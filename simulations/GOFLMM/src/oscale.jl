## Paper 0 option of the vendored copy (17 Nov 2026): normalisation of the primary marks of the projected
## processes. Not part of GOFLMM.jl upstream; the only hook is one line in `sweep_processes!` (pipeline.jl).
##
## With `O_SCALE[] = :sigma` (the default) the primary marks of `O` and `O_l` are `R ê / σ̂`, as before (the
## scaling of `sweep_processes!` is unchanged, bit for bit). With `O_SCALE[] = :norm` they are `R ê / σ̃` with
## `σ̃ = ‖R ê‖ / √r`, `r = rank R`, so that the primary marks have norm `√r`. The secondary processes (the
## simulated Gaussian construction), the process `F` and the p-value rules are unchanged; since the statistics are
## positively 1-homogeneous in the marks, every observed O-type statistic is the `:sigma` one divided by the radial
## factor `d = ‖R ê‖ / (σ̂ √r)` ([`o_radial_factor`](@ref)), and the p-values of every scale, of the min-p rule and
## of the standardised-maximum (`adaptive`) rule are computed from these statistics as usual.


"Normalisation of the primary marks of the O-type processes: `:sigma` (`R ê / σ̂`, default) or `:norm` (`R ê / σ̃`, `σ̃ = ‖R ê‖ / √r`)."
const O_SCALE = Ref(:sigma)

"If positive, the rank `r` used for `σ̃` instead of [`o_rank`](@ref) (e.g. an exact rank computed by the caller)."
const O_RANK = Ref(0)

"""
If `true`, `sweep_processes!` skips the statistics of `F` (an O-only test: the statistics and p-values of `F` in the
result are then meaningless and must not be used). Paper 0's reruns of the expensive cells (17 Nov 2026); the
projected processes do not depend on it.
"""
const SKIP_F = Ref(false)

"""
Paper 0 (17 Nov 2026, pilot): if `true`, `gof` adds the process `O_∅` (column name `O0`, the member S = ∅ of the O_S
family): the marks of `O` (the same primary and secondary marks, under either `O_SCALE`) ordered by the fitted fixed
part `Xβ̂` (the ordering of `F`, ties as for `F`), as an extra element `ProcessO_l` with `l = 0` at the end of
`procsO_ls`, i.e. the last column of `p_vals`, `stats`, `p_minp`, `p_adapt`. Every other column is unchanged; with
`false` (default) the package is as before.
"""
const O_EMPTY = Ref(false)

"""
Paper 0 (17 Nov 2026, O_∅ full run): if `true` (with `O_EMPTY[] = true`), `sweep_processes!` computes the statistics
of the last process (O_∅) only; the statistics and p-values of every other process are then meaningless.
"""
const ONLY_O0 = Ref(false)

"""
Paper 0 (18 Nov 2026, null rates with non-Gaussian errors): the law of the errors ε drawn by `update_random!`
(`simulate.jl`, the data of `paper_lmm` / `redraw!` and of every other simulated design), before the multiplication by σ:

* `:gauss` (default): `randn!(ε)`, exactly the call made before the option existed (the same random stream, bit for bit);
* `:t5`: Student t with 5 degrees of freedom divided by √(5/3), i.e. `z √(3/w)` with `z` standard Gaussian and `w` the
  sum of 5 squared standard Gaussians (mean 0, variance 1, skewness 0, kurtosis 9);
* `:chisq4`: `(w − 4)/√8` with `w` the sum of 4 squared standard Gaussians (mean 0, variance 1, skewness √2, kurtosis 6);
* `:hetero`: `s_i z_i` with `z_i` standard Gaussian and `s_i = 0.75 + 0.25 (x₁ᵢ + x₂ᵢ)`, `x₁`, `x₂` the columns 2 and 3 of
  the fixed design (unequal variances, linear in the fixed prediction 1 + x₁ + x₂ of the simulation designs; with
  x₁, x₂ ~ U(0, 1) the mean of `s_i` is 1 and the mean of `s_i²` is 1 + 1/96).

The random effects stay Gaussian. `:t5` and `:chisq4` consume 6 and 4 Gaussians per observation from the same stream,
so the random effects and the secondary processes of a replicate differ from those of the Gaussian replicate with the
same seed (the covariates, drawn before, are the same); `:hetero` consumes the stream as `:gauss`.
"""
const ERROR_LAW = Ref(:gauss)

"Draw the errors of [`ERROR_LAW`](@ref) into `ϵ` (before the multiplication by σ); `X` is the fixed design (used by `:hetero`)."
function draw_errors!(ϵ::AbstractVector{T}, X::AbstractMatrix) where {T}
    law = ERROR_LAW[]

    if law == :gauss
        randn!(ϵ)
    elseif law == :t5
        @inbounds for i in eachindex(ϵ)
            z = randn(T)
            w = zero(T)
            for _ in 1:5
                w += randn(T)^2
            end
            ϵ[i] = z * sqrt(3 / w)              # (z / √(w/5)) / √(5/3)
        end
    elseif law == :chisq4
        @inbounds for i in eachindex(ϵ)
            w = zero(T)
            for _ in 1:4
                w += randn(T)^2
            end
            ϵ[i] = (w - 4) / sqrt(T(8))
        end
    elseif law == :hetero
        size(X, 2) >= 3 && size(X, 1) == length(ϵ) || throw(ArgumentError("ERROR_LAW = :hetero needs the columns x₁, x₂ of the fixed design"))
        randn!(ϵ)
        @inbounds for i in eachindex(ϵ)
            ϵ[i] *= 0.75 + 0.25 * (X[i, 2] + X[i, 3])
        end
    else
        throw(ArgumentError("GOFLMM.ERROR_LAW must be :gauss, :t5, :chisq4 or :hetero, got :$law"))
    end

    return ϵ
end


"""
Relative tolerance of the numerical ranks in [`o_rank`](@ref): a pivot of a pivoted Cholesky factor counts if it
exceeds `O_RANK_RTOL` times the largest diagonal entry of the factorised Gram matrix (`ZᵀZ`, resp. `XᵀX` for
`XᵀQX`). The ranks stored in the factors (`CholPivoted.rank`, LAPACK's default tolerance relative to each Schur
block) are not used: they count rounding-level pivots of Schur blocks that vanish in exact arithmetic (e.g. the
intercepts of a level nested in another, or `x` columns of `X` that lie in `col(Z)`).
"""
const O_RANK_RTOL = 1e-10

"Pivots of a diagonal block of the blocked pivoted Cholesky factor above `τ`."
dblock_rank(b::DiagonalDBlock, τ) = count(>(τ), b.M.diag)
dblock_rank(b::BlockDiagonalDBlock, τ) = sum(chol_rank(c, τ) for c in b.chol_M; init=0)
dblock_rank(b::DenseDBlock, τ) = chol_rank(b.chol_M, τ)

"Pivots (squared diagonal of `U`, non-increasing) of a pivoted Cholesky factor above `τ`."
chol_rank(c::CholPivoted, τ) = count(i -> c.U[i, i]^2 > τ, 1:c.rank)

"Largest diagonal entry of `A = ZᵀZ`: the largest sum of squares of a column of `Z`."
function max_diag_A(ran_efs)
    m = 0.0
    for re in ran_efs
        k, ng = Int(re.groups.k), Int(re.groups.n)
        acc = zeros(k, ng)
        for (i, g) in enumerate(re.groups.refs), c in 1:k
            acc[c, g] += re.Z[c, i]^2
        end
        m = max(m, maximum(acc; init=0.0))
    end
    return m
end

"Rank of `A = ZᵀZ` from the blocked pivoted Cholesky factor `chol_A` (pivots above `O_RANK_RTOL` times the largest diagonal entry of `A`)."
rank_A(chol_A::SCBC, ran_efs) = (τ = O_RANK_RTOL * max_diag_A(ran_efs); sum(dblock_rank(b, τ) for b in chol_A.dblocks; init=0))

"""
    o_rank(lmm)

The rank `r` of the projection of the O-type marks, from the package's pivoted Cholesky factors (pivots above the
relative tolerance `O_RANK_RTOL`): `N − rank(ZᵀZ) − rank(XᵀQX)` for `LMM_P1` (`R = I − [X, Z][X, Z]⁺`,
`Q = I − Z Z⁺`) and `N − rank(ZᵀZ)` for `LMM_P` (`Q`). `O_RANK[]`, if positive, replaces it.
"""
function o_rank(lmm::LMM)
    O_RANK[] > 0 && return O_RANK[]
    rA = rank_A(lmm.chol_A, lmm.ran_efs)
    lmm isa LMM_P && return Int(lmm.N) - rA
    lmm isa LMM_P1 || throw(ArgumentError("o_rank: only LMM_P and LMM_P1 are supported"))
    τX = O_RANK_RTOL * maximum(sum(abs2, lmm.X; dims=1); init=0.0)
    return Int(lmm.N) - rA - chol_rank(lmm.cholXtPX, τX)
end


"""
    o_radial_factor(lmm, eO=project_O(residuals)) -> d

The radial factor `d = ‖R ê‖ / (σ̂ √r)` of a fitted model (`R ê` the projected residual `eO` of the model plan,
`r = o_rank(lmm)`). Under `O_SCALE[] = :norm` every observed O-type statistic is the `:sigma` statistic divided by `d`.
"""
function o_radial_factor(lmm::LMM{T}, eO::AbstractVector{T}) where {T}
    return norm(eO) / (lmm.σ * sqrt(T(o_rank(lmm))))
end

o_radial_factor(g) = o_radial_factor(g.lmm, g.plan.eO)


"""
The scaling of the primary O-type marks in `sweep_processes!`: `s1 = 1/(σ̂ √N)` under `:sigma` (returned unchanged),
`√r / (‖R ê‖ √N)` under `:norm` (`s1` if `R ê = 0`).
"""
function o_primary_scale(s1::T, lmm, plan, multiplier::Symbol) where {T}
    O_SCALE[] == :sigma && return s1
    O_SCALE[] == :norm || throw(ArgumentError("GOFLMM.O_SCALE must be :sigma or :norm, got :$(O_SCALE[])"))
    multiplier == :gaussian || throw(ArgumentError("O_SCALE = :norm is defined for the Gaussian construction only"))
    nrm = norm(plan.eO)
    nrm > 0 || return s1
    return sqrt(T(o_rank(lmm))) / (nrm * sqrt(T(lmm.N)))
end
