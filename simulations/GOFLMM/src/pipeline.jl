## Row-blocked evaluation of the test.
##
## Every operation on the `n_p × N` process matrices is a right-multiplication that acts on each
## replicate (row) separately. The replicates are therefore processed in blocks of `R` rows: for
## one block, the pseudo-residuals, the marks of all processes, the processes and their
## statistics are computed while the block is in the cache, instead of streaming full
## `n_p × N` matrices through memory for every step. Only the operations in the random-effect
## space (the substitutions with the blocked Cholesky factors, whose dense blocks are best
## applied to all replicates at once) run on full `n_p × q` matrices, between two sweeps over the
## blocks.
##
## Let the pseudo-outcome be `y# = Xβ̂ + x` (row form), with `x = σ̂ u`, `u = ξ₀ + ξ₁ Zλᵀ` for
## Gaussian multipliers and `x = u = (R ⊙ ê B) A` for the wild bootstrap. The GLS refit gives the
## secondary residual `e# = x − C Xᵀ` with `C = (x V⁻¹ X) H⁻¹` (`Xβ̂` is reproduced by the refit
## and drops out). Since `V⁻¹ = B Bᵀ` (`BᵀVB = I`),
##
##     x V⁻¹ X = (x B)(Bᵀ X) = x U_F + G_B W_F,        U_F = BᵀX,  W_F = Zλᵀ U_F,
##
## where `x B = x + G_B Zλᵀ` and `G_B = −(x Zλ) R⁻¹ (I + Rᵀ)⁻¹` (`apply_B!`). The marks are
##
##     F:  e# B = x + G_B Zλᵀ − C (Xᵀ B),
##     O:  e# Q = x − H Zᵀ − C (Xᵀ Q),                 H = (x Z) A⁺  (Q = I − Z A⁺ Zᵀ, A = ZᵀZ),
##
## (similarly for the projections of `LMM_P1` and `LMM_P2`), so a block needs a pass over the
## observations for the reductions `u Z` and `u U_F`, the solves in the random-effect space, and a
## pass that forms the marks. Row 1 is the observed residual `ê`, whose marks `ê B` and `ê Q` are
## computed once per model. The scale `σ̂` of `x` cancels against the scaling `1/(σ̂ √N)` of the
## processes.
##
## The random draws are the same as in the unblocked implementation, from the same streams (one
## `Xoshiro` stream per chunk of `RNG_CHUNK` columns of the `n_p × N` matrix, see
## `threaded_randn!`): only the order of the floating-point operations differs, so the statistics
## agree to rounding and the p-values are the same.



## Block layout


"""
Rows per block. 32 was the fastest of 4–64 for all designs of the simulation study at
`N = 1000–32000` (2 threads, M2 Max): smaller blocks cost more per-group and per-level passes than
they gain in the cache. It does not depend on `N` or on the number of threads (the results do not
depend on it either).
"""
block_rows(N) = 32



## Random draws in the block layout


"""
    randn_step(rng::Xoshiro, s, wi, ki) -> (x, s)

One draw of `randn(rng)` from the state `s = (s0, s1, s2, s3)` of `rng`, held in registers by the
caller (`wi`, `ki`: the ziggurat tables of `Random`, passed in so that they are not reloaded): the
number and the new state. The rare second tries of the ziggurat go through
`Random.randn_unlikely` (with the state written back to `rng`), so a sequence of steps gives the
numbers and the final state of the same sequence of calls `randn(rng)`. Only used if
[`check_randn`](@ref) found it identical to `randn` (`FAST_RANDN`).
"""
@inline function randn_step(rng::Xoshiro, s::NTuple{4,UInt64}, wi::Vector{Float64}, ki::Vector{UInt64})
    s0, s1, s2, s3 = s

    # xoshiro256++, as `rand(rng, UInt64)`
    tmp = s0 + s3
    res = ((tmp << 23) | (tmp >> 41)) + s0
    t = s1 << 17
    s2 ⊻= s0
    s3 ⊻= s1
    s1 ⊻= s2
    s0 ⊻= s3
    s2 ⊻= t
    s3 = (s3 << 45) | (s3 >> 19)

    # the ziggurat of `randn`, with `rand(rng, UInt52()) = rand(rng, UInt64) >>> 12`
    u = res >>> 12
    rabs = Int64(u >> 1)
    idx = rabs & 0xFF
    x = @inbounds ifelse(u % Bool, -rabs, rabs) * wi[idx+1]

    if !(@inbounds rabs < ki[idx+1])
        rng.s0, rng.s1, rng.s2, rng.s3 = s0, s1, s2, s3
        x = Random.randn_unlikely(rng, idx, rabs, x)
        s0, s1, s2, s3 = rng.s0, rng.s1, rng.s2, rng.s3
    end

    return x, (s0, s1, s2, s3)
end


"Whether [`randn_step`](@ref) is used; set at load time by [`check_randn`](@ref)."
const FAST_RANDN = Ref(false)


"`A[1:n, j] = randn(rng)` for `j` in `cols`, in this order (as `randn!(rng, view(A, 1:n, cols))`)."
function randn_columns!(A::AbstractMatrix{Float64}, rng::Xoshiro, cols, n)
    if !FAST_RANDN[]
        @inbounds for j in cols, r in 1:n
            A[r, j] = randn(rng)
        end

        return A
    end

    s = (rng.s0, rng.s1, rng.s2, rng.s3)
    wi = Random.wi
    ki = Random.ki

    @inbounds for j in cols, r in 1:n
        x, s = randn_step(rng, s, wi, ki)
        A[r, j] = x
    end

    rng.s0, rng.s1, rng.s2, rng.s3 = s
    return A
end


"As [`randn_columns!`](@ref) for the `n_p × N` matrix whose rows `(b − 1)R .+ (1:R)` are the blocks `Ξ0[:, :, b]`."
function randn_blocks!(Ξ0::Array{Float64,3}, rng::Xoshiro, cols, n_p)
    R = size(Ξ0, 1)
    nb = cld(n_p, R)

    if !FAST_RANDN[]
        @inbounds for j in cols, b in 1:nb, m in 1:min(R, n_p - (b - 1) * R)
            Ξ0[m, j, b] = randn(rng)
        end

        return Ξ0
    end

    s = (rng.s0, rng.s1, rng.s2, rng.s3)
    wi = Random.wi
    ki = Random.ki

    @inbounds for j in cols, b in 1:nb, m in 1:min(R, n_p - (b - 1) * R)
        x, s = randn_step(rng, s, wi, ki)
        Ξ0[m, j, b] = x
    end

    rng.s0, rng.s1, rng.s2, rng.s3 = s
    return Ξ0
end


"Check that [`randn_step`](@ref) reproduces `randn` (numbers and state); sets `FAST_RANDN`."
function check_randn()
    FAST_RANDN[] = true
    ok = true

    for seed in (1, 20260925, 0x9e3779b97f4a7c15)
        A = zeros(300, 200)
        B = zeros(300, 200)
        C = zeros(8, 200, 38)
        r1 = Xoshiro(seed)
        r2 = Xoshiro(seed)
        r3 = Xoshiro(seed)
        randn!(r1, view(A, :, 1:200))
        randn_columns!(B, r2, 1:200, 300)
        randn_blocks!(C, r3, 1:200, 300)
        ok &= A == B && r1 == r2 && r1 == r3 && all(A[r, j] == C[mod1(r, 8), j, cld(r, 8)] for r in 1:300, j in 1:200)
    end

    FAST_RANDN[] = ok
    return ok
end



"""
Gaussian draws: `ξ₀` (`n_p × N`, as the old `E`) into the blocks `Ξ0[:, :, b]` and `ξ₁` (`n_p × q`,
as the old `M`) into the rows `1:n_p` of `Ξ1`, from the same chunk streams as `threaded_randn!`.
"""
function draw_gaussian!(Ξ0::Array{T,3}, Ξ1::Matrix{T}, n_p) where {T}
    N = size(Ξ0, 2)
    q = size(Ξ1, 2)
    chunks0 = fixed_chunks(N)
    seeds0 = chunk_seeds(chunks0)
    chunks1 = fixed_chunks(q)
    seeds1 = chunk_seeds(chunks1)
    n0 = length(chunks0)

    Threads.@threads for c in 1:(n0+length(chunks1))
        if c <= n0
            randn_blocks!(Ξ0, Xoshiro(seeds0[c]), chunks0[c], n_p)
        else
            randn_columns!(Ξ1, Xoshiro(seeds1[c-n0]), chunks1[c-n0], n_p)
        end
    end

    return Ξ0
end



"""
Rademacher signs into the blocks `Ξ0[:, :, b]`: for every column, `rand!(rng, v, (−1, 1))` for its
`n_p` entries, from one stream per chunk of `RNG_CHUNK` columns (as the draws of `randn`).
"""
function draw_signs!(Ξ0::Array{T,3}, n_p) where {T}
    R = size(Ξ0, 1)
    chunks = fixed_chunks(size(Ξ0, 2))
    seeds = chunk_seeds(chunks)
    signs = (-one(T), one(T))

    Threads.@threads for c in eachindex(chunks)
        v = Vector{T}(undef, n_p)
        rng = Xoshiro(seeds[c])

        for j in chunks[c]
            rand!(rng, v, signs)

            @inbounds for b in 1:cld(n_p, R), m in 1:min(R, n_p - (b - 1) * R)
                Ξ0[m, j, b] = v[(b-1)*R+m]
            end
        end
    end

    return Ξ0
end



## Kernels on one block of rows (serial; the blocks run in parallel)


"`U[m, i] += α Σ_c G[r0 + m, off + (refs[i] − 1) k + c] Y[c, i]`: the level's terms `G Yᵀ` of the block."
function add_level_terms!(U::Matrix{T}, α::T, G::Matrix{T}, r0::Int, refs::Vector{Int32}, off::Int, k::Int, Y::Matrix{T}) where {T}
    R, N = size(U)

    @turbo for i in 1:N, m in 1:R
        acc = zero(T)

        for c in 1:k
            acc += G[r0+m, off+(refs[i]-1)*k+c] * Y[c, i]
        end

        U[m, i] = muladd(α, acc, U[m, i])
    end

    return U
end


"`M[r0 + m, cols_g] = Σ_{i ∈ g} U[m, i] Y_g[i, :]` for every group `g` of the level `Z` (`MatrixZ_l`)."
function reduce_groups!(M::Matrix{T}, r0::Int, U::Matrix{T}, Z::MatrixZ_l{T}, perm::Vector{Int}) where {T}
    R = size(U, 1)

    @inbounds for g in 1:Z.n
        Zg = Z.Zs[g]
        p0 = first(Z.row_ranges[g]) - 1
        c0 = first(Z.col_ranges[g]) - 1
        ng = size(Zg, 1)
        k = size(Zg, 2)

        @turbo for c in 1:k, m in 1:R
            acc = zero(T)

            for ii in 1:ng
                acc += U[m, perm[p0+ii]] * Zg[ii, c]
            end

            M[r0+m, c0+c] = acc
        end
    end

    return M
end


"`S[r0 + m, c] = Σ_i U[m, i] V[i, c]`."
function reduce_dense!(S::Matrix{T}, r0::Int, U::Matrix{T}, V::Matrix{T}) where {T}
    R, N = size(U)
    p = size(V, 2)

    @turbo for c in 1:p, m in 1:R
        acc = zero(T)

        for i in 1:N
            acc += U[m, i] * V[i, c]
        end

        S[r0+m, c] = acc
    end

    return S
end


"""
The base and rank part of the marks of a block: `EF = s (x − C UFᵀ)` and `EO = s (x − D VOᵀ)`, with
the base `x[m, i] = Ξ[m, i] w[i]` of the pseudo-residuals (`w = 1`, or `ê B` for the wild bootstrap).
"""
function marks_base!(EF::Matrix{T}, EO::Matrix{T}, s::T, Ξ::AbstractMatrix{T}, w::Vector{T}, C::Matrix{T}, D::Matrix{T},
    r0::Int, UF::Matrix{T}, VO::Matrix{T}) where {T}
    rank_marks!(EF, s, Ξ, w, C, r0, UF)
    rank_marks!(EO, s, Ξ, w, D, r0, VO)
    return nothing
end


# One loop nest per mark: `@turbo` (LoopVectorization 0.12) truncates the second of two sibling
# inner loops with different trip counts (here `p` and `pO = 2p` for `LMM_P2`).
function rank_marks!(E::Matrix{T}, s::T, Ξ::AbstractMatrix{T}, w::Vector{T}, D::Matrix{T}, r0::Int, V::Matrix{T}) where {T}
    R, N = size(E)
    p = size(V, 2)

    @turbo for i in 1:N, m in 1:R
        a = zero(T)

        for c in 1:p
            a += D[r0+m, c] * V[i, c]
        end

        E[m, i] = s * (Ξ[m, i] * w[i] - a)
    end

    return E
end


"""
The terms of one level in the marks of a block: `EF += s (Ξ1 + GB) Zλᵀ` and `EO += s (Ξ1 Zλᵀ − GO Yᵀ)`,
with `Y = Z` (or `Zλ` for `LMM_P2`), the rows `r0 .+ (1:R)` of the random-effect matrices and the
columns of the groups `refs` of the observations.
"""
function marks_level!(EF::Matrix{T}, EO::Matrix{T}, s::T, Ξ1::Matrix{T}, GB::Matrix{T}, GO::Matrix{T}, r0::Int,
    refs::Vector{Int32}, off::Int, k::Int, Zλ::Matrix{T}, Y::Matrix{T}) where {T}
    R, N = size(EF)

    @turbo for i in 1:N, m in 1:R
        f = zero(T)
        o = zero(T)

        for c in 1:k
            col = off + (refs[i] - 1) * k + c
            ξ = Ξ1[r0+m, col]
            f += (ξ + GB[r0+m, col]) * Zλ[c, i]
            o += ξ * Zλ[c, i] - GO[r0+m, col] * Y[c, i]
        end

        EF[m, i] = muladd(s, f, EF[m, i])
        EO[m, i] = muladd(s, o, EO[m, i])
    end

    return nothing
end



## Processes of one block: the marks `E` (natural order) are ordered by `perm`, summed
## (indicator weights) or smoothed (quintic weights), and reduced to the KS and CvM statistics.


"Prefix fast path, used only when every finite smoothing window contains its own threshold alone."
function cumsum_stats!(ks::Vector{T}, ss::Vector{T}, W::Matrix{T}, E::Matrix{T}, perm::Vector{Int32}) where {T}
    R, N = size(E)

    if isempty(W)
        @turbo for m in 1:R
            a = zero(T)
            mx = zero(T)
            s = zero(T)

            for j in 1:N
                a += E[m, perm[j]]
                mx = max(mx, abs(a))
                s = muladd(a, a, s)
            end

            ks[m] = mx
            ss[m] = s
        end
    else
        @turbo for m in 1:R
            a = zero(T)
            mx = zero(T)
            s = zero(T)

            for j in 1:N
                a += E[m, perm[j]]
                W[m, j] = a
                mx = max(mx, abs(a))
                s = muladd(a, a, s)
            end

            ks[m] = mx
            ss[m] = s
        end
    end

    return nothing
end

"""
Exact threshold statistics for indicator weights. `ends` contains the last index of each
equal-value block. Only completed blocks contribute to KS; every member of a block receives
its common endpoint value, retaining the empirical measure's multiplicity in the CvM sum.
"""
function indicator_stats!(ks::Vector{T}, ss::Vector{T}, W::Matrix{T}, E::Matrix{T},
                          perm::Vector{Int32}, ends::Vector{Int32}) where {T}
    # With no ties, use the unchanged prefix kernel. Besides being faster, this
    # preserves its floating-point accumulation and fused square-sum exactly.
    length(ends) == size(E, 2) && return cumsum_stats!(ks, ss, W, E, perm)
    store = !isempty(W)
    @inbounds for m in axes(E, 1)
        a = zero(T)
        mx = zero(T)
        s = zero(T)
        first = 1
        for last in ends
            for j in first:last
                a += E[m, perm[j]]
            end
            mx = max(mx, abs(a))
            s = muladd(T(last - first + 1), a * a, s)
            if store
                for j in first:last
                    W[m, j] = a
                end
            end
            first = last + 1
        end
        ks[m] = mx
        ss[m] = s
    end
    return nothing
end

"""
`Es[m, j, g] = E[8(g − 1) + m, perm[j]]`: the marks in the order of the process, in sub-blocks of 8 rows
(each `8 × N` sub-block contiguous, as the band sweep reads it).
"""
function gather_sorted!(Es::Array{T,3}, E::Matrix{T}, perm::Vector{Int32}) where {T}
    N = size(E, 2)
    G = size(Es, 3)

    @turbo for g in 1:G, j in 1:N, m in 1:8
        Es[m, j, g] = E[8*(g-1)+m, perm[j]]
    end

    return Es
end


"KS and CvM statistics of the processes `W[m, :, g]` of the rows `8(g − 1) + m`."
function sub_block_stats!(ks::Vector{T}, ss::Vector{T}, W::Array{T,3}) where {T}
    N = size(W, 2)
    G = size(W, 3)

    @turbo for g in 1:G, m in 1:8
        mx = zero(T)
        s = zero(T)

        for j in 1:N
            w = W[m, j, g]
            mx = max(mx, abs(w))
            s = muladd(w, w, s)
        end

        ks[8*(g-1)+m] = mx
        ss[8*(g-1)+m] = s
    end

    return nothing
end



## Two Float64 lanes of one SIMD register (NEON, SSE2) for the band sweep: the moments of eight
## rows stay in registers (tuples of `Float64`s are not vectorized reliably by the compiler).

const Lanes = NTuple{2,Core.VecElement{Float64}}

@inline lanes(x::Float64) = (Core.VecElement(x), Core.VecElement(x))

@inline lanes_load(A::AbstractMatrix{Float64}, i, j) = @inbounds (Core.VecElement(A[i, j]), Core.VecElement(A[i+1, j]))

@inline function lanes_store!(A::AbstractMatrix{Float64}, i, j, x::Lanes)
    @inbounds A[i, j] = x[1].value
    @inbounds A[i+1, j] = x[2].value
    return nothing
end

@inline ladd(a::Lanes, b::Lanes) = Base.llvmcall("""
    %r = fadd <2 x double> %0, %1
    ret <2 x double> %r""", Lanes, Tuple{Lanes,Lanes}, a, b)

@inline lsub(a::Lanes, b::Lanes) = Base.llvmcall("""
    %r = fsub <2 x double> %0, %1
    ret <2 x double> %r""", Lanes, Tuple{Lanes,Lanes}, a, b)

# a b + c, fused (`contract`)
@inline lfma(a::Lanes, b::Lanes, c::Lanes) = Base.llvmcall("""
    %m = fmul contract <2 x double> %0, %1
    %r = fadd contract <2 x double> %m, %2
    ret <2 x double> %r""", Lanes, Tuple{Lanes,Lanes,Lanes}, a, b, c)


# `H` registers: rows `m0 + 1 : m0 + 2H`
@inline hload(A, m0, j, ::Val{H}) where {H} = ntuple(h -> lanes_load(A, m0 + 2h - 1, j), Val(H))

@inline function hstore!(A, m0, j, x::NTuple{H,Lanes}) where {H}
    for h in 1:H
        lanes_store!(A, m0 + 2h - 1, j, x[h])
    end
end

@inline hadd(a::NTuple{H,Lanes}, b::NTuple{H,Lanes}) where {H} = ntuple(h -> ladd(a[h], b[h]), Val(H))

@inline hsub(a::NTuple{H,Lanes}, b::NTuple{H,Lanes}) where {H} = ntuple(h -> lsub(a[h], b[h]), Val(H))

@inline hfma(e::NTuple{H,Lanes}, c::Float64, s::NTuple{H,Lanes}) where {H} = (cv = lanes(c); ntuple(h -> lfma(e[h], cv, s[h]), Val(H)))


"""
Coefficients `k_a` of `p(w − d) = Σ_a k_a wᵃ` for the quintic weight `p(x) = 1 − 10x³ + 15x⁴ − 6x⁵`
(the closed form of [`shifted_coefficients`](@ref)).
"""
@inline function quintic_coefficients(d::T) where {T}
    q = -d
    q2 = q * q
    q3 = q2 * q
    q4 = q2 * q2
    q5 = q4 * q
    return (1 - 10q3 + 15q4 - 6q5, -30q2 + 60q3 - 30q4, -30q + 90q2 - 60q3, -10 + 60q - 60q2, 15 - 30q, T(-6))
end


"The last index of the smoothing band of every threshold: `rend[j] = max{i : λ(v_i − v_j) < 1}` (`v` sorted)."
function band_ends(v::Vector{T}, λ::T) where {T}
    N = length(v)
    rend = Vector{Int32}(undef, N)
    r = 0

    @inbounds for j in 1:N
        r = max(r, j)

        while r < N && λ * (v[r+1] - v[j]) < one(T)
            r += 1
        end

        rend[j] = r
    end

    return rend
end


"""
    band_sweep!(W, Es, m0, v, λ, chunks, rend, Val(H))

The smoothed processes of the rows `m0 .+ (1:2H)` of the sorted marks `Es` at the thresholds `v`:
`W[:, j] = Σ_{i<j} e_i + Σ_{j ≤ i ≤ rend[j]} e_i p(λ(v_i − v_j))`, by the moment sweep of
[`band_part!`](@ref) (moments about the first threshold of every chunk) with the moments in registers.
"""
function band_sweep!(W::AbstractMatrix{Float64}, Es::AbstractMatrix{Float64}, m0::Int, v::Vector{Float64}, λ::Float64,
    chunks::Vector{UnitRange{Int}}, rend::Vector{Int32}, ::Val{H}) where {H}
    z = ntuple(_ -> lanes(0.0), Val(H))
    a = z

    @inbounds for chunk in chunks
        j0 = first(chunk)
        c = v[j0]
        r = j0 - 1
        s0 = s1 = s2 = s3 = s4 = s5 = z

        for j in chunk
            # drop `j − 1`, which left the band
            if j > j0
                e = hload(Es, m0, j - 1, Val(H))
                w = λ * (v[j-1] - c)
                c1 = -w
                c2 = c1 * w
                c3 = c2 * w
                c4 = c3 * w
                c5 = c4 * w
                s0 = hsub(s0, e)
                s1 = hfma(e, c1, s1)
                s2 = hfma(e, c2, s2)
                s3 = hfma(e, c3, s3)
                s4 = hfma(e, c4, s4)
                s5 = hfma(e, c5, s5)
            end

            # add the indices that entered the band
            re = Int(rend[j])

            for i in (r+1):re
                e = hload(Es, m0, i, Val(H))
                w = λ * (v[i] - c)
                c2 = w * w
                c3 = c2 * w
                c4 = c3 * w
                c5 = c4 * w
                s0 = hadd(s0, e)
                s1 = hfma(e, w, s1)
                s2 = hfma(e, c2, s2)
                s3 = hfma(e, c3, s3)
                s4 = hfma(e, c4, s4)
                s5 = hfma(e, c5, s5)
            end

            r = max(r, re)
            k0, k1, k2, k3, k4, k5 = quintic_coefficients(λ * (v[j] - c))
            hstore!(W, m0, j, hfma(s5, k5, hfma(s4, k4, hfma(s3, k3, hfma(s2, k2, hfma(s1, k1, hfma(s0, k0, a)))))))
            a = hadd(a, hload(Es, m0, j, Val(H)))
        end
    end

    return W
end


"Registers of [`band_sweep!`](@ref): 8 rows at a time."
const BAND_REGISTERS = 4



## Workspace


"Scratch of one task of the sweeps over the blocks."
struct BlockScratch{T}
    U::Matrix{T}        # R × N: u; then the sorted marks of a smoothed process
    EF::Matrix{T}       # R × N: marks of F
    EO::Matrix{T}       # R × N: marks of O and O_l
    W::Matrix{T}        # R × N: a process at the sorted thresholds
    ks::Vector{T}
    ss::Vector{T}
end


BlockScratch{T}(R, N) where {T} = BlockScratch{T}(Matrix{T}(undef, R, N), Matrix{T}(undef, R, N),
    Matrix{T}(undef, R, N), Matrix{T}(undef, R, N), zeros(T, R), zeros(T, R))



"""
    Workspace{T}

The arrays of a test that depend on the dimensions only (`N`, `q`, `n_p`, `L`): the random draws
in blocks of `R` rows, the `n_p × q` matrices of the random-effect space (rows padded to `nb R`)
and the per-task scratch.
"""
struct Workspace{T}
    R::Int
    nb::Int
    n_p::Int
    Ξ0::Array{T,3}      # R × N × nb: ξ₀ (Gaussian) or the signs (wild bootstrap), block b = rows (b − 1)R .+ (1:R)
    Ξ1::Matrix{T}       # nb R × q: ξ₁ (Gaussian) or G_A = (R ⊙ ê B) Zλ (I + R)⁻¹ (wild bootstrap)
    MZ::Matrix{T}       # u Z, then H = u Z A⁺
    MB::Matrix{T}       # u Zλ; workspace of the solves
    GB::Matrix{T}       # G_B = −(u Zλ) R⁻¹ (I + Rᵀ)⁻¹
    MO::Matrix{T}       # LMM_P2: (u − (u X H⁻¹) Xᵀ) Zλ C⁻¹ (empty otherwise)
    scratch::Vector{BlockScratch{T}}
end


function Workspace{T}(N, q, n_p, L, with_MO::Bool=false) where {T}
    R = block_rows(N)
    R % 8 == 0 || throw(ArgumentError("the block rows must be a multiple of 8 (band sweep)"))
    nb = cld(n_p, R)
    n_pp = nb * R
    Ξ0 = zeros(T, R, N, nb)                     # padding rows stay zero
    Ξ1 = zeros(T, n_pp, q)
    mat() = Matrix{T}(undef, n_pp, q)
    MO = with_MO ? mat() : Matrix{T}(undef, 0, 0)
    scratch = [BlockScratch{T}(R, N) for _ in 1:Threads.nthreads()]
    return Workspace{T}(R, nb, n_p, Ξ0, Ξ1, mat(), mat(), mat(), MO, scratch)
end



"""
    ModelPlan{T}

The quantities of the fitted model used by the sweeps (rows `r` of the `nb R × ⋅` matrices are the
replicates):

* `UF = BᵀX` (`N × p`), with `WF = Zλᵀ UF`: `x V⁻¹ X = x UF + G_B WF`;
* `U1` (`N × p1`): the reductions `S = u U1`, `U1 = [UF]`, `[UF (XᵀQ)ᵀ]` (`LMM_P1`) or `[UF XH⁻¹]` (`LMM_P2`);
* `VO` (`N × pO`) and `D` (`nb R × pO`): the rank part `D VOᵀ` of the O marks;
* `eF = ê B`, `eO = ê P_O`: the marks of the observed residual (row 1);
* `C = (x V⁻¹ X) H⁻¹` per replicate, the scalings, and the per-level operators `Λ`.
"""
struct ModelPlan{T}
    UF::Matrix{T}
    U1::Matrix{T}
    WF::Matrix{T}
    VO::Matrix{T}
    eF::Vector{T}
    eO::Vector{T}
    P::Matrix{T}                    # LMM_P2: Zλᵀ X
    W2::Matrix{T}                   # LMM_P2: Zλᵀ X H⁻¹
    S::Matrix{T}                    # nb R × p1
    C::Matrix{T}                    # nb R × p
    D::Matrix{T}                    # nb R × pO
    tmp::Matrix{T}                  # nb R × max(p1, pO)
    lambda_ops::Vector{BlockOperator{T}}
    w::Vector{T}                    # base weights of the pseudo-residuals: 1, or ê B (wild bootstrap)
end


"`X ← X P_O`, the projection of the O processes of the model type, for a matrix `X` with few rows."
function project_O(X::Matrix{T}, lmm) where {T}
    q = size(lmm.chol_B, 1)
    n = size(X, 1)
    Y = copy(X)
    return mult_P!(Y, similar(Y), similar(Y), zeros(T, n, max(q, size(lmm.X, 2))), zeros(T, n, max(q, size(lmm.X, 2))), lmm)
end


"`X ← X B`, the whitening, for a matrix `X` with few rows."
function whiten(X::Matrix{T}, lmm) where {T}
    q = size(lmm.chol_B, 1)
    n = size(X, 1)
    Y = copy(X)
    return mult_Vi05!(Y, similar(Y), similar(Y), zeros(T, n, q), zeros(T, n, q), zeros(T, n, q), lmm)
end


"`(X Zλ)ᵀ` (`q × n`) for a matrix `X` with few rows."
Zλt_times(X::Matrix{T}, lmm) where {T} = Matrix(multZλ!(zeros(T, size(X, 1), size(lmm.chol_B, 1)), similar(X), lmm.ran_efs, X)')


function ModelPlan(lmm::LMM{T}, n_pp, multiplier::Symbol) where {T}
    p = size(lmm.X, 2)
    Xt = Matrix(lmm.X')
    UF = Matrix(whiten(Xt, lmm)')
    WF = Zλt_times(Matrix(UF'), lmm)
    eh = lmm.y - lmm.X * lmm.β
    eF = vec(whiten(Matrix(eh'), lmm))
    eO = vec(project_O(Matrix(eh'), lmm))
    empty = Matrix{T}(undef, 0, 0)

    if lmm isa LMM_P
        U1, VO, P, W2, pO = UF, Matrix(project_O(Xt, lmm)'), empty, empty, p
    elseif lmm isa LMM_P1
        U1, VO, P, W2, pO = [UF Matrix(lmm.XtP')], Matrix(lmm.XtP'), empty, empty, p
    else
        U1, VO, P, W2, pO = [UF lmm.XHi], [lmm.X Matrix(project_O(Xt, lmm)')], Zλt_times(Xt, lmm), Zλt_times(Matrix(lmm.XHi'), lmm), 2p
    end

    lambda_ops = map(lmm.ran_efs) do re
        k = Int(re.groups.k)
        λ = Matrix(re.λ)
        BlockOperator([λ for _ in 1:re.groups.n], [((g-1)*k+1):(g*k) for g in 1:re.groups.n])
    end

    p1 = size(U1, 2)
    return ModelPlan{T}(UF, U1, WF, VO, eF, eO, P, W2, zeros(T, n_pp, p1), zeros(T, n_pp, p), zeros(T, n_pp, pO),
        zeros(T, n_pp, max(p1, pO)), lambda_ops, multiplier == :gaussian ? ones(T, length(eF)) : eF)
end



## The sweeps


"Run `f(b, scratch)` for the blocks `b = 1:nb` in parallel; every task has its own scratch."
function foreach_block(f::F, nb, scratch) where {F}
    ntasks = min(length(scratch), nb)
    next = Threads.Atomic{Int}(1)

    @sync for t in 1:ntasks
        Threads.@spawn begin
            sc = scratch[t]
            b = Threads.atomic_add!(next, 1)

            while b <= nb
                f(b, sc)
                b = Threads.atomic_add!(next, 1)
            end
        end
    end

    return nothing
end


"The base of `u` for block `b`: `x[m, i] = Ξ0[m, i, b] w[i]` (`w = 1`, or `ê B` for the wild bootstrap)."
function base_u!(U::Matrix{T}, ws::Workspace{T}, plan::ModelPlan{T}, b) where {T}
    Ξ = view(ws.Ξ0, :, :, b)
    w = plan.w
    R, N = size(U)

    @turbo for i in 1:N, m in 1:R
        U[m, i] = Ξ[m, i] * w[i]
    end

    return U
end


"`u` of block `b`: its base plus `Ξ1 Zλᵀ` (`ξ₁ Zλᵀ`, or `G_A Zλᵀ` for the wild bootstrap)."
function build_u!(U::Matrix{T}, ws::Workspace{T}, plan::ModelPlan{T}, lmm, b) where {T}
    base_u!(U, ws, plan, b)
    r0 = (b - 1) * ws.R

    for (l, re) in enumerate(lmm.ran_efs)
        add_level_terms!(U, one(T), ws.Ξ1, r0, re.groups.refs, Int(lmm.col_starts[l]), Int(re.groups.k), re.Zλ)
    end

    return U
end


"Wild bootstrap: `Ξ1 = G_A = ((R ⊙ ê B) Zλ)(I + R)⁻¹`, so that `u = (R ⊙ ê B) A = base + G_A Zλᵀ`."
function sqrt_factor_terms!(ws::Workspace{T}, plan::ModelPlan{T}, lmm) where {T}
    foreach_block(ws.nb, ws.scratch) do b, sc
        U = base_u!(sc.U, ws, plan, b)
        r0 = (b - 1) * ws.R

        for re in lmm.ran_efs
            reduce_groups!(ws.MB, r0, U, re.Zλmat, re.groups.perm)
        end
    end

    return apply_A!(ws.Ξ1, ws.MB, lmm.sqrtV)
end


"First sweep: the reductions `u Z` (into `MZ`) and `u U1` (into `S`)."
function reduce_u!(ws::Workspace{T}, plan::ModelPlan{T}, lmm) where {T}
    foreach_block(ws.nb, ws.scratch) do b, sc
        U = build_u!(sc.U, ws, plan, lmm, b)
        r0 = (b - 1) * ws.R

        for re in lmm.ran_efs
            reduce_groups!(ws.MZ, r0, U, re.Zmat, re.groups.perm)
        end

        reduce_dense!(plan.S, r0, U, plan.U1)
    end
end


"""
The random-effect space: `G_B`, `C = (u V⁻¹ X) H⁻¹`, and the terms of the O marks (`H = u Z A⁺` into
`MZ` and `D`, or for `LMM_P2` `c` into `MO` and `D`).
"""
function solve_q!(ws::Workspace{T}, plan::ModelPlan{T}, lmm) where {T}
    p = size(lmm.X, 2)
    offs = lmm.col_starts

    for (l, op) in enumerate(plan.lambda_ops)
        cols = (offs[l]+1):offs[l+1]
        apply_blocks!(view(ws.MB, :, cols), view(ws.MZ, :, cols), op)         # u Zλ = (u Z) Λ
    end

    if lmm isa LMM_P2
        size(ws.MO) == size(ws.MB) || throw(DimensionMismatch("workspace without the LMM_P2 matrix"))
        copyto!(ws.MO, ws.MB)
    end

    apply_B!(ws.GB, ws.MB, lmm.sqrtV)

    C = plan.C
    copyto!(C, view(plan.S, :, 1:p))
    mul!(C, ws.GB, plan.WF, one(T), one(T))
    solv!(C, view(plan.tmp, :, 1:p), lmm.H)

    if lmm isa LMM_P
        solv!(ws.MZ, ws.MB, lmm.chol_A)
        copyto!(plan.D, C)
    elseif lmm isa LMM_P1
        solv!(ws.MZ, ws.MB, lmm.chol_A)
        copyto!(plan.D, view(plan.S, :, (p+1):(2p)))
        solv!(plan.D, view(plan.tmp, :, 1:p), lmm.cholXtPX)
    else
        mul!(ws.MO, view(plan.S, :, (p+1):(2p)), plan.P', -one(T), one(T))
        solv!(ws.MO, ws.MB, lmm.chol_C)
        mul!(view(plan.D, :, 1:p), ws.MO, plan.W2, -one(T), zero(T))
        copyto!(view(plan.D, :, (p+1):(2p)), C)
    end

    return ws
end


"Second sweep: the marks of block `b` and the statistics of all processes and smoothing scales (and the processes, if stored)."
function sweep_processes!(gof)
    ws = gof.ws
    plan = gof.plan
    lmm = gof.lmm
    T = eltype(ws.Ξ1)
    N = Int(lmm.N)
    s1 = 1 / (lmm.σ * sqrt(T(N)))                                     # observed residual
    s = gof.multiplier == :gaussian ? 1 / sqrt(T(N)) : s1                 # σ̂ of the pseudo-outcomes cancels
    GO, YO = lmm isa LMM_P2 ? (ws.MO, [re.Zλ for re in lmm.ran_efs]) : (ws.MZ, [re.Z for re in lmm.ran_efs])
    procs = [gof.procsF, gof.procsO, gof.procsO_ls...]

    foreach_block(ws.nb, ws.scratch) do b, sc
        r0 = (b - 1) * ws.R
        marks_base!(sc.EF, sc.EO, s, view(ws.Ξ0, :, :, b), plan.w, plan.C, plan.D, r0, plan.UF, plan.VO)

        for (l, re) in enumerate(lmm.ran_efs)
            marks_level!(sc.EF, sc.EO, s, ws.Ξ1, ws.GB, GO, r0, re.groups.refs, Int(lmm.col_starts[l]), Int(re.groups.k), re.Zλ, YO[l])
        end

        if b == 1
            @views sc.EF[1, :] .= s1 .* plan.eF
            @views sc.EO[1, :] .= o_primary_scale(s1, lmm, plan, gof.multiplier) .* plan.eO   # paper 0 hook (oscale.jl): s1 unless O_SCALE[] = :norm
        end

        for (id, pr) in enumerate(procs)
            id == 1 && SKIP_F[] && continue                                   # paper 0 hook (oscale.jl): O-only test
            ONLY_O0[] && id != length(procs) && continue                      # paper 0 hook (oscale.jl): O_∅ only
            process_block!(gof.stats, ws, pr, id == 1 ? sc.EF : sc.EO, sc, b, id)
        end
    end
end


"""
The statistics (and, if stored, the paths) of every smoothing scale of the process `pr` for the
replicates of block `b`, into `stats[:, r, id, k]` (scale `k`). The marks `E` are gathered in the
order of the process once for all quintic scales.
"""
function process_block!(stats::Array{T,4}, ws::Workspace{T}, pr, E::Matrix{T}, sc::BlockScratch{T}, b, id) where {T}
    R = ws.R
    r0 = (b - 1) * R
    N = size(E, 2)
    G = R ÷ 8
    store = stores_paths(pr)
    mb = min(R, ws.n_p - r0)
    Es = reshape(sc.U, 8, N, G)
    W3 = reshape(sc.W, 8, N, G)
    gathered = false

    for (k, sm) in enumerate(pr.smoothers)
        if is_band(sm)
            if !gathered
                gather_sorted!(Es, E, pr.perm)
                gathered = true
            end

            for g in 1:G
                band_sweep!(view(W3, :, :, g), view(Es, :, :, g), 0, sm.S.v, sm.λ, sm.chunks, sm.rend, Val(BAND_REGISTERS))
            end

            sub_block_stats!(sc.ks, sc.ss, W3)

            if store
                Wk = view(pr.W, :, :, k)

                for g in 1:cld(mb, 8)
                    store_paths!(Wk, r0 + 8(g - 1), view(W3, :, :, g), min(8, mb - 8(g - 1)))
                end
            end
        elseif sm.S isa SigfMat_indicator
            indicator_stats!(sc.ks, sc.ss, store ? sc.W : EMPTY_W, E, pr.perm, sm.S.ends)
            store && store_paths!(view(pr.W, :, :, k), r0, sc.W, mb)
        else
            cumsum_stats!(sc.ks, sc.ss, store ? sc.W : EMPTY_W, E, pr.perm)
            store && store_paths!(view(pr.W, :, :, k), r0, sc.W, mb)
        end

        @inbounds for m in 1:R
            stats[1, r0+m, id, k] = sc.ks[m]
            stats[2, r0+m, id, k] = sqrt(sc.ss[m])
        end
    end

    return nothing
end


"`W[j, r0 + m] = S[m, j]` for the rows `m = 1:mb` of a block: the paths of the replicates, transposed."
function store_paths!(W::AbstractMatrix{T}, r0::Int, S::AbstractMatrix{T}, mb::Int) where {T}
    N = size(W, 1)

    @turbo for m in 1:mb, j in 1:N
        W[j, r0+m] = S[m, j]
    end

    return W
end


const EMPTY_W = Matrix{Float64}(undef, 0, 0)
