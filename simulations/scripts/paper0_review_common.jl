# Paper 0, fifth pass (17 Nov 2026): helpers of the review computations (included after paper0_app_common.jl).
# The lexdec models are copied from scripts/paper0_app_main.jl (data-file labels: S1-S3 = I1-I3 of the displays).
using MixedModels: StatsModels
using .StatsModels: Term, ConstantTerm, FormulaTerm

const CONTRASTS = Dict(:NativeLanguage => EffectsCoding(), :Correct => EffectsCoding(), :PrevType => EffectsCoding())
fixedpart(resp) = Term(resp) ~ ConstantTerm(1) + Term(:Correct) + Term(:trial) + Term(:PrevType) * Term(:meanWeight) +
                               Term(:freq) + Term(:NativeLanguage) * Term(:len)
const RANDOM = Dict(
    "1" => @formula(0 ~ (1 | Word) + (1 | Subject)).rhs,
    "2" => @formula(0 ~ (1 | Word) + (1 + trial | Subject)).rhs,
    "3" => @formula(0 ~ (1 | Word) + (1 + trial + len | Subject)).rhs,
    "4" => @formula(0 ~ (1 + NativeLanguage | Word) + (1 + trial + len | Subject)).rhs,
)
formula(resp, k) = (f = fixedpart(resp); FormulaTerm(f.lhs, (f.rhs..., RANDOM[k]...)))
const LABEL = Dict("1" => "random intercepts", "2" => "+ subject trial slope", "3" => "+ subject length slope",
    "4" => "+ word native-language slope")

include(joinpath(@__DIR__, "paper0_review_common_min.jl"))      # joint_minp

## exact draw (computation C3): helpers copied from scripts/paper0_norm_gfail.jl (from simulations1 exact_lib.jl)
"The package's draws ξ₀ of the n_p pseudo-residuals as rows (n_p × N) of one matrix."
function xi0_rows(g)
    ws = g.ws
    N = size(ws.Ξ0, 2)
    Ξ0 = Matrix{Float64}(undef, g.n_p, N)
    for b in 1:g.n_p
        blk, m = fldmod1(b, ws.R)
        Ξ0[b, :] = @view ws.Ξ0[m, :, blk]
    end
    return Ξ0
end

"KS and CvM statistics of every row of the mark matrix `E` for the process `pr`, with the package's conventions."
function process_statistics(E::Matrix{Float64}, pr)
    n_p, N = size(E)
    Es = E[:, pr.perm]
    cs = cumsum(Es; dims=2)
    sc = 1 / sqrt(N)
    ks = Vector{Vector{Float64}}(undef, length(pr.smoothers)); cvm = similar(ks)
    B = similar(Es)
    for (k, sm) in enumerate(pr.smoothers)
        S = sm.S
        if S isa GOFLMM.SigfMat_band
            fill!(B, 0.0)
            GOFLMM.band_part!(B, Es, pr.y, sm.λ)
            W = cs .- Es .+ B
            ks[k] = vec(maximum(abs, W; dims=2)) .* sc
            cvm[k] = vec(sqrt.(sum(abs2, W; dims=2))) .* sc
        elseif S isa GOFLMM.SigfMat_indicator
            ends = S.ends
            if length(ends) == N
                ks[k] = vec(maximum(abs, cs; dims=2)) .* sc
                cvm[k] = vec(sqrt.(sum(abs2, cs; dims=2))) .* sc
            else
                kk = zeros(n_p); ss = zeros(n_p); first = 1
                for last in ends
                    @inbounds for m in 1:n_p
                        a = cs[m, last]
                        kk[m] = max(kk[m], abs(a)); ss[m] += (last - first + 1) * a * a
                    end
                    first = last + 1
                end
                ks[k] = kk .* sc; cvm[k] = sqrt.(ss) .* sc
            end
        else
            ks[k] = vec(maximum(abs, cs; dims=2)) .* sc
            cvm[k] = vec(sqrt.(sum(abs2, cs; dims=2))) .* sc
        end
    end
    return ks, cvm
end
mc_pvalue(T) = count(>=(T[1]), T) / length(T)
"The minimum-p rule over the statistics `Ts` (vectors, observed first) of several columns."
function minp_cols(Ts)
    n = length(Ts[1]); M = ones(n)
    for T in Ts
        sv = sort(T)
        for b in 1:n
            M[b] = min(M[b], (n - searchsortedfirst(sv, T[b]) + 1) / n)
        end
    end
    return count(<=(M[1]), M) / n
end
