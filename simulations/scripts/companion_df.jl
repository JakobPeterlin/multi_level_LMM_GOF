# Degenerate projected processes in the companion papers (coordinator request, 16 Nov 2026, after the radon
# finding of scripts/paper0_radon2.jl). For every fitted model reported with O-type processes in papers 1-3
# and every O-type ordering: the number K of tie blocks of the ordering and df = rank(R B), B the N x K block
# indicators, R the orthogonal projection onto col[X, Z]^perp (exact, from the SVD of the column-normalised
# dense [X, Z]). df = 0: the process is identically zero for the data and every secondary draw.
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric julia +1.12 -t 8 --project=. scripts/companion_df.jl
#
# Two computations of df:
#   direct  (as process_dims in paper0_radon2.jl): rank of R B = B - U (U'B), U the left singular vectors of
#           [X, Z]; done when K <= KMAX;
#   formula df = K - rank[X, Z] + rank(W_c), W_c = [X, Z] centred within the tie blocks (exactly zero where a
#           column is constant on a block): dim(col B  cap  col[X, Z]) = rank[X, Z] - rank(W_c); done always
#           (only the rows of blocks with two or more observations enter W_c).
# Both must agree where both are computed (checked). Also recorded: pkg_rel, the largest relative norm of the
# package's own projection (LMM_P1, project_O) of a column of [X, Z]; it is ~1e-15 when the package's
# projection annihilates col[X, Z] and large when it does not (radon county-slope models: Z column-rank
# deficient within the county factor).
#
# Models (read-only sources; formulas copied):
#   paper 1  kb07: APPLICATIONS[:kb07] of src/application.jl with EFFECTS_CODING (paper1/main.tex sec:kb07),
#            ML and REML; few-profile factorial: paper1/simulations/scripts/factorial.jl (factorial_frame,
#            draw_y!, FORMULAS), layouts 56x32 and 112x64, tau = 0 and 0.5, one replicate each (Random.seed!(1)).
#   paper 2  egsingle: paper2/simulations/scripts/egsingle_application.jl:28-34 (seven models, ML), with the
#            block-mean ordering of egsingle_og.jl:52-54 (blocks = children); mrk17: mrk17_application.jl:20-29
#            (five models, ML), block-mean ordering with blocks = items and = subjects (lines 38-48, 103-104).
#   paper 3  reports no O-type process (checked by grep of paper3/sections).
#   paper 0  radon, the four models (check of the method against radon2_process_df.csv).
# Output: data/exp_pro/companion_df/companion_df.csv
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, CSV, Printf, Statistics, Random, LinearAlgebra
using GOFLMMSimulations: load_dataset, APPLICATIONS, EFFECTS_CODING

BLAS.set_num_threads(min(8, Threads.nthreads()))
const OUT = datadir("exp_pro", "companion_df"); mkpath(OUT)
const KMAX = 3000
const T0 = time()
logt(msg) = (@printf("[%7.1f s] %s\n", time() - T0, msg); flush(stdout))

"Column-normalised copy of A without its zero columns (norm <= rtol * reference norm)."
function normcols(A, ref=nothing; rtol=1e-10)
    nr = [norm(view(A, :, j)) for j in axes(A, 2)]
    rf = ref === nothing ? nr : ref
    keep = [j for j in axes(A, 2) if nr[j] > rtol * max(rf[j], floatmin())]
    return A[:, keep] ./ nr[keep]'
end

"Numerical rank from the singular values (tolerance max(size) * eps * s_max)."
# LAPACK's divide-and-conquer SVD (gesdd) can fail to converge (it did for one egsingle design); QR iteration then
svdsafe(A) = try svd(A) catch err; err isa LAPACKException || rethrow(); svd(A; alg=LinearAlgebra.QRIteration()) end
svdvalsafe(A) = try svdvals(A) catch err; err isa LAPACKException || rethrow(); svd(A; alg=LinearAlgebra.QRIteration()).S end

function numrank(A)
    (isempty(A) || size(A, 2) == 0) && return 0
    s = svdvalsafe(A)
    return count(>(maximum(size(A)) * eps() * s[1]), s)
end

"Tie blocks (vectors of row indices) of the ordering values v (exact equality)."
function tie_blocks(v)
    p = sortperm(v)
    blocks = Vector{Vector{Int}}()
    i = 1
    while i <= length(p)
        j = i
        while j < length(p) && v[p[j+1]] == v[p[i]]
            j += 1
        end
        push!(blocks, p[i:j]); i = j + 1
    end
    return blocks
end

"rank of W centred within the blocks (exact zero for a column constant on a block); rows of singleton blocks are zero."
function rank_centred(W, wnorm, blocks)
    multi = [b for b in blocks if length(b) > 1]
    isempty(multi) && return 0
    rows = reduce(vcat, multi)
    Wc = zeros(length(rows), size(W, 2))
    r0 = 0
    for b in multi
        m = length(b)
        for j in axes(W, 2)
            x1 = W[b[1], j]
            if any(W[i, j] != x1 for i in b)
                mu = sum(W[i, j] for i in b) / m
                for (k, i) in enumerate(b)
                    Wc[r0+k, j] = W[i, j] - mu
                end
            end
        end
        r0 += m
    end
    return numrank(normcols(Wc, wnorm))
end

function direct_df(U, blocks, N)
    K = length(blocks)
    B = zeros(N, K)
    for (k, b) in enumerate(blocks)
        B[b, k] .= 1.0
    end
    s = svdvalsafe(B - U * (U' * B))
    return count(>(1e-8), s), s[1]
end

"The orderings of the O-type processes of a fit (as the package forms them) and, optionally, block-mean orderings."
function orderings(fm, l1; blockmean=Pair{String,Int}[])
    out = Pair{String,Vector{Float64}}[]
    push!(out, "O" => GOFLMM.calculate_yO(l1, 0))
    for (l, rt) in enumerate(fm.reterms)
        push!(out, ("O_" * string(rt.trm.sym)) => GOFLMM.calculate_yO_l(l1, l))
    end
    # block-mean ordering of paper 2 (egsingle_og.jl:52-54, mrk17_application.jl:103-104): fixed part plus the
    # intercept-only prediction of the block means with the fitted intercept variance of the block factor
    for (lab, lf) in blockmean
        re = l1.ran_efs[lf]; Λ = re.λ * re.λ'; σ = l1.σ; τ2 = σ^2 * Λ[1, 1]
        Xβ = Matrix(l1.X) * l1.β; res = l1.y - Xβ; yt = copy(Xβ)
        for idx in re.groups.indexes
            nb = length(idx); yt[idx] .+= nb * τ2 / (nb * τ2 + σ^2) * mean(view(res, idx))
        end
        push!(out, lab => yt)
    end
    return out
end

rows = DataFrame(paper=String[], data=String[], model=String[], fit=String[], process=String[], N=Int[], rank_XZ=Int[], r=Int[],
    blocks=Int[], df=Int[], df_direct=Int[], sv1_direct=Float64[], pkg_rel=Float64[], singular=Bool[])

function analyse!(paper, data, label, fm; fitlab="ML", blockmean=Pair{String,Int}[])
    t = time()
    l1 = GOFLMM.LMM_P1(fm)
    N = Int(l1.N)
    W = [Matrix(l1.X) GOFLMM.get_Z(l1.ran_efs, l1.col_starts)]
    wnorm = [norm(view(W, :, j)) for j in axes(W, 2)]
    Wn = normcols(W)
    F = svdsafe(Wn)
    k = count(>(maximum(size(Wn)) * eps() * F.S[1]), F.S)
    U = F.U[:, 1:k]
    # the package's projection of the columns of [X, Z]
    P = GOFLMM.project_O(Matrix(W'), l1)
    pkg_rel = maximum(norm(view(P, j, :)) / wnorm[j] for j in axes(W, 2) if wnorm[j] > 0)
    for (proc, v) in orderings(fm, l1; blockmean)
        bl = tie_blocks(v)
        K = length(bl)
        dff = K - k + rank_centred(W, wnorm, bl)
        dd, s1 = K <= KMAX ? direct_df(U, bl, N) : (-1, NaN)
        dd >= 0 && dd != dff && @warn "direct and formula df differ" paper data label proc dd dff
        push!(rows, (paper, data, label, fitlab, proc, N, k, N - k, K, dff, dd, s1, pkg_rel, issingular(fm)))
    end
    sub = last(rows, length(fm.reterms) + 1 + length(blockmean))
    logt(@sprintf("%-6s %-9s %-28s %-4s N=%d rank=%d pkg_rel=%.1e | %s  (%.0f s)", paper, data, label, fitlab, N, k, pkg_rel,
        join([@sprintf("%s K=%d df=%d%s", r.process, r.blocks, r.df, r.df_direct >= 0 ? "/" * string(r.df_direct) : "") for r in eachrow(sub)], "; "), time() - t))
    CSV.write(joinpath(OUT, "companion_df.csv"), rows)
end

## paper 0: radon (check of the method)
dr = load_dataset(:radon)
for (label, f) in APPLICATIONS[:radon]
    analyse!("paper0", "radon", label, fit(MixedModel, f, dr; progress=false))
end

## paper 1: kb07 (ML and REML)
dk = load_dataset(:kb07)
for (label, f) in APPLICATIONS[:kb07], reml in (false, true)
    fm = fit(MixedModel, f, dk; REML=reml, contrasts=EFFECTS_CODING[:kb07], progress=false)
    analyse!("paper1", "kb07", label, fm; fitlab=reml ? "REML" : "ML")
end

## paper 1: few-profile factorial (factorial.jl:53-54, 71-89; SDS b0 1, b1 0.5, c0 0.7, sigma 1; beta (1, 0.2))
function factorial_frame(S, I)
    s = repeat(1:S; inner=I); i = repeat(1:I; outer=S)
    a = [isodd(si + ii) ? -1.0 : 1.0 for (si, ii) in zip(s, i)]
    return DataFrame(y=zeros(S * I), a=a, subj=string.(s), item=string.(i), s=s, i=i)
end
function draw_y!(df, S, I, τ)
    b0 = randn(S); b1 = 0.5 .* randn(S); c0 = 0.7 .* randn(I); c1 = τ .* randn(I); ε = randn(nrow(df))
    @. df.y = 1.0 + 0.2 * df.a + b0[df.s] + b1[df.s] * df.a + c0[df.i] + c1[df.i] * df.a + ε
    return df
end
FACT = [:omitted => @formula(y ~ 1 + a + (1 + a | subj) + (1 | item)), :correct => @formula(y ~ 1 + a + (1 + a | subj) + (1 + a | item))]
for (S, I) in ((56, 32), (112, 64)), (τ, fitm) in ((0.0, :omitted), (0.5, :omitted), (0.5, :correct))
    Random.seed!(1)
    d = draw_y!(factorial_frame(S, I), S, I, τ)
    fm = fit(MixedModel, Dict(FACT)[fitm], d; progress=false)
    analyse!("paper1", "factorial", "$(S)x$(I) tau=$(τ) $(fitm)", fm)
end

## paper 2: egsingle (egsingle_application.jl:25-34), block-mean ordering with blocks = children
de = load_dataset(:egsingle)
de.year2 = de.year .^ 2
EG = [
    "intercepts" => @formula(math ~ 1 + year + lowinc + size + mobility + (1 | child) + (1 | school)),
    "slopes" => @formula(math ~ 1 + year + lowinc + size + mobility + (1 + year | child) + (1 + year | school)),
    "slopes + year^2" => @formula(math ~ 1 + year + year2 + lowinc + size + mobility + (1 + year | child) + (1 + year | school)),
    "grade means + covariates" => @formula(math ~ 1 + grade + retained + female + black + hispanic + lowinc + mobility + size + (1 + year | child) + (1 + year | school)),
    "+ grade x lowinc" => @formula(math ~ 1 + grade * lowinc + retained + female + black + hispanic + mobility + size + (1 + year | child) + (1 + year | school)),
    "+ grade x race" => @formula(math ~ 1 + grade * (lowinc + black + hispanic) + retained + female + mobility + size + (1 + year | child) + (1 + year | school)),
    "+ child curvature" => @formula(math ~ 1 + grade * (lowinc + black + hispanic) + retained + female + mobility + size + (1 + year + year2 | child) + (1 + year | school)),
]
for (label, f) in EG
    fm = fit(MixedModel, f, de; REML=false, progress=false)
    lf = argmax([length(rt.levels) for rt in fm.reterms])           # children (egsingle_og.jl structure(): finest factor)
    analyse!("paper2", "egsingle", label, fm; blockmean=["O_E^b (blocks child)" => lf])
end

## paper 2: mrk17 (mrk17_application.jl:20-29), block-mean ordering with blocks = items (default) and = subjects
d0 = DataFrame(MixedModels.dataset(:mrk17_exp1))
dm = DataFrame(lrt=log.(Float64.(d0.rt)), subj=string.(d0.subj), item=string.(d0.item), F=string.(d0.F), P=string.(d0.P), Q=string.(d0.Q),
    lQ=string.(d0.lQ), lT=string.(d0.lT), trial=(Float64.(d0.trial) .- mean(d0.trial)) ./ 100)
dm.trial2 = dm.trial .^ 2
MR = [
    "additive, intercepts" => @formula(lrt ~ 1 + F + P + Q + lQ + lT + trial + (1 | subj) + (1 | item)),
    "two-way, intercepts" => @formula(lrt ~ 1 + (F + P + Q + lQ + lT)^2 + trial + (1 | subj) + (1 | item)),
    "two-way, subject slopes" => @formula(lrt ~ 1 + (F + P + Q + lQ + lT)^2 + trial + zerocorr(1 + F + P + Q + lQ + lT | subj) + (1 | item)),
    "two-way, both slopes" => @formula(lrt ~ 1 + (F + P + Q + lQ + lT)^2 + trial + zerocorr(1 + F + P + Q + lQ + lT | subj) + zerocorr(1 + P + Q + lQ + lT | item)),
    "+ trial curvature and slope" => @formula(lrt ~ 1 + (F + P + Q + lQ + lT)^2 + trial + trial2 + zerocorr(1 + F + P + Q + lQ + lT + trial | subj) + zerocorr(1 + P + Q + lQ + lT | item)),
]
for (label, f) in MR
    fm = fit(MixedModel, f, dm; REML=false, progress=false)
    ng = [length(rt.levels) for rt in fm.reterms]
    analyse!("paper2", "mrk17", label, fm; blockmean=["O_E^b (blocks item)" => argmax(ng), "O_E^b (blocks subj)" => argmin(ng)])
end
logt("done")
