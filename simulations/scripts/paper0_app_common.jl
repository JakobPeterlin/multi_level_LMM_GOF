# Paper 0, data application (17 Nov 2026): helpers shared by scripts/paper0_app_screen.jl and
# scripts/paper0_app_main.jl. Included, not run on its own. Parts are copied from scripts/paper0_radon2.jl
# (exact projection by a thin SVD of [X, Z]; df = rank(R B) of the tie blocks of an ordering) and from the
# vendored package (GOFLMM/src/gof.jl: the p-value rules), so that this script does not change either.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, CSV, Printf, Statistics, Random, LinearAlgebra
using GOFLMMSimulations: SCALES, gof_table, projection_suffix, weights_label, OSCALE
using MixedModels: Distributions

const APP_OUT = datadir("exp_pro", "paper0_app")
const T0 = time()
logt(msg) = (@printf("[%7.1f s] %s\n", time() - T0, msg); flush(stdout))

## ------------------------------------------------------------------ data
"""
    load_app(name) -> DataFrame

* `:beginningReaders` – languageR (Baayen and Shafaei-Bajestan 2025, version 1.6, CRAN): visual lexical decision
  latencies of 59 beginning readers (8-year-old Dutch children) for 184 words, n = 7923, crossed subjects and
  words. File data/exp_raw/languageR/beginningReaders.csv (exported from the CRAN source; SOURCE.txt).
  Derived variables: `trial = (Trial − 1) / 100` (position in the experimental list, hundreds of trials),
  `len = OrthLength − 6`, `freq = LogFrequency − mean`, `fam = LogFamilySize − mean`, `rs = (ReadingScore − mean) / 10`,
  `speed = −1000 / RT` (RT in ms; increasing in RT), `block25`, `block50`, `block100` (subject × blocks of 25, 50, 100
  consecutive list positions).
* `:lexdec` – languageR: lexical decision latencies (log RT) of 21 subjects for 79 English nouns, n = 1659
  (Baayen 2008, Ch. 7). Derived: `trial = (Trial − 1) / 100`, `len = Length − mean`, `freq = Frequency − mean`,
  `speed = −1000 / RT` (RT in ms; increasing in RT).
"""
function load_app(name::Symbol)
    if name == :beginningReaders
        d = CSV.read(datadir("exp_raw", "languageR", "beginningReaders.csv"), DataFrame)
        d.Subject = string.(d.Subject); d.Word = string.(d.Word)
        d.trial = (d.Trial .- 1) ./ 100
        d.len = Float64.(d.OrthLength) .- 6
        d.freq = d.LogFrequency .- mean(d.LogFrequency)
        d.fam = d.LogFamilySize .- mean(d.LogFamilySize)
        d.rs = (d.ReadingScore .- mean(d.ReadingScore)) ./ 10
        d.speed = -1000 ./ exp.(d.LogRT)                # -1000 / RT (RT in ms): the speed scale
        for w in (25, 50, 100)                          # blocks of w consecutive positions of the experimental list
            d[!, "block$w"] = string.(d.Subject, ":", (d.Trial .- 1) .÷ w)
        end
        return d
    elseif name == :lexdec
        d = CSV.read(datadir("exp_raw", "languageR", "lexdec.csv"), DataFrame)
        d.Subject = string.(d.Subject); d.Word = string.(d.Word)
        d.trial = (d.Trial .- 1) ./ 100
        d.len = Float64.(d.Length) .- mean(d.Length)
        d.freq = d.Frequency .- mean(d.Frequency)
        d.speed = -1000 ./ exp.(d.RT)                  # -1000 / RT (RT in ms): the speed scale
        return d
    end
    throw(ArgumentError("unknown data set :$name"))
end

## ------------------------------------------------------------------ exact projection and df
"""
    exact_projection(fm) -> NamedTuple

In the package's observation order (`GOFLMM.LMM_P1(fm)`): an orthonormal basis `U` of col[X, Z] from a thin SVD
(tolerance `max(S) · max(size) · eps`), `rank_XZ`, `r = n − rank_XZ`, `Ry = y − U U'y`, the radial factor
`d = ‖R y‖ / (σ̂ √r)`, and two checks of the package's projection (`project_O` of the R-mark model): the relative
difference of ‖R y‖ (`rel_Ry`) and the largest norm of the package's projection of a column of [X, Z] relative
to the column's norm (`leak`; 0 in exact arithmetic, large when the package does not annihilate col[X, Z]).
"""
function exact_projection(fm)
    l1 = GOFLMM.LMM_P1(fm; whitening=:symmetric)
    X, y, σ = l1.X, l1.y, l1.σ
    Z = GOFLMM.get_Z(l1.ran_efs, l1.col_starts)
    A = [X Z]
    F = svd(A)
    tol = maximum(F.S) * maximum(size(A)) * eps(Float64)
    k = count(>(tol), F.S)
    U = F.U[:, 1:k]
    Ry = y - U * (U' * y)
    n = length(y)
    Ry1 = vec(GOFLMM.project_O(Matrix(y'), l1))
    rel = abs(norm(Ry) - norm(Ry1)) / norm(Ry)
    PA = GOFLMM.project_O(Matrix(A'), l1)                     # rows: the package's projection of the columns of A
    leak = maximum(norm(PA[j, :]) / max(norm(A[:, j]), eps()) for j in axes(PA, 1))
    gap = k < length(F.S) ? F.S[k+1] / F.S[1] : 0.0
    return (; U, l1, rank_XZ=k, r=n - k, n, Ry, d=norm(Ry) / (σ * sqrt(n - k)), rel_Ry=rel, leak,
        smin=F.S[k] / F.S[1], gap)
end

"The ordering vectors (package order) of the O-type processes of a fit: O, then O_l for every factor."
function o_orderings(fm, l1)
    labels = ["O"; ["O_" * string(rt.trm.sym) for rt in fm.reterms]]
    vs = [j == 1 ? GOFLMM.calculate_yO(l1, 0) : GOFLMM.calculate_yO_l(l1, j - 1) for j in eachindex(labels)]
    return labels, vs
end

"""
    process_df(v, U) -> (blocks, df, maxeig)

Every path of a projected process depends on the marks only through the sums `B'(R y)` over the blocks of tied
ordering values (`B`: n × K block indicators), so its dimension is `df = rank(R B)`. With `P_B` the projection
onto col(B) (block means) and `U` an orthonormal basis of col[X, Z], `rank(R B) = K − #{eigenvalues of U' P_B U
equal to 1}` (the unit eigenvalues are the directions of col(B) ∩ col[X, Z]); counted with tolerance 1e-8.
`maxeig` is the largest eigenvalue below 1 − 1e-8 (how close the nearest non-intersecting direction comes).
`df = 0`: the process is identically zero for every y (nothing to test).
"""
function process_df(v::AbstractVector, U::AbstractMatrix)
    u = sort(unique(v)); K = length(u)
    K == length(v) && return (blocks=K, df=size(U, 1) - size(U, 2), maxeig=NaN)   # no ties: df = r
    idx = Dict(x => i for (i, x) in enumerate(u))
    g = [idx[x] for x in v]
    cnt = zeros(Int, K)
    S = zeros(K, size(U, 2))                           # block sums of the rows of U
    for i in eachindex(g)
        cnt[g[i]] += 1
        @views S[g[i], :] .+= U[i, :]
    end
    M = S' * (S ./ cnt)                               # U' P_B U
    ev = eigvals(Symmetric(M))
    nint = count(>(1 - 1e-8), ev)
    below = filter(<=(1 - 1e-8), ev)
    return (blocks=K, df=K - nint, maxeig=isempty(below) ? NaN : maximum(below))
end

## ------------------------------------------------------------------ p-value rules (copied from GOFLMM/src/gof.jl)
"Per-scale Monte Carlo p-values `#{r : T_r ≥ T_1} / n_p` of a vector of statistics (row 1 the primary)."
pval(v) = count(x -> x >= v[1], v) / length(v)

"The standardised-maximum (2023) rule over the finite scales `ks` of a `n_p × n_λ` matrix of statistics."
function p_adaptive(S::AbstractMatrix, ks)
    n_p = size(S, 1); M = zeros(n_p)
    for k in ks
        sd = std(view(S, :, k)); (isfinite(sd) && sd > 0) || continue
        M .= max.(M, view(S, :, k) ./ sd)
    end
    return count(x -> x >= M[1], M) / n_p
end

"The minimum-p rule over the finite scales `ks` of a `n_p × n_λ` matrix of statistics."
function p_minp(S::AbstractMatrix, ks)
    n_p = size(S, 1); M = ones(n_p); sv = zeros(n_p)
    for k in ks
        v = view(S, :, k); copyto!(sv, v); sort!(sv)
        for r in 1:n_p
            M[r] = min(M[r], (n_p - searchsortedfirst(sv, v[r]) + 1) / n_p)
        end
    end
    return count(x -> x <= M[1], M) / n_p
end

"""
    pvalue_table(stats, λs, labels, scale, n_p) -> DataFrame

The p-values (KS, CvM) of every process and scale and of the two data-driven rules, recomputed from the package's
statistics `stats` (2 × rows × (2 + L) × n_λ, of which the first `n_p` rows are used: row 1 the primary process) after dividing the primary statistic of every O-type process
(columns 2, …, 2 + L) by `scale`. With `scale = 1` this reproduces the package's p-values (checked by the caller);
with `scale = d` it gives the normalised projected marks (primary marks R y / σ̃, σ̃ = ‖R y‖ / √r).
"""
function pvalue_table(stats, λs, labels, scale, n_p)
    S = stats[:, 1:n_p, :, :]                          # the package pads the rows to a block multiple
    S[:, 1, 2:end, :] ./= scale
    ks = findall(λ -> isfinite(λ) && λ < GOFLMM.INDICATOR_SCALE, λs)
    rows = DataFrame(process=String[], weights=String[], KS=Float64[], CvM=Float64[])
    for (k, λ) in enumerate(λs), (j, lab) in enumerate(labels)
        push!(rows, (lab, weights_label(λ, true), pval(view(S, 1, :, j, k)), pval(view(S, 2, :, j, k))))
    end
    for (j, lab) in enumerate(labels)
        push!(rows, (lab, "adaptive", p_adaptive(view(S, 1, :, j, :), ks), p_adaptive(view(S, 2, :, j, :), ks)))
        push!(rows, (lab, "minp", p_minp(view(S, 1, :, j, :), ks), p_minp(view(S, 2, :, j, :), ks)))
    end
    return rows
end

## ------------------------------------------------------------------ likelihood-ratio tests
"Upper tail of the boundary mixture `½χ²_{k-1} + ½χ²_k` (one added random slope, correlated with k−1 existing terms)."
pmix(x, k) = x <= 0 ? 1.0 : 0.5 * (k - 1 == 0 ? 0.0 : Distributions.ccdf(Distributions.Chisq(k - 1), x)) + 0.5 * Distributions.ccdf(Distributions.Chisq(k), x)
pchisq(x, k) = x <= 0 ? 1.0 : Distributions.ccdf(Distributions.Chisq(k), x)

## ------------------------------------------------------------------ one model
"""
    test_fit(set, label, fm; n_p=1000, seed=1, keep=false)

Exact projection, df of every O-type process, and the tests (`gof_table`, B = n_p − 1, `Random.seed!(seed)`), with
the package's own p-values (columns `KS`, `CvM`, normalisation of the run: `GOFLMM.O_SCALE[]`) and the p-values
recomputed from its statistics after dividing the primary O-type statistics by `d` (`KS_norm`, `CvM_norm`) when the
run uses `O_SCALE = :sigma` (a preview of the normalised marks), or multiplied by `d` (`KS_sigma`, `CvM_sigma`: the old
normalisation) when it uses `:norm`; in both cases the package's own p-values are first recomputed from its statistics
and must agree exactly (error otherwise). Returns (fitrow, testrows, dfrows, g-or-nothing).
"""
function test_fit(set, label, fm; n_p=1000, seed=1, keep=false)
    ex = exact_projection(fm)
    GOFLMM.O_RANK[] = ex.r                               # the exact rank r for σ̃ (used only under O_SCALE = :norm)
    t_gof = @elapsed (tab, g) = gof_table(fm; n_p, seed)
    GOFLMM.O_RANK[] = 0
    labels = ["F"; "O"; ["O_" * string(rt.trm.sym) for rt in fm.reterms]]
    dpkg = GOFLMM.o_radial_factor(g.lmm, g.plan.eO)
    # recomputation from the statistics: per-scale p-values must reproduce the package's
    pt1 = pvalue_table(g.stats, g.λs, labels, 1.0, g.n_p)
    chk = innerjoin(tab[:, [:process, :weights, :KS, :CvM]], pt1; on=[:process, :weights], makeunique=true)
    bad = .!((chk.KS .== chk.KS_1) .& (chk.CvM .== chk.CvM_1))
    any(bad) && (show(chk[bad, :]; allrows=true); println(); error("recomputed p-values differ from the package's"))
    if GOFLMM.O_SCALE[] == :sigma
        ptn = pvalue_table(g.stats, g.λs, labels, ex.d, g.n_p)
        tab = leftjoin(tab, rename(ptn, :KS => :KS_norm, :CvM => :CvM_norm); on=[:process, :weights], order=:left)
    else                                                # the old normalisation, for comparison: observed O-type statistics × d
        pts = pvalue_table(g.stats, g.λs, labels, 1 / ex.d, g.n_p)
        tab = leftjoin(tab, rename(pts, :KS => :KS_sigma, :CvM => :CvM_sigma); on=[:process, :weights], order=:left)
    end
    tab.set .= set; tab.model .= label; tab.oscale .= string(GOFLMM.O_SCALE[])
    ll = fm.optsum.REML ? -objective(fm) / 2 : loglikelihood(fm)
    sds = join([@sprintf("%s:%s", k, join([@sprintf("%.5g", x) for x in v], "/")) for (k, v) in pairs(fm.σs)], "; ")
    fitrow = (set=set, model=label, method=fm.optsum.REML ? "REML" : "ML", n=nobs(fm), loglik=ll, dof=dof(fm),
        singular=issingular(fm), sigma=fm.σ, sd_components=sds, rank_XZ=ex.rank_XZ, r=ex.r, d=ex.d, d_package=dpkg,
        r_package=GOFLMM.o_rank(g.lmm), rel_Ry=ex.rel_Ry, leak=ex.leak, t_gof=t_gof)
    labs, vs = o_orderings(fm, ex.l1)
    dfrows = [(set=set, model=label, method=fitrow.method, process=lab, process_df(v, ex.U)...) for (lab, v) in zip(labs, vs)]
    return fitrow, tab, dfrows, keep ? (g, ex) : nothing
end
