# Paper 0, data application (17 Nov 2026): lexical decision latencies (languageR::lexdec; Baayen 2008, Section 7.1),
# 21 subjects crossed with 79 words, n = 1659. Final runs with the normalised projected marks.
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm VECLIB_MAXIMUM_THREADS=4 \
#     julia +1.12 -t 4 --project=. scripts/paper0_app_main.jl
#
# Tests: Gaussian secondary processes, B = 999 (n_p = 1000), R marks normalised by sigma_tilde = ||R y|| / sqrt(r)
# (r = n - rank[X, Z] from a thin SVD, passed to the package as GOFLMM.O_RANK), symmetric whitener of F, indicator
# weights, the five relative scales c = 1, 2, 10, 100, 1000 and the minimum-p rule; Random.seed!(1) before the test of
# every model (gof_table), so every model is tested with the same draws xi_b.
#
# Models (Baayen 2008, Section 7.1, and the languageR documentation of lexdec; covariates rescaled, factors effects-
# coded, which reparametrises the same models): log RT ~ Correct + trial + PrevType * meanWeight + freq +
# NativeLanguage * len with
#   D1  (1 | Word) + (1 | Subject)
#   D2  (1 | Word) + (1 + trial | Subject)
#   D3  (1 | Word) + (1 + trial + len | Subject)      [the documentation's (Trial|Subject) + (Length|Subject) has two
#                                                     subject intercepts; one correlated block keeps Z of full rank]
# Sets (column `set`): "main" (D1-D3, ML), "reml" (D1-D3, REML), "inverse" (S1-S3: the same models for -1000/RT),
# "trimmed" (D3 refitted without the observations whose standardised conditional residual of D3 exceeds 2 in absolute
# value: the model-criticism step of the documentation, lexdec.lmerC), "word slope" (D4 = D3 + by-word slope of
# NativeLanguage; log RT).
#
# Outputs (data/exp_pro/paper0_app/):
#   app_descriptives.csv  item, value
#   app_fits.csv          per fit: set, model, method, n, loglik, dof, singular, sigma, SDs, rank_XZ, r, d (exact),
#                         d_package, r_package, rel_Ry, leak (checks of the package's projection), times
#   app_tests.csv         p-values: set, model, method, process, weights (indicator, c=..., adaptive, minp), KS, CvM
#                         (normalised marks; this paper), KS_sigma, CvM_sigma (old normalisation R y / sigma_hat)
#   app_df.csv            per fit and O-type process: tie blocks of the ordering, df = rank(R B), maxeig
#   app_lrt.csv           likelihood-ratio tests of the refinements
#   app_boxcox.csv        Box-Cox profile log-likelihood of D3 (ML) for RT in ms, lambda on a grid
#   app_paths.csv         paths of the figure (indicator weights): panel, set, model, process, t, primary, s1..s50
#   app_check.txt         checks
include(joinpath(@__DIR__, "paper0_app_common.jl"))
projection_suffix() == "RSN" || error("run with GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm")
mkpath(APP_OUT)
using MixedModels: StatsModels
using .StatsModels: Term, ConstantTerm, FormulaTerm
const CONTRASTS = Dict(:NativeLanguage => EffectsCoding(), :Correct => EffectsCoding(), :PrevType => EffectsCoding())
const N_P = 1000
const SEED = 1

df = load_app(:lexdec)
df.ms = exp.(df.RT)
const FIXED = "Correct + trial + PrevType * meanWeight + freq + NativeLanguage * len"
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

## ------------------------------------------------------------------ descriptives
desc = DataFrame(item=String[], value=Float64[])
note!(item, v) = push!(desc, (item, Float64(v)))
skew(x) = (m = mean(x); s = std(x; corrected=false); mean((x .- m) .^ 3) / s^3)
kurt(x) = (m = mean(x); s = std(x; corrected=false); mean((x .- m) .^ 4) / s^4)
note!("n", nrow(df)); note!("subjects", length(unique(df.Subject))); note!("words", length(unique(df.Word)))
note!("distinct (subject, word) pairs", nrow(unique(df[:, [:Subject, :Word]])))
cs = combine(groupby(df, :Subject), nrow => :m, :Trial => (x -> length(unique(x))) => :nt, :Trial => minimum => :t0, :Trial => maximum => :t1,
    :Length => (x -> length(unique(x))) => :nl, :Frequency => (x -> length(unique(x))) => :nf)
cw = combine(groupby(df, :Word), nrow => :m, :Trial => (x -> length(unique(x))) => :nt, :NativeLanguage => (x -> length(unique(x))) => :nnl)
note!("observations per subject: min", minimum(cs.m)); note!("observations per subject: max", maximum(cs.m))
note!("observations per word: min", minimum(cw.m)); note!("observations per word: max", maximum(cw.m))
note!("distinct trial positions within a subject: min", minimum(cs.nt))
note!("distinct lengths within a subject: min", minimum(cs.nl)); note!("distinct frequencies within a subject: min", minimum(cs.nf))
note!("distinct trial positions within a word: min", minimum(cw.nt)); note!("distinct trial positions within a word: median", median(cw.nt))
note!("trial position (rank in the list): min", minimum(df.Trial)); note!("trial position: max", maximum(df.Trial))
note!("first trial position of a subject: min", minimum(cs.t0)); note!("last trial position of a subject: max", maximum(cs.t1))
note!("subjects with native language English", length(unique(df.Subject[df.NativeLanguage .== "English"])))
note!("subjects with native language other", length(unique(df.Subject[df.NativeLanguage .== "Other"])))
note!("incorrect responses", count(df.Correct .== "incorrect"))
note!("previous item a nonword", count(df.PrevType .== "nonword"))
note!("word length (letters): min", minimum(df.Length)); note!("word length: max", maximum(df.Length))
note!("distinct lengths", length(unique(df.Length)))
note!("log frequency: min", minimum(df.Frequency)); note!("log frequency: max", maximum(df.Frequency))
note!("meanWeight: min", minimum(df.meanWeight)); note!("meanWeight: max", maximum(df.meanWeight))
for (lab, x) in (("log RT", df.RT), ("-1000/RT", df.speed))
    note!("$lab: mean", mean(x)); note!("$lab: SD", std(x)); note!("$lab: skewness", skew(x)); note!("$lab: kurtosis", kurt(x))
    note!("$lab: distinct values", length(unique(x)))
    for q in (0, 0.01, 0.5, 0.99, 1)
        note!("$lab: quantile $q", quantile(x, q))
    end
end
note!("RT (ms): min", minimum(df.ms)); note!("RT (ms): median", median(df.ms)); note!("RT (ms): max", maximum(df.ms))
note!("most frequent log RT value: count", maximum(combine(groupby(DataFrame(x=df.RT), :x), nrow => :k).k))
logt("descriptives")

## ------------------------------------------------------------------ fits and tests
fits = NamedTuple[]; tests = DataFrame[]; dfs = NamedTuple[]; kept = Dict{Tuple{String,String},Any}()
fitted = Dict{Tuple{String,String},Any}()
function run!(set, label, f, data; reml=false, keep=false)
    t_fit = @elapsed fm = fit(MixedModel, f, data; REML=reml, progress=false, contrasts=CONTRASTS)
    fr, tab, dr, kg = test_fit(set, label, fm; n_p=N_P, seed=SEED, keep)
    push!(fits, merge(fr, (t_fit=t_fit,))); push!(tests, tab); append!(dfs, dr)
    fitted[(set, label)] = fm
    keep && (kept[(set, label)] = kg)
    sel(p, w) = tab[(tab.process .== p) .& (tab.weights .== w), :]
    logt(@sprintf("%-10s %-30s %-4s n=%d ll=%.2f r=%d d=%.4f d_pkg=%.4f r_pkg=%d leak=%.1e", set, label, fr.method, fr.n, fr.loglik, fr.r, fr.d, fr.d_package, fr.r_package, fr.leak))
    for p in unique(tab.process)
        a = sel(p, "indicator"); b = sel(p, "minp")
        logt(@sprintf("      %-10s ind %.3f / %.3f  minp %.3f / %.3f   (sigma: ind %.3f / %.3f  minp %.3f / %.3f)", p, a.KS[1], a.CvM[1], b.KS[1], b.CvM[1],
            a.KS_sigma[1], a.CvM_sigma[1], b.KS_sigma[1], b.CvM_sigma[1]))
    end
    return fm
end

for k in ("1", "2", "3")
    run!("main", "D$k " * LABEL[k], formula(:RT, k), df; keep=true)
end
for k in ("1", "2", "3")
    run!("reml", "D$k " * LABEL[k], formula(:RT, k), df; reml=true)
end
for k in ("1", "2", "3")
    run!("inverse", "S$k " * LABEL[k], formula(:speed, k), df; keep=(k == "3"))
end
# model criticism of the documentation: refit D3 without |standardised conditional residual| > 2
fm3 = fitted[("main", "D3 " * LABEL["3"])]
res3 = residuals(fm3)                                  # y - X beta_hat - Z b_hat, in the order of df
z3 = (res3 .- mean(res3)) ./ std(res3)
keep3 = abs.(z3) .< 2
dtrim = df[keep3, :]
note!("trimmed: observations removed (|standardised conditional residual of D3| >= 2)", count(.!keep3))
note!("trimmed: removed with positive residual", count((.!keep3) .& (z3 .> 0)))
note!("trimmed: n", nrow(dtrim))
for (lab, fmx) in (("D3", fm3),)
    r = residuals(fmx); note!("$lab conditional residuals: skewness", skew(r)); note!("$lab conditional residuals: kurtosis", kurt(r))
end
run!("trimmed", "D3 " * LABEL["3"], formula(:RT, "3"), dtrim)
run!("word slope", "D4 " * LABEL["4"], formula(:RT, "4"), df)
fs3 = fitted[("inverse", "S3 " * LABEL["3"])]
r = residuals(fs3); note!("S3 conditional residuals: skewness", skew(r)); note!("S3 conditional residuals: kurtosis", kurt(r))

## ------------------------------------------------------------------ likelihood-ratio tests
llof(set, lab) = only(f.loglik for f in fits if f.set == set && f.model == lab)
dofof(set, lab) = only(f.dof for f in fits if f.set == set && f.model == lab)
lrt = DataFrame(set=String[], model0=String[], model1=String[], stat=Float64[], ddof=Int[], reference=String[], p=Float64[])
for (set, pre, pairs) in (("main", "D", (("1", "2", 2), ("2", "3", 3))), ("reml", "D", (("1", "2", 2), ("2", "3", 3))),
        ("inverse", "S", (("1", "2", 2), ("2", "3", 3))))
    for (a, b, k) in pairs
        m0 = pre * a * " " * LABEL[a]; m1 = pre * b * " " * LABEL[b]
        x = 2 * (llof(set, m1) - llof(set, m0))
        push!(lrt, (set, m0, m1, x, dofof(set, m1) - dofof(set, m0), "0.5 chi2_$(k-1) + 0.5 chi2_$k", pmix(x, k)))
    end
end
let m0 = "D3 " * LABEL["3"], m1 = "D4 " * LABEL["4"]
    x = 2 * (llof("word slope", m1) - llof("main", m0))
    push!(lrt, ("word slope", m0, m1, x, dofof("word slope", m1) - dofof("main", m0), "0.5 chi2_1 + 0.5 chi2_2", pmix(x, 2)))
end
logt("LRTs:"); show(lrt; allrows=true, truncate=80); println()

## ------------------------------------------------------------------ Box-Cox profile of D3 (ML), RT in ms
# l(lambda) = l_LMM(y_lambda) + (lambda - 1) sum(log ms), y_lambda = (ms^lambda - 1)/lambda (log ms at 0)
bc = DataFrame(lambda=Float64[], loglik=Float64[])
for λ in -2.0:0.1:0.5
    λ = round(λ; digits=1)
    df.bc = abs(λ) < 1e-12 ? log.(df.ms) : (df.ms .^ λ .- 1) ./ λ
    fmb = fit(MixedModel, formula(:bc, "3"), df; REML=false, progress=false, contrasts=CONTRASTS)
    push!(bc, (λ, loglikelihood(fmb) + (λ - 1) * sum(log.(df.ms))))
end
ib = argmax(bc.loglik)
note!("Box-Cox (D3, ML): lambda maximising the profile on the grid -2:0.1:0.5", bc.lambda[ib])
note!("Box-Cox: 2 (l(-1) - l(0))", 2 * (bc.loglik[bc.lambda .== -1.0][1] - bc.loglik[bc.lambda .== 0.0][1]))
note!("Box-Cox: 2 (l(max) - l(-1))", 2 * (bc.loglik[ib] - bc.loglik[bc.lambda .== -1.0][1]))
note!("Box-Cox: 2 (l(max) - l(0))", 2 * (bc.loglik[ib] - bc.loglik[bc.lambda .== 0.0][1]))
logt(@sprintf("Box-Cox: lambda_hat = %.1f", bc.lambda[ib]))

## ------------------------------------------------------------------ paths of the figure (indicator weights)
kind = findfirst(isinf, SCALES)
const PANELS = [("a", "main", "D1 " * LABEL["1"], "O_Subject"), ("b", "main", "D3 " * LABEL["3"], "O_Subject"),
    ("c", "main", "D3 " * LABEL["3"], "O_Word"), ("d", "inverse", "S3 " * LABEL["3"], "O_Word")]
io = IOBuffer()
pathrows = DataFrame[]
for (panel, set, label, proc) in PANELS
    g, ex = kept[(set, label)]
    fm = fitted[(set, label)]
    labels = ["F"; "O"; ["O_" * string(rt.trm.sym) for rt in fm.reterms]]
    j = findfirst(==(proc), labels)
    pr = j == 2 ? g.procsO : g.procsO_ls[j-2]
    W = GOFLMM.paths(pr, kind)
    v = pr.y
    ends = [i for i in eachindex(v) if i == length(v) || v[i+1] != v[i]]
    d = DataFrame(panel=panel, set=set, model=label, process=proc, t=v[ends], primary=W[ends, 1])
    for b in 1:50
        d[!, "s$b"] = W[ends, b+1]
    end
    ok = isapprox(maximum(abs, W[ends, 1]), g.stats[1, 1, j, kind]; rtol=1e-10)
    println(io, "panel $panel ($set, $label, $proc): KS statistic of the stored primary path = max |path| at the block ends: $ok")
    ok || error("path check failed")
    push!(pathrows, d)
end
CSV.write(joinpath(APP_OUT, "app_paths.csv"), reduce(vcat, pathrows))

## ------------------------------------------------------------------ check of the normalisation on D3 (main)
# rerun the test of D3 under the old normalisation (same seed): F statistics and secondary statistics identical;
# observed O-type statistics (every scale) = old / d.
let label = "D3 " * LABEL["3"]
    fm = fitted[("main", label)]
    g, ex = kept[("main", label)]
    GOFLMM.O_SCALE[] = :sigma
    _, g0 = gof_table(fm; n_p=N_P, seed=SEED)
    GOFLMM.O_SCALE[] = :norm
    S, S0 = g.stats[:, 1:N_P, :, :], g0.stats[:, 1:N_P, :, :]
    println(io, "normalisation check (main, $label): F statistics identical: ", S[:, :, 1, :] == S0[:, :, 1, :],
        "; secondary O-type statistics identical: ", S[:, 2:end, 2:end, :] == S0[:, 2:end, 2:end, :])
    @printf(io, "  observed O-type statistics: max relative |new - old/d| = %.2e (d = %.6f)\n",
        maximum(abs.(S[:, 1, 2:end, :] .- S0[:, 1, 2:end, :] ./ ex.d) ./ abs.(S0[:, 1, 2:end, :] ./ ex.d)), ex.d)
    @printf(io, "  norm of the normalised primary marks / sqrt(r): %.12f\n", norm(ex.Ry) / (ex.d * fm.σ) / sqrt(ex.r))
    GOFLMM.O_RANK[] = ex.r
    tab0, _ = gof_table(fm; n_p=N_P, seed=SEED)       # under :norm again: reproducibility of the stored p-values
    GOFLMM.O_RANK[] = 0
    t1 = tests[findfirst(t -> t.set[1] == "main" && t.model[1] == label, tests)]
    jj = innerjoin(t1[:, [:process, :weights, :KS, :CvM]], tab0[:, [:process, :weights, :KS, :CvM]]; on=[:process, :weights], makeunique=true)
    println(io, "  rerun under :norm reproduces all ", nrow(jj), " p-values: ", all(jj.KS .== jj.KS_1) && all(jj.CvM .== jj.CvM_1))
end

## ------------------------------------------------------------------ outputs
alltests = reduce(vcat, tests; cols=:union)
alltests.method = [only(f.method for f in fits if f.set == s && f.model == m) for (s, m) in zip(alltests.set, alltests.model)]
CSV.write(joinpath(APP_OUT, "app_tests.csv"), select(alltests, :set, :model, :method, :process, :weights, :KS, :CvM, :KS_sigma, :CvM_sigma, :c_sel_KS, :c_sel_CvM, :oscale))
CSV.write(joinpath(APP_OUT, "app_fits.csv"), DataFrame(fits))
CSV.write(joinpath(APP_OUT, "app_df.csv"), DataFrame(dfs))
CSV.write(joinpath(APP_OUT, "app_lrt.csv"), lrt)
CSV.write(joinpath(APP_OUT, "app_boxcox.csv"), bc)
CSV.write(joinpath(APP_OUT, "app_descriptives.csv"), desc)
println(io, "every fit: recomputed per-scale, adaptive and min-p p-values identical to the package's (checked in test_fit)")
println(io, "every fit: largest relative leak of the package's projection of a column of [X, Z]: ", @sprintf("%.1e", maximum(f.leak for f in fits)),
    "; max relative |‖Ry‖ package − exact|: ", @sprintf("%.1e", maximum(f.rel_Ry for f in fits)),
    "; r_package == r exact in ", count(f.r_package == f.r for f in fits), " of ", length(fits), " fits")
@printf(io, "total time %.1f s\n", time() - T0)
write(joinpath(APP_OUT, "app_check.txt"), String(take!(io)))
print(read(joinpath(APP_OUT, "app_check.txt"), String))
show(desc; allrows=true, truncate=120); println()
