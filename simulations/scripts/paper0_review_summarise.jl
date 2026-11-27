# Paper 0, fifth pass (17 Nov 2026): summaries of the review computations C1, C2 (null size), C4, C5.
#
#   julia +1.12 --project=. scripts/paper0_review_summarise.jl
#
# Inputs (data/exp_pro/paper0_review/): boot/part_*.csv (C1), joint_null/part_*.csv (C2), x1x2_reset/part_*.csv (C4);
# data/sims/paper0_lmm2023 (C5, raw) with the reruns' raw chunks (data/sims/paperRSN) for the paired comparison.
# Outputs (same folder): boot_rates.csv, joint_null_rates.csv, x1x2_reset_rates.csv, lmm2023_rates.csv,
# review_numbers.txt.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, DataFrames, CSV, Statistics, Printf, JLD2
OUTR = datadir("exp_pro", "paper0_review")
readparts(dir) = reduce(vcat, [CSV.read(joinpath(dir, f), DataFrame) for f in readdir(dir) if endswith(f, ".csv")])
se(p, m) = sqrt(p * (1 - p) / m)
io = IOBuffer()
println(io, "# Fifth pass (17 Nov 2026): review computations (scripts/paper0_review_*.jl)\n")

## C1: lexdec parametric bootstrap
B = readparts(joinpath(OUTR, "boot"))
rt = combine(groupby(B, [:model, :scheme, :process]), nrow => :reps,
    :CvM_minp => (p -> mean(p .<= 0.05)) => :CvM_minp, :KS_minp => (p -> mean(p .<= 0.05)) => :KS_minp,
    :CvM_ind => (p -> mean(p .<= 0.05)) => :CvM_ind, :singular => mean => :singular)
jt = combine(groupby(unique(B[:, [:model, :scheme, :rep, :joint]]), [:model, :scheme]), nrow => :reps, :joint => (p -> mean(p .<= 0.05)) => :CvM_minp)
jt.process .= "joint"; jt.KS_minp .= NaN; jt.CvM_ind .= NaN; jt.singular .= NaN
rt = vcat(rt, select(jt, names(rt)))
rt.se = se.(rt.CvM_minp, rt.reps)
sort!(rt, [:model, :scheme, :process])
CSV.write(joinpath(OUTR, "boot_rates.csv"), rt)
println(io, "## C1 lexdec parametric bootstrap from the fitted model (500 replicates per model and error scheme; ML refit; B = 999)")
println(io, "schemes: gauss, iid (resampled standardised residuals), decile (resampled within deciles of X b: keeps the decile means of z,")
println(io, "i.e. a mean misfit along X b, and the decile SD/skewness), decile_c (as decile, z centred within each decile)")
println(io, "rejection rates at 0.05, CvM min-p (KS min-p, CvM indicator); joint = min-p over the four projected processes and five scales")
for g in groupby(rt, [:model, :scheme])
    @printf(io, "  %-3s %-7s: %s\n", g.model[1], g.scheme[1], join([@sprintf("%s %.3f (%.3f, %.3f)", r.process, r.CvM_minp,
        r.KS_minp, r.CvM_ind) for r in eachrow(g)], "; "))
end
@printf(io, "  SE at 0.05 with 500 replicates: %.4f; 99%% band 0.05 ± %.4f; mean refit+test time %.2f s\n", se(0.05, 500), 2.576 * se(0.05, 500), mean(B.t))

## C2: joint min-p null size on simulated data
J = readparts(joinpath(OUTR, "joint_null"))
jn = combine(groupby(J, :design), nrow => :reps, :nproc => first => :processes,
    :joint_CvM => (p -> mean(p .<= 0.05)) => :joint_CvM, :joint_KS => (p -> mean(p .<= 0.05)) => :joint_KS,
    :joint_noO0_CvM => (p -> mean(p .<= 0.05)) => :joint_noO0_CvM, :O_minp_CvM => (p -> mean(p .<= 0.05)) => :O_minp_CvM,
    :O0_minp_CvM => (p -> mean(p .<= 0.05)) => :O0_minp_CvM)
CSV.write(joinpath(OUTR, "joint_null_rates.csv"), jn)
# check: O's per-process min-p equals the reruns' (paperRSN) on the same replicates
nsame = 0; ntot = 0
for d in ("crossed", "three"), c in 1:30
    f = datadir("sims", "paperRSN", d, "H0", savename((; n=1000, chunk=c), "jld2"))
    isfile(f) || continue
    R = filter(r -> r.process == "O" && r.weights == "minp" && r.statistic == "CvM", wload(f)["results"])
    j = innerjoin(select(J[J.design .== d, :], :rep, :O_minp_CvM), select(R, :rep, :p); on=:rep)
    global nsame += count(j.O_minp_CvM .== j.p); global ntot += nrow(j)
end
println(io, "\n## C2 joint min-p over the projected processes, null size (H0, n = 1000, replicates 1-3000 of paperRSN)")
for r in eachrow(jn)
    @printf(io, "  %-8s %d replicates, %d projected processes: joint CvM %.3f (SE %.4f), joint KS %.3f, joint without O0 CvM %.3f; per-process O %.3f, O0 %.3f\n",
        r.design, r.reps, r.processes, r.joint_CvM, se(r.joint_CvM, r.reps), r.joint_KS, r.joint_noO0_CvM, r.O_minp_CvM, r.O0_minp_CvM)
end
@printf(io, "  check: per-process O min-p equal to paperRSN in %d of %d replicates\n", nsame, ntot)

## C4: RESET and LRT for x1*x2, with O0 and F of the x1*x2 runs on the same replicates
X = readparts(joinpath(OUTR, "x1x2_reset"))
nfail = count(X.status .!= "ok"); X = X[X.status .== "ok", :]
xr = combine(groupby(X, [:design, :n]), nrow => :reps, :p_reset => (p -> mean(p .<= 0.05)) => :reset, :p_lrt => (p -> mean(p .<= 0.05)) => :lrt)
# O0, O, F (CvM min-p) of the x1*x2 runs on replicates 1-2000
xs = NamedTuple[]
for r in eachrow(xr)
    dfs = DataFrame[]
    for c in 1:20
        f = datadir("sims", "paper0_oempty_pilot_x1x2RSN", r.design, "x1x2", savename((; n=r.n, chunk=c), "jld2"))
        isfile(f) && push!(dfs, wload(f)["results"])
    end
    D = filter(z -> z.weights == "minp" && z.statistic == "CvM" && z.status == "ok", reduce(vcat, dfs; cols=:union))
    rate(p) = (s = D.p[D.process .== p]; isempty(s) ? NaN : mean(s .<= 0.05))
    push!(xs, (; design=r.design, n=r.n, reps_runs=length(unique(D.rep)), O0=rate("O0"), O=rate("O"), F=rate("F")))
end
xr = innerjoin(xr, DataFrame(xs); on=[:design, :n])
CSV.write(joinpath(OUTR, "x1x2_reset_rates.csv"), xr)
println(io, "\n## C4 x1*x2 omitted: RESET (chi2_2) and targeted LRT (chi2_1) on replicates 1-2000 of the x1*x2 data sets; O0, O, F (CvM min-p) on the same replicates")
for r in eachrow(xr)
    @printf(io, "  %-8s n=%5d (%d reps): RESET %.3f  LRT %.3f | O0 %.3f  O %.3f  F %.3f\n", r.design, r.n, r.reps, r.reset, r.lrt, r.O0, r.O, r.F)
end
@printf(io, "  failed fits: %d\n", nfail)

## C5: the 2023 procedure (one-level design), head to head on the same data sets
c5 = datadir("sims", "paper0_lmm2023")
if isdir(c5)
    L = filter(r -> r.status == "ok" && !isnan(r.p), collect_pvalues((; name="paper0_lmm2023")))
    lr = combine(groupby(L, [:hypothesis, :n, :weights, :process, :statistic]), nrow => :reps, :p => (p -> mean(p .<= 0.05)) => :rate)
    # this paper's tests on the same replicates (paperRSN raw: O always, F where computed, n <= 2000)
    P = NamedTuple[]
    for h in ("H0", "fixed", "slope1"), n in (1000, 4000), c in 1:20
        f = datadir("sims", "paperRSN", "single", h, savename((; n, chunk=c), "jld2"))
        isfile(f) || continue
        for z in eachrow(filter(z -> z.status == "ok" && z.rep <= 2000 && z.statistic == "CvM" && z.weights in ("minp", "indicator", "adaptive"), wload(f)["results"]))
            push!(P, (; hypothesis=h, n, weights=z.weights, process=z.process, p=z.p))
        end
    end
    pr = combine(groupby(DataFrame(P), [:hypothesis, :n, :weights, :process]), nrow => :reps, :p => (p -> mean(p .<= 0.05)) => :rate_this)
    lr.hypothesis = string.(lr.hypothesis)
    C = leftjoin(filter(r -> r.statistic == "CvM", lr), pr; on=[:hypothesis, :n, :weights, :process], makeunique=true)
    sort!(C, [:hypothesis, :n, :process, :weights])
    CSV.write(joinpath(OUTR, "lmm2023_rates.csv"), C)
    println(io, "\n## C5 the 2023 procedure (rademacher multipliers, P marks / sigma_hat, F_C; B = 999) in the one-level design, replicates 1-2000 of paperRSN")
    println(io, "  CvM rejection rates, 2023 [this paper on the same replicates: normalised R marks, Gaussian draws; F only where recomputed]")
    for r in eachrow(C[in.(C.weights, Ref(("adaptive", "minp", "indicator"))), :])
        @printf(io, "  %-7s n=%5d %-4s %-9s 2023 %.3f (%d) | this paper %s\n", r.hypothesis, r.n, r.process, r.weights, r.rate, r.reps,
            ismissing(r.rate_this) ? "--" : @sprintf("%.3f (%d)", r.rate_this, r.reps_1))
    end
end
write(joinpath(OUTR, "review_numbers.txt"), String(take!(io)))
print(read(joinpath(OUTR, "review_numbers.txt"), String))
