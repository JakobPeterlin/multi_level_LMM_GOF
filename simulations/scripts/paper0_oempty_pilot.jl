# Paper 0 (17 Nov 2026): pilot of the process O_∅ (code name O0; GOFLMM.O_EMPTY): the normalised projected marks
# R y / σ̃ of O ordered by the fitted fixed part X β̂ (the ordering of F), against O, O_l and F, under fixed-part
# misspecification.
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm julia +1.12 --project=. scripts/paper0_oempty_pilot.jl [run=0] [workers=12]
#
# Runs (ML, B = 999, six scales, both data-driven rules, every process computed with the symmetric root of F; the
# seeds of the configurations `paper` (base 20260925) and `paper0_fixed` (base 20261116, 10-item design), so the data
# sets and secondary draws of O, O_l and F are those of the reruns paperRSN / paper0_fixedRSN; replicates 1-1000):
#   data/sims/paper0_oempty_pilotRSN       six designs, n = 1000 and 4000: H0, x₁² omitted, x₁² and slope 1 omitted
#                                          (where defined); at n = 4000 also slope 1 and slope 2 omitted (random part only)
#   data/sims/paper0_oempty_pilot_x1x2RSN  six designs, n = 1000 and 4000: extra fixed-part alternative `:x1x2` (the data
#                                          contain x₁x₂ with coefficient 1, the fitted model is that of H0; other data
#                                          sets than the rest, see src/scenarios.jl EXTRA_HYPOTHESES)
# Analysis (data/exp_pro/paper0_oempty_pilot/): rejection_rates.csv (every process, statistic, scale and rule; column
# `set` = main / x1x2), paired_diff.csv (per cell O0 − O and O0 − F on the same replicates, with the Monte Carlo SE of
# the paired difference), regression_check.txt/.csv (O, O_l, F and d of the pilot against the reruns' raw chunks on the
# same replicates), summary.txt.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, DataFrames, CSV, Statistics, Printf, JLD2, Dates
using GOFLMMSimulations: DESIGNS, HYPOTHESES, jobs, job_file, run_and_save, run_jobs, OSCALE

OSCALE[] == :norm || error("run with GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm")
kv = Dict(String(a) => String(b) for (a, b) in split.(ARGS, '='))
RUN = get(kv, "run", "1") == "1"
workers = parse(Int, get(kv, "workers", "12"))
D6 = [DESIGNS; :crossfix]
FIXALT = Dict(d => filter(in((:H0, :fixed, :fixed_slope1)), HYPOTHESES[d]) for d in D6)
RANDALT = Dict(d => filter(in((:slope1, :slope2)), HYPOTHESES[d]) for d in D6)
X12 = Dict(d => [:x1x2] for d in D6)
pil(name, base, designs, hyps, ns; reps=1000) = merge(get_config(base; name, designs, hypotheses=hyps, ns, reps, chunk=100), (oempty=true,))
H0 = Dict(d => [:H0] for d in D6)
CFGS = [pil("paper0_oempty_pilot", "paper", DESIGNS, FIXALT, [1000, 4000]),
        pil("paper0_oempty_pilot", "paper", DESIGNS, RANDALT, [4000]),
        pil("paper0_oempty_pilot", "paper0_fixed", [:crossfix], FIXALT, [1000, 4000]),
        pil("paper0_oempty_pilot", "paper0_fixed", [:crossfix], RANDALT, [4000]),
        pil("paper0_oempty_pilot_x1x2", "paper", DESIGNS, X12, [1000, 4000]),
        pil("paper0_oempty_pilot_x1x2", "paper0_fixed", [:crossfix], X12, [1000, 4000]),
        # H0 extended to 3000 replicates (added after the first pass: O0 at 0.068 in the nested design at n = 4000)
        pil("paper0_oempty_pilot", "paper", DESIGNS, H0, [1000, 4000]; reps=3000),
        pil("paper0_oempty_pilot", "paper0_fixed", [:crossfix], H0, [1000, 4000]; reps=3000),
        # and to 10000 in the one-level design at n = 1000 (O0 at 0.062-0.067 over replicates 1-3000)
        pil("paper0_oempty_pilot", "paper", [:single], H0, [1000]; reps=10000)]
OUT = datadir("exp_pro", "paper0_oempty_pilot"); mkpath(OUT)
logfile = projectdir("logs", "paper0_oempty_pilot.log")
log(msg) = (line = string(Dates.format(now(), "yyyy-mm-dd HH:MM:SS"), "  ", msg); println(line); flush(stdout); open(io -> println(io, line), logfile, "a"))

if RUN
    todo = NamedTuple[]
    for c in CFGS
        append!(todo, filter(j -> !isfile(job_file(j.config, j.design, j.hypothesis, j.n, j.chunk)), jobs(c)))
    end
    sort!(todo; by=j -> -j.n * length(j.config.λs[j.design]) * length(GOFLMMSimulations.LEVEL_NAMES[j.design]))
    log("O_∅ pilot: $(length(todo)) jobs, $workers workers x 1 thread")
    run_jobs(todo, run_and_save, log; workers, threads=1, mem_budget=40.0)
end

## ------------------------------------------------------------------ collect
function collect_dir(root, set)
    dfs = DataFrame[]
    for (dir, _, files) in walkdir(root), f in files
        endswith(f, ".jld2") || continue
        d = wload(joinpath(dir, f)); job = d["job"]
        df = copy(d["results"]); nr = nrow(df)
        df.design = fill(String(Symbol(job["design"])), nr); df.hypothesis = fill(String(Symbol(job["hypothesis"])), nr)
        df.n = fill(Int(job["n"]), nr); df.set = fill(set, nr)
        push!(dfs, df)
    end
    return reduce(vcat, dfs; cols=:union)
end
P = vcat(collect_dir(datadir("sims", "paper0_oempty_pilotRSN"), "main"), collect_dir(datadir("sims", "paper0_oempty_pilot_x1x2RSN"), "x1x2"))
P = filter(r -> r.status == "ok" && !isnan(r.p), P)
KEYC = [:set, :design, :hypothesis, :n, :weights, :process, :statistic]
rates = combine(groupby(P, KEYC), :p => (p -> mean(p .<= 0.05)) => :rate, nrow => :reps, :singular => mean => :singular)
rates.se = sqrt.(rates.rate .* (1 .- rates.rate) ./ rates.reps)
sort!(rates, KEYC)
CSV.write(joinpath(OUT, "rejection_rates.csv"), rates)

## paired differences O0 − O and O0 − F on the same replicates
W = select(P, :set, :design, :hypothesis, :n, :rep, :weights, :statistic, :process, :p)
pairs = DataFrame[]
for ref in ("O", "F")
    a = rename(filter(r -> r.process == "O0", W), :p => :p0); b = rename(filter(r -> r.process == ref, W), :p => :p1)
    j = innerjoin(select(a, Not(:process)), select(b, Not(:process)); on=[:set, :design, :hypothesis, :n, :rep, :weights, :statistic])
    j.r0 = j.p0 .<= 0.05; j.r1 = j.p1 .<= 0.05
    g = combine(groupby(j, [:set, :design, :hypothesis, :n, :weights, :statistic]), nrow => :reps, :r0 => mean => :rate_O0, :r1 => mean => :rate_ref,
        [:r0, :r1] => ((x, y) -> mean(x .& .!y)) => :p10, [:r0, :r1] => ((x, y) -> mean(.!x .& y)) => :p01)
    g.ref .= ref
    g.diff = g.rate_O0 .- g.rate_ref
    g.se_diff = sqrt.(max.(g.p10 .+ g.p01 .- g.diff .^ 2, 0.0) ./ g.reps)
    push!(pairs, g)
end
PD = sort!(reduce(vcat, pairs), [:ref, :set, :design, :hypothesis, :n, :weights, :statistic])
CSV.write(joinpath(OUT, "paired_diff.csv"), PD)

## ------------------------------------------------------------------ regression: O, O_l, F and d against the reruns
function reference_rows(cfgname, design, hyp, n)
    rows = DataFrame[]
    for c in 1:10
        f = datadir("sims", cfgname, string(design), string(hyp), savename((; n, chunk=c), "jld2"))
        isfile(f) || continue
        push!(rows, wload(f)["results"])
    end
    isempty(rows) && return nothing
    return filter(r -> r.status == "ok" && r.rep <= 1000, reduce(vcat, rows; cols=:union))
end
regr = NamedTuple[]
for g in groupby(filter(r -> r.set == "main", P), [:design, :hypothesis, :n])
    d, h, n = g.design[1], g.hypothesis[1], g.n[1]
    R = reference_rows(d == "crossfix" ? "paper0_fixedRSN" : "paperRSN", d, h, n)
    R === nothing && (push!(regr, (; design=d, hypothesis=h, n, rows=0, identical=0, F_rows=0, d_identical=false)); continue)
    j = innerjoin(select(g, :rep, :weights, :process, :statistic, :p, :d), select(R, :rep, :weights, :process, :statistic, :p => :p_ref, :d => :d_ref);
        on=[:rep, :weights, :process, :statistic])
    push!(regr, (; design=d, hypothesis=h, n, rows=nrow(j), identical=count(j.p .== j.p_ref), F_rows=count(j.process .== "F"),
        d_identical=all(j.d .== j.d_ref)))
end
RG = DataFrame(regr)
CSV.write(joinpath(OUT, "regression_check.csv"), RG)
msg = @sprintf("O, O_l and F (where the rerun computed it) of the pilot against the raw chunks of paperRSN / paper0_fixedRSN on the same replicates (1-1000): %d cells, %d of %d p-values identical (%d F rows); d identical in %d of %d cells\n",
    nrow(RG), sum(RG.identical), sum(RG.rows), sum(RG.F_rows), count(RG.d_identical), nrow(RG))
write(joinpath(OUT, "regression_check.txt"), msg); print(msg)

## ------------------------------------------------------------------ summary
io = IOBuffer()
println(io, "O_∅ pilot (O0: normalised projected marks ordered by X β̂), ML, B = 999, 1000 replicates per cell (H0: 3000); ", msg)
cell(set, d, h, n, w, p, s) = (r = rates[(rates.set .== set) .& (rates.design .== d) .& (rates.hypothesis .== h) .& (rates.n .== n) .& (rates.weights .== w) .& (rates.process .== p) .& (rates.statistic .== s), :]; nrow(r) == 1 ? r.rate[1] : NaN)
pd(set, d, h, n, w, s, ref) = (r = PD[(PD.ref .== ref) .& (PD.set .== set) .& (PD.design .== d) .& (PD.hypothesis .== h) .& (PD.n .== n) .& (PD.weights .== w) .& (PD.statistic .== s), :]; nrow(r) == 1 ? (r.diff[1], r.se_diff[1]) : (NaN, NaN))
band = 2.576 * sqrt(0.05 * 0.95 / 3000)
bandm(m) = 2.576 * sqrt(0.05 * 0.95 / m)
println(io, @sprintf("\n## Size of O0 under H0, 3000 replicates (10000 in the one-level design at n = 1000; 99%% band 0.05 ± %.4f at 3000): CvM min-p, KS min-p, CvM indicator; range over all 14 O0 null cells (2 statistics x 7 weights); F CvM min-p on the same replicates", band))
for d in string.(D6), n in (1000, 4000)
    s = rates[(rates.set .== "main") .& (rates.design .== d) .& (rates.hypothesis .== "H0") .& (rates.n .== n) .& (rates.process .== "O0") .& (rates.weights .!= "adaptive"), :]
    nrow(s) == 0 && continue
    @printf(io, "  %-9s n=%5d (%5d reps): %.4f  %.4f  %.4f | all cells %.4f-%.4f, outside band %d of %d | F %.4f, O %.4f\n", d, n, s.reps[1], cell("main", d, "H0", n, "minp", "O0", "CvM"),
        cell("main", d, "H0", n, "minp", "O0", "KS"), cell("main", d, "H0", n, "indicator", "O0", "CvM"), minimum(s.rate), maximum(s.rate),
        count(abs.(s.rate .- 0.05) .> bandm.(s.reps)), nrow(s), cell("main", d, "H0", n, "minp", "F", "CvM"), cell("main", d, "H0", n, "minp", "O", "CvM"))
end
for (title, set, hyps, ns) in (("Fixed-part alternatives", "main", ["fixed", "fixed_slope1"], (1000, 4000)), ("Extra fixed-part alternative x1x2 (other data sets)", "x1x2", ["x1x2"], (1000, 4000)),
                               ("Random-part-only alternatives", "main", ["slope1", "slope2"], (4000,)))
    println(io, "\n## ", title, ": rate O0, O, F, max O_l; O0 - O (paired SE); O0 - F (paired SE)")
    for (w, s) in (("minp", "CvM"), ("minp", "KS"), ("indicator", "CvM"))
        println(io, "  ", s, " ", w)
        for d in string.(D6), h in hyps, n in ns
            isnan(cell(set, d, h, n, w, "O0", s)) && continue
            ol = [cell(set, d, h, n, w, p, s) for p in ("O_1", "O_2", "O_3")]
            ol = filter(!isnan, ol)
            a, b = pd(set, d, h, n, w, s, "O"), pd(set, d, h, n, w, s, "F")
            @printf(io, "    %-9s %-13s n=%5d: O0 %.3f  O %.3f  F %.3f  O_l max %s | O0-O %+.3f (%.3f) | O0-F %+.3f (%.3f)\n", d, h, n,
                cell(set, d, h, n, w, "O0", s), cell(set, d, h, n, w, "O", s), cell(set, d, h, n, w, "F", s),
                isempty(ol) ? "  -  " : @sprintf("%.3f", maximum(ol)), a..., b...)
        end
    end
end
write(joinpath(OUT, "summary.txt"), String(take!(io)))
println(read(joinpath(OUT, "summary.txt"), String))
