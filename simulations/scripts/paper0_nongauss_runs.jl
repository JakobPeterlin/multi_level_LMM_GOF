# Paper 0, seventh pass (18 Nov 2026): null rejection rates when the errors of the data are not Gaussian or do not
# have equal variances, while the reference stays the simulated Gaussian construction; finished chunks are skipped
# (resumable).
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm julia +1.12 --project=. scripts/paper0_nongauss_runs.jl \
#       [workers=12] [laws=gauss,t5,chisq4,hetero] [timing=k [tn=250,1000,4000]] [ext=design:law,...] [extf=1]
#
# Null hypothesis only (the fitted model is the data-generating model), ML, B = 999, every process (F with the
# symmetric root, O, O_l, and O_∅ = "O0" through `oempty = true`), KS and CvM, indicator weights, the five scales and
# both data-driven rules, as in the configuration `paper`, and with its seeds (base 20260925): replicate r of a design
# at n has the same seed under every law, so the covariates are the same.
#   designs   :single (one level), :crossed, :finite (nested, 5 centres)
#   n         250, 1000, 4000; replicates 1-2000 (chunks of 100)
#   laws      config field `errorlaw` -> GOFLMM.ERROR_LAW (GOFLMM/src/oscale.jl, `draw_errors!`); σ = 1:
#               gauss    standard Gaussian (the control: replicates 1-2000 of paperRSN / paper0_oemptyRSN)
#               t5       Student t, 5 degrees of freedom, divided by sqrt(5/3)
#               chisq4   (chi-square with 4 degrees of freedom - 4)/sqrt(8)
#               hetero   Gaussian with standard deviation s_i = 0.75 + 0.25 (x_1i + x_2i)
#             the random effects are Gaussian under every law
#   output    data/sims/paper0_nongauss_<law>RSN (one folder per law; raw chunks, git-ignored)
# `timing=k`: no run; times k replicates of every law and design at the sizes `tn` in this process (start it with
#   `-t 1` and VECLIB_MAXIMUM_THREADS=1 to mimic a worker), writes data/exp_pro/paper0_nongauss/timing.csv and prints
#   the estimated wall time of the grid (single-process time x 1.45 / workers; 1.45 is the slowdown of a chunk with 12
#   workers measured in the third pass).
# `ext=design:law,...` (the conditional extension, chosen from the summary of the main grid): n = 16 000, replicates
#   1-1000 (chunks of 50) of the named (design, law) cells into the same folders; `extf=0` computes the projected
#   processes only (`fprocess = false`, Cholesky-type whitener, which they do not depend on).
# Progress: logs/paper0_nongauss_runs.log. Summary: scripts/paper0_nongauss_summarise.jl.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, Dates, Printf, DataFrames, CSV, Statistics
using GOFLMMSimulations: jobs, job_file, run_job, run_and_save, run_jobs, OSCALE, PROJECTION, WHITENING, LEVEL_NAMES

OSCALE[] == :norm && PROJECTION[] == :P1 && WHITENING[] == :symmetric ||
    error("run with GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm")
kv = Dict(String(a) => String(b) for (a, b) in split.(ARGS, '='))
workers = parse(Int, get(kv, "workers", "12"))
const LAWS = [:gauss, :t5, :chisq4, :hetero]
const NG_DESIGNS = [:single, :crossed, :finite]
const NS = [250, 1000, 4000]
const REPS = 2000
laws = haskey(kv, "laws") ? Symbol.(split(kv["laws"], ',')) : LAWS
all(in(LAWS), laws) || error("laws must be among $(LAWS)")

"The configuration of one law: `paper` restricted to H0 of `designs` at `ns`, every process and O_∅, errors of `law`."
ngconfig(law, designs, ns; reps=REPS, chunk=100, fprocess=true) = merge(
    get_config("paper"; name="paper0_nongauss_$law", designs, hypotheses=Dict(d => [:H0] for d in designs), ns, reps, chunk),
    (oempty=true, errorlaw=law), fprocess ? (;) : (whitening=:cholesky, fprocess=false))

logfile = projectdir("logs", "paper0_nongauss_runs.log")
log(msg) = (line = string(Dates.format(now(), "yyyy-mm-dd HH:MM:SS"), "  ", msg); println(line); flush(stdout); open(io -> println(io, line), logfile, "a"))

if haskey(kv, "timing")
    k = parse(Int, kv["timing"])
    tn = haskey(kv, "tn") ? parse.(Int, split(kv["tn"], ',')) : NS
    tfull = get(kv, "extf", "1") == "1"
    for d in NG_DESIGNS                                     # compilation
        run_job(only(jobs(ngconfig(:gauss, [d], [250]; reps=1, chunk=1))))
    end
    rows = NamedTuple[]
    for law in laws, d in NG_DESIGNS, n in tn
        job = only(jobs(ngconfig(law, [d], [n]; reps=k, chunk=k, fprocess=tfull)))
        t = @elapsed df = run_job(job)
        ok = df[df.status .== "ok", :]
        per = combine(groupby(ok, :rep), :t_fit => first => :t_fit, :t_gof => first => :t_gof)
        push!(rows, (; law, design=d, n, reps=k, fprocess=tfull, sec_per_rep=t / k, t_fit=mean(per.t_fit), t_gof_median=median(per.t_gof), failed=k - nrow(per)))
        log(@sprintf("timing %-7s %-8s n=%5d: %.3f s per replicate (fit %.3f, test median %.3f)", law, d, n, t / k, mean(per.t_fit), median(per.t_gof)))
    end
    T = DataFrame(rows)
    out = datadir("exp_pro", "paper0_nongauss"); mkpath(out)
    CSV.write(joinpath(out, tn == NS ? "timing.csv" : "timing_n=" * join(tn, "_") * ".csv"), T)
    if tn == NS
        cpu = REPS * sum(T.sec_per_rep) * length(LAWS) / length(laws)
        log(@sprintf("grid (%d laws x %d designs x %d sizes x %d replicates): %.2f h in one process; estimated wall time with %d workers x 1 thread: %.2f h (factor 1.45)",
            length(LAWS), length(NG_DESIGNS), length(NS), REPS, cpu / 3600, workers, 1.45 * cpu / 3600 / workers))
    end
    exit()
end

cfgs = haskey(kv, "ext") ? NamedTuple[] : [ngconfig(law, NG_DESIGNS, NS) for law in laws]
if haskey(kv, "ext")
    for s in split(kv["ext"], ',')
        d, law = Symbol.(split(s, ':'))
        d in NG_DESIGNS && law in LAWS || error("ext: unknown cell $s")
        push!(cfgs, ngconfig(law, [d], [16000]; reps=1000, chunk=50, fprocess=get(kv, "extf", "1") == "1"))
    end
end
todo = NamedTuple[]
for c in cfgs
    append!(todo, filter(j -> !isfile(job_file(j.config, j.design, j.hypothesis, j.n, j.chunk)), jobs(c)))
end
sort!(todo; by=j -> -j.n * length(LEVEL_NAMES[j.design]))                       # largest jobs first (stable: laws interleaved by chunk)
log("$(haskey(kv, "ext") ? "extension n = 16000 ($(kv["ext"]))" : "main grid, laws $(join(laws, ", "))"): $(length(todo)) jobs to run, $workers workers x 1 thread")
t0 = time()
isempty(todo) || run_jobs(todo, run_and_save, log; workers, threads=1, mem_budget=40.0)
log(@sprintf("done: wall time %.3f h", (time() - t0) / 3600))
