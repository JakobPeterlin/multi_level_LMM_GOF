# Paper 0, eighth pass (18 Nov 2026): O_∅ (code O0) on the benchmark's data sets under the two omitted slopes.
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm julia +1.12 --project=. scripts/paper0_oempty_bench_runs.jl [workers=12]
#
# The benchmark (stored extraARS/lrt_rates.csv: targeted LRT, RESET) uses replicates 1-2000 of the seeds of the
# configuration `paper` (base 20260925) in the nested and crossed designs at n = 250, 1000, 4000, 16 000 under H0,
# x₁² omitted, slope 1 omitted and slope 2 omitted. O_∅ exists on these replicates under H0 and x₁² (raw chunks
# data/sims/paper0_oemptyRSN, fourth pass) but not under the omitted slopes; this script adds those 16 cells:
# O_∅ alone (`fprocess = false`, `o0only = true`, as scripts/paper0_oempty_runs.jl; Cholesky-type whitener, which
# O_∅ does not involve), ML, B = 999, six scales and both data-driven rules, replicates 1-2000, chunks of 100.
# Results: data/sims/paper0_oempty_benchRSN (its own name; nothing existing is overwritten); finished chunks are
# skipped (resumable). Summary and checks: scripts/paper0_oempty_bench_summarise.jl. Log: logs/paper0_oempty_bench_runs.log.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, Dates, Printf
using GOFLMMSimulations: jobs, job_file, run_and_save, run_jobs, OSCALE

OSCALE[] == :norm || error("run with GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm")
kv = Dict(String(a) => String(b) for (a, b) in split.(ARGS, '='))
workers = parse(Int, get(kv, "workers", "12"))
const BENCH_DESIGNS = [:nested, :crossed]
cfg = merge(get_config("paper"; name="paper0_oempty_bench", designs=BENCH_DESIGNS,
        hypotheses=Dict(d => [:slope1, :slope2] for d in BENCH_DESIGNS), ns=[250, 1000, 4000, 16000], reps=2000, chunk=100),
    (whitening=:cholesky, fprocess=false, o0only=true))
logfile = projectdir("logs", "paper0_oempty_bench_runs.log")
log(msg) = (line = string(Dates.format(now(), "yyyy-mm-dd HH:MM:SS"), "  ", msg); println(line); flush(stdout); open(io -> println(io, line), logfile, "a"))
todo = filter(j -> !isfile(job_file(j.config, j.design, j.hypothesis, j.n, j.chunk)), jobs(cfg))
log("config $(cfg.name) (seed $(cfg.seed), O0 only): $(length(todo)) jobs to run of $(length(jobs(cfg))), $workers workers x 1 thread")
run_jobs(todo, run_and_save, log; workers, threads=1, mem_budget=40.0)
log("done")
