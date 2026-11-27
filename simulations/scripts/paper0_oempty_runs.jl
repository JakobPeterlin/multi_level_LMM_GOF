# Paper 0, fourth pass (17 Nov 2026): the full runs of the process O_∅ (code O0; GOFLMM.O_EMPTY / ONLY_O0), in order of
# priority, on one set of workers; finished chunks are skipped (resumable).
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm julia +1.12 --project=. scripts/paper0_oempty_runs.jl [phases=1,2,...] [workers=12]
#
# Same configurations and seeds as paperRSN (`paper`, base 20260925), paper0_fixedRSN (`paper0_fixed`, 20261116),
# remlRSN (`reml`) and paper0_fixed_remlRSN, so every O0 rate is paired with O, O_l and F on the same replicates.
# O0-only jobs (`o0only = true`): only the statistics of O0 are computed (Cholesky-type whitener; O0 does not involve
# F's whitener); only O0 rows are written. Phases:
#   1  H0, every design and n (10-item design on its grid), 5000 replicates          -> data/sims/paper0_oempty{,_fix}RSN
#   2  fixed-part alternatives shown in the displays (cells of paperRSN / paper0_fixedRSN): 5000 replicates at
#      n <= 4000 (10-item: 2000; 400 at 16 000), at n >= 8000 the first 1000
#   3  x1*x2 (pilot alternative), n = 1000 and 4000, every process (symmetric root), 5000 replicates
#                                                                                     -> data/sims/paper0_oempty_pilot_x1x2RSN
#   4  fixed-part alternatives at n >= 8000, replicates 1001-2000
#   5  REML H0, O0 only, REML grids (1000; 10-item 400 at 16 000)                    -> data/sims/paper0_oempty{,_fix}_remlRSN
# Progress: logs/paper0_oempty_runs.log.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, Dates, Printf
using GOFLMMSimulations: DESIGNS, HYPOTHESES, jobs, job_file, run_and_save, run_jobs, OSCALE

OSCALE[] == :norm || error("run with GOFLMM_OSCALE=norm")
kv = Dict(String(a) => String(b) for (a, b) in split.(ARGS, '='))
workers = parse(Int, get(kv, "workers", "12"))
D6 = [DESIGNS; :crossfix]
o0(base, name, designs, hyps, ns; reps=nothing, chunk=nothing) = merge(get_config(base; name, designs, hypotheses=hyps, ns,
    (reps === nothing ? (;) : (; reps))..., (chunk === nothing ? (;) : (; chunk))...), (whitening=:cholesky, fprocess=false, o0only=true))
full(base, name, designs, hyps, ns; reps) = merge(get_config(base; name, designs, hypotheses=hyps, ns, reps, chunk=100), (oempty=true,))
H(hs...) = Dict(d => filter(in(hs), [HYPOTHESES[d]; [:x1x2]]) for d in D6)
NSALL = [250, 500, 1000, 2000, 4000, 8000, 16000, 32000]
FIG = [:nested, :crossed, :three]
alts_low = [o0("paper", "paper0_oempty", FIG, H(:fixed), NSALL[1:5]),
            o0("paper", "paper0_oempty", [:single], H(:fixed, :fixed_slope1), [1000, 4000]),
            o0("paper", "paper0_oempty", [:nested, :crossed], H(:fixed_slope1), [1000, 4000]),
            o0("paper", "paper0_oempty", [:finite], H(:fixed), [250, 1000, 4000]),
            o0("paper0_fixed", "paper0_oempty_fix", [:crossfix], H(:fixed), [250, 1000, 4000]),
            o0("paper0_fixed", "paper0_oempty_fix", [:crossfix], H(:fixed), [16000]; reps=400)]
alts_high(reps) = [o0("paper", "paper0_oempty", FIG, H(:fixed), [8000, 16000, 32000]; reps),
            o0("paper", "paper0_oempty", [:single], H(:fixed, :fixed_slope1), [16000]; reps),
            o0("paper", "paper0_oempty", [:nested, :crossed], H(:fixed_slope1), [16000]; reps),
            o0("paper", "paper0_oempty", [:finite], H(:fixed), [16000, 32000]; reps)]
phase_list = [
    (1, "H0, every design and n, 5000 replicates, O0 only",
        [o0("paper", "paper0_oempty", DESIGNS, H(:H0), NSALL), o0("paper0_fixed", "paper0_oempty_fix", [:crossfix], H(:H0), [250, 1000, 4000, 8000, 16000]; reps=5000)]),
    (2, "fixed-part alternatives, n <= 4000 (5000; 10-item 2000/400), n >= 8000 replicates 1-1000, O0 only", [alts_low; alts_high(1000)]),
    (3, "x1*x2, n = 1000, 4000, every process, 5000 replicates",
        [full("paper", "paper0_oempty_pilot_x1x2", DESIGNS, H(:x1x2), [1000, 4000]; reps=5000),
         full("paper0_fixed", "paper0_oempty_pilot_x1x2", [:crossfix], H(:x1x2), [1000, 4000]; reps=5000)]),
    (4, "fixed-part alternatives at n >= 8000, replicates 1001-2000", alts_high(2000)),
    (5, "REML H0, O0 only", [o0("reml", "paper0_oempty_reml", DESIGNS, H(:H0), [250, 1000, 4000, 16000]),
         o0("paper0_fixed_reml", "paper0_oempty_fix_reml", [:crossfix], H(:H0), [250, 1000, 4000]),
         o0("paper0_fixed_reml", "paper0_oempty_fix_reml", [:crossfix], H(:H0), [16000]; reps=400)]),
]
sel = haskey(kv, "phases") ? parse.(Int, split(kv["phases"], ',')) : [p[1] for p in phase_list]
logfile = projectdir("logs", "paper0_oempty_runs.log")
log(msg) = (line = string(Dates.format(now(), "yyyy-mm-dd HH:MM:SS"), "  ", msg); println(line); flush(stdout); open(io -> println(io, line), logfile, "a"))
todo = NamedTuple[]
for (k, label, cfgs_) in phase_list
    k in sel || continue
    js = NamedTuple[]
    for c in cfgs_
        append!(js, filter(j -> !isfile(job_file(j.config, j.design, j.hypothesis, j.n, j.chunk)), jobs(c)))
    end
    sort!(js; by=j -> (cld(first(j.reps), 1000), -j.n * length(j.config.λs[j.design]) * length(GOFLMMSimulations.LEVEL_NAMES[j.design])))
    seen = Set(job_file(j.config, j.design, j.hypothesis, j.n, j.chunk) for j in todo)
    js = filter(j -> !(job_file(j.config, j.design, j.hypothesis, j.n, j.chunk) in seen), js)
    log(@sprintf("phase %d (%s): %d jobs to run", k, label, length(js)))
    append!(todo, js)
end
log("total $(length(todo)) jobs, $workers workers x 1 thread")
run_jobs(todo, run_and_save, log; workers, threads=1, mem_budget=40.0)
log("done")
