# Paper 0, third pass (17 Nov 2026): the reruns with the normalised projected marks (GOFLMM_OSCALE=norm), in order of
# priority, on one set of worker processes. Finished chunks are skipped, so an interrupted run resumes.
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm julia +1.12 --project=. scripts/paper0_norm_runs.jl [phases=1,2,...] [workers=12]
#
# Every job is a chunk of 100 (paper) or 50 (REML) replicates of one design, hypothesis and n, with the seeds of the
# stored study (configuration `paper`/`reml`, base seed 20260925; `paper0_fixed*`, base 20261116), B = 999, the six
# scales and both data-driven rules; results in data/sims/<config>RSN. The phases (`phase_list` below): 1 H0 of the
# paper configuration at every n; 2 the alternatives of figures/sim-power.pdf; 3 REML; 4 the designs with a fixed
# number of levels; 5 the other alternatives of the power tables; 6 more replicates at n = 32000; 7 the rest.
# Progress: logs/paper0_norm_runs.log.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, Dates, Printf
using GOFLMMSimulations: DESIGNS, HYPOTHESES, jobs, job_file, run_and_save, run_jobs, OSCALE

OSCALE[] == :norm || error("run with GOFLMM_OSCALE=norm")
kv = Dict(String(a) => String(b) for (a, b) in split.(ARGS, '='))
workers = parse(Int, get(kv, "workers", "12"))
H(hs...) = Dict(d => filter(in(hs), HYPOTHESES[d]) for d in [DESIGNS; :crossfix])
ALT(d) = filter(!=(:H0), HYPOTHESES[d])
NSALL = [250, 500, 1000, 2000, 4000, 8000, 16000, 32000]
# cheap cells (n <= 2000; REML and the 10-item design n <= 1000): every process, F with the symmetric root (F must
# reproduce the stored F exactly). Expensive cells: O-only (`fprocess = false`: the F statistics are skipped and the
# whitener is the cheap Cholesky-type factor, which the projected processes do not depend on); F is taken from the
# stored study there. Every chunk also records the p-values of the old normalisation (column p_sigma), which must
# reproduce the stored O-type rates exactly in every cell.
oonly(c) = merge(c, (whitening=:cholesky, fprocess=false))
function cfgs(name, hyps, designs; ns, reps=nothing, cheap=2000)
    kw = reps === nothing ? (;) : (; reps)
    full = filter(<=(cheap), ns); exp_ = filter(>(cheap), ns)
    out = NamedTuple[]
    isempty(full) || push!(out, get_config(name; hypotheses=hyps, designs, ns=full, kw...))
    isempty(exp_) || push!(out, oonly(get_config(name; hypotheses=hyps, designs, ns=exp_, kw...)))
    return out
end
D5 = [:single, :nested, :crossed, :finite, :three]
FIG = [:fixed, :slope1, :slope2, :slopes]                    # alternatives of figures/sim-power.pdf (nested, crossed, three-level)
FIGH = Dict(d => FIG for d in (:nested, :crossed, :three))
FINH = Dict(:finite => [:fixed, :slope1, :omit2])           # tables/sim-fixed-levels.tex
SUPH = Dict(:single => ALT(:single), :nested => [:fixed_slope1, :omit2], :crossed => [:fixed_slope1, :omit2], :three => [:omit3])
RESTH = Dict(d => ALT(d) for d in D5)

# Revised at 10:00 after the first chunks: with 12 workers the jobs ran ~1.6 times slower than the single-process
# timing, so the replicates of the alternatives were cut at n = 32000 first (500), then at n = 8000 and 16000 (2000);
# phase 6 tops them up to 5000 if time remains.
FIG4 = [250, 500, 1000, 2000, 4000]
phase_list = [
    (1, "paper H0, every design and n (5000 replicates)", cfgs("paper", H(:H0), D5; ns=NSALL)),
    (2, "paper, alternatives of figures/sim-power.pdf: n <= 4000 (5000 replicates), 8000 and 16000 (2000), 32000 (500)",
        [cfgs("paper", FIGH, [:nested, :crossed, :three]; ns=FIG4); cfgs("paper", FIGH, [:nested, :crossed, :three]; ns=[8000, 16000], reps=2000);
         cfgs("paper", FIGH, [:nested, :crossed, :three]; ns=[32000], reps=500)]),
    (3, "reml (1000 replicates; n = 250, 1000, 4000, 16000)", cfgs("reml", Dict(d => filter(in((:H0, :fixed, :slope1, :slope2)), HYPOTHESES[d]) for d in D5), D5;
        ns=[250, 1000, 4000, 16000], cheap=1000)),
    (4, "fixed number of levels: five centres (alternatives; n <= 4000 5000 replicates, 16000 2000, 32000 500) and the crossed design with 10 items",
        [cfgs("paper", FINH, [:finite]; ns=[250, 1000, 4000]); cfgs("paper", FINH, [:finite]; ns=[16000], reps=2000); cfgs("paper", FINH, [:finite]; ns=[32000], reps=500);
         cfgs("paper0_fixed", H(:H0, :fixed, :slope1, :slope2), [:crossfix]; ns=[250, 1000, 4000], cheap=1000);
         cfgs("paper0_fixed", H(:H0, :fixed, :slope1, :slope2), [:crossfix]; ns=[16000], reps=400, cheap=1000);
         cfgs("paper0_fixed_h0", H(:H0), [:crossfix]; ns=[8000, 16000], reps=2000, cheap=1000);
         cfgs("paper0_fixed_reml", H(:H0), [:crossfix]; ns=[250, 1000, 4000], cheap=1000);
         cfgs("paper0_fixed_reml", H(:H0), [:crossfix]; ns=[16000], reps=400, cheap=1000)]),
    (5, "paper, the other alternatives of the power tables (n = 1000, 4000: 5000 replicates; 16000: 2000)",
        [cfgs("paper", SUPH, [:single, :nested, :crossed, :three]; ns=[1000, 4000]); cfgs("paper", SUPH, [:single, :nested, :crossed, :three]; ns=[16000], reps=2000)]),
    (6, "top-ups to 5000 replicates: alternatives at n = 8000, 16000, then 32000",
        [cfgs("paper", FIGH, [:nested, :crossed, :three]; ns=[8000, 16000]); cfgs("paper", FINH, [:finite]; ns=[16000]);
         cfgs("paper", SUPH, [:single, :nested, :crossed, :three]; ns=[16000]);
         cfgs("paper", FIGH, [:nested, :crossed, :three]; ns=[32000]); cfgs("paper", FINH, [:finite]; ns=[32000])]),
    (7, "paper, the remaining cells (alternatives at n shown in no display)", cfgs("paper", RESTH, D5; ns=NSALL)),
]
sel = haskey(kv, "phases") ? parse.(Int, split(kv["phases"], ',')) : [p[1] for p in phase_list]

logfile = projectdir("logs", "paper0_norm_runs.log")
function log(msg)
    line = string(Dates.format(now(), "yyyy-mm-dd HH:MM:SS"), "  ", msg)
    println(line); flush(stdout)
    open(io -> println(io, line), logfile, "a")
end

todo = NamedTuple[]
for (k, label, cfgs_) in phase_list
    k in sel || continue
    js = NamedTuple[]
    for c in cfgs_
        append!(js, filter(j -> !isfile(job_file(j.config, j.design, j.hypothesis, j.n, j.chunk)), jobs(c)))
    end
    # blocks of 1000 replicates (every cell of the phase gets its replicates 1-1000 before any gets 1001-2000, so that an
    # interrupted phase leaves comparable replicate counts); within a block the largest jobs first (load balancing)
    sort!(js; by=j -> (cld(first(j.reps), 1000), -j.n * length(j.config.λs[j.design]) * length(GOFLMMSimulations.LEVEL_NAMES[j.design])))
    seen = Set(job_file(j.config, j.design, j.hypothesis, j.n, j.chunk) for j in todo)
    js = filter(j -> !(job_file(j.config, j.design, j.hypothesis, j.n, j.chunk) in seen), js)
    log(@sprintf("phase %d (%s): %d jobs to run", k, label, length(js)))
    append!(todo, js)
end
log("total $(length(todo)) jobs, $workers workers x 1 thread, GOFLMM_OSCALE=$(OSCALE[])")
run_jobs(todo, run_and_save, log; workers, threads=1, mem_budget=40.0)
log("done")
