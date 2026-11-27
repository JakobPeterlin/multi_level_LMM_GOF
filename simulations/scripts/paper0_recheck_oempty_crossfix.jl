# Paper 0, recheck of 18 Nov 2026: the null cell of O_∅ (code O0) in the 10-item design at n = 4000, whose CvM
# minimum-p rate was 0.038 on replicates 1-5000 (data/sims/paper0_oempty_fixRSN). Fresh replicates 5001-10000 of the
# same configuration (`paper0_fixed`, O0 only), so the seeds are new; nothing of the earlier run is overwritten.
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm julia +1.12 --project=. scripts/paper0_recheck_oempty_crossfix.jl [workers=8]
#
# Raw chunks: data/sims/paper0_oempty_fix_recheckRSN; summary: data/exp_pro/paper0_review/oempty_crossfix_recheck.csv
# (rates of O0 on replicates 1-5000 of the earlier run, on 5001-10000, and on all 10 000).
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, Dates, Printf, DataFrames, CSV, Statistics, JLD2
using GOFLMMSimulations: jobs, job_file, run_and_save, run_jobs, OSCALE

OSCALE[] == :norm || error("run with GOFLMM_OSCALE=norm")
kv = Dict(String(a) => String(b) for (a, b) in split.(ARGS, '='))
workers = parse(Int, get(kv, "workers", "8"))
cfg = merge(get_config("paper0_fixed"; name="paper0_oempty_fix_recheck", designs=[:crossfix],
        hypotheses=Dict(:crossfix => [:H0]), ns=[4000], reps=10000, chunk=100),
    (whitening=:cholesky, fprocess=false, o0only=true))
logfile = projectdir("logs", "paper0_recheck_oempty_crossfix.log")
log(msg) = (line = string(Dates.format(now(), "yyyy-mm-dd HH:MM:SS"), "  ", msg); println(line); flush(stdout); open(io -> println(io, line), logfile, "a"))
todo = filter(j -> first(j.reps) > 5000 && !isfile(job_file(j.config, j.design, j.hypothesis, j.n, j.chunk)), jobs(cfg))
log("$(length(todo)) jobs (replicates 5001-10000), $workers workers x 1 thread")
isempty(todo) || run_jobs(todo, run_and_save, log; workers, threads=1, mem_budget=40.0)

function chunks(root)
    fs = String[]
    for (dir, _, files) in walkdir(root), f in files
        occursin(r"^chunk=\d+_n=4000\.jld2$", f) && basename(dir) == "H0" && push!(fs, joinpath(dir, f))
    end
    return fs
end
load(fs) = filter(r -> r.status == "ok" && !isnan(r.p) && r.process == "O0", reduce(vcat, [wload(f)["results"] for f in fs]; cols=:union))
old = load(chunks(datadir("sims", "paper0_oempty_fixRSN", "crossfix")))
new = load(chunks(datadir("sims", "paper0_oempty_fix_recheckRSN", "crossfix")))
rows = NamedTuple[]
for (label, df) in (("1-5000", old), ("5001-10000", new), ("1-10000", vcat(old, new; cols=:union)))
    for g in groupby(df, [:weights, :statistic])
        r = mean(g.p .<= 0.05); m = nrow(g)
        push!(rows, (; replicates=label, weights=g.weights[1], statistic=g.statistic[1], rate=r, reps=m,
            se=sqrt(r * (1 - r) / m), z=(r - 0.05) / sqrt(0.05 * 0.95 / m), rep_min=minimum(g.rep), rep_max=maximum(g.rep)))
    end
end
out = DataFrame(rows)
sort!(out, [:statistic, :weights, :replicates])
CSV.write(datadir("exp_pro", "paper0_review", "oempty_crossfix_recheck.csv"), out)
show(stdout, MIME("text/plain"), out; allrows=true, allcols=true); println()
log("done")
