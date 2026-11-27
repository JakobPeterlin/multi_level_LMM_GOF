# Paper 0, fifth pass (17 Nov 2026, review m14; computation C5): the complete procedure of the 2023 paper (LMMpaper) in
# the one-level design, head to head with this paper's tests on the same data sets: wild-bootstrap multipliers
# (`multiplier = :rademacher`: pseudo-outcomes Xβ̂ + V̂^{1/2}(signs ⊙ V̂^{-1/2} ê), fixed effects refitted by GLS),
# marks from P = I - Z Z⁺ divided by σ̂ (`projection = :P`, `oscale = :sigma`), the Cholesky-type whitener of F (F_C),
# B = 999, and its data-driven rule, the standardised maximum over the five scales (`adaptive`; every scale and the
# min-p rule are recorded too). H0, x₁² omitted and slope 1 omitted; n = 1000 and 4000; replicates 1-2000 of the
# paper configuration's seeds (base 20260925), so the data sets are those of paperRSN.
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm julia +1.12 --project=. scripts/paper0_review_lmm2023.jl [workers=12]
#
# Results: data/sims/paper0_lmm2023 (raw), summarised by scripts/paper0_review_summarise.jl.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, Dates
using GOFLMMSimulations: jobs, job_file, run_and_save, run_jobs
kv = Dict(String(a) => String(b) for (a, b) in split.(ARGS, '='))
workers = parse(Int, get(kv, "workers", "12"))
c = merge(get_config("paper"; designs=[:single], hypotheses=Dict(:single => [:H0, :fixed, :slope1]), ns=[1000, 4000], reps=2000),
    (name="paper0_lmm2023", projection=:P, whitening=:cholesky, oscale=:sigma, multiplier=:rademacher))
todo = filter(j -> !isfile(job_file(j.config, j.design, j.hypothesis, j.n, j.chunk)), jobs(c))
log(msg) = (println(Dates.format(now(), "HH:MM:SS"), "  ", msg); flush(stdout))
log("2023 procedure: $(length(todo)) jobs")
run_jobs(todo, run_and_save, log; workers, threads=1, mem_budget=40.0)
log("done")
