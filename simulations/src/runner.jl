## Running the simulations: one job = one chunk of replicates of one scenario at one n,
## saved to its own file, so that an interrupted run resumes where it stopped.

"""
    replicate_seed(base, design, n, r)

Seed of replicate `r` of `design` at `n` observations. It does not depend on the hypothesis,
so all hypotheses of a design are evaluated on the same data sets, nor on the chunking, the
number of workers or the number of threads (the package draws the secondary processes from
fixed column chunks with their own streams): a replicate is reproducible bit for bit.
"""
replicate_seed(base, design, n, r) = ((Int128(base) * 100 + DESIGN_ID[design]) * 10^8 + n) * 10^6 + r

"Path of the result file of a job."
job_file(config, design, hypothesis, n, chunk) =
    datadir("sims", config.name, string(design), string(hypothesis), savename((; n, chunk), "jld2"))

"""
    jobs(config)

All jobs of a configuration, as named tuples `(config, design, hypothesis, n, chunk, reps)`,
ordered from the most to the least expensive (largest n first) for load balancing.
"""
function jobs(config)
    js = NamedTuple[]
    nchunks = cld(config.reps, config.chunk)

    for (d, h) in scenarios(config), n in config.ns, c in 1:nchunks
        reps = ((c-1)*config.chunk+1):min(c * config.chunk, config.reps)
        push!(js, (; config, design=d, hypothesis=h, n, chunk=c, reps))
    end

    cost(j) = j.n * length(config.λs[j.design]) * length(LEVEL_NAMES[j.design])
    return sort!(js; by=cost, rev=true)
end


"""
    run_job(job) -> DataFrame

Run the replicates `job.reps` of one scenario: draw the data, fit the model by ML (or REML),
and apply the tests with every smoothing scale of the design in one call (the same secondary
processes for all scales). Returns one row per replicate, scale (`weights`: `indicator`, `c=…`
and, if the configuration is `adaptive`, the data-driven `adaptive` and `minp`), process (`F`, `O`, `O_l`
with `l` the design level) and statistic (`KS`, `CvM`), with the Monte Carlo p-value
`(1 + #{T# ≥ T})/(B + 1)`, B = n_p − 1; `λ` is the scale (Inf, the multiplier c, or NaN for the
data-driven rows), `c_sel` the multiplier selected by the data-driven rule (NaN otherwise). A
replicate that throws is kept with `p = NaN` and the error message in `status`.
"""
function run_job(job)
    (; config, design, hypothesis, n, reps) = job
    sc = build_scenario(design, hypothesis, n, config.effects)
    λs = config.λs[design]
    relative = config.relative
    # paper 0 (18 Nov 2026): the law of the errors of the data (`errorlaw`, GOFLMM.ERROR_LAW; default :gauss = as before)
    GOFLMM.ERROR_LAW[] = get(config, :errorlaw, :gauss)
    lmd = paper_lmm(sc.levels, n, sc.β, sc.σ; mfit=sc.mfit)
    workspace = nothing                 # one test workspace for all replicates (it does not depend on the data)

    out = (rep=Int[], λ=Float64[], weights=String[], process=String[], statistic=String[], p=Float64[],
        c_sel=Float64[], singular=Bool[], t_fit=Float64[], t_gof=Float64[], status=String[], d=Float64[], r=Int[],
        p_sigma=Float64[], c_sel_sigma=Float64[])
    # paper 0 (17 Nov 2026): the normalisation of the primary O-type marks (`oscale`, GOFLMM.O_SCALE) and, per
    # replicate, the radial factor d = ‖R y‖ / (σ̂ √r) and the rank r of the O-type projection (columns d, r). Under
    # :norm, `p_sigma` (`c_sel_sigma`) is the p-value (selected scale) of the same test with the :sigma normalisation
    # on the same data and secondary draws ([`sigma_pvalues`](@ref)); under :sigma it repeats `p` (`c_sel`).
    GOFLMM.O_SCALE[] = get(config, :oscale, :sigma)
    # O-only jobs (`fprocess = false`): the statistics of F are not computed (GOFLMM.SKIP_F) and no F rows are written
    fproc = get(config, :fprocess, true)
    GOFLMM.SKIP_F[] = !fproc
    # O_∅ pilot (paper 0, 17 Nov 2026): `oempty = true` adds the process O_∅ (label "O0", GOFLMM.O_EMPTY)
    # O_∅ full run: `o0only = true` computes O_∅ alone (GOFLMM.ONLY_O0) and writes only its rows
    o0only = get(config, :o0only, false)
    oempty = get(config, :oempty, false) || o0only
    GOFLMM.O_EMPTY[] = oempty
    GOFLMM.ONLY_O0[] = o0only
    keeprow(j, nlab) = (fproc || j > 1) && (!o0only || j == nlab)
    dr = (NaN, 0)

    function push_row!(r, λ, weights, process, statistic, p, c_sel, singular, t_fit, t_gof, status, p_sig=p, c_sig=c_sel)
        for (v, x) in zip(out, (r, λ, weights, process, statistic, p, c_sel, singular, t_fit, t_gof, status, dr..., p_sig, c_sig))
            push!(v, x)
        end
    end

    for r in reps
        Random.seed!(replicate_seed(config.seed, design, n, r))

        try
            redraw!(lmd, sc.levels)
            t_fit = @elapsed fm = GOFLMM.fit(lmd; REML=config.reml, progress=false)
            lmm = projection_model(fm; projection=get(config, :projection, :P), whitening=get(config, :whitening, :cholesky))
            labels = process_labels(fm)
            oempty && push!(labels, "O0")
            singular = issingular(fm)
            t_gof = @elapsed g = workspace === nothing ? gof(lmm, config.n_p, λs; relative, processes=false, multiplier=get(config, :multiplier, :gaussian)) :
                                 gof(workspace, lmm, λs; relative)
            workspace = g
            dr = (GOFLMM.o_radial_factor(g), GOFLMM.o_rank(lmm))
            ps = GOFLMM.O_SCALE[] == :norm ? sigma_pvalues(g, dr[1]) : g

            for (k, λ) in enumerate(λs), (j, lab) in enumerate(labels), (s, stat) in enumerate(("KS", "CvM"))
                keeprow(j, length(labels)) || continue
                push_row!(r, λ, weights_label(λ, relative), lab, stat, g.p_vals[s, j, k], NaN, singular, t_fit, t_gof, "ok", ps.p_vals[s, j, k], NaN)
            end

            if config.adaptive && !isempty(GOFLMM.finite_scales(g))
                for (j, lab) in enumerate(labels), (s, stat) in enumerate(("KS", "CvM"))
                    keeprow(j, length(labels)) || continue
                    k, k0 = g.k_adapt[s, j], ps.k_adapt[s, j]
                    push_row!(r, NaN, "adaptive", lab, stat, g.p_adapt[s, j], k > 0 ? λs[k] : NaN, singular, t_fit, t_gof, "ok",
                        ps.p_adapt[s, j], k0 > 0 ? λs[k0] : NaN)
                    k, k0 = g.k_minp[s, j], ps.k_minp[s, j]
                    push_row!(r, NaN, "minp", lab, stat, g.p_minp[s, j], k > 0 ? λs[k] : NaN, singular, t_fit, t_gof, "ok",
                        ps.p_minp[s, j], k0 > 0 ? λs[k0] : NaN)
                end
            end
        catch err
            err isa InterruptException && rethrow()
            msg = first(sprint(showerror, err), 300)
            @warn "replicate failed" design hypothesis n r msg
            dr = (NaN, 0)
            push_row!(r, NaN, "", "", "", NaN, NaN, false, NaN, NaN, msg)
        end
    end

    GOFLMM.ERROR_LAW[] = :gauss         # the option concerns the data of this job only
    return DataFrame(out)
end


"""
    sigma_pvalues(g, d)

The p-values of every scale and of both data-driven rules (and their selected scales) of the test `g`, computed under
`O_SCALE = :norm`, for the :sigma normalisation of the primary O-type marks on the same data and secondary draws:
the observed O-type statistics multiplied by the radial factor `d` (the statistics are positively 1-homogeneous in
the marks; the secondary statistics and `F` do not depend on the normalisation), then the package's rules. `g` is
left as it was.
"""
function sigma_pvalues(g, d)
    keep = (g.stats, g.p_vals, g.p_adapt, g.k_adapt, g.p_minp, g.k_minp)
    st = copy(g.stats)
    @views st[:, 1, 2:end, :] .*= d
    g.stats, g.p_vals, g.p_adapt, g.k_adapt, g.p_minp, g.k_minp = st, copy(g.p_vals), copy(g.p_adapt), copy(g.k_adapt), copy(g.p_minp), copy(g.k_minp)
    GOFLMM.calculate_p_vals!(g); GOFLMM.adaptive_p_vals!(g); GOFLMM.minp_p_vals!(g)
    res = (p_vals=g.p_vals, p_adapt=g.p_adapt, k_adapt=g.k_adapt, p_minp=g.p_minp, k_minp=g.k_minp)
    g.stats, g.p_vals, g.p_adapt, g.k_adapt, g.p_minp, g.k_minp = keep
    return res
end


"Provenance stored with every result file."
function run_meta()
    vendored = joinpath(pkgdir(GOFLMM), "VENDORED.md")
    return Dict(
        "julia" => string(VERSION),
        "threads" => Threads.nthreads(),
        "blas" => string(LinearAlgebra.BLAS.get_config()),
        "host" => gethostname(),
        "date" => string(now()),
        "maxrss_GiB" => Sys.maxrss() / 2^30,
        "goflmm" => isfile(vendored) ? strip(readline(vendored)) : string(pkgversion(GOFLMM)),
    )
end


"""
    job_memory(job)

Estimated peak memory (GiB) of a worker running `job`: the random draws are `n × n_p` and the
per-task scratch a few `32 × n` matrices (the paths are not stored). Calibrated on the
measured peak memory of the workers (`maxrss_GiB` in the result files) of the smoke and timing
runs, conservatively.
"""
job_memory(job) = 0.8 + 0.06 * (job.n / 1000) * (job.config.n_p / 1000)


"Run a job unless its result file exists; returns the elapsed time (0 if skipped)."
function run_and_save(job)
    file = job_file(job.config, job.design, job.hypothesis, job.n, job.chunk)
    isfile(file) && return 0.0
    t = @elapsed df = run_job(job)
    jobinfo = Dict(string(k) => v for (k, v) in pairs(job) if k != :config)
    wsave(file, Dict("results" => df, "job" => jobinfo, "config" => job.config, "meta" => run_meta()))
    GC.gc()                           # release the large workspaces before the next job
    return t
end


"""
    run_config(config; workers=config.workers, threads=config.threads, kind=:gof)

Run all jobs of `config` whose result files do not exist yet. With `workers > 1` the jobs
are distributed over that many worker processes, each with `threads` Julia threads and the
same number of Accelerate threads, largest n first; a job starts only while the estimated peak
memory of the running jobs ([`job_memory`](@ref)) stays within `config.mem_budget` GiB (a job
larger than the budget runs alone). Progress is printed and appended to
`data/sims/<name>/log.txt`. `kind = :named` runs the named-alternative tests of
[`named_tests_job`](@ref) on the same replicates instead of the paper's tests (files
`named_*.jld2` next to the test results).
"""
function run_config(config; workers::Integer=config.workers, threads::Integer=config.threads, kind::Symbol=:gof)
    file_of, runner = kind == :gof ? (job_file, run_and_save) :
                      kind == :named ? (named_file, run_and_save_named) :
                      throw(ArgumentError("kind must be :gof or :named, got :$kind"))
    todo = filter(j -> !isfile(file_of(j.config, j.design, j.hypothesis, j.n, j.chunk)), jobs(config))
    ntotal = length(todo)
    logfile = datadir("sims", config.name, "log.txt")
    mkpath(dirname(logfile))

    function log(msg)
        line = string(Dates.format(now(), "yyyy-mm-dd HH:MM:SS"), "  ", msg)
        println(line)
        flush(stdout)
        open(io -> println(io, line), logfile, "a")
    end

    label = kind == :gof ? config.name : "$(config.name) ($kind tests)"
    log("config $label: $ntotal jobs to run ($(length(jobs(config)) - ntotal) done), $workers worker(s) × $threads thread(s)")
    ntotal == 0 && return nothing
    run_jobs(todo, runner, log; workers, threads, mem_budget=config.mem_budget)
    log("config $label: finished")
    return nothing
end


"""
    run_jobs(todo, runner, log; workers, threads, mem_budget)

Run the jobs `todo` in this order (the body of [`run_config`](@ref), shared with the paper 0 driver
`scripts/paper0_norm_runs.jl`, which runs the jobs of several configurations in order of priority): `runner(job)`
on `workers` worker processes with `threads` threads each, a job starting only while the estimated memory of the
running jobs stays within `mem_budget` GiB; progress through `log(message)`.
"""
function run_jobs(todo, runner, log; workers::Integer, threads::Integer, mem_budget::Real)
    ntotal = length(todo)
    ntotal == 0 && return nothing

    if VERSION == v"1.13.0" && threads > 1
        @warn "Julia 1.13.0 has a multithreaded GC bug (JuliaLang/julia#63217); use Julia 1.12 or threads = 1"
    end

    t0 = time()
    ndone = Ref(0)
    report(job, t) = (ndone[] += 1; log(@sprintf("[%d/%d] %s/%s n=%d chunk %d: %.1f s (elapsed %.2f h)",
        ndone[], ntotal, job.design, job.hypothesis, job.n, job.chunk, t, (time() - t0) / 3600)))

    if workers <= 1
        for job in todo
            report(job, runner(job))
        end
        return nothing
    end

    ws = start_workers(workers, threads)

    try
        queue = copy(todo)
        running_mem = Ref(0.0)
        nrunning = Ref(0)
        lk = ReentrantLock()

        function take_job!()
            lock(lk) do
                i = findfirst(j -> nrunning[] == 0 || running_mem[] + job_memory(j) <= mem_budget, queue)
                i === nothing && return nothing
                job = popat!(queue, i)
                running_mem[] += job_memory(job)
                nrunning[] += 1
                return job
            end
        end

        @sync for w in ws
            @async while true
                job = take_job!()

                if job === nothing
                    isempty(queue) && break
                    sleep(2.0)        # the remaining jobs do not fit into the memory budget yet
                    continue
                end

                try
                    report(job, remotecall_fetch(runner, w, job))
                catch err
                    log("FAILED $(job.design)/$(job.hypothesis) n=$(job.n) chunk $(job.chunk): " *
                        first(sprint(showerror, err), 500))
                finally
                    lock(lk) do
                        running_mem[] -= job_memory(job)
                        nrunning[] -= 1
                    end
                end
            end
        end
    finally
        rmprocs(ws)
    end

    log("jobs finished in $(round((time() - t0) / 3600; digits=2)) h")
    return nothing
end


"Start worker processes in this project, each with `threads` Julia and Accelerate threads."
function start_workers(n, threads)
    ws = addprocs(n; exeflags=["--project=$(projectdir())", "--threads=$threads"],
        env=["VECLIB_MAXIMUM_THREADS" => string(threads), "OPENBLAS_NUM_THREADS" => string(threads),
            "GOFLMM_PROJECTION" => string(PROJECTION[]), "GOFLMM_WHITENING" => string(WHITENING[]), "GOFLMM_OSCALE" => string(OSCALE[])])
    Distributed.remotecall_eval(Main, ws, :(using GOFLMMSimulations))
    return ws
end
