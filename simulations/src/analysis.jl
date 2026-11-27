## Collecting the result files and summarizing them.

"""
    collect_pvalues(config; save=true) -> DataFrame

All replicates of `config` found in `data/sims/<name>`, with the columns `design`,
`hypothesis`, `n`, `B` (secondary processes) added. Results of the first implementation (no
`weights` column) get the labels of their absolute scales. The label columns are pooled (the
paper run has about 80 million rows). With `save`, the table is also written to
`data/exp_pro/<name>/pvalues.jld2` (large for the paper run; the analysis does not need it).
"""
function collect_pvalues(config; save::Bool=false, designs=nothing)
    root = datadir("sims", config.name)
    dfs = DataFrame[]
    pooled(v) = DataFrames.PooledArrays.PooledArray(v, UInt32)
    # paper 0 (17 Nov 2026): `designs` restricts the collection to the folders of these designs (memory)
    roots = designs === nothing ? [root] : filter(isdir, [joinpath(root, string(d)) for d in designs])

    for rt in roots, (dir, _, files) in walkdir(rt), f in files
        endswith(f, ".jld2") || continue
        d = wload(joinpath(dir, f))
        haskey(d, "results") || continue           # e.g. the named-test files of the benchmark
        df = copy(d["results"])
        job = d["job"]
        nr = nrow(df)
        "weights" in names(df) || (df.weights = [weights_label(λ, false) for λ in df.λ])
        "c_sel" in names(df) || (df.c_sel = fill(NaN, nr))
        df.weights = pooled(df.weights)
        df.process = pooled(df.process)
        df.statistic = pooled(df.statistic)
        df.status = pooled(df.status)
        df.design = pooled(fill(Symbol(job["design"]), nr))
        df.hypothesis = pooled(fill(Symbol(job["hypothesis"]), nr))
        df.n = fill(Int(job["n"]), nr)
        df.B = fill(Int(d["config"].n_p - 1), nr)
        push!(dfs, df)
    end

    isempty(dfs) && error("no results in $(join(roots, ", "))")
    df = reduce(vcat, dfs; cols=:union)
    dfs = nothing
    sort!(df, [:design, :hypothesis, :n, :rep, order(:weights; by=weights_rank), :process, :statistic])
    save && wsave(datadir("exp_pro", config.name, "pvalues.jld2"), Dict("pvalues" => df))
    return df
end


"""
    rejection_rates(df; α=0.05) -> DataFrame

Rejection rates `mean(p ≤ α)` (p the Monte Carlo p-value `(1 + #{T# ≥ T})/(B + 1)`) per design,
hypothesis, n, smoothing scale (`weights`), process and statistic, with the Monte Carlo
standard error `se`, the number of replicates `reps`, the proportion of singular fits and the
number of failed replicates `failed` of the scenario and n.
"""
function rejection_rates(df::DataFrame; α=0.05)
    ok = filter(r -> r.status == "ok" && !isnan(r.p), df)
    failed = combine(groupby(filter(r -> r.status != "ok", df), [:design, :hypothesis, :n]), nrow => :failed)
    rates = combine(groupby(ok, [:design, :hypothesis, :n, :weights, :process, :statistic]),
        :p => (p -> mean(p .<= α)) => :rate,
        nrow => :reps,
        :singular => mean => :singular,
        :λ => first => :λ)
    rates.se = sqrt.(rates.rate .* (1 .- rates.rate) ./ rates.reps)
    rates = leftjoin(rates, failed; on=[:design, :hypothesis, :n])
    rates.failed = coalesce.(rates.failed, 0)
    rates.α .= α
    return sort!(rates, [:design, :hypothesis, order(:weights; by=weights_rank), :statistic, :process, :n])
end


"""
    selection_rates(df) -> DataFrame

How often the data-driven rules (`weights` = `adaptive`, `minp`) select each multiplier `c`
(`c_sel`): the share of the replicates per rule, design, hypothesis, n, process and statistic.
"""
function selection_rates(df::DataFrame)
    ad = filter(r -> r.status == "ok" && r.weights in ADAPTIVE_WEIGHTS && !isnan(r.c_sel), df)
    isempty(ad) && return DataFrame(weights=String[], design=Symbol[], hypothesis=Symbol[], n=Int[], process=String[],
        statistic=String[], c_sel=Float64[], share=Float64[], reps=Int[])
    counts = combine(groupby(ad, [:weights, :design, :hypothesis, :n, :process, :statistic, :c_sel]), nrow => :count)
    totals = combine(groupby(ad, [:weights, :design, :hypothesis, :n, :process, :statistic]), nrow => :reps)
    sel = leftjoin(counts, totals; on=[:weights, :design, :hypothesis, :n, :process, :statistic])
    sel.share = sel.count ./ sel.reps
    select!(sel, Not(:count))
    return sort!(sel, [order(:weights; by=weights_rank), :design, :hypothesis, :n, :process, :statistic, :c_sel])
end


"Replicates that failed, with their error messages."
failures(df::DataFrame) = unique(filter(r -> r.status != "ok", df), [:design, :hypothesis, :n, :rep])


"""
    timings(df) -> DataFrame

Mean fitting and test times per design and n (seconds per replicate; the test time covers all
smoothing scales of the replicate), the B they were measured with and the number of scales. With
`drop_first`, the first replicate of every scenario and n is left out: it includes the
compilation of the worker.
"""
function timings(df::DataFrame; drop_first::Bool=true)
    ok = filter(r -> r.status == "ok", df)
    reps = unique(ok, [:design, :hypothesis, :n, :rep])

    if drop_first
        firsts = Dict((r.design, r.hypothesis, r.n) => r.first for r in eachrow(combine(groupby(reps, [:design, :hypothesis, :n]), :rep => minimum => :first)))
        reps = filter(r -> r.rep != firsts[(r.design, r.hypothesis, r.n)], reps)
    end

    scales = combine(groupby(ok, [:design, :n]), :weights => (w -> length(unique(w))) => :n_scales)
    tm = combine(groupby(reps, [:design, :n]), :t_fit => mean => :t_fit, :t_gof => mean => :t_gof,
        :B => first => :B, nrow => :count)
    return leftjoin(tm, scales; on=[:design, :n])
end


"""
    estimate_runtime(df, target; workers=target.workers, speedup=1.0) -> (table, wall_hours)

Estimate the run time of the configuration `target` from the timings recorded in `df` (the
results of an earlier run, e.g. `timing`, made with the same number of threads per worker and
the same smoothing scales). Per design and n the measured mean fitting and test times are used;
sizes that were not measured are extrapolated by `log t = a + b log n` fitted per design. Test
times are scaled linearly in the number of secondary processes. The returned table has the time
per replicate and the CPU hours per design and n; the wall time (hours, on a machine `speedup`
times faster) accounts for the memory budget: jobs with at least n observations can only use
`min(workers, mem_budget ÷ job_memory)` slots at a time, so the wall time is at least the CPU
time of those jobs divided by that number, for every n, and at least the total CPU time
divided by `workers`.
"""
function estimate_runtime(df::DataFrame, target; workers::Integer=target.workers, speedup=1.0)
    tm = timings(df)
    rows = NamedTuple[]
    loglin(n, t) = (A = [ones(length(n)) log.(n)]; A \ log.(t))

    for d in target.designs
        sub = filter(r -> r.design == d, tm)
        isempty(sub) && error("no timings for design :$d")
        fit_c = loglin(sub.n, max.(sub.t_fit, 1e-4))
        gof_c = loglin(sub.n, max.(sub.t_gof, 1e-4))
        B_src = first(sub.B)
        nhyp = length(target.hypotheses[d])

        for n in target.ns
            meas = filter(r -> r.n == n, sub)
            t_fit = nrow(meas) > 0 ? mean(meas.t_fit) : exp(fit_c[1] + fit_c[2] * log(n))
            t_gof = (nrow(meas) > 0 ? mean(meas.t_gof) : exp(gof_c[1] + gof_c[2] * log(n))) * (target.n_p - 1) / B_src
            push!(rows, (; design=d, n, t_rep=t_fit + t_gof, cpu_hours=nhyp * target.reps * (t_fit + t_gof) / 3600))
        end
    end

    est = DataFrame(rows)
    wall = sum(est.cpu_hours) / workers

    for n in target.ns
        slots = clamp(floor(Int, target.mem_budget / job_memory((; n, config=target))), 1, workers)
        wall = max(wall, sum(est.cpu_hours[est.n.>=n]) / slots)
    end

    return est, wall / speedup
end
