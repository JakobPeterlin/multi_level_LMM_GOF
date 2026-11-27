## Stored summaries.
##
## A run writes one JLD2 file per chunk of replicates to data/sims/<config>/ (the raw results:
## every p-value of every replicate). They are large (about 30 GB for the studies of the paper)
## and are neither kept nor distributed. When a run is analysed, everything the tables and the
## figures need is exported to CSV files in data/exp_pro/<config>/ (and tables/<study>/), and
## the analysis scripts work from those files: with raw results present they are summarised
## again and the CSV files rewritten; without them the stored CSV files are read.

"Whether `dir` holds raw result files (JLD2 chunks), at any depth."
has_raw(dir) = isdir(dir) && any(endswith(f, ".jld2") for (_, _, files) in walkdir(dir) for f in files)


"""
    run_requested(args, rawdir, summaries...) -> Bool

Whether a script that simulates and then summarises should simulate: `run=1` among `args` forces
a run, `run=0` forbids it; otherwise a run is made (or resumed) when raw results are present in
`rawdir` or a stored summary file is missing. With the stored summaries and no raw results the
script only rebuilds its tables.
"""
function run_requested(args, rawdir, summaries...)
    "run=1" in args && return true
    "run=0" in args && return false
    return has_raw(rawdir) || !all(isfile, summaries)
end


"""
    read_summary(file) -> DataFrame

A stored summary (CSV), with the `design` and `hypothesis` columns as Symbols, as in the tables
computed from raw results.
"""
function read_summary(file)
    isfile(file) || error("no stored summary $file (and no raw results to compute it from)")
    df = CSV.read(file, DataFrame)
    for c in ("design", "hypothesis")
        c in names(df) && (df[!, c] = Symbol.(df[!, c]))
    end
    return df
end


"""
    null_pvalue_ecdf(pvalues; step=0.005, weights=("indicator", "adaptive", "minp")) -> DataFrame

The empirical distribution functions of the p-values under H0 at the largest n, on the grid
`step, 2step, …, 1`, per design, statistic and process, for the scales `weights` (those of the
p-value figures; all scales of the run if it has none of them): the summary behind
`pvalue_figure`. The value at 0.05 is the rejection rate of the cell.
"""
function null_pvalue_ecdf(pvalues::DataFrame; step=0.005, weights=("indicator", "adaptive", "minp"))
    nmax = maximum(pvalues.n)
    keep = any(in(weights), unique(pvalues.weights)) ? weights : unique(pvalues.weights)
    df = filter(r -> r.hypothesis == :H0 && r.n == nmax && r.status == "ok" && !isnan(r.p) && r.weights in keep, pvalues)
    K = round(Int, 1 / step)
    rows = NamedTuple[]

    for g in groupby(df, [:design, :weights, :statistic, :process])
        counts = zeros(Int, K)
        for p in g.p
            counts[clamp(ceil(Int, p / step - 1e-9), 1, K)] += 1     # p in ((k − 1) step, k step]
        end
        cum = cumsum(counts)
        for k in 1:K
            push!(rows, (; design=Symbol(g.design[1]), n=nmax, weights=String(g.weights[1]), statistic=String(g.statistic[1]),
                process=String(g.process[1]), p=k * step, ecdf=cum[k] / nrow(g), reps=nrow(g)))
        end
    end

    out = DataFrame(rows)
    isempty(out) || sort!(out, [:design, order(:weights; by=weights_rank), :statistic, :process, :p])
    return out
end


"""
    run_provenance(root) -> DataFrame

The software and machine behind the raw results under `root`: one row per distinct combination
of the metadata stored with the chunks (Julia version, threads, BLAS configuration, host, the
state of the vendored package), with the number of result files, the dates of the first and the
last one and the largest peak memory. Written next to the summaries, since the raw results are
not kept.
"""
function run_provenance(root)
    acc = Dict{Vector{Pair{String,String}},Vector{Any}}()

    for (dir, _, files) in walkdir(root), f in files
        endswith(f, ".jld2") || continue
        meta = jldopen(io -> haskey(io, "meta") ? io["meta"] : nothing, joinpath(dir, f), "r")
        meta === nothing && continue
        key = [k => string(meta[k]) for k in sort!(collect(keys(meta))) if k ∉ ("date", "maxrss_GiB")]
        date = string(get(meta, "date", ""))
        rss = Float64(get(meta, "maxrss_GiB", NaN))
        a = get!(acc, key, Any[0, date, date, NaN])
        a[1] += 1
        a[2] = min(a[2], date)
        a[3] = max(a[3], date)
        isnan(rss) || (a[4] = isnan(a[4]) ? rss : max(a[4], rss))
    end

    cols = sort!(unique(first.(reduce(vcat, collect(keys(acc)); init=Pair{String,String}[]))))
    out = DataFrame([c => String[] for c in cols]..., "files" => Int[], "first_date" => String[], "last_date" => String[], "max_rss_GiB" => Float64[])
    for (key, a) in acc
        d = Dict(key)
        push!(out, (; (Symbol(c) => get(d, c, "") for c in cols)..., files=a[1], first_date=a[2], last_date=a[3], max_rss_GiB=a[4]))
    end
    return sort!(out, :first_date)
end
