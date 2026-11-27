# Paper 0: summarise the raw results of a new run (data/sims/<config><suffix>) into CSV files in
# data/exp_pro/<config><suffix>/, as the ancestor study did, plus the rejection rates split by the
# singular-fit flag of the replicate.
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric [GOFLMM_OSCALE=norm] julia +1.12 --project=. scripts/paper0_summarise.jl <config> [key=value ...]
#
# The overrides are those of scripts/run_simulations.jl (e.g. name=paper0_repro_sigma); the suffix of the result
# folder follows the environment (RS, or RSN with GOFLMM_OSCALE=norm). The raw results are read one design at a time.
# Writes rejection_rates.csv (schema of the stored paperRS file), rejection_rates_by_singular.csv
# (rate, reps and se among singular and among nonsingular fits), failures.csv, provenance.csv, timings.csv,
# selected_scales.csv and, for runs that record them (third pass, 17 Nov 2026):
#   d_summary.csv              per design, hypothesis and n the radial factor d = ||R y|| / (sigma_hat sqrt(r)) over
#                              the replicates (mean, sd, 1st, 50th, 99th percentile, min, max), the rank r, singular share;
#   rejection_rates_sigma.csv  the rates of the old normalisation R y / sigma_hat on the same replicates (column p_sigma);
#   paired_diff.csv            per cell new and old rate on the same replicates, the discordant shares and the Monte
#                              Carlo SE of the difference, sqrt((p10 + p01 - (p10 - p01)^2) / m).
# For `paper0_repro*` it also compares every cell with stored/data/exp_pro/paperRS/rejection_rates.csv
# (repro_check.csv, repro_check.txt). For a run with the normalised marks (suffix N) it compares every cell with
# the run of the same configuration without them (stored paperRS / remlRS, or data/exp_pro/<config>RS):
# reference_check.{csv,txt}: F (where computed) and the old-normalisation rates of every process must be identical.
# For the paper configuration also bench_rates.csv (and bench_rates_sigma.csv): the columns of the benchmark (stored
# extraARS/lrt_rates.csv: F, O, O_1, O_2, CvM, indicator weights and min-p) on replicates 1-2000 of the nested and
# crossed designs, H0, fixed, slope1, slope2, n = 250, 1000, 4000, 16000 (the benchmark's data sets), and
# bench_check.txt (the old-normalisation columns against the stored file).
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, DataFrames, CSV, Statistics, Printf
using GOFLMMSimulations: run_provenance, timings, selection_rates

name = ARGS[1]
parse_override(k, v) = k == "ns" ? parse.(Int, split(v, ',')) :
    k == "designs" ? Symbol.(split(v, ',')) : k == "name" ? String(v) : parse(Int, v)
overrides = Dict(Symbol(k) => parse_override(k, v) for (k, v) in split.(ARGS[2:end], '='))
config = get_config(name; overrides...)
out = datadir("exp_pro", config.name); mkpath(out)
rootdesigns = unique(filter(d -> isdir(datadir("sims", config.name, string(d))), [config.designs; GOFLMMSimulations.EXTRA_DESIGNS]))
const CELL = [:design, :hypothesis, :n, :weights, :process, :statistic]

ratesv, ratessv, pairv, failv, bysv, dsv, tmv, selv, benchv, benchsv = (DataFrame[] for _ in 1:10)
nrows = 0
qnt(x, p) = isempty(x) ? NaN : quantile(x, p)
isbench(name) = startswith(name, "paper") && !startswith(name, "paper0")

"The benchmark columns (lrt_rates.csv) from the p-values `pcol` of replicates 1-2000."
function bench_cols(df, pcol)
    bk = filter(r -> r.status == "ok" && r.rep <= 2000 && r.statistic == "CvM" && r.hypothesis in (:H0, :fixed, :slope1, :slope2) &&
        r.n in (250, 1000, 4000, 16000) && r.weights in ("indicator", "minp"), df)
    g = combine(groupby(bk, [:design, :hypothesis, :n, :weights, :process]),
        pcol => (p -> (s = filter(!isnan, p); isempty(s) ? NaN : mean(s .<= 0.05))) => :rate, :rep => (x -> length(unique(x))) => :reps)
    rows = DataFrame[]
    for sub in groupby(g, [:design, :hypothesis, :n])
        get_(w, p) = (k = findfirst((sub.weights .== w) .& (sub.process .== p)); k === nothing ? NaN : sub.rate[k])
        push!(rows, DataFrame(design=string(sub.design[1]), hypothesis=string(sub.hypothesis[1]), n=sub.n[1], reps=maximum(sub.reps),
            rej_F_ind=get_("indicator", "F"), rej_O_ind=get_("indicator", "O"), rej_O1_ind=get_("indicator", "O_1"), rej_O2_ind=get_("indicator", "O_2"),
            rej_F_minp=get_("minp", "F"), rej_O_minp=get_("minp", "O"), rej_O1_minp=get_("minp", "O_1"), rej_O2_minp=get_("minp", "O_2")))
    end
    return isempty(rows) ? DataFrame() : reduce(vcat, rows)
end

for d in rootdesigns
    df = collect_pvalues(config; designs=[d])
    global nrows += nrow(df)
    push!(ratesv, rejection_rates(df))
    push!(failv, filter(r -> r.status != "ok", df))
    ok = filter(r -> r.status == "ok" && !isnan(r.p), df)
    b = combine(groupby(ok, [:design, :hypothesis, :n, :weights, :process, :statistic, :singular]),
        :p => (p -> mean(p .<= 0.05)) => :rate, nrow => :reps)
    b.se = sqrt.(b.rate .* (1 .- b.rate) ./ b.reps)
    push!(bysv, b)
    push!(tmv, timings(df))
    push!(selv, selection_rates(df))
    if "d" in names(df)
        drow = filter(r -> r.status == "ok" && r.weights == "indicator" && r.process == "O" && r.statistic == "CvM", df)   # one row per replicate
        push!(dsv, combine(groupby(drow, [:design, :hypothesis, :n]), nrow => :reps, :d => mean => :d_mean, :d => std => :d_sd,
            :d => (x -> qnt(x, 0.01)) => :d_p01, :d => (x -> qnt(x, 0.5)) => :d_p50, :d => (x -> qnt(x, 0.99)) => :d_p99,
            :d => minimum => :d_min, :d => maximum => :d_max, :r => minimum => :r_min, :r => maximum => :r_max,
            :singular => mean => :singular))
    end
    if "p_sigma" in names(df) && any(!ismissing, df.p_sigma)
        dfs = select(df, Not(:p))
        dfs.p = coalesce.(df.p_sigma, NaN)
        push!(ratessv, rejection_rates(dfs))
        dfs = nothing
        okp = filter(r -> r.status == "ok" && !isnan(r.p) && !ismissing(r.p_sigma) && !isnan(r.p_sigma), df)
        a, s = okp.p .<= 0.05, okp.p_sigma .<= 0.05
        okp.n10 = a .& .!s; okp.n01 = .!a .& s; okp.rn = a; okp.rs = s
        pr = combine(groupby(okp, CELL), nrow => :reps, :rn => mean => :rate_new, :rs => mean => :rate_old, :n10 => mean => :p10, :n01 => mean => :p01)
        pr.diff = pr.rate_new .- pr.rate_old
        pr.se_diff = sqrt.(max.(pr.p10 .+ pr.p01 .- pr.diff .^ 2, 0.0) ./ pr.reps)
        pr.se_new = sqrt.(pr.rate_new .* (1 .- pr.rate_new) ./ pr.reps)
        push!(pairv, pr)
        okp = nothing
    end
    if d in (:nested, :crossed) && isbench(config.name)
        bc = bench_cols(df, :p)
        isempty(bc) || push!(benchv, bc)
        if "p_sigma" in names(df)
            bc = bench_cols(df, :p_sigma)
            isempty(bc) || push!(benchsv, bc)
        end
    end
    df = nothing; ok = nothing; GC.gc()
end
rates = reduce(vcat, ratesv)
CSV.write(joinpath(out, "rejection_rates.csv"), rates)
CSV.write(joinpath(out, "failures.csv"), reduce(vcat, failv; cols=:union))
CSV.write(joinpath(out, "rejection_rates_by_singular.csv"), sort!(reduce(vcat, bysv), [:design, :hypothesis, :n, :weights, :process, :statistic, :singular]))
CSV.write(joinpath(out, "timings.csv"), reduce(vcat, tmv))
CSV.write(joinpath(out, "selected_scales.csv"), reduce(vcat, selv))
isempty(dsv) || CSV.write(joinpath(out, "d_summary.csv"), sort!(reduce(vcat, dsv), [:design, :hypothesis, :n]))
rates_sigma = isempty(ratessv) ? nothing : reduce(vcat, ratessv)
rates_sigma === nothing || CSV.write(joinpath(out, "rejection_rates_sigma.csv"), rates_sigma)
isempty(pairv) || CSV.write(joinpath(out, "paired_diff.csv"), sort!(reduce(vcat, pairv), CELL))
try
    CSV.write(joinpath(out, "provenance.csv"), run_provenance(datadir("sims", config.name)))
catch err
    @warn "provenance not written" err
end
println(config.name, ": ", nrow(rates), " cells, ", nrows, " rows")

strcols(df) = transform(df, (c => ByRow(string) => c for c in (:design, :hypothesis, :weights, :process, :statistic))...)

if startswith(config.name, "paper0_repro")
    stored = CSV.read(projectdir("stored", "data", "exp_pro", "paperRS", "rejection_rates.csv"), DataFrame)
    j = innerjoin(select(strcols(rates), CELL..., :rate, :reps, :singular), select(stored, CELL..., :rate => :rate_stored, :reps => :reps_stored, :singular => :singular_stored); on=CELL)
    j.identical = (j.rate .== j.rate_stored) .& (j.reps .== j.reps_stored) .& (j.singular .== j.singular_stored)
    CSV.write(joinpath(out, "repro_check.csv"), j)
    msg = @sprintf("%d of %d rejection-rate cells (H0, n = 250 and 500, five designs, all processes, statistics, scales and rules) identical to the stored paperRS values (rate, replicates and share of singular fits); max |Δrate| = %.4g\n",
        count(j.identical), nrow(j), maximum(abs.(j.rate .- j.rate_stored)))
    write(joinpath(out, "repro_check.txt"), msg)
    print(msg)
end

# normalised marks (suffix N): every cell against the same configuration without them
if endswith(config.name, "N")
    base = config.name[1:end-1]
    cands = [projectdir("stored", "data", "exp_pro", base, "rejection_rates.csv"), datadir("exp_pro", base, "rejection_rates.csv")]
    i = findfirst(isfile, cands)
    if i !== nothing
        ref = select(CSV.read(cands[i], DataFrame), CELL..., :rate => :rate_ref, :reps => :reps_ref, :singular => :singular_ref)
        j = innerjoin(select(strcols(rates), CELL..., :rate, :reps, :singular), ref; on=CELL)
        j.same_data = (j.reps .== j.reps_ref) .& (j.singular .== j.singular_ref)
        j.diff = j.rate .- j.rate_ref
        F = j[j.process .== "F", :]; O = j[j.process .!= "F", :]
        io = IOBuffer()
        @printf(io, "reference %s (cells with the same replicate count):\n", relpath(cands[i], projectdir()))
        jj = j[j.reps .== j.reps_ref, :]
        F = jj[jj.process .== "F", :]; O = jj[jj.process .!= "F", :]
        @printf(io, "  new normalisation: %d common cells; singular share equal in %d; F (computed in the cheap cells only) identical in %d of %d (max |Δ| %.4g); O-type cells %d, identical %d, max |Δ| %.4g, median |Δ| %.4g\n",
            nrow(jj), count(jj.singular .== jj.singular_ref), count(F.diff .== 0), nrow(F), isempty(F) ? NaN : maximum(abs.(F.diff)),
            nrow(O), count(O.diff .== 0), isempty(O) ? NaN : maximum(abs.(O.diff)), isempty(O) ? NaN : median(abs.(O.diff)))
        if rates_sigma !== nothing
            js = innerjoin(select(strcols(rates_sigma), CELL..., :rate => :rate_sigma, :reps => :reps_sigma), ref; on=CELL)
            js = js[js.reps_sigma .== js.reps_ref, :]
            Os = js[js.process .!= "F", :]
            @printf(io, "  old normalisation recomputed in this run (p_sigma), every process: %d of %d cells identical to the reference (O-type %d of %d); max |Δ| %.4g\n",
                count(js.rate_sigma .== js.rate_ref), nrow(js), count(Os.rate_sigma .== Os.rate_ref), nrow(Os), isempty(js) ? NaN : maximum(abs.(js.rate_sigma .- js.rate_ref)))
            CSV.write(joinpath(out, "reference_check_sigma.csv"), js)
        end
        @printf(io, "  cells of this run with fewer replicates than the reference: %d\n", count(j.reps .< j.reps_ref))
        CSV.write(joinpath(out, "reference_check.csv"), j)
        msg = String(take!(io))
        write(joinpath(out, "reference_check.txt"), msg)
        print(msg)
    else
        println("no reference run for ", config.name)
    end
end

if !isempty(benchv)
    bench = sort!(reduce(vcat, benchv), [:design, :hypothesis, :n])
    CSV.write(joinpath(out, "bench_rates.csv"), bench)
    lrt = CSV.read(projectdir("stored", "data", "exp_pro", "extraARS", "lrt_rates.csv"), DataFrame)
    lrtc = select(lrt, :design, :hypothesis, :n, :reps => :reps_lrt, [Symbol(c) => Symbol(c * "_lrt") for c in names(lrt) if occursin(r"^rej_(F|O)", c)]...)
    io = IOBuffer()
    cols = ["rej_F_ind", "rej_F_minp", "rej_O_ind", "rej_O_minp", "rej_O1_minp", "rej_O2_minp"]
    for (lab, b) in (("new run, p (F where computed)", bench), ("new run, p_sigma (old normalisation)", isempty(benchsv) ? DataFrame() : reduce(vcat, benchsv)))
        isempty(b) && continue
        lab == "new run, p_sigma (old normalisation)" && CSV.write(joinpath(out, "bench_rates_sigma.csv"), sort(b, [:design, :hypothesis, :n]))
        local j = innerjoin(b, lrtc; on=[:design, :hypothesis, :n])
        @printf(io, "benchmark cells against stored extraARS/lrt_rates.csv, %s: %d cells, replicates equal in %d\n", lab, nrow(j), count(j.reps .== j.reps_lrt))
        for c in cols
            x, y = j[!, c], j[!, c * "_lrt"]
            okc = .!(isnan.(x) .| isnan.(y))
            @printf(io, "  %-12s identical in %d of %d cells (both defined), max |Δ| %.4g\n", c, count(x[okc] .== y[okc]), count(okc), any(okc) ? maximum(abs.(x[okc] .- y[okc])) : NaN)
        end
    end
    msg = String(take!(io))
    write(joinpath(out, "bench_check.txt"), msg)
    print(msg)
end
