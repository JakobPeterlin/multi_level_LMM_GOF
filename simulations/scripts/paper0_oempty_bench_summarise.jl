# Paper 0, eighth pass (18 Nov 2026): summaries of O_∅ (code O0) for the benchmark and for the table of singular fits.
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm julia +1.12 --project=. scripts/paper0_oempty_bench_summarise.jl
#
# Reads raw chunks only (no simulation): data/sims/paper0_oempty_benchRSN (scripts/paper0_oempty_bench_runs.jl: O0 under
# slope 1 and slope 2 omitted, nested and crossed designs, n = 250, 1000, 4000, 16 000, replicates 1-2000),
# data/sims/paper0_oemptyRSN (fourth pass: O0 under H0 and x₁² omitted), data/sims/paper0_oempty_pilotRSN (pilot: every
# process, replicates 1-1000) and data/sims/paperRSN (the reruns: O, O_l on the same seeds). Writes to
# data/exp_pro/paper0_oempty/ (next to the other O0 summaries):
#   bench_O0.csv              O0 on the benchmark's replicates 1-2000 (CvM): design, hypothesis, n, reps, rej_O0_ind,
#                             rej_O0_minp, singular (share of singular fits), run (the folder of the raw chunks)
#   rates_O0_bench.csv        every cell of the new run (schema of rates_O0.csv: KS and CvM, every scale and rule)
#   rates_O0_by_singular.csv  O0 under H0 (ML) at n = 250 and 500 among singular and among nonsingular fits (schema of
#                             <run>/rejection_rates_by_singular.csv; for tables/sim-limits.tex (a))
#   bench_O0_check.txt        the checks: (1) O0 of the new run = O0 of the pilot on the common replicates (p-values and
#                             selected scales); (2) the data sets and fits of the new run are those of paperRSN (per
#                             replicate: singular flag, radial factor d, rank r) and of the stored benchmark (share of
#                             singular fits of the fitted model, stored/data/exp_pro/extraARS/lrt_rates.csv); (3) the
#                             replicate counts
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, DataFrames, CSV, Statistics, Printf, JLD2

OUT = datadir("exp_pro", "paper0_oempty"); mkpath(OUT)
const WSEL = ("indicator", "c=1", "c=2", "c=10", "c=100", "c=1000", "minp", "adaptive")
const BENCH_NS = (250, 1000, 4000, 16000)
const BENCH_REPS = 2000

"Chunk files of a run: Dict (design, hypothesis, n) => [(chunk, path)]."
function cells(root)
    out = Dict{Tuple{String,String,Int},Vector{Tuple{Int,String}}}()
    isdir(root) || return out
    for (dir, _, files) in walkdir(root), f in files
        m = match(r"^chunk=(\d+)_n=(\d+)\.jld2$", f)
        m === nothing && continue
        h = basename(dir); d = basename(dirname(dir))
        push!(get!(out, (d, h, parse(Int, m[2])), Tuple{Int,String}[]), (parse(Int, m[1]), joinpath(dir, f)))
    end
    return out
end
loadraw(files) = reduce(vcat, [wload(f)["results"] for (_, f) in files]; cols=:union)
load(files) = filter(r -> r.status == "ok" && !isnan(r.p), loadraw(files))

NEW = cells(datadir("sims", "paper0_oempty_benchRSN"))       # slope1, slope2 (this pass)
OLD = cells(datadir("sims", "paper0_oemptyRSN"))             # H0, fixed (fourth pass)
PIL = cells(datadir("sims", "paper0_oempty_pilotRSN"))       # pilot, every process
REF = cells(datadir("sims", "paperRSN"))                     # reruns of the third pass: O, O_l (F at n <= 2000)
io = IOBuffer()

## ------------------------------------------------------------------ rates of the new run and the benchmark columns
rate_rows = NamedTuple[]; bench_rows = NamedTuple[]; nfail = 0
function bench_row!(d, h, n, A, run)
    a = filter(r -> r.rep <= BENCH_REPS && r.statistic == "CvM", A)
    g(w) = (s = a[a.weights .== w, :]; (mean(s.p .<= 0.05), length(unique(s.rep)), nrow(s)))
    (ri, mi, ki), (rm, mm, km) = g("indicator"), g("minp")
    (mi == mm == ki == km) || error("replicate counts differ in $d/$h/n=$n")
    push!(bench_rows, (; design=d, hypothesis=h, n, reps=mi, rej_O0_ind=ri, rej_O0_minp=rm, singular=mean(a.singular[a.weights .== "minp"]), run))
end
for ((d, h, n), files) in sort(collect(NEW))
    raw = loadraw(files)
    global nfail += count(raw.status .!= "ok")
    A = filter(r -> r.status == "ok" && !isnan(r.p) && r.process == "O0", raw)
    for g in groupby(filter(r -> r.weights in WSEL, A), [:weights, :statistic])
        r = mean(g.p .<= 0.05); m = nrow(g)
        push!(rate_rows, (; fit="ML", design=d, hypothesis=h, n, process="O0", weights=g.weights[1], statistic=g.statistic[1],
            rate=r, reps=m, se=sqrt(r * (1 - r) / m), singular=mean(g.singular)))
    end
    bench_row!(d, h, n, A, "paper0_oempty_benchRSN")
end
for d in ("nested", "crossed"), h in ("H0", "fixed"), n in BENCH_NS
    files = [(c, f) for (c, f) in OLD[(d, h, n)] if c <= BENCH_REPS ÷ 100]         # chunks of 100: replicates 1-2000
    bench_row!(d, h, n, filter(r -> r.process == "O0", load(files)), "paper0_oemptyRSN")
end
RT = sort!(DataFrame(rate_rows), [:fit, :design, :hypothesis, :n, :weights, :statistic])
horder(h) = findfirst(==(h), ["H0", "fixed", "slope1", "slope2"])
BT = sort!(DataFrame(bench_rows), [:design, order(:hypothesis; by=horder), :n])
CSV.write(joinpath(OUT, "rates_O0_bench.csv"), RT); CSV.write(joinpath(OUT, "bench_O0.csv"), BT)

## ------------------------------------------------------------------ check 1: the new run against the pilot's O0
n1, s1, c1 = 0, 0, 0
println(io, "(1) O0 of the new run paper0_oempty_benchRSN (O0 computed alone) against the O0 of the pilot paper0_oempty_pilotRSN (every process computed) on the common replicates; rows = replicate x 8 weights rows x KS/CvM:")
for (k, files) in sort(collect(NEW))
    haskey(PIL, k) || continue
    a = filter(r -> r.process == "O0", load(PIL[k])); b = filter(r -> r.process == "O0", load(files))
    j = innerjoin(select(a, :rep, :weights, :statistic, :p, :c_sel), select(b, :rep, :weights, :statistic, :p => :p2, :c_sel => :c2); on=[:rep, :weights, :statistic])
    same = count((j.p .== j.p2) .& isequal.(j.c_sel, j.c2))
    @printf(io, "    %-8s %-7s n=%5d: replicates %d-%d (%d), %d of %d p-values and selected scales identical (p-values alone: %d)\n", k[1], k[2], k[3],
        minimum(j.rep), maximum(j.rep), length(unique(j.rep)), same, nrow(j), count(j.p .== j.p2))
    global n1 += nrow(j); global s1 += same; global c1 += 1
end
@printf(io, "    total: %d cells, %d of %d p-values and selected scales identical\n", c1, s1, n1)

## ------------------------------------------------------------------ check 2: same data sets and fits as paperRSN and as the stored benchmark
println(io, "(2) data sets and fits of the new run against the reruns paperRSN (O rows, CvM indicator: one row per replicate) on replicates 1-2000: singular flag, radial factor d and rank r per replicate:")
n2, s2, sr2, dmax2 = 0, 0, 0, 0.0
for (k, files) in sort(collect(NEW))
    haskey(REF, k) || (println(io, "    ", k, ": no paperRSN cell"); continue)
    a = filter(r -> r.process == "O0" && r.weights == "indicator" && r.statistic == "CvM", load(files))
    b = filter(r -> r.process == "O" && r.weights == "indicator" && r.statistic == "CvM", load([(c, f) for (c, f) in REF[k] if c <= BENCH_REPS ÷ 100]))
    j = innerjoin(select(a, :rep, :singular, :d, :r), select(b, :rep, :singular => :s2, :d => :d2, :r => :r2); on=:rep)
    same = count((j.singular .== j.s2) .& (j.d .== j.d2) .& (j.r .== j.r2))
    samesr = count((j.singular .== j.s2) .& (j.r .== j.r2))
    @printf(io, "    %-8s %-7s n=%5d: singular flag and r identical in %d of %d replicates, d bit-identical in %d, max |d - d_ref| %.3g\n", k[1], k[2], k[3], samesr, nrow(j), same, maximum(abs.(j.d .- j.d2)))
    global n2 += nrow(j); global s2 += same; global sr2 += samesr; global dmax2 = max(dmax2, maximum(abs.(j.d .- j.d2)))
end
@printf(io, "    total: singular flag and r identical in %d of %d replicates; d bit-identical in %d, largest |d - d_ref| %.3g (one unit in the last place of a number near 1 is 2.2e-16: the two runs form d on different code paths, every process computed in paperRSN at n <= 2000 against O0 alone here)\n", sr2, n2, s2, dmax2)
lrt = CSV.read(projectdir("stored", "data", "exp_pro", "extraARS", "lrt_rates.csv"), DataFrame; stringtype=String)
jb = innerjoin(BT, select(lrt, :design, :hypothesis, :n, :reps => :reps_lrt, :singular_red); on=[:design, :hypothesis, :n])
@printf(io, "    share of singular fits of the fitted model on replicates 1-2000 against the stored benchmark (extraARS/lrt_rates.csv, column singular_red): equal in %d of %d cells (replicates equal in %d); max |difference| %.4g\n",
    count(jb.singular .== jb.singular_red), nrow(jb), count(jb.reps .== jb.reps_lrt), maximum(abs.(jb.singular .- jb.singular_red)))

## ------------------------------------------------------------------ check 3: counts
println(io, "(3) new run: ", length(NEW), " cells, ", sum(length(v) for v in values(NEW)), " chunk files, failed replicates ", nfail,
    "; replicates per cell ", join(sort(unique(RT.reps)), "/"), "; bench_O0.csv: ", nrow(BT), " cells, replicates ", join(sort(unique(BT.reps)), "/"))

## ------------------------------------------------------------------ O0 under H0 among singular and nonsingular fits (n = 250, 500; ML)
bys = NamedTuple[]
for ((d, h, n), files) in sort(collect(OLD))
    (h == "H0" && n in (250, 500)) || continue
    A = filter(r -> r.process == "O0" && r.weights in WSEL, load(files))
    for g in groupby(A, [:weights, :statistic, :singular])
        r = mean(g.p .<= 0.05); m = nrow(g)
        push!(bys, (; design=d, hypothesis=h, n, weights=g.weights[1], process="O0", statistic=g.statistic[1], singular=g.singular[1], rate=r, reps=m, se=sqrt(r * (1 - r) / m)))
    end
end
BS = sort!(DataFrame(bys), [:design, :hypothesis, :n, :weights, :process, :statistic, :singular])
CSV.write(joinpath(OUT, "rates_O0_by_singular.csv"), BS)
# consistency with rates_O0.csv (the pooled rate of every cell) and with the singular flags of paperRSN
r0 = CSV.read(joinpath(OUT, "rates_O0.csv"), DataFrame; stringtype=String)
pooled = combine(groupby(BS, [:design, :hypothesis, :n, :weights, :statistic]), [:rate, :reps] => ((r, m) -> sum(r .* m) / sum(m)) => :rate, :reps => sum => :reps,
    [:singular, :reps] => ((s, m) -> sum(m[s]) / sum(m)) => :singular)
jp = innerjoin(pooled, select(r0[r0.fit .== "ML", :], :design, :hypothesis, :n, :weights, :statistic, :rate => :rate0, :reps => :reps0, :singular => :sing0); on=[:design, :hypothesis, :n, :weights, :statistic])
@printf(io, "(4) rates_O0_by_singular.csv (H0, n = 250 and 500, ML): %d cells; pooled over the two groups they give the rate, replicates and singular share of rates_O0.csv in %d of %d cells (max |rate difference| %.2g)\n",
    nrow(BS), count((abs.(jp.rate .- jp.rate0) .< 1e-12) .& (jp.reps .== jp.reps0) .& (abs.(jp.singular .- jp.sing0) .< 1e-12)), nrow(jp), maximum(abs.(jp.rate .- jp.rate0)))
refb = CSV.read(datadir("exp_pro", "paperRSN", "rejection_rates_by_singular.csv"), DataFrame; stringtype=String)
refb = refb[(refb.hypothesis .== "H0") .& (refb.process .== "O") .& in.(refb.n, Ref((250, 500))), :]
jr = innerjoin(select(BS, :design, :n, :weights, :statistic, :singular, :reps), select(refb, :design, :n, :weights, :statistic, :singular, :reps => :reps_O); on=[:design, :n, :weights, :statistic, :singular])
@printf(io, "    numbers of singular and nonsingular fits equal to those of O in paperRSN/rejection_rates_by_singular.csv in %d of %d cells\n", count(jr.reps .== jr.reps_O), nrow(jr))
write(joinpath(OUT, "bench_O0_check.txt"), String(take!(io)))
print(read(joinpath(OUT, "bench_O0_check.txt"), String))
println(BT)
