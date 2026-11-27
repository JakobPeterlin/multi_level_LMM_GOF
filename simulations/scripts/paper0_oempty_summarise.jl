# Paper 0, fourth pass (17 Nov 2026): summaries of the O_∅ runs (scripts/paper0_oempty_runs.jl).
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm julia +1.12 --project=. scripts/paper0_oempty_summarise.jl
#
# Reads the raw chunks of the O0-only runs (data/sims/paper0_oempty{,_fix}{,_reml}RSN) and pairs every O0 cell with
# the O, O_l and F p-values of the same replicates in the reruns of the third pass (paperRSN, paper0_fixedRSN, remlRSN,
# paper0_fixed_remlRSN; F there only where it was computed, n <= 2000, REML and 10-item design n <= 1000). The
# x1*x2 alternative (data/sims/paper0_oempty_pilot_x1x2RSN) has every process in one run. Writes to
# data/exp_pro/paper0_oempty/:
#   rates_O0.csv     fit, design, hypothesis, n, weights, statistic, rate, reps, se, singular (O0)
#   rates_x1x2.csv   the same for every process of the x1*x2 run
#   paired.csv       per O0 cell and reference process (O, O_1, O_2, O_3, F): replicates in common, rate_O0, rate_ref,
#                    diff = rate_O0 - rate_ref, p10, p01, se_diff = sqrt((p10 + p01 - diff^2) / m)
#   check.txt        O0 of the full run against the O0 of the pilot (data/sims/paper0_oempty_pilotRSN) on the common
#                    replicates; replicate counts
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, DataFrames, CSV, Statistics, Printf, JLD2

OUT = datadir("exp_pro", "paper0_oempty"); mkpath(OUT)
const RUNS = [("ML", "paper0_oemptyRSN", "paperRSN"), ("ML", "paper0_oempty_fixRSN", "paper0_fixedRSN"),
              ("REML", "paper0_oempty_remlRSN", "remlRSN"), ("REML", "paper0_oempty_fix_remlRSN", "paper0_fixed_remlRSN")]
const WSEL = ("indicator", "c=1", "c=2", "c=10", "c=100", "c=1000", "minp", "adaptive")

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
load(files) = filter(r -> r.status == "ok" && !isnan(r.p), reduce(vcat, [wload(f)["results"] for (_, f) in files]; cols=:union))

rate_rows = NamedTuple[]; pair_rows = NamedTuple[]
function add_rates!(fit, d, h, n, df)
    for g in groupby(filter(r -> r.weights in WSEL, df), [:process, :weights, :statistic])
        r = mean(g.p .<= 0.05); m = nrow(g)
        push!(rate_rows, (; fit, design=d, hypothesis=h, n, process=g.process[1], weights=g.weights[1], statistic=g.statistic[1],
            rate=r, reps=m, se=sqrt(r * (1 - r) / m), singular=mean(g.singular)))
    end
end
function add_pairs!(fit, d, h, n, A, B)                # A: O0 rows, B: rows of the reference processes
    a = select(A, :rep, :weights, :statistic, :p => :p0)
    for g in groupby(filter(r -> r.process != "O0" && r.weights in WSEL, B), :process)
        j = innerjoin(a, select(g, :rep, :weights, :statistic, :p => :p1); on=[:rep, :weights, :statistic])
        for s in groupby(j, [:weights, :statistic])
            x = s.p0 .<= 0.05; y = s.p1 .<= 0.05; m = nrow(s)
            p10 = mean(x .& .!y); p01 = mean(.!x .& y); dlt = mean(x) - mean(y)
            push!(pair_rows, (; fit, design=d, hypothesis=h, n, ref=g.process[1], weights=s.weights[1], statistic=s.statistic[1], reps=m,
                rate_O0=mean(x), rate_ref=mean(y), diff=dlt, p10, p01, se_diff=sqrt(max(p10 + p01 - dlt^2, 0.0) / m)))
        end
    end
end

for (fit, run, ref) in RUNS
    C = cells(datadir("sims", run)); R = cells(datadir("sims", ref))
    for ((d, h, n), files) in sort(collect(C))
        A = filter(r -> r.process == "O0", load(files))
        add_rates!(fit, d, h, n, A)
        haskey(R, (d, h, n)) || continue
        chunks = Set(c for (c, _) in files)
        B = load([(c, f) for (c, f) in R[(d, h, n)] if c in chunks])
        repset = Set(A.rep)
        B = filter(r -> r.rep in repset, B)
        add_pairs!(fit, d, h, n, A, B)
    end
end
# x1*x2: every process in one run
X = cells(datadir("sims", "paper0_oempty_pilot_x1x2RSN"))
xrate_rows = NamedTuple[]
for ((d, h, n), files) in sort(collect(X))
    D = load(files)
    for g in groupby(filter(r -> r.weights in WSEL, D), [:process, :weights, :statistic])
        r = mean(g.p .<= 0.05); m = nrow(g)
        push!(xrate_rows, (; fit="ML", design=d, hypothesis=h, n, process=g.process[1], weights=g.weights[1], statistic=g.statistic[1],
            rate=r, reps=m, se=sqrt(r * (1 - r) / m), singular=mean(g.singular)))
    end
    add_pairs!("ML", d, h, n, filter(r -> r.process == "O0", D), D)
end
RT = sort!(DataFrame(rate_rows), [:fit, :design, :hypothesis, :n, :weights, :statistic])
PT = sort!(DataFrame(pair_rows), [:fit, :design, :hypothesis, :n, :ref, :weights, :statistic])
XT = sort!(DataFrame(xrate_rows), [:design, :hypothesis, :n, :process, :weights, :statistic])
CSV.write(joinpath(OUT, "rates_O0.csv"), RT); CSV.write(joinpath(OUT, "paired.csv"), PT); CSV.write(joinpath(OUT, "rates_x1x2.csv"), XT)

# check against the pilot's O0 on the common replicates
P = cells(datadir("sims", "paper0_oempty_pilotRSN"))
F = merge(cells(datadir("sims", "paper0_oemptyRSN")), cells(datadir("sims", "paper0_oempty_fixRSN")))
nrow_, nsame, ncell = 0, 0, 0
for (k, files) in P
    haskey(F, k) || continue
    a = filter(r -> r.process == "O0", load(files)); b = load(F[k])
    j = innerjoin(select(a, :rep, :weights, :statistic, :p, :c_sel), select(b, :rep, :weights, :statistic, :p => :p2, :c_sel => :c2); on=[:rep, :weights, :statistic])
    global nrow_ += nrow(j); global nsame += count((j.p .== j.p2) .& isequal.(j.c_sel, j.c2)); global ncell += 1
end
io = IOBuffer()
@printf(io, "O0 of the full run (O0-only, Cholesky-type whitener) against the pilot's O0 (every process, symmetric root) on the common replicates: %d cells, %d of %d p-values and selected scales identical\n", ncell, nsame, nrow_)
println(io, "replicates per O0 cell (ML / REML):")
for g in groupby(unique(RT[:, [:fit, :design, :hypothesis, :n, :reps]]), [:fit, :reps])
    @printf(io, "  %-4s %5d replicates: %d cells\n", g.fit[1], g.reps[1], nrow(g))
end
@printf(io, "x1*x2 cells: %d (replicates %s)\n", length(X), join(sort(unique(XT.reps)), "/"))
write(joinpath(OUT, "check.txt"), String(take!(io)))
print(read(joinpath(OUT, "check.txt"), String))
