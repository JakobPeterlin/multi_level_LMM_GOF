# Paper 0, seventh pass (18 Nov 2026): summaries of the null runs with non-Gaussian errors (scripts/paper0_nongauss_runs.jl).
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm julia +1.12 --project=. scripts/paper0_nongauss_summarise.jl
#
# Reads the raw chunks data/sims/paper0_nongauss_<law>RSN (law = gauss, t5, chisq4, hetero; H0 of the designs single,
# crossed, finite) and writes to data/exp_pro/paper0_nongauss/:
#   rates.csv          design, law, n, process, weights, statistic, rate (share of p <= 0.05), reps, se = sqrt(rate (1 - rate) / reps),
#                      singular (share of singular fits); every weights row (indicator, c = 1 ... 1000, minp, adaptive), KS and CvM
#   cells.csv          per design, law, n: replicates ok / failed, share of singular fits, NaN p-values, mean radial factor d, times
#   failures.csv       the replicates with status != "ok" (empty if none)
#   control_check.csv  law gauss against the stored chunks of the same replicates (data/sims/paperRSN: F, O, O_l;
#   control_check.txt  data/sims/paper0_oemptyRSN: O0): p-values and selected scales compared and equal, per design, n, process
#   moments.csv        mean, variance, skewness, kurtosis of 10^6 errors per law: drawn directly through GOFLMM.draw_errors!
#                      (covariates as X_paper!, seed 20261118), and the errors of replicates 1-250 of the crossed design
#                      at n = 4000 (drawn as in run_job); with the theoretical values
#   paired_hetero.csv  hetero minus gauss on the same replicates (same covariates, Gaussian draws, random effects and
#                      secondary processes): difference of the rates and the SE of the paired difference
#   summary.txt        the numbers for RESULTS_FOR_TEXT.md: the CvM minimum-p table, ranges, z values, cells outside the
#                      99% band, the cells that meet the condition of the n = 16 000 extension
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, DataFrames, CSV, Statistics, Printf, JLD2, Random

OUT = datadir("exp_pro", "paper0_nongauss"); mkpath(OUT)
const LAWS = ["gauss", "t5", "chisq4", "hetero"]
const NG_DESIGNS = ["single", "crossed", "finite"]
const WPAPER = ["indicator", "c=1", "c=2", "c=10", "c=100", "c=1000", "minp"]       # the rules of paper 0 ('adaptive' is stored, not used)
const PROJ = ["O", "O_1", "O_2", "O0"]
run_of(law) = "paper0_nongauss_$(law)RSN"

"Chunk files of H0 of design `d` at `n` in the run folder `run`: [(chunk, path)], sorted."
function chunk_files(run, d, n)
    dir = datadir("sims", run, d, "H0")
    out = Tuple{Int,String}[]
    isdir(dir) || return out
    for f in readdir(dir)
        m = match(r"^chunk=(\d+)_n=(\d+)\.jld2$", f)
        m !== nothing && parse(Int, m[2]) == n && push!(out, (parse(Int, m[1]), joinpath(dir, f)))
    end
    return sort!(out)
end
"The sizes n with chunks of H0 of design `d` in the run folder `run`."
function sizes_of(run, d)
    dir = datadir("sims", run, d, "H0")
    isdir(dir) || return Int[]
    ms = [match(r"^chunk=\d+_n=(\d+)\.jld2$", f) for f in readdir(dir)]
    return sort!(unique(parse(Int, m[1]) for m in ms if m !== nothing))
end
"All rows of the chunks `files`; with `law`, the stored configuration of every chunk is checked."
function load_raw(files; law=nothing)
    dfs = DataFrame[]
    for (_, f) in files
        x = wload(f)
        if law !== nothing
            c = x["config"]
            String(get(c, :errorlaw, :gauss)) == law && c.seed == 20260925 && c.n_p == 1000 && !c.reml && get(c, :oempty, false) &&
                c.projection == :P1 && get(c, :oscale, :sigma) == :norm || error("unexpected configuration in $f")
            get(c, :fprocess, true) == (c.whitening == :symmetric) || error("whitener / fprocess mismatch in $f")
        end
        push!(dfs, x["results"])
    end
    return reduce(vcat, dfs; cols=:union)
end
okrows(df) = filter(r -> r.status == "ok", df)
zval(rate, m) = (rate - 0.05) / sqrt(0.05 * 0.95 / m)
band(m) = 2.5758293035489 * sqrt(0.05 * 0.95 / m)

## ------------------------------------------------------------------ rates, cells, failures
rate_rows = NamedTuple[]; cell_rows = NamedTuple[]; fail_rows = NamedTuple[]
RAW = Dict{Tuple{String,String,Int},DataFrame}()        # CvM / KS minp and indicator rows kept for the paired comparison
for law in LAWS, d in NG_DESIGNS, n in sizes_of(run_of(law), d)
    files = chunk_files(run_of(law), d, n)
    all_ = load_raw(files; law)
    bad = filter(r -> r.status != "ok", all_)
    for r in eachrow(bad)
        push!(fail_rows, (; design=d, law, n, rep=r.rep, status=r.status))
    end
    df = okrows(all_)
    nanp = count(isnan, df.p)
    df = filter(r -> !isnan(r.p), df)
    per = combine(groupby(df, :rep), :singular => first => :singular, :d => first => :d, :t_fit => first => :t_fit, :t_gof => first => :t_gof)
    push!(cell_rows, (; design=d, law, n, chunks=length(files), reps_ok=nrow(per), failed=nrow(bad), rep_min=minimum(per.rep), rep_max=maximum(per.rep),
        singular=mean(per.singular), nan_p=nanp, d_mean=mean(per.d), t_fit=mean(per.t_fit), t_gof=mean(per.t_gof), processes=join(sort(unique(df.process)), " ")))
    for g in groupby(df, [:process, :weights, :statistic])
        r = mean(g.p .<= 0.05); m = nrow(g)
        push!(rate_rows, (; design=d, law, n, process=g.process[1], weights=g.weights[1], statistic=g.statistic[1],
            rate=r, reps=m, se=sqrt(r * (1 - r) / m), singular=mean(g.singular)))
    end
    RAW[(law, d, n)] = select(filter(r -> r.weights in ("minp", "indicator"), df), :rep, :process, :weights, :statistic, :p)
end
RT = DataFrame(rate_rows)
sort!(RT, [order(:design; by=x -> findfirst(==(x), NG_DESIGNS)), order(:law; by=x -> findfirst(==(x), LAWS)), :n, :process, :statistic,
    order(:weights; by=GOFLMMSimulations.weights_rank)])
CT = DataFrame(cell_rows)
FT = isempty(fail_rows) ? DataFrame(design=String[], law=String[], n=Int[], rep=Int[], status=String[]) : DataFrame(fail_rows)
CSV.write(joinpath(OUT, "rates.csv"), RT); CSV.write(joinpath(OUT, "cells.csv"), CT); CSV.write(joinpath(OUT, "failures.csv"), FT)

## ------------------------------------------------------------------ control: law gauss against the stored chunks
ctrl_rows = NamedTuple[]
for d in NG_DESIGNS, n in sizes_of(run_of("gauss"), d)
    A = okrows(load_raw(chunk_files(run_of("gauss"), d, n)))
    reps = Set(A.rep)
    S = vcat(okrows(load_raw(chunk_files("paperRSN", d, n))), okrows(load_raw(chunk_files("paper0_oemptyRSN", d, n))); cols=:union)
    S = filter(r -> r.rep in reps, S)
    j = innerjoin(select(A, :rep, :weights, :process, :statistic, :p, :c_sel, :singular),
        select(S, :rep, :weights, :process, :statistic, :p => :p_st, :c_sel => :c_st, :singular => :sing_st); on=[:rep, :weights, :process, :statistic])
    for p in sort(unique(A.process))
        a = A[A.process .== p, :]; g = j[j.process .== p, :]
        push!(ctrl_rows, (; design=d, n, process=p, rows_new=nrow(a), compared=nrow(g), equal_p=count(isequal.(g.p, g.p_st)),
            equal_c_sel=count(isequal.(g.c_sel, g.c_st)), equal_singular=count(g.singular .== g.sing_st),
            max_abs_dp=isempty(g.p) ? NaN : maximum(abs.(g.p .- g.p_st)), reps_compared=length(unique(g.rep))))
    end
end
KT = DataFrame(ctrl_rows)
CSV.write(joinpath(OUT, "control_check.csv"), KT)
io = IOBuffer()
println(io, "Control: law gauss through the new code path (GOFLMM.ERROR_LAW = :gauss, data/sims/paper0_nongauss_gaussRSN) against the stored")
println(io, "chunks of the same replicates (data/sims/paperRSN: F where stored, O, O_l; data/sims/paper0_oemptyRSN: O0).")
println(io, "Rows: replicate x weights (indicator, five scales, adaptive, minp) x statistic (KS, CvM).")
for (lab, sel) in (("O, O_l", r -> r.process in ("O", "O_1", "O_2")), ("O0", r -> r.process == "O0"), ("F (stored at n <= 2000 only)", r -> r.process == "F"))
    k = filter(sel, KT)
    @printf(io, "  %-30s rows of the new run %8d, compared %8d, equal p-values %8d, equal selected scales %8d, max |dp| %.3g\n", lab * ":",
        sum(k.rows_new), sum(k.compared), sum(k.equal_p), sum(k.equal_c_sel), maximum(filter(!isnan, k.max_abs_dp); init=0.0))
end
ko = filter(r -> r.process != "F", KT)
println(io, "  projected processes, every (design, n, process) cell fully compared and equal: ",
    all((ko.compared .== ko.rows_new) .& (ko.equal_p .== ko.compared) .& (ko.equal_c_sel .== ko.compared)), " (", nrow(ko), " cells; replicates per cell ",
    join(sort(unique(ko.reps_compared)), "/"), ")")
println(io, "  singular flags equal in every compared row: ", all(KT.equal_singular .== KT.compared))
kf = filter(r -> r.process == "F", KT)
println(io, "  F not compared (no stored raw F at this n): ", join(["$(r.design) n=$(r.n)" for r in eachrow(kf) if r.compared == 0], ", "))
# F of the crossed design: the stored benchmark (stored/data/exp_pro/extraARS/lrt_rates.csv) has the CvM rates of F
# (indicator, minimum-p) on replicates 1-2000 of the same seeds, also at n = 4000
let B = CSV.read(projectdir("stored", "data", "exp_pro", "extraARS", "lrt_rates.csv"), DataFrame; stringtype=String), parts = String[]
    for n in sizes_of(run_of("gauss"), "crossed")
        b = B[(B.design .== "crossed") .& (B.hypothesis .== "H0") .& (B.n .== n), :]
        nrow(b) == 1 && b.reps[1] == 2000 || continue
        g(w) = only(RT.rate[(RT.design .== "crossed") .& (RT.law .== "gauss") .& (RT.n .== n) .& (RT.process .== "F") .& (RT.weights .== w) .& (RT.statistic .== "CvM")])
        push!(parts, @sprintf("n = %d indicator %.4f / %.4f, minimum-p %.4f / %.4f", n, g("indicator"), b.rej_F_ind[1], g("minp"), b.rej_F_minp[1]))
    end
    println(io, "  F, crossed design, CvM rate of the new run / stored benchmark rate on replicates 1-2000 (stored/data/exp_pro/extraARS/lrt_rates.csv): ", join(parts, "; "))
end
write(joinpath(OUT, "control_check.txt"), String(take!(io)))
print(read(joinpath(OUT, "control_check.txt"), String))

## ------------------------------------------------------------------ moments of the generated errors
Es2 = 1 + 1 / 96; Es4 = 1 + 1 / 16 + 1 / 3840                 # s = 0.75 + 0.25 (x1 + x2), x1, x2 ~ U(0, 1)
theory = Dict("gauss" => (0.0, 1.0, 0.0, 3.0), "t5" => (0.0, 1.0, 0.0, 9.0), "chisq4" => (0.0, 1.0, sqrt(2.0), 6.0),
    "hetero" => (0.0, Es2, 0.0, 3 * Es4 / Es2^2))
mom_rows = NamedTuple[]
function add_moments!(law, source, e)
    m = mean(e); v = mean(abs2, e .- m); s = mean((e .- m) .^ 3) / v^1.5; k = mean((e .- m) .^ 4) / v^2
    th = theory[law]
    push!(mom_rows, (; law, source, draws=length(e), mean=m, variance=v, skewness=s, kurtosis=k, mean_theory=th[1], variance_theory=th[2],
        skewness_theory=th[3], kurtosis_theory=th[4], min=minimum(e), max=maximum(e)))
end
for law in LAWS
    GOFLMM.ERROR_LAW[] = Symbol(law)
    # (a) a direct draw of 10^6 errors through the function that draws the errors of the data
    Random.seed!(20261118)
    N = 10^6
    X = rand(N, 3); X[:, 1] .= 1.0                             # as X_paper!: columns 1, x1, x2
    add_moments!(law, "direct", GOFLMM.draw_errors!(zeros(N), X))
    # (b) the errors of the data sets themselves: replicates 1-250 of the crossed design at n = 4000 (10^6 errors),
    #     drawn as in `run_job` (replicate seed, `redraw!`)
    sc = GOFLMMSimulations.build_scenario(:crossed, :H0, 4000)
    lmd = GOFLMM.paper_lmm(sc.levels, 4000, sc.β, sc.σ; mfit=sc.mfit)
    e = Float64[]
    for r in 1:250
        Random.seed!(GOFLMMSimulations.replicate_seed(20260925, :crossed, 4000, r))
        GOFLMM.redraw!(lmd, sc.levels)
        append!(e, lmd.ϵ)
    end
    add_moments!(law, "data (crossed, n = 4000, replicates 1-250)", e)
end
# (c) t5: the empirical kurtosis has no finite variance (the eighth moment of t5 is infinite), so its spread over 20
#     seeds is recorded; tail probabilities of the two non-Gaussian laws against the exact quantiles
tail_lines = String[]
let ks = Float64[]
    GOFLMM.ERROR_LAW[] = :t5
    for seed in 1:20
        Random.seed!(seed)
        X = rand(10^6, 3); e = GOFLMM.draw_errors!(zeros(10^6), X)
        m = mean(e); v = mean(abs2, e .- m)
        push!(ks, mean((e .- m) .^ 4) / v^2)
    end
    Random.seed!(99); e = GOFLMM.draw_errors!(zeros(4 * 10^6), rand(4 * 10^6, 3)) .* sqrt(5 / 3)
    push!(tail_lines, @sprintf("t5: empirical kurtosis of 10^6 draws over the seeds 1-20: %.2f to %.2f, median %.2f (theory 9; the eighth moment is infinite); P(|T| > 2.5706) = %.4f (0.05), P(|T| > 4.0321) = %.4f (0.01) in 4 x 10^6 draws",
        minimum(ks), maximum(ks), median(ks), mean(abs.(e) .> 2.5706), mean(abs.(e) .> 4.0321)))
    GOFLMM.ERROR_LAW[] = :chisq4
    Random.seed!(99); w = GOFLMM.draw_errors!(zeros(4 * 10^6), rand(4 * 10^6, 3)) .* sqrt(8) .+ 4
    push!(tail_lines, @sprintf("chisq4: P(W > 9.4877) = %.4f (0.05), P(W > 13.2767) = %.4f (0.01), P(W < 0.7107) = %.4f (0.05) in 4 x 10^6 draws, W = sqrt(8) e + 4",
        mean(w .> 9.4877), mean(w .> 13.2767), mean(w .< 0.7107)))
end
GOFLMM.ERROR_LAW[] = :gauss
MT = DataFrame(mom_rows)
CSV.write(joinpath(OUT, "moments.csv"), MT)

## ------------------------------------------------------------------ hetero minus gauss, paired
pair_rows = NamedTuple[]
for d in NG_DESIGNS, n in sizes_of(run_of("hetero"), d)
    haskey(RAW, ("gauss", d, n)) || continue
    j = innerjoin(RAW[("hetero", d, n)], rename(RAW[("gauss", d, n)], :p => :p0); on=[:rep, :process, :weights, :statistic])
    for g in groupby(j, [:process, :weights, :statistic])
        x = g.p .<= 0.05; y = g.p0 .<= 0.05; m = nrow(g)
        p10 = mean(x .& .!y); p01 = mean(.!x .& y); dlt = mean(x) - mean(y)
        push!(pair_rows, (; design=d, n, process=g.process[1], weights=g.weights[1], statistic=g.statistic[1], reps=m,
            rate_hetero=mean(x), rate_gauss=mean(y), diff=dlt, se_diff=sqrt(max(p10 + p01 - dlt^2, 0.0) / m)))
    end
end
PT = DataFrame(pair_rows)
CSV.write(joinpath(OUT, "paired_hetero.csv"), PT)

## ------------------------------------------------------------------ summary for the text
LAWLAB = Dict("gauss" => "Gaussian", "t5" => "t5", "chisq4" => "chisq4", "hetero" => "unequal variance")
cellv(df, d, law, n, p, w, s) = (r = df[(df.design .== d) .& (df.law .== law) .& (df.n .== n) .& (df.process .== p) .& (df.weights .== w) .& (df.statistic .== s), :];
    nrow(r) == 1 ? r.rate[1] : NaN)
rh(x, dg) = (y = round(x * 10.0^dg; digits=9); round(y, RoundNearestTiesAway) / 10.0^dg)
f3(x) = isnan(x) ? "   -- " : @sprintf("%.3f", rh(x, 3))
f4(x) = isnan(x) ? "   --  " : @sprintf("%.4f", x)
# the one-level design: O_1 = O (the same process); counted once
uniq(df) = filter(r -> !(r.design == "single" && r.process == "O_1"), df)
P = filter(r -> r.weights in WPAPER, RT)
P.z = zval.(P.rate, P.reps)
P.out = abs.(P.rate .- 0.05) .> band.(P.reps)
io = IOBuffer()
println(io, "Null rejection rates at alpha = 0.05 with non-Gaussian errors (ML, B = 999, Gaussian reference, R marks normalised, symmetric root for F)")
println(io, "source: data/exp_pro/paper0_nongauss/rates.csv; z = (rate - 0.05)/sqrt(0.05 * 0.95 / reps); 99% band 0.05 +- 2.576 sqrt(0.05 * 0.95 / reps)")
let pm = 0.95^2000, c = 0.0, lo = -1, hi = -1                   # exact binomial quantiles for 2000 replicates
    for k in 0:2000
        c += pm
        lo < 0 && c >= 0.005 && (lo = k)
        hi < 0 && c >= 0.995 && (hi = k)
        pm *= (2000 - k) / (k + 1) * 0.05 / 0.95
    end
    @printf(io, "2000 replicates: normal band %.4f to %.4f; exact binomial 0.5%% and 99.5%% quantiles %d and %d of 2000 (%.4f, %.4f)\n\n",
        0.05 - band(2000), 0.05 + band(2000), lo, hi, lo / 2000, hi / 2000)
end
for (s, w, title) in (("CvM", "minp", "CvM, minimum-p (the table)"), ("KS", "minp", "KS, minimum-p"), ("CvM", "indicator", "CvM, indicator weights"))
    println(io, "== ", title, " ==")
    println(io, "design   law      n      reps  sing%   F       O       O_1     O_2     O0")
    for d in NG_DESIGNS, law in LAWS, n in sort(unique(RT.n[(RT.design .== d) .& (RT.law .== law)]))
        c = CT[(CT.design .== d) .& (CT.law .== law) .& (CT.n .== n), :]
        vals = [cellv(RT, d, law, n, p, w, s) for p in ("F", "O", "O_1", "O_2", "O0")]
        mark = [!isnan(v) && abs(v - 0.05) > band(c.reps_ok[1]) ? "*" : " " for v in vals]
        @printf(io, "%-8s %-7s %6d %5d %5.1f   %s\n", d, law, n, c.reps_ok[1], rh(100 * c.singular[1], 1), join([f4(v) * m for (v, m) in zip(vals, mark)], " "))
    end
    println(io, "(* outside the 99% band of the cell's replicates)\n")
end
main = filter(r -> r.n <= 4000, P)                               # the main grid (the n = 16 000 extension is reported apart)
println(io, "== main grid (n = 250, 1000, 4000; 2000 replicates): ranges per law and design, over processes (F, O, O_l, O0; one level: O_1 = O counted once) and n ==")
for (s, w) in (("CvM", "minp"), ("KS", "minp"), ("CvM", "indicator"))
    println(io, s, " ", w, ":")
    for law in LAWS
        parts = String[]
        for d in NG_DESIGNS
            g = uniq(main[(main.law .== law) .& (main.design .== d) .& (main.statistic .== s) .& (main.weights .== w), :])
            push!(parts, @sprintf("%s %.4f-%.4f (out %d/%d)", d, minimum(g.rate), maximum(g.rate), count(g.out), nrow(g)))
        end
        g = uniq(main[(main.law .== law) .& (main.statistic .== s) .& (main.weights .== w), :])
        i = argmax(abs.(g.z))
        @printf(io, "  %-7s %s; max |z| %.2f (%s, %s, n = %d, rate %.4f); out %d/%d\n", law, join(parts, "; "), abs(g.z[i]), g.design[i], g.process[i], g.n[i], g.rate[i], count(g.out), nrow(g))
    end
end
println(io, "\n== main grid, projected processes only (O, O_l, O0) and F only, CvM minimum-p: range, max |z| ==")
for law in LAWS, (lab, sel) in (("projected", r -> r.process != "F"), ("F", r -> r.process == "F"))
    g = uniq(filter(r -> r.law == law && r.statistic == "CvM" && r.weights == "minp" && sel(r), main))
    i = argmax(abs.(g.z))
    @printf(io, "  %-7s %-9s %.4f-%.4f, mean %.4f, max |z| %.2f (%s, %s, n = %d, rate %.4f), out %d/%d\n", law, lab, minimum(g.rate), maximum(g.rate), mean(g.rate),
        abs(g.z[i]), g.design[i], g.process[i], g.n[i], g.rate[i], count(g.out), nrow(g))
end
println(io, "\n== main grid, all cells of paper 0 (KS and CvM; indicator, five scales, minimum-p), per law: range, max |z|, cells outside the 99% band ==")
for law in LAWS
    g = uniq(main[main.law .== law, :])
    i = argmax(abs.(g.z))
    @printf(io, "  %-7s %.4f-%.4f; max |z| %.2f (%s, %s, n = %d, %s %s, rate %.4f); out %d/%d (above %d, below %d)\n", law, minimum(g.rate), maximum(g.rate), abs(g.z[i]),
        g.design[i], g.process[i], g.n[i], g.statistic[i], g.weights[i], g.rate[i], count(g.out), nrow(g), count(g.out .& (g.rate .> 0.05)), count(g.out .& (g.rate .< 0.05)))
end
println(io, "\n== cells outside the 99% band, CvM minimum-p (every n) ==")
g = uniq(P[(P.statistic .== "CvM") .& (P.weights .== "minp") .& P.out, :])
isempty(g) && println(io, "  none")
for r in eachrow(g)
    @printf(io, "  %-8s %-7s n = %5d %-4s rate %.4f (reps %d, z %+.2f)\n", r.design, r.law, r.n, r.process, r.rate, r.reps, r.z)
end
println(io, "\n== all cells outside the 99% band in the main grid (KS and CvM, the seven rules of paper 0) ==")
g = uniq(main[main.out, :])
isempty(g) && println(io, "  none")
for r in eachrow(g)
    @printf(io, "  %-8s %-7s n = %5d %-4s %-3s %-9s rate %.4f (z %+.2f)\n", r.design, r.law, r.n, r.process, r.statistic, r.weights, r.rate, r.z)
end
println(io, "\n== condition of the n = 16 000 extension: non-Gaussian law, projected process (O, O_l, O0), CvM minimum-p, above the 99% band at n = 4000 and higher than at n = 1000 ==")
cand = Tuple{String,String}[]
for law in LAWS[2:end], d in NG_DESIGNS, p in PROJ
    d == "single" && p == "O_1" && continue
    a = cellv(RT, d, law, 1000, p, "minp", "CvM"); b = cellv(RT, d, law, 4000, p, "minp", "CvM")
    (isnan(a) || isnan(b)) && continue
    if b > 0.05 + band(2000) && b > a
        @printf(io, "  %-8s %-7s %-4s n = 1000: %.4f, n = 4000: %.4f\n", d, law, p, a, b)
        (d, law) in cand || push!(cand, (d, law))
    end
end
println(io, isempty(cand) ? "  no cell meets the condition: the extension is not run" : "  extension cells: ext=" * join(["$d:$law" for (d, law) in cand], ","))
ext = P[P.n .> 4000, :]
if !isempty(ext)
    println(io, "\n== extension n = 16 000, CvM minimum-p, with the rates of the same cell at n = 1000 and 4000 ==")
    for r in eachrow(uniq(ext[(ext.statistic .== "CvM") .& (ext.weights .== "minp"), :]))
        @printf(io, "  %-8s %-7s %-4s n = 1000: %.4f, 4000: %.4f, %d: %.4f (reps %d, se %.4f, z %+.2f%s)\n", r.design, r.law, r.process,
            cellv(RT, r.design, r.law, 1000, r.process, "minp", "CvM"), cellv(RT, r.design, r.law, 4000, r.process, "minp", "CvM"), r.n, r.rate, r.reps, r.se, r.z, r.out ? ", outside" : "")
    end
end
println(io, "\n== unequal variance minus Gaussian on the same replicates, CvM minimum-p: difference (SE of the paired difference) ==")
for r in eachrow(sort(uniq(PT[(PT.statistic .== "CvM") .& (PT.weights .== "minp"), :]), [order(:design; by=x -> findfirst(==(x), NG_DESIGNS)), :process, :n]))
    @printf(io, "  %-8s %-4s n = %5d: %+.4f (%.4f)%s\n", r.design, r.process, r.n, r.diff, r.se_diff, abs(r.diff) > 2.5758 * r.se_diff && r.se_diff > 0 ? "  |diff| > 2.576 SE" : "")
end
println(io, "\n== replicates, failures, singular fits ==")
@printf(io, "cells %d; failed replicates %d; NaN p-values %d; replicates per cell: %s\n", nrow(CT), sum(CT.failed), sum(CT.nan_p), join(sort(unique(CT.reps_ok)), "/"))
for d in NG_DESIGNS
    println(io, "  singular share (%), ", d, ": ", join([law * " " * join([@sprintf("%.1f", rh(100 * r.singular, 1)) for r in eachrow(CT[(CT.design .== d) .& (CT.law .== law), :])], "/") for law in LAWS], "; "),
        "   (n = ", join(sort(unique(CT.n[CT.design .== d])), "/"), "; extension cells last)")
end
o1 = filter(r -> r.design == "single" && r.process == "O_1", RT); o = filter(r -> r.design == "single" && r.process == "O", RT)
println(io, "one level: O_1 rates equal to O rates in ", count(o1.rate .== o.rate), " of ", nrow(o1), " rows")
println(io, "\n== moments of 10^6 generated errors (empirical / theoretical): a direct draw through GOFLMM.draw_errors!, and the errors of 250 data sets ==")
for r in eachrow(MT)
    @printf(io, "  %-7s mean %+.4f / %.0f   variance %.4f / %.4f   skewness %+.4f / %.4f   kurtosis %.3f / %.3f   range %.2f to %.2f   [%s]\n", r.law, r.mean, r.mean_theory,
        r.variance, r.variance_theory, r.skewness, r.skewness_theory, r.kurtosis, r.kurtosis_theory, r.min, r.max, r.source)
end
foreach(l -> println(io, "  ", l), tail_lines)
write(joinpath(OUT, "summary.txt"), String(take!(io)))
print(read(joinpath(OUT, "summary.txt"), String))
