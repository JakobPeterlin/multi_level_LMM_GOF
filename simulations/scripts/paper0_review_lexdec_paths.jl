# Paper 0, fifth pass (17 Nov 2026, review M2(3)): the paths of F and O_∅ for the lexdec fit D3 (log RT, ML), the two
# processes with the same ordering X β̂, at the CvM scale selected by the minimum-p rule of each (F: c = 2, O_∅: c = 1
# in the stored tests), each with the pointwise 2.5% and 97.5% quantiles of its 999 secondary paths; data of the
# supplement figure figures/app-lexdec-paths-F-O0.pdf (scripts/paper0_app_displays.jl).
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm VECLIB_MAXIMUM_THREADS=4 julia +1.12 -t 4 --project=. scripts/paper0_review_lexdec_paths.jl
# (4 threads and 4 Accelerate threads as scripts/paper0_app_main.jl, so that the fit and the p-values are the stored ones)
#
# The test is the stored one (Random.seed!(1), B = 999, processes=true, normalised marks with the exact r, O_EMPTY on):
# the script checks that the CvM p-values of F and O_∅ (every scale and min-p) equal data/exp_pro/paper0_app/app_tests.csv
# and data/exp_pro/paper0_oempty/lexdec_O0.csv, and that the CvM statistic (√ of the sum over the observations of the
# squared path) recomputed from the stored paths equals the package's.
# Output: data/exp_pro/paper0_review/lexdec_paths_F_O0.csv (per process: the ordering value t at the end of every tie
# block of X β̂, the primary path, the pointwise 2.5% / 97.5% quantiles of the secondary paths), lexdec_paths_check.txt
# (checks and the numbers for the text).
include(joinpath(@__DIR__, "paper0_app_common.jl"))
include(joinpath(@__DIR__, "paper0_review_common.jl"))
projection_suffix() == "RSN" || error("run with GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm")
Threads.nthreads() == 4 || error("run with julia -t 4 (and VECLIB_MAXIMUM_THREADS=4)")
OUTR = datadir("exp_pro", "paper0_review"); mkpath(OUTR)
df = load_app(:lexdec)
stored = CSV.read(joinpath(APP_OUT, "app_tests.csv"), DataFrame)
o0lex = CSV.read(datadir("exp_pro", "paper0_oempty", "lexdec_O0.csv"), DataFrame)
label = "D3 " * LABEL["3"]
fm = fit(MixedModel, formula(:RT, "3"), df; REML=false, progress=false, contrasts=CONTRASTS)
ex = exact_projection(fm)
GOFLMM.O_EMPTY[] = true
GOFLMM.O_RANK[] = ex.r
Random.seed!(1)
g = gof(GOFLMMSimulations.projection_model(fm), 1000, SCALES; relative=true, processes=true)
GOFLMM.O_RANK[] = 0
GOFLMM.O_EMPTY[] = false
labels = ["F"; "O"; ["O_" * string(rt.trm.sym) for rt in fm.reterms]; "O0"]
J = length(labels); size(g.p_vals, 2) == J || error("columns")
wl = weights_label.(SCALES, true)
lines = String[]
note(s) = (push!(lines, s); println(s))
note("D3 ($label), ML, n = $(nobs(fm)), r = $(ex.r); B = 999, Random.seed!(1), threads $(Threads.nthreads())")
# stored p-values (CvM and KS, every scale and min-p) of F and O_∅
st = stored[(stored.set .== "main") .& (stored.model .== label), :]; o0 = o0lex[(o0lex.set .== "main") .& (o0lex.model .== label), :]
for (j, ref) in ((1, st[st.process .== "F", :]), (J, o0))
    same = all(g.p_vals[s, j, k] == only(ref[ref.weights .== wl[k], stat]) for (s, stat) in ((1, "KS"), (2, "CvM")) for k in eachindex(SCALES)) &&
           all(g.p_minp[s, j] == only(ref[ref.weights .== "minp", stat]) for (s, stat) in ((1, "KS"), (2, "CvM")))
    note(@sprintf("%s: stored p-values reproduced (every scale, min-p, KS and CvM): %s", labels[j], same))
    same || error("p-values differ from the stored ones")
end
rows = DataFrame[]
qs(x) = quantile(x, [0.025, 0.975])
for (j, pr, name) in ((1, g.procsF, "F"), (J, g.procsO_ls[end], "O0"))
    k = g.k_minp[2, j]
    W = GOFLMM.paths(pr, k)                                # N × 1000 (column 1 the observed process), observations in the order of t
    size(W, 2) == g.n_p == 1000 || error("paths: ", size(W))
    stat = sqrt.(vec(sum(abs2, W; dims=1)))                 # CvM statistic of every path
    isapprox(stat[1], g.stats[2, 1, j, k]; rtol=1e-10) && isapprox(stat, g.stats[2, 1:g.n_p, j, k]; rtol=1e-10) || error("CvM check failed")
    v = pr.y
    ends = [i for i in eachindex(v) if i == length(v) || v[i+1] != v[i]]
    Q = reduce(hcat, [qs(view(W, i, 2:size(W, 2))) for i in ends])
    d = DataFrame(process=name, scale=wl[k], t=v[ends], primary=W[ends, 1], lo=Q[1, :], hi=Q[2, :], nobs=diff([0; ends]))
    push!(rows, d)
    # numbers for the text: where the primary path is outside its band (by observation, i.e. weighted by block size)
    out = (d.primary .> d.hi) .| (d.primary .< d.lo)
    sd = vec(std(view(W, ends, 2:size(W, 2)); dims=2))
    z = d.primary ./ sd
    note(@sprintf("%s at %s (min-p choice for CvM): CvM p at this scale %.3f, min-p %.3f; observed CvM %.2f, secondary CvM median %.2f, 95%% point %.2f",
        name, wl[k], g.p_vals[2, j, k], g.p_minp[2, j], stat[1], median(stat[2:end]), quantile(stat[2:end], 0.95)))
    note(@sprintf("  primary outside the pointwise 2.5/97.5%% band at %d of %d observations (%.1f%%), %d of %d tie blocks",
        sum(d.nobs[out]), sum(d.nobs), 100 * sum(d.nobs[out]) / sum(d.nobs), count(out), nrow(d)))
    # the runs of consecutive blocks outside the band
    runs = Tuple{Int,Int}[]; i = 1
    while i <= nrow(d)
        if out[i]
            a = i; while i < nrow(d) && out[i+1]; i += 1; end; push!(runs, (a, i))
        end
        i += 1
    end
    big = sort(runs; by=r -> -sum(d.nobs[r[1]:r[2]]))
    for (a, b) in big[1:min(6, length(big))]
        note(@sprintf("  run t = %.3f to %.3f (%d obs., quantiles %.2f to %.2f of X b), sign %s, max |path / pointwise SD| %.2f",
            d.t[a], d.t[b], sum(d.nobs[a:b]), (cumsum(d.nobs)[a] - d.nobs[a] + 1) / sum(d.nobs), cumsum(d.nobs)[b] / sum(d.nobs),
            d.primary[a] > 0 ? "+" : "-", maximum(abs, z[a:b])))
    end
    im = argmax(abs.(z))
    note(@sprintf("  max |primary / pointwise SD| %.2f at t = %.3f (quantile %.2f of X b); max |primary| %.3f at t = %.3f; band half-width (hi-lo)/2 median %.3f",
        abs(z[im]), d.t[im], cumsum(d.nobs)[im] / sum(d.nobs), maximum(abs, d.primary), d.t[argmax(abs.(d.primary))], median((d.hi .- d.lo) ./ 2)))
    note(@sprintf("  mean of (primary / pointwise SD)^2 over observations %.3f (secondary paths: median %.3f)",
        sum(d.nobs .* z .^ 2) / sum(d.nobs), median([sum(d.nobs .* (W[ends, b] ./ sd) .^ 2) / sum(d.nobs) for b in 2:size(W, 2)])))
end
# the two primaries on a common footing
dF, dO = rows
dF.t == dO.t || error("orderings differ")
zF = dF.primary ./ ((dF.hi .- dF.lo) ./ 2); zO = dO.primary ./ ((dO.hi .- dO.lo) ./ 2)
note(@sprintf("F and O0: correlation of the primary paths over the blocks %.3f (weighted by block size %.3f); of primary / band half-width %.3f",
    cor(dF.primary, dO.primary), cor(dF.primary .* sqrt.(dF.nobs), dO.primary .* sqrt.(dO.nobs)), cor(zF, zO)))
# the same two processes at the other's scale (for context)
for (j, name) in ((1, "F"), (J, "O0"))
    note(name * " CvM p by scale: " * join([@sprintf("%s %.3f", wl[k], g.p_vals[2, j, k]) for k in eachindex(SCALES)], ", ") *
         @sprintf("; min-p %.3f (scale %s)", g.p_minp[2, j], wl[g.k_minp[2, j]]))
end
note(@sprintf("range of X b: %.3f to %.3f; quartiles %.3f, %.3f, %.3f", minimum(dF.t), maximum(dF.t),
    quantile(g.procsF.y, 0.25), quantile(g.procsF.y, 0.5), quantile(g.procsF.y, 0.75)))
CSV.write(joinpath(OUTR, "lexdec_paths_F_O0.csv"), reduce(vcat, rows))
write(joinpath(OUTR, "lexdec_paths_check.txt"), join(lines, "\n") * "\n")
