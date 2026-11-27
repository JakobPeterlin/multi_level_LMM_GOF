# Paper 0, third pass (17 Nov 2026): checks of the option GOFLMM_OSCALE (normalised primary O-type marks).
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric julia +1.12 --project=. scripts/paper0_norm_check.jl
#
# On replicates of the paper configuration (seeds of `paperRS`, base 20260925; `crossfix` with 20261116), every
# design and hypothesis, n = 250 and 1000 (replicates 1-3), the same data and the same secondary draws evaluated with
# O_SCALE = :sigma and :norm (the replicate seed is set before each evaluation, as in `run_job`):
#   (b) F: statistics and p-values identical; O-type: secondary statistics identical, observed statistics
#       new = old / d (relative error), p-values of every scale, of the min-p rule and of the `adaptive` rule equal
#       to those recomputed by the package's rules from the old statistics with the observed O-type ones divided by d;
#   (c) n = 250, 1000, 4000 (replicates 1, 2): r from the package's pivoted Cholesky factors (GOFLMM.o_rank, relative
#       tolerance O_RANK_RTOL) equals the exact n - rank[X, Z] (thin SVD of the dense [X, Z]); the package's R y
#       against the exact R y; the normalised primary marks have norm sqrt(r).
#   O-only: the same replicates with the F statistics skipped (GOFLMM.SKIP_F) and the Cholesky-type whitener give the
#       same O-type p-values and selected scales as the full run (statistics equal to rounding).
# Check (a) (option off = stored results) is the run `paper0_repro name=paper0_repro_sigma` (see README.md).
# Output: logs/paper0_norm_check.log, data/exp_pro/paper0_norm_check/{check_b,check_c}.csv.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, CSV, Random, LinearAlgebra, Printf, Statistics
using GOFLMMSimulations: build_scenario, replicate_seed, SCALES, DESIGNS, HYPOTHESES, projection_model, process_labels
using GOFLMM: paper_lmm, redraw!

GOFLMMSimulations.projection_suffix(GOFLMMSimulations.PROJECTION[], GOFLMMSimulations.WHITENING[], :sigma) == "RS" ||
    error("run with GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric")
out = datadir("exp_pro", "paper0_norm_check"); mkpath(out)
logio = open(projectdir("logs", "paper0_norm_check.log"), "w")
logp(x...) = (println(x...); println(logio, x...); flush(logio))

const NP = 1000
designs = [DESIGNS; :crossfix]
base(d) = d == :crossfix ? 20261116 : 20260925

"Data, fit and test of one replicate with the normalisation `osc` (the seed is set first, as in run_job)."
function evaluate(d, h, n, r, osc; whitening=:symmetric, skipF=false)
    sc = build_scenario(d, h, n)
    lmd = paper_lmm(sc.levels, n, sc.β, sc.σ; mfit=sc.mfit)
    Random.seed!(replicate_seed(base(d), d, n, r))
    redraw!(lmd, sc.levels)
    fm = GOFLMM.fit(lmd; REML=false, progress=false)
    lmm = projection_model(fm; projection=:P1, whitening)
    GOFLMM.O_SCALE[] = osc
    GOFLMM.SKIP_F[] = skipF
    g = gof(lmm, NP, SCALES; relative=true, processes=false)
    GOFLMM.O_SCALE[] = :sigma
    GOFLMM.SKIP_F[] = false
    return (; fm, lmm, g)
end

"Recompute the p-values of every scale and of both data-driven rules with the package's rules from `stats`."
function repvals(g, stats)
    g2 = deepcopy(g)
    g2.stats .= stats
    GOFLMM.calculate_p_vals!(g2); GOFLMM.adaptive_p_vals!(g2); GOFLMM.minp_p_vals!(g2)
    return g2
end

rows_b = NamedTuple[]
rows_c = NamedTuple[]
for d in designs, h in HYPOTHESES[d], n in (250, 1000), r in 1:3
    a = evaluate(d, h, n, r, :sigma)
    b = evaluate(d, h, n, r, :norm)
    ga, gb = a.g, b.g
    L2 = size(ga.stats, 3)
    dfac = GOFLMM.o_radial_factor(ga)
    rk = GOFLMM.o_rank(a.lmm)
    # (b) statistics
    Fsame = ga.stats[:, :, 1, :] == gb.stats[:, :, 1, :] && ga.p_vals[:, 1, :] == gb.p_vals[:, 1, :] &&
            isequal(ga.p_minp[:, 1], gb.p_minp[:, 1]) && isequal(ga.p_adapt[:, 1], gb.p_adapt[:, 1])
    secsame = ga.stats[:, 2:NP, 2:L2, :] == gb.stats[:, 2:NP, 2:L2, :]
    obs_a = ga.stats[:, 1, 2:L2, :]; obs_b = gb.stats[:, 1, 2:L2, :]
    relerr = maximum(abs.(obs_b .- obs_a ./ dfac) ./ max.(abs.(obs_a ./ dfac), eps()))
    # p-values from the old statistics, observed O-type statistics divided by d
    st = copy(ga.stats); st[:, 1, 2:L2, :] ./= dfac
    gc = repvals(ga, st)
    npv = length(gb.p_vals[:, 2:L2, :]) + 2 * length(gb.p_minp[:, 2:L2])
    ndiff = count(gb.p_vals[:, 2:L2, :] .!= gc.p_vals[:, 2:L2, :]) + count(.!isequal.(gb.p_minp[:, 2:L2], gc.p_minp[:, 2:L2])) +
            count(.!isequal.(gb.p_adapt[:, 2:L2], gc.p_adapt[:, 2:L2]))
    nchanged = count(gb.p_vals[:, 2:L2, :] .!= ga.p_vals[:, 2:L2, :]) + count(.!isequal.(gb.p_minp[:, 2:L2], ga.p_minp[:, 2:L2])) +
               count(.!isequal.(gb.p_adapt[:, 2:L2], ga.p_adapt[:, 2:L2]))
    # O-only evaluation (F statistics skipped, Cholesky-type whitener): O-type statistics and p-values as in the full run
    c = evaluate(d, h, n, r, :norm; whitening=:cholesky, skipF=true)
    gc2 = c.g
    so, sf = gc2.stats[:, 1:NP, 2:L2, :], gb.stats[:, 1:NP, 2:L2, :]
    stat_rel = maximum(abs.(so .- sf) ./ max.(abs.(sf), eps()))      # rounding level (summation order of the SIMD kernels)
    nonly = count(gc2.p_vals[:, 2:L2, :] .!= gb.p_vals[:, 2:L2, :]) +
            count(.!isequal.(gc2.p_minp[:, 2:L2], gb.p_minp[:, 2:L2])) + count(.!isequal.(gc2.p_adapt[:, 2:L2], gb.p_adapt[:, 2:L2])) +
            count(gc2.k_minp[:, 2:L2] .!= gb.k_minp[:, 2:L2]) + count(gc2.k_adapt[:, 2:L2] .!= gb.k_adapt[:, 2:L2])
    # the runner's reconstruction of the sigma p-values from the norm run (column p_sigma of the result files)
    ps = GOFLMMSimulations.sigma_pvalues(gb, GOFLMM.o_radial_factor(gb))
    nsig = count(ps.p_vals .!= ga.p_vals) + count(.!isequal.(ps.p_minp, ga.p_minp)) + count(.!isequal.(ps.p_adapt, ga.p_adapt)) +
           count(ps.k_minp .!= ga.k_minp) + count(ps.k_adapt .!= ga.k_adapt)
    push!(rows_b, (; design=d, hypothesis=h, n, rep=r, d=dfac, r=rk, F_identical=Fsame, secondary_identical=secsame,
        max_relerr_observed=relerr, pvalues=npv, pvalues_differing_from_recomputed=ndiff, pvalues_changed_vs_sigma=nchanged,
        sigma_reconstruction_differing=nsig, oonly_differing=nonly, oonly_stat_relerr=stat_rel))
end
# (c) rank, R y, norm of the normalised marks (n = 250, 1000, 4000; replicates 1 and 2)
for d in designs, h in HYPOTHESES[d], n in (250, 1000, 4000), r in 1:2
    a = evaluate(d, h, n, r, :sigma)
    lmm = a.lmm
    rk = GOFLMM.o_rank(lmm)
    Z = GOFLMM.get_Z(lmm.ran_efs, lmm.col_starts)
    F = svd([lmm.X Z])
    k = count(>(maximum(F.S) * maximum(size(Z)) * eps(Float64)), F.S)
    U = F.U[:, 1:k]
    Ry = lmm.y - U * (U' * lmm.y)
    eO = a.g.plan.eO
    N = Int(lmm.N)
    GOFLMM.O_SCALE[] = :norm
    marks = GOFLMM.o_primary_scale(1 / (lmm.σ * sqrt(N)), lmm, a.g.plan, :gaussian) .* eO .* sqrt(N)   # the primary marks R y / σ̃
    GOFLMM.O_SCALE[] = :sigma
    push!(rows_c, (; design=d, hypothesis=h, n, rep=r, r_package=rk, r_exact=N - k, rank_XZ=k,
        relerr_Ry=norm(eO - Ry) / norm(Ry), norm_marks=norm(marks), sqrt_r=sqrt(rk), d_package=GOFLMM.o_radial_factor(a.g),
        d_exact=norm(Ry) / (lmm.σ * sqrt(N - k)), sv_gap=k < length(F.S) ? F.S[k+1] / F.S[k] : 0.0))
end
B = DataFrame(rows_b); C = DataFrame(rows_c)
CSV.write(joinpath(out, "check_b.csv"), B); CSV.write(joinpath(out, "check_c.csv"), C)

logp("(b) ", nrow(B), " replicates (", length(designs), " designs, all hypotheses, n = 250 and 1000, replicates 1-3), B = 999, six scales:")
logp("    F statistics and p-values (every scale, min-p, adaptive) identical in ", count(B.F_identical), " of ", nrow(B))
logp("    O-type secondary statistics identical in ", count(B.secondary_identical), " of ", nrow(B))
logp(@sprintf("    observed O-type statistics: max relative |new - old/d| = %.2e", maximum(B.max_relerr_observed)))
logp("    O-type p-values (every scale, min-p, adaptive): ", sum(B.pvalues), " in all; differing from those recomputed from old/d: ",
    sum(B.pvalues_differing_from_recomputed), "; changed against sigma: ", sum(B.pvalues_changed_vs_sigma))
logp("    p-values and selected scales of the sigma test reconstructed from the norm run (runner's sigma_pvalues, column p_sigma): ",
    sum(B.sigma_reconstruction_differing), " differ from the sigma run")
logp("    O-only evaluation (F skipped, Cholesky-type whitener) against the full run: O-type p-values and selected scales (every scale, min-p, adaptive) differing: ",
    sum(B.oonly_differing), @sprintf("; O-type statistics equal to max relative difference %.1e (rounding)", maximum(B.oonly_stat_relerr)))
logp(@sprintf("    d over these replicates: %.4f to %.4f", minimum(B.d), maximum(B.d)))
logp("(c) ", nrow(C), " fits (replicates 1 and 2 of every design and hypothesis, n = 250, 1000, 4000):")
logp("    r (package Cholesky ranks) = exact n - rank[X, Z] in ", count(C.r_package .== C.r_exact), " of ", nrow(C))
logp(@sprintf("    max relative |R y (package) - R y (exact)| = %.2e; max | ||marks|| - sqrt(r) | / sqrt(r) = %.2e; max |d_package/d_exact - 1| = %.2e",
    maximum(C.relerr_Ry), maximum(abs.(C.norm_marks .- C.sqrt_r) ./ C.sqrt_r), maximum(abs.(C.d_package ./ C.d_exact .- 1))))
logp(@sprintf("    largest ratio of the first neglected to the last kept singular value of [X, Z]: %.1e", maximum(C.sv_gap)))
for rw in eachrow(C[C.rep .== 1, :])
    logp(@sprintf("    %-8s %-12s n=%5d r=%5d (exact %5d) rank[X,Z]=%4d d=%.4f", rw.design, rw.hypothesis, rw.n, rw.r_package, rw.r_exact, rw.rank_XZ, rw.d_package))
end
close(logio)
