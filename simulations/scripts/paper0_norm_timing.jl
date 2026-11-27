# Paper 0, third pass (17 Nov 2026): cost of one replicate at the largest n of every design, split between the
# fixed-part process F and the projected (O-type) processes, on one thread (as the workers of the rerun).
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric VECLIB_MAXIMUM_THREADS=1 julia +1.12 -t 1 --project=. scripts/paper0_norm_timing.jl
#
# Per replicate (H0, seeds of the paper configuration): data and ML fit; the package model (LMM_P1 with the
# symmetric root: extract, ZᵀZ factor [O], the factors of V and the symmetric root [F only], H = XᵀV⁻¹X [F only]);
# the test (B = 999, six scales) in total and by stage: draws, first sweep (shared), random-effect solves
# (apply_B! and C: F only; the rest O), second sweep: marks (shared kernel, counted half F), statistics of F and of
# the O-type processes. Output: data/exp_pro/paper0_norm_check/timing_split.csv and logs/paper0_norm_timing.log.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, CSV, Random, LinearAlgebra, Printf, Statistics
using GOFLMMSimulations: build_scenario, replicate_seed, SCALES, projection_model
using GOFLMM: paper_lmm, redraw!

const NP = 1000
out = datadir("exp_pro", "paper0_norm_check"); mkpath(out)
logio = open(projectdir("logs", "paper0_norm_timing.log"), "w")
logp(x...) = (println(x...); println(logio, x...); flush(logio))

"The second sweep of `sweep_processes!`, on one thread, timed by part: marks, F statistics, O-type statistics."
function timed_sweep(g)
    ws, plan, lmm = g.ws, g.plan, g.lmm
    N = Int(lmm.N)
    s = 1 / sqrt(Float64(N))
    GO, YO = ws.MZ, [re.Z for re in lmm.ran_efs]
    procsO = [g.procsO, g.procsO_ls...]
    sc = ws.scratch[1]
    tm = tF = tO = 0.0
    for b in 1:ws.nb
        r0 = (b - 1) * ws.R
        tm += @elapsed begin
            GOFLMM.marks_base!(sc.EF, sc.EO, s, view(ws.Ξ0, :, :, b), plan.w, plan.C, plan.D, r0, plan.UF, plan.VO)
            for (l, re) in enumerate(lmm.ran_efs)
                GOFLMM.marks_level!(sc.EF, sc.EO, s, ws.Ξ1, ws.GB, GO, r0, re.groups.refs, Int(lmm.col_starts[l]), Int(re.groups.k), re.Zλ, YO[l])
            end
        end
        tF += @elapsed GOFLMM.process_block!(g.stats, ws, g.procsF, sc.EF, sc, b, 1)
        tO += @elapsed for (id, pr) in enumerate(procsO)
            GOFLMM.process_block!(g.stats, ws, pr, sc.EO, sc, b, id + 1)
        end
    end
    return (; tm, tF, tO)
end

function one_rep(d, h, n, r, base; prev=nothing)
    sc = build_scenario(d, h, n)
    lmd = paper_lmm(sc.levels, n, sc.β, sc.σ; mfit=sc.mfit)
    Random.seed!(replicate_seed(base, d, n, r))
    t_fit = @elapsed begin
        redraw!(lmd, sc.levels)
        fm = GOFLMM.fit(lmd; REML=false, progress=false)
    end
    t_lmm = @elapsed lmm = projection_model(fm; projection=:P1, whitening=:symmetric)
    # parts of the model construction
    t_extract = @elapsed ex = GOFLMM.extract_LMM(fm)
    X, ran_efs, nest = ex[2], ex[6], ex[7]
    t_A = @elapsed GOFLMM.calculate_A(ran_efs, nest)
    t_BS = @elapsed (cB = GOFLMM.calculate_B(ran_efs, nest); cS = GOFLMM.calculate_S(ran_efs, nest))
    t_root = @elapsed GOFLMM.PrincipalRootFactor(ran_efs)
    t_H = @elapsed GOFLMM.calculate_H(X, ran_efs, cB, cS)
    t_gof = @elapsed g = prev === nothing ? gof(lmm, NP, SCALES; relative=true, processes=false) : gof(prev, lmm, SCALES; relative=true)
    # stages, on the same model and workspace
    ws, plan = g.ws, g.plan
    t_draw = @elapsed GOFLMM.draw_gaussian!(ws.Ξ0, ws.Ξ1, NP)
    t_red = @elapsed GOFLMM.reduce_u!(ws, plan, lmm)
    t_solve = @elapsed GOFLMM.solve_q!(ws, plan, lmm)
    t_applyB = @elapsed GOFLMM.apply_B!(ws.GB, ws.MB, lmm.sqrtV)
    p = size(lmm.X, 2)
    t_C = @elapsed begin
        C = plan.C
        copyto!(C, view(plan.S, :, 1:p))
        mul!(C, ws.GB, plan.WF, 1.0, 1.0)
        GOFLMM.solv!(C, view(plan.tmp, :, 1:p), lmm.H)
    end
    sw = timed_sweep(g)
    t_pv = @elapsed (GOFLMM.calculate_p_vals!(g); GOFLMM.adaptive_p_vals!(g); GOFLMM.minp_p_vals!(g))
    nO = 1 + length(g.procsO_ls)
    # F-only cost: symmetric root, factors of V and H (construction), apply_B! and C, half of the marks, F statistics
    F_only = t_root + t_BS + t_H + t_applyB + t_C + sw.tm / 2 + sw.tF
    stages = t_draw + t_red + t_solve + sw.tm + sw.tF + sw.tO + t_pv
    return (; design=d, hypothesis=h, n, rep=r, nO, t_fit, t_lmm, t_extract, t_A, t_BS, t_root, t_H, t_gof, t_draw, t_red, t_solve,
        t_applyB, t_C, t_marks=sw.tm, t_statsF=sw.tF, t_statsO=sw.tO, t_pvals=t_pv, stages, total=t_fit + t_lmm + t_gof,
        F_only, F_share=F_only / (t_fit + t_lmm + t_gof)), g
end

logp("threads: ", Threads.nthreads(), ", BLAS: ", LinearAlgebra.BLAS.get_num_threads())
# warm-up (compilation)
for d in (:single, :nested, :crossed, :finite, :three, :crossfix)
    one_rep(d, :H0, 250, 1, d == :crossfix ? 20261116 : 20260925)
end
rows = NamedTuple[]
for (d, n) in ((:single, 32000), (:nested, 32000), (:crossed, 32000), (:finite, 32000), (:three, 32000), (:crossfix, 16000))
    base = d == :crossfix ? 20261116 : 20260925
    prev = nothing
    for r in 1:3
        row, g = one_rep(d, :H0, n, r, base; prev)
        prev = g
        r == 1 && continue                     # first replicate at this n allocates the workspace
        push!(rows, row)
        logp(@sprintf("%-8s n=%6d rep %d: total %.2f s = fit %.2f + model %.2f (root %.2f, V factors %.2f, H %.2f, ZᵀZ %.2f) + test %.2f (draws %.2f, sweep1 %.2f, solves %.2f [apply_B %.2f, C %.2f], marks %.2f, stats F %.2f, O-type (%d) %.2f); F-only %.2f (%.0f%%)",
            d, n, r, row.total, row.t_fit, row.t_lmm, row.t_root, row.t_BS, row.t_H, row.t_A, row.t_gof, row.t_draw, row.t_red, row.t_solve,
            row.t_applyB, row.t_C, row.t_marks, row.t_statsF, row.nO, row.t_statsO, row.F_only, 100 * row.F_share))
    end
end
CSV.write(joinpath(out, "timing_split.csv"), DataFrame(rows))
close(logio)
