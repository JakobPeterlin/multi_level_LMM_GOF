# Paper 0, fifth pass (17 Nov 2026, review M3 and M1; computations C2 and C3) on the lexdec models of the main table
# (D1-D3 log RT, I1-I3 = S1-S3 of the data files, -1000/RT; ML), the REML fits of D1-D3, the trimmed D3 and D4:
#   C2  the joint minimum-p over the projected processes {O, O_Subject, O_Word, O_∅} and the five scales (`joint_minp`,
#       the per-process rule of the package applied to all 20 columns; F outside), on the draws of the stored tests
#       (Random.seed!(1), B = 999, normalised marks with the exact r); also without O_∅ (the three processes of the
#       stored tables);
#   C3  the exact-draw p-values of the companion paper (secondary marks √r Rξ_b/‖Rξ_b‖, primary √r Ry/‖Ry‖, the same
#       ξ_b), per projected process (indicator weights, min-p) and jointly. The Gaussian p-values recomputed from the
#       same mark matrices with the package's conventions must equal the package's (check column).
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm VECLIB_MAXIMUM_THREADS=4 julia +1.12 -t 4 --project=. scripts/paper0_review_lexdec_joint.jl
# (4 threads and 4 Accelerate threads as scripts/paper0_app_main.jl: with 1 thread the fits differ at rounding level and a
# few p-values of D3, I3, trimmed D3 and D4 differ from the stored ones)
#
# Output: data/exp_pro/paper0_review/lexdec_joint_exact.csv, lexdec_joint_check.txt.
include(joinpath(@__DIR__, "paper0_app_common.jl"))
include(joinpath(@__DIR__, "paper0_review_common.jl"))
projection_suffix() == "RSN" || error("run with GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm")
OUTR = datadir("exp_pro", "paper0_review"); mkpath(OUTR)
df = load_app(:lexdec)
stored = CSV.read(joinpath(APP_OUT, "app_tests.csv"), DataFrame)
o0lex = CSV.read(datadir("exp_pro", "paper0_oempty", "lexdec_O0.csv"), DataFrame)
rows = NamedTuple[]; checks = String[]
GOFLMM.O_EMPTY[] = true
function run_model(set, label, f, data; reml=false)
    fm = fit(MixedModel, f, data; REML=reml, progress=false, contrasts=CONTRASTS)
    ex = exact_projection(fm)
    GOFLMM.O_RANK[] = ex.r
    Random.seed!(1)
    # processes=true as gof_table (src/application.jl) in the stored tests: the path-storing kernels reproduce them exactly
    g = gof(GOFLMMSimulations.projection_model(fm), 1000, SCALES; relative=true, processes=true)
    GOFLMM.O_RANK[] = 0
    labels = ["F"; "O"; ["O_" * string(rt.trm.sym) for rt in fm.reterms]; "O0"]
    J = length(labels); size(g.p_vals, 2) == J || error("columns")
    # the package's p-values against the stored tables
    st = stored[(stored.set .== set) .& (stored.model .== label), :]; o0 = o0lex[(o0lex.set .== set) .& (o0lex.model .== label), :]
    nsame = 0; ntot = 0
    for (j, lab) in enumerate(labels), (s, stat) in enumerate(("KS", "CvM"))
        ref = lab == "O0" ? o0 : st[st.process .== lab, :]
        for (k, w) in enumerate(weights_label.(SCALES, true))
            ntot += 1; nsame += g.p_vals[s, j, k] == only(ref[ref.weights .== w, stat])
        end
        ntot += 1; nsame += g.p_minp[s, j] == only(ref[ref.weights .== "minp", stat])
    end
    # single-process joint rule = package's min-p (consistency of joint_minp)
    cons = all(joint_minp(g, [j]; s=2) == g.p_minp[2, j] && joint_minp(g, [j]; s=1) == g.p_minp[1, j] for j in 1:J)
    # exact draw: mark matrices with the package's projection
    lmm = g.lmm; r = ex.r
    RX = GOFLMM.project_O(xi0_rows(g), lmm)
    eO = g.plan.eO                                        # R ê = R y, the package's primary O-type marks before scaling
    prim = sqrt(r) .* eO ./ norm(eO)
    EG = copy(RX); EG[1, :] = prim
    EE = sqrt(r) .* RX ./ sqrt.(sum(abs2, RX; dims=2)); EE[1, :] = prim
    procs = [g.procsO; g.procsO_ls]
    fin = findall(λ -> isfinite(λ), SCALES)
    ngs = 0; ngt = 0
    for (jj, pr) in enumerate(procs)
        kG, cG = process_statistics(EG, pr); kE, cE = process_statistics(EE, pr)
        j = jj + 1
        for (s, TG, TE) in ((1, kG, kE), (2, cG, cE))
            pg = [mc_pvalue(TG[k]) for k in eachindex(SCALES)]
            ngt += length(pg) + 1
            ngs += count(pg .== g.p_vals[s, j, :]) + (minp_cols([TG[k] for k in fin]) == g.p_minp[s, j])
            push!(rows, (; set, model=label, process=labels[j], statistic=s == 1 ? "KS" : "CvM",
                gauss_ind=g.p_vals[s, j, 1], gauss_minp=g.p_minp[s, j], exact_ind=mc_pvalue(TE[1]), exact_minp=minp_cols([TE[k] for k in fin])))
        end
    end
    for (s, stat) in ((1, "KS"), (2, "CvM"))
        for (lab, js) in (("joint", 2:J), ("joint_without_O0", 2:(J-1)))
            jsE = Vector{Float64}[]
            for jj in js
                kE, cE = process_statistics(EE, procs[jj-1])
                append!(jsE, [s == 1 ? kE[k] : cE[k] for k in fin])
            end
            push!(rows, (; set, model=label, process=lab, statistic=stat, gauss_ind=NaN, gauss_minp=joint_minp(g, js; s), exact_ind=NaN,
                exact_minp=minp_cols(jsE)))
        end
    end
    push!(checks, @sprintf("%-10s %-32s stored p-values reproduced %d/%d; joint rule on one process = package min-p: %s; Gaussian p-values recomputed from the mark matrices = package's %d/%d; r=%d",
        set, label, nsame, ntot, cons, ngs, ngt, r))
    logt(checks[end])
end
for k in ("1", "2", "3")
    run_model("main", "D$k " * LABEL[k], formula(:RT, k), df)
end
for k in ("1", "2", "3")
    run_model("reml", "D$k " * LABEL[k], formula(:RT, k), df; reml=true)
end
for k in ("1", "2", "3")
    run_model("inverse", "S$k " * LABEL[k], formula(:speed, k), df)
end
fm3 = fit(MixedModel, formula(:RT, "3"), df; REML=false, progress=false, contrasts=CONTRASTS)
res3 = residuals(fm3); z3 = (res3 .- mean(res3)) ./ std(res3)
run_model("trimmed", "D3 " * LABEL["3"], formula(:RT, "3"), df[abs.(z3) .< 2, :])
run_model("word slope", "D4 " * LABEL["4"], formula(:RT, "4"), df)
GOFLMM.O_EMPTY[] = false
R = DataFrame(rows)
CSV.write(joinpath(OUTR, "lexdec_joint_exact.csv"), R)
write(joinpath(OUTR, "lexdec_joint_check.txt"), join(checks, "\n") * "\n")
show(R[R.statistic .== "CvM", [:set, :model, :process, :gauss_minp, :exact_minp]]; allrows=true); println()
