# Paper 0, data application: screening of the shortlisted data sets (17 Nov 2026). Old normalisation of the
# projected marks (O_SCALE = sigma) with the normalised p-values recomputed from the statistics (columns *_norm).
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric VECLIB_MAXIMUM_THREADS=4 \
#     julia +1.12 -t 4 --project=. scripts/paper0_app_screen.jl <set> [<set> ...]
#
# Sets (SETS below): beginningReaders br1 (random part: intercepts, subject slopes), br2 (previous-RT covariates of the
# documentation, word slope, the documented model), br3 (word slope of reading score, subject curvature, interactions),
# br4 (subject-by-block intercepts, blocks of 25, 50, 100 list positions), br5 (-1000/RT); lexdec lex1 (short fixed part),
# lex2 (documented fixed part, word slope, quadratic frequency), lex3 (the documented sequence, word slope, -1000/RT).
# All sets of the record were run in one call:
#   ... scripts/paper0_app_screen.jl br1 br2 br3 br4 br5 lex1 lex2 lex3     (log logs/paper0_app_screen.log, ~4 min)
# Outputs (data/exp_pro/paper0_app/): screen_<set>_fits.csv, screen_<set>_tests.csv (KS, CvM: old normalisation;
# KS_norm, CvM_norm: normalised marks, recomputed from the statistics), screen_<set>_df.csv, screen_<set>_lrt.csv.
include(joinpath(@__DIR__, "paper0_app_common.jl"))
projection_suffix() in ("RS", "RSN") || error("run with GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric")
mkpath(APP_OUT)

const BR_FIX = "LogRT ~ 1 + trial + rs + len + freq + fam"
const SETS = Dict(
    # beginningReaders, first pass: random part
    "br1" => (:beginningReaders, [
        "M1 intercepts" => @formula(LogRT ~ 1 + trial + rs + len + freq + fam + (1 | Word) + (1 | Subject)),
        "M2 subject trial slope" => @formula(LogRT ~ 1 + trial + rs + len + freq + fam + (1 | Word) + (1 + trial | Subject)),
        "M3 subject slopes trial, len, freq" => @formula(LogRT ~ 1 + trial + rs + len + freq + fam + (1 | Word) + (1 + trial + len + freq | Subject)),
    ], [("M1 intercepts", "M2 subject trial slope", :mix, 2), ("M2 subject trial slope", "M3 subject slopes trial, len, freq", :mix, 3)]),
    # beginningReaders, second pass: previous-RT covariates (the model documented with the data), word slopes
    "br2" => (:beginningReaders, [
        "M3 subject slopes trial, len, freq" => @formula(LogRT ~ 1 + trial + rs + len + freq + fam + (1 | Word) + (1 + trial + len + freq | Subject)),
        "M4 M3 + previous RTs" => @formula(LogRT ~ 1 + trial + rs + len + freq + fam + PC1 + PC2 + PC3 + (1 | Word) + (1 + trial + len + freq | Subject)),
        "M5 M4 + PC1 slope" => @formula(LogRT ~ 1 + trial + rs + len + freq + fam + PC1 + PC2 + PC3 + (1 | Word) + (1 + trial + len + freq + PC1 | Subject)),
        "M6 M5 + word rs slope" => @formula(LogRT ~ 1 + trial + rs + len + freq + fam + PC1 + PC2 + PC3 + (1 + rs | Word) + (1 + trial + len + freq + PC1 | Subject)),
        "D documented" => @formula(LogRT ~ 1 + PC1 + PC2 + PC3 + ReadingScore + OrthLength + OrthLength^2 + LogFrequency + LogFamilySize + (1 | Word) + (1 | Subject) + (0 + LogFrequency | Subject) + (0 + OrthLength | Subject) + (0 + PC1 | Subject)),
        "M2 subject trial slope" => @formula(LogRT ~ 1 + trial + rs + len + freq + fam + (1 | Word) + (1 + trial | Subject)),
        "M2p M2 + previous RTs" => @formula(LogRT ~ 1 + trial + rs + len + freq + fam + PC1 + PC2 + PC3 + (1 | Word) + (1 + trial | Subject)),
        "M1p M1 + previous RTs" => @formula(LogRT ~ 1 + trial + rs + len + freq + fam + PC1 + PC2 + PC3 + (1 | Word) + (1 | Subject)),
    ], [("M3 subject slopes trial, len, freq", "M4 M3 + previous RTs", :chi, 0), ("M4 M3 + previous RTs", "M5 M4 + PC1 slope", :mix, 5),
        ("M5 M4 + PC1 slope", "M6 M5 + word rs slope", :mix, 2), ("M1p M1 + previous RTs", "M2p M2 + previous RTs", :mix, 2),
        ("M2p M2 + previous RTs", "M4 M3 + previous RTs", :chi, 0)]),
    "lex1" => (:lexdec, [
        "L1 intercepts" => @formula(RT ~ 1 + trial + freq + NativeLanguage * len + (1 | Word) + (1 | Subject)),
        "L2 subject trial slope" => @formula(RT ~ 1 + trial + freq + NativeLanguage * len + (1 | Word) + (1 + trial | Subject)),
        "L3 subject trial and length slopes" => @formula(RT ~ 1 + trial + freq + NativeLanguage * len + (1 | Word) + (1 + trial + len | Subject)),
    ], [("L1 intercepts", "L2 subject trial slope", :mix, 2), ("L2 subject trial slope", "L3 subject trial and length slopes", :mix, 3)]),
)

SETS["lex2"] = (:lexdec, [
        "L3 subject trial and length slopes" => @formula(RT ~ 1 + trial + freq + NativeLanguage * len + (1 | Word) + (1 + trial + len | Subject)),
        "L4 L3 + documented fixed part" => @formula(RT ~ 1 + Correct + trial + PrevType * meanWeight + freq + NativeLanguage * len + (1 | Word) + (1 + trial + len | Subject)),
        "L5 L4 + word native-language slope" => @formula(RT ~ 1 + Correct + trial + PrevType * meanWeight + freq + NativeLanguage * len + (1 + NativeLanguage | Word) + (1 + trial + len | Subject)),
        "L6 L4 + quadratic frequency" => @formula(RT ~ 1 + Correct + trial + PrevType * meanWeight + freq + freq^2 + NativeLanguage * len + (1 | Word) + (1 + trial + len | Subject)),
    ], [("L3 subject trial and length slopes", "L4 L3 + documented fixed part", :chi, 0), ("L4 L3 + documented fixed part", "L5 L4 + word native-language slope", :mix, 2),
        ("L4 L3 + documented fixed part", "L6 L4 + quadratic frequency", :chi, 0)])
SETS["br3"] = (:beginningReaders, [
        "M2w M2 + word rs slope" => @formula(LogRT ~ 1 + trial + rs + len + freq + fam + (1 + rs | Word) + (1 + trial | Subject)),
        "M2q M2 + subject trial curvature" => @formula(LogRT ~ 1 + trial + trial^2 + rs + len + freq + fam + (1 | Word) + (1 + trial + trial^2 | Subject)),
        "M2i M2 + rs interactions" => @formula(LogRT ~ 1 + trial + rs * (len + freq + fam) + (1 | Word) + (1 + trial | Subject)),
    ], Tuple{String,String,Symbol,Int}[])

SETS["br4"] = (:beginningReaders, [
        "M2 subject trial slope" => @formula(LogRT ~ 1 + trial + rs + len + freq + fam + (1 | Word) + (1 + trial | Subject)),
        "B50 M2 + subject-block intercepts (50)" => @formula(LogRT ~ 1 + trial + rs + len + freq + fam + (1 | Word) + (1 + trial | Subject) + (1 | block50)),
        "B100 M2 + subject-block intercepts (100)" => @formula(LogRT ~ 1 + trial + rs + len + freq + fam + (1 | Word) + (1 + trial | Subject) + (1 | block100)),
        "B25 M2 + subject-block intercepts (25)" => @formula(LogRT ~ 1 + trial + rs + len + freq + fam + (1 | Word) + (1 + trial | Subject) + (1 | block25)),
        "B1 M1 + subject-block intercepts (50)" => @formula(LogRT ~ 1 + trial + rs + len + freq + fam + (1 | Word) + (1 | Subject) + (1 | block50)),
    ], [("M2 subject trial slope", "B50 M2 + subject-block intercepts (50)", :mix, 1)])

SETS["lex3"] = (:lexdec, [
        "D1 intercepts" => @formula(RT ~ 1 + Correct + trial + PrevType * meanWeight + freq + NativeLanguage * len + (1 | Word) + (1 | Subject)),
        "D2 subject trial slope" => @formula(RT ~ 1 + Correct + trial + PrevType * meanWeight + freq + NativeLanguage * len + (1 | Word) + (1 + trial | Subject)),
        "D3 subject trial and length slopes" => @formula(RT ~ 1 + Correct + trial + PrevType * meanWeight + freq + NativeLanguage * len + (1 | Word) + (1 + trial + len | Subject)),
        "D4 D3 + word native-language slope" => @formula(RT ~ 1 + Correct + trial + PrevType * meanWeight + freq + NativeLanguage * len + (1 + NativeLanguage | Word) + (1 + trial + len | Subject)),
        "D1w D1 + word native-language slope" => @formula(RT ~ 1 + Correct + trial + PrevType * meanWeight + freq + NativeLanguage * len + (1 + NativeLanguage | Word) + (1 | Subject)),
        "S3 D3 on the speed scale" => @formula(speed ~ 1 + Correct + trial + PrevType * meanWeight + freq + NativeLanguage * len + (1 | Word) + (1 + trial + len | Subject)),
        "S4 D4 on the speed scale" => @formula(speed ~ 1 + Correct + trial + PrevType * meanWeight + freq + NativeLanguage * len + (1 + NativeLanguage | Word) + (1 + trial + len | Subject)),
    ], [("D1 intercepts", "D2 subject trial slope", :mix, 2), ("D2 subject trial slope", "D3 subject trial and length slopes", :mix, 3),
        ("D3 subject trial and length slopes", "D4 D3 + word native-language slope", :mix, 2), ("D1 intercepts", "D1w D1 + word native-language slope", :mix, 2),
        ("S3 D3 on the speed scale", "S4 D4 on the speed scale", :mix, 2)])

SETS["br5"] = (:beginningReaders, [
        "V1 intercepts (speed)" => @formula(speed ~ 1 + trial + rs + len + freq + fam + (1 | Word) + (1 | Subject)),
        "V2 subject trial slope (speed)" => @formula(speed ~ 1 + trial + rs + len + freq + fam + (1 | Word) + (1 + trial | Subject)),
        "V3 subject slopes trial, len, freq (speed)" => @formula(speed ~ 1 + trial + rs + len + freq + fam + (1 | Word) + (1 + trial + len + freq | Subject)),
        "V2b V2 + subject-block intercepts (100)" => @formula(speed ~ 1 + trial + rs + len + freq + fam + (1 | Word) + (1 + trial | Subject) + (1 | block100)),
    ], [("V1 intercepts (speed)", "V2 subject trial slope (speed)", :mix, 2), ("V2 subject trial slope (speed)", "V3 subject slopes trial, len, freq (speed)", :mix, 3),
        ("V2 subject trial slope (speed)", "V2b V2 + subject-block intercepts (100)", :mix, 1)])

const CONTRASTS = Dict(:NativeLanguage => EffectsCoding(), :Correct => EffectsCoding(), :PrevType => EffectsCoding())

for set in ARGS
    name, models, lrts = SETS[set]
    df = load_app(name)
    logt("$set: $name n = $(nrow(df))")
    fits = NamedTuple[]; tests = DataFrame[]; dfs = NamedTuple[]
    lls = Dict{String,Float64}(); dofs = Dict{String,Int}()
    for (label, f) in models
        t_fit = @elapsed fm = fit(MixedModel, f, df; REML=false, progress=false, contrasts=CONTRASTS)
        fr, tab, dr, _ = test_fit(set, label, fm)
        push!(fits, merge(fr, (t_fit=t_fit,))); push!(tests, tab); append!(dfs, dr)
        lls[label] = fr.loglik; dofs[label] = fr.dof
        sel(p, w) = tab[(tab.process .== p) .& (tab.weights .== w), :]
        logt(@sprintf("%-40s ll=%.2f dof=%d r=%d d=%.4f leak=%.1e relRy=%.1e (fit %.1f s, test %.1f s)", label, fr.loglik, fr.dof, fr.r, fr.d, fr.leak, fr.rel_Ry, t_fit, fr.t_gof))
        for p in unique(tab.process)
            a = sel(p, "indicator"); b = sel(p, "minp")
            dfp = p == "F" ? "" : string(filter(x -> x.process == p && x.model == label, dr)[1].df)
            logt(@sprintf("    %-12s df=%-6s ind KS %.3f CvM %.3f | minp KS %.3f CvM %.3f | norm: ind CvM %.3f minp CvM %.3f",
                p, dfp, a.KS[1], a.CvM[1], b.KS[1], b.CvM[1], a.CvM_norm[1], b.CvM_norm[1]))
        end
        fm = nothing; GC.gc()
    end
    lrt = DataFrame(set=String[], model0=String[], model1=String[], stat=Float64[], ddof=Int[], ref=String[], p=Float64[])
    for (m0, m1, kind, k) in lrts
        x = 2 * (lls[m1] - lls[m0]); dd = dofs[m1] - dofs[m0]
        p = kind == :mix ? pmix(x, k) : pchisq(x, dd)
        push!(lrt, (set, m0, m1, x, dd, kind == :mix ? "mix chi2_$(k-1)/chi2_$k" : "chi2_$dd", p))
        logt(@sprintf("LRT %s -> %s: %.2f (ddof %d) p = %.3g", m0, m1, x, dd, p))
    end
    CSV.write(joinpath(APP_OUT, "screen_$(set)_fits.csv"), DataFrame(fits))
    CSV.write(joinpath(APP_OUT, "screen_$(set)_tests.csv"), reduce(vcat, tests; cols=:union))
    CSV.write(joinpath(APP_OUT, "screen_$(set)_df.csv"), DataFrame(dfs))
    CSV.write(joinpath(APP_OUT, "screen_$(set)_lrt.csv"), lrt)
end
logt("done")
