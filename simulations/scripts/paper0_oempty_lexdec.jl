# Paper 0 (17 Nov 2026), O_∅ pilot: the process O_∅ (code name O0, GOFLMM.O_EMPTY; normalised projected marks ordered
# by X β̂) on the lexdec application, every fit of scripts/paper0_app_main.jl: D1-D3 (log RT, ML and REML), S1-S3
# (-1000/RT, ML), the trimmed refit of D3 and D4 (D3 + by-word slope of native language).
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm julia +1.12 --project=. scripts/paper0_oempty_lexdec.jl
#
# Uses the application's helpers read-only (scripts/paper0_app_common.jl: load_app, test_fit, process_df; the models
# below are copied from scripts/paper0_app_main.jl, which is not run): the same fits, B = 999, Random.seed!(1) before
# every test (so the same draws as the stored tests), exact r passed as GOFLMM.O_RANK. Checks that F, O and the
# factor processes reproduce the stored data/exp_pro/paper0_app/app_tests.csv exactly, and reports for O0 the
# p-values of every scale and rule (package's own), the number of tie blocks of X β̂ and df = rank(R B).
# Output: data/exp_pro/paper0_oempty/lexdec_O0.csv, lexdec_check.txt.
include(joinpath(@__DIR__, "paper0_app_common.jl"))
projection_suffix() == "RSN" || error("run with GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm")
using MixedModels: StatsModels
using .StatsModels: Term, ConstantTerm, FormulaTerm
OUT = datadir("exp_pro", "paper0_oempty"); mkpath(OUT)          # fourth pass (the pilot wrote to paper0_oempty_pilot)

# --- copied from scripts/paper0_app_main.jl (models of the application)
const CONTRASTS = Dict(:NativeLanguage => EffectsCoding(), :Correct => EffectsCoding(), :PrevType => EffectsCoding())
fixedpart(resp) = Term(resp) ~ ConstantTerm(1) + Term(:Correct) + Term(:trial) + Term(:PrevType) * Term(:meanWeight) +
                               Term(:freq) + Term(:NativeLanguage) * Term(:len)
const RANDOM = Dict(
    "1" => @formula(0 ~ (1 | Word) + (1 | Subject)).rhs,
    "2" => @formula(0 ~ (1 | Word) + (1 + trial | Subject)).rhs,
    "3" => @formula(0 ~ (1 | Word) + (1 + trial + len | Subject)).rhs,
    "4" => @formula(0 ~ (1 + NativeLanguage | Word) + (1 + trial + len | Subject)).rhs,
)
formula(resp, k) = (f = fixedpart(resp); FormulaTerm(f.lhs, (f.rhs..., RANDOM[k]...)))
const LABEL = Dict("1" => "random intercepts", "2" => "+ subject trial slope", "3" => "+ subject length slope",
    "4" => "+ word native-language slope")
# ---

df = load_app(:lexdec)
stored = CSV.read(joinpath(APP_OUT, "app_tests.csv"), DataFrame)
GOFLMM.O_EMPTY[] = true
rows = DataFrame[]; checks = String[]
function o0!(set, label, f, data; reml=false)
    fm = fit(MixedModel, f, data; REML=reml, progress=false, contrasts=CONTRASTS)
    fr, tab, dr, (g, ex) = test_fit(set, label, fm; n_p=1000, seed=1, keep=true)
    st = stored[(stored.set .== set) .& (stored.model .== label), :]
    j = innerjoin(tab[:, [:process, :weights, :KS, :CvM]], st[:, [:process, :weights, :KS, :CvM]]; on=[:process, :weights], makeunique=true)
    same = count((j.KS .== j.KS_1) .& (j.CvM .== j.CvM_1))
    push!(checks, @sprintf("%-8s %-28s F, O, factor processes: %d of %d p-value pairs identical to app_tests.csv", set, label, same, nrow(j)))
    J = size(g.p_vals, 2)                                  # O0 is the last column
    J == length(fm.reterms) + 3 || error("no O0 column")
    v = GOFLMM.calculate_yO_l(ex.l1, 0)                   # X β̂ in the package's order (the ordering of O0 and F)
    pdf = process_df(v, ex.U)
    out = DataFrame(set=String[], model=String[], method=String[], weights=String[], KS=Float64[], CvM=Float64[])
    for (k, λ) in enumerate(g.λs)
        push!(out, (set, label, fr.method, weights_label(λ, true), g.p_vals[1, J, k], g.p_vals[2, J, k]))
    end
    push!(out, (set, label, fr.method, "adaptive", g.p_adapt[1, J], g.p_adapt[2, J]))
    push!(out, (set, label, fr.method, "minp", g.p_minp[1, J], g.p_minp[2, J]))
    out.blocks .= pdf.blocks; out.df .= pdf.df; out.r .= ex.r
    push!(rows, out)
    sel(p) = (r = tab[(tab.process .== p) .& (tab.weights .== "minp"), :]; nrow(r) == 1 ? r.CvM[1] : NaN)
    logt(@sprintf("%-8s %-28s O0 CvM min-p %.3f (ind %.3f) | O %.3f  O_Subject %.3f  O_Word %.3f  F %.3f | blocks of X b %d, df %d (r %d)",
        set, label, g.p_minp[2, J], g.p_vals[2, J, 1], sel("O"), sel("O_Subject"), sel("O_Word"), sel("F"), pdf.blocks, pdf.df, ex.r))
    return fm
end
fms = Dict{String,Any}()
for k in ("1", "2", "3")
    fms[k] = o0!("main", "D$k " * LABEL[k], formula(:RT, k), df)
end
for k in ("1", "2", "3")
    o0!("reml", "D$k " * LABEL[k], formula(:RT, k), df; reml=true)
end
for k in ("1", "2", "3")
    o0!("inverse", "S$k " * LABEL[k], formula(:speed, k), df)
end
# trimmed refit of D3 and D4 (as in paper0_app_main.jl)
res3 = residuals(fms["3"]); z3 = (res3 .- mean(res3)) ./ std(res3)
o0!("trimmed", "D3 " * LABEL["3"], formula(:RT, "3"), df[abs.(z3) .< 2, :])
o0!("word slope", "D4 " * LABEL["4"], formula(:RT, "4"), df)
GOFLMM.O_EMPTY[] = false
R = reduce(vcat, rows)
CSV.write(joinpath(OUT, "lexdec_O0.csv"), R)
write(joinpath(OUT, "lexdec_check.txt"), join(checks, "\n") * "\n")
println(join(checks, "\n"))
show(R[R.weights .∈ Ref(("indicator", "minp")), :]; allrows=true); println()
