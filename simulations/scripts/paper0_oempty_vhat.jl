# Paper 0, fourth pass (17 Nov 2026): the non-degeneracy quantity v̂_j of Algorithm 1 for the process O_∅ (ordering
# X β̂) in the lexdec models of tables/app-lexdec-vhat.tex (ML: D1-D3 for log RT, S1-S3 for -1000/RT), computed exactly
# as scripts/paper0_app_vhat.jl does for O and the factor processes (its two functions `wquintic` and `vvar` are copied
# below unchanged; that script is not run, so app_vhat.csv is untouched), with the same empirical check on D3.
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm VECLIB_MAXIMUM_THREADS=4 \
#     julia +1.12 -t 4 --project=. scripts/paper0_oempty_vhat.jl
#
# Outputs (data/exp_pro/paper0_oempty/): lexdec_vhat_O0.csv (set, model, process = O0, weights, lambda, I_n, vhat_KS,
# vhat_CvM), lexdec_vhat_O0_check.csv (D3: theory against the empirical variance of the 999 secondary paths of the test,
# Random.seed!(1), whose O_∅ p-values must equal lexdec_O0.csv).
include(joinpath(@__DIR__, "paper0_app_common.jl"))
projection_suffix() == "RSN" || error("run with GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm")
using MixedModels: StatsModels
using .StatsModels: Term, ConstantTerm, FormulaTerm
OUT = datadir("exp_pro", "paper0_oempty")
const CONTRASTS = Dict(:NativeLanguage => EffectsCoding(), :Correct => EffectsCoding(), :PrevType => EffectsCoding())
df = load_app(:lexdec)
fixedpart(resp) = Term(resp) ~ ConstantTerm(1) + Term(:Correct) + Term(:trial) + Term(:PrevType) * Term(:meanWeight) +
                               Term(:freq) + Term(:NativeLanguage) * Term(:len)
const RANDOM = Dict(
    "1" => @formula(0 ~ (1 | Word) + (1 | Subject)).rhs,
    "2" => @formula(0 ~ (1 | Word) + (1 + trial | Subject)).rhs,
    "3" => @formula(0 ~ (1 | Word) + (1 + trial + len | Subject)).rhs,
)
formula(resp, k) = (f = fixedpart(resp); FormulaTerm(f.lhs, (f.rhs..., RANDOM[k]...)))
const LABEL = Dict("1" => "random intercepts", "2" => "+ subject trial slope", "3" => "+ subject length slope")

# --- copied unchanged from scripts/paper0_app_vhat.jl
"The quintic weight of the paper, sigma_lambda(x); indicator weights for lambda >= INDICATOR_SCALE."
function wquintic(x, λ)
    x <= 0 && return 1.0
    λ >= GOFLMM.INDICATOR_SCALE && return 0.0
    u = λ * x
    u >= 1 && return 0.0
    return 1 - 10u^3 + 15u^4 - 6u^5
end

"""
v_j(t) at every fitted ordering value t = v_i (rows i = 1..n, observation order of `v`) for the absolute scale λ:
(||σ(v_i)||² − ||U'σ(v_i)||²)/n with σ(v_i)_k = w(v_k − v_i).
"""
function vvar(v::AbstractVector, U::AbstractMatrix, λ)
    n = length(v)
    W = [wquintic(v[k] - v[i], λ) for i in 1:n, k in 1:n]     # row i: the weight vector at threshold v_i
    WU = W * U
    return (vec(sum(abs2, W; dims=2)) .- vec(sum(abs2, WU; dims=2))) ./ n
end
# ---

const CS = [Inf, 1.0, 2.0, 10.0, 100.0, 1000.0]
@assert CS == SCALES
o0lex = CSV.read(joinpath(OUT, "lexdec_O0.csv"), DataFrame)
rows = NamedTuple[]; checkrows = NamedTuple[]
for (set, resp, pre) in (("main", :RT, "D"), ("inverse", :speed, "S")), k in ("1", "2", "3")
    label = pre * k * " " * LABEL[k]
    fm = fit(MixedModel, formula(resp, k), df; REML=false, progress=false, contrasts=CONTRASTS)
    ex = exact_projection(fm)
    v = GOFLMM.calculate_yO_l(ex.l1, 0)                   # X β̂ in the package's order: the ordering of O_∅
    vs_sorted = sort(v); I_n = GOFLMM.ordering_interval(vs_sorted)
    vt = Dict{Float64,Vector{Float64}}()
    for c in CS
        λ = GOFLMM.absolute_scale(vs_sorted, c, true)
        t = vvar(v, ex.U, λ); vt[c] = t
        push!(rows, (set=set, model=label, process="O0", weights=weights_label(c, true), lambda=λ, I_n=I_n, vhat_KS=maximum(t), vhat_CvM=mean(t)))
    end
    sub = filter(r -> r.set == set && r.model == label, rows); fin = filter(r -> r.weights != "indicator", sub)
    logt(@sprintf("%-8s %-28s O0 ind: KS %.4f CvM %.4f | min over c: KS %.4f (%s) CvM %.4f (%s)", set, label, sub[1].vhat_KS, sub[1].vhat_CvM,
        minimum(r.vhat_KS for r in fin), fin[argmin([r.vhat_KS for r in fin])].weights, minimum(r.vhat_CvM for r in fin), fin[argmin([r.vhat_CvM for r in fin])].weights))
    if set == "main" && k == "3"                          # the empirical check, as for the other processes
        GOFLMM.O_EMPTY[] = true; GOFLMM.O_RANK[] = ex.r
        tab, g = gof_table(fm; n_p=1000, seed=1)
        GOFLMM.O_RANK[] = 0; GOFLMM.O_EMPTY[] = false
        J = size(g.p_vals, 2)
        ref = o0lex[(o0lex.set .== set) .& (o0lex.model .== label), :]
        pmin = only(ref.CvM[ref.weights .== "minp"])
        g.p_minp[2, J] == pmin || error("the O_∅ test of D3 does not reproduce lexdec_O0.csv")
        pr = g.procsO_ls[end]
        pr.l == 0 || error("the last process is not O_∅")
        perm = sortperm(v)
        isapprox(v[perm], pr.y; rtol=0, atol=1e-12) || error("ordering differs from the package's")
        ends = [i for i in eachindex(pr.y) if i == length(pr.y) || pr.y[i+1] != pr.y[i]]
        for (kk, c) in enumerate(CS)
            Wp = GOFLMM.paths(pr, kk)
            emp = vec(var(Wp[ends, 2:g.n_p]; dims=2, corrected=true))
            th = vt[c][perm][ends]
            push!(checkrows, (set=set, model=label, process="O0", weights=weights_label(c, true), thresholds=length(ends),
                mean_theory=mean(th), mean_empirical=mean(emp), ratio_mean=mean(emp) / mean(th),
                max_theory=maximum(th), max_empirical=maximum(emp), ratio_max=maximum(emp) / maximum(th),
                max_rel_dev=maximum(abs.(emp .- th) ./ th)))
        end
    end
end
CSV.write(joinpath(OUT, "lexdec_vhat_O0.csv"), DataFrame(rows))
ck = DataFrame(checkrows)
CSV.write(joinpath(OUT, "lexdec_vhat_O0_check.csv"), ck)
show(select(ck, :weights, :thresholds, :mean_theory, :ratio_mean, :max_theory, :ratio_max, :max_rel_dev); allrows=true); println()
@printf("O_∅ check over %d columns: ratio of averages %.3f to %.3f; ratio of maxima %.3f to %.3f\n",
    nrow(ck), minimum(ck.ratio_mean), maximum(ck.ratio_mean), minimum(ck.ratio_max), maximum(ck.ratio_max))
