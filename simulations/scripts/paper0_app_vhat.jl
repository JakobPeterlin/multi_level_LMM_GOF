# Paper 0, data application (17 Nov 2026): the non-degeneracy quantity of Algorithm 1 (step 3) and
# Proposition prop:gaussian-O-main (iii) for every projected process of every model of the main table (ML: D1-D3 for
# log RT, S1-S3 for -1000/RT), and a check against the empirical variance of the secondary processes of the test of D3.
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm VECLIB_MAXIMUM_THREADS=4 \
#     julia +1.12 -t 4 --project=. scripts/paper0_app_vhat.jl
#
# Definition (paper0/sections/theory.tex, Proposition prop:gaussian-O-main (iii); model.tex Algorithm 1): for a
# projected process a with fitted ordering values yhat_1, ..., yhat_n and scale column j,
#     v_j(t) = n^{-1} sigma_j(t)' R sigma_j(t),   sigma_j(t) = (sigma_{lambda_j}(yhat_k - t))_{k=1..n},
# the variance of the secondary process of column j at threshold t given the fit (secondary marks R xi, xi ~ N(0, I);
# the package's secondary path is sigma_j(t)' R xi / sqrt(n)). vhat_j is the maximum (KS) or the average (CvM) of
# v_j(t) over the fitted ordering values t = yhat_i, i = 1..n (with multiplicity). The relative scales enter as
# lambda_j = c_j / I_n, I_n the 5%-95% range of the fitted ordering values of the process (GOFLMM.absolute_scale,
# the package's own quantile rule), so that sigma_j(t) has a quintic band of width I_n / c_j above t; the indicator
# column is lambda = infinity. Computed with the exact R (thin SVD basis U of [X, Z]):
#     sigma' R sigma = ||sigma||^2 - ||U' sigma||^2.
# Reported per process and statistic: vhat_j for the indicator column and for c = 1, 2, 10, 100, 1000, and the
# minimum over the five scale columns of the minimum-p rule.
#
# Outputs (data/exp_pro/paper0_app/):
#   app_vhat.csv        set, model, process, weights, lambda (absolute), I_n, vhat_KS (max), vhat_CvM (average)
#   app_vhat_check.csv  D3 (main): per process and column, the theoretical v_j(t) against the empirical variance over
#                       the B = 999 secondary paths of the test (Random.seed!(1), as in app_tests.csv), at the ends of
#                       the tie blocks: ratio of the averages, ratio of the maxima, largest relative deviation
include(joinpath(@__DIR__, "paper0_app_common.jl"))
projection_suffix() == "RSN" || error("run with GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm")
using MixedModels: StatsModels
using .StatsModels: Term, ConstantTerm, FormulaTerm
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

const CS = [Inf, 1.0, 2.0, 10.0, 100.0, 1000.0]               # = SCALES (indicator first, then c)
@assert CS == SCALES
rows = NamedTuple[]
checkrows = NamedTuple[]
for (set, resp, pre) in (("main", :RT, "D"), ("inverse", :speed, "S")), k in ("1", "2", "3")
    label = pre * k * " " * LABEL[k]
    fm = fit(MixedModel, formula(resp, k), df; REML=false, progress=false, contrasts=CONTRASTS)
    ex = exact_projection(fm)
    labs, vs = o_orderings(fm, ex.l1)
    ref = only(eachrow(CSV.read(joinpath(APP_OUT, "app_fits.csv"), DataFrame)[
        (CSV.read(joinpath(APP_OUT, "app_fits.csv"), DataFrame).set .== set) .& (CSV.read(joinpath(APP_OUT, "app_fits.csv"), DataFrame).model .== label), :]))
    isapprox(loglikelihood(fm), ref.loglik; rtol=1e-10) || error("fit differs from app_fits.csv: $label")
    vt = Dict{Tuple{String,Float64},Vector{Float64}}()
    for (lab, v) in zip(labs, vs)
        vs_sorted = sort(v)
        I_n = GOFLMM.ordering_interval(vs_sorted)
        for c in CS
            λ = GOFLMM.absolute_scale(vs_sorted, c, true)
            t = vvar(v, ex.U, λ)
            vt[(lab, c)] = t
            push!(rows, (set=set, model=label, process=lab, weights=weights_label(c, true), lambda=λ, I_n=I_n,
                vhat_KS=maximum(t), vhat_CvM=mean(t)))
        end
    end
    logt(@sprintf("%-8s %-28s r=%d", set, label, ex.r))
    for lab in labs
        sub = filter(r -> r.set == set && r.model == label && r.process == lab, rows)
        fin = filter(r -> r.weights != "indicator", sub)
        logt(@sprintf("    %-10s ind: KS %.4f CvM %.4f | min over c: KS %.4f (%s) CvM %.4f (%s)", lab, sub[1].vhat_KS, sub[1].vhat_CvM,
            minimum(r.vhat_KS for r in fin), fin[argmin([r.vhat_KS for r in fin])].weights,
            minimum(r.vhat_CvM for r in fin), fin[argmin([r.vhat_CvM for r in fin])].weights))
    end
    # empirical check on D3 (main): the secondary paths of the test of app_tests.csv
    if set == "main" && k == "3"
        GOFLMM.O_RANK[] = ex.r
        tab, g = gof_table(fm; n_p=1000, seed=1)
        GOFLMM.O_RANK[] = 0
        old = CSV.read(joinpath(APP_OUT, "app_tests.csv"), DataFrame)
        o = old[(old.set .== set) .& (old.model .== label), :]
        j = innerjoin(tab[:, [:process, :weights, :KS, :CvM]], o[:, [:process, :weights, :KS, :CvM]]; on=[:process, :weights], makeunique=true)
        all(j.KS .== j.KS_1) && all(j.CvM .== j.CvM_1) || error("the test of D3 does not reproduce app_tests.csv")
        for (jj, lab) in enumerate(labs)
            pr = jj == 1 ? g.procsO : g.procsO_ls[jj-1]
            v = vs[jj]
            perm = sortperm(v)                                  # thresholds in sorted order
            isapprox(v[perm], pr.y; rtol=0, atol=1e-12) || error("ordering differs from the package's")
            ends = [i for i in eachindex(pr.y) if i == length(pr.y) || pr.y[i+1] != pr.y[i]]
            for (kk, c) in enumerate(CS)
                Wp = GOFLMM.paths(pr, kk)
                emp = vec(var(Wp[ends, 2:g.n_p]; dims=2, corrected=true))   # 999 secondary paths
                th = vt[(lab, c)][perm][ends]
                push!(checkrows, (set=set, model=label, process=lab, weights=weights_label(c, true), thresholds=length(ends),
                    mean_theory=mean(th), mean_empirical=mean(emp), ratio_mean=mean(emp) / mean(th),
                    max_theory=maximum(th), max_empirical=maximum(emp), ratio_max=maximum(emp) / maximum(th),
                    max_rel_dev=maximum(abs.(emp .- th) ./ th)))
            end
        end
    end
end
vh = DataFrame(rows)
CSV.write(joinpath(APP_OUT, "app_vhat.csv"), vh)
ck = DataFrame(checkrows)
CSV.write(joinpath(APP_OUT, "app_vhat_check.csv"), ck)
show(select(ck, :process, :weights, :mean_theory, :ratio_mean, :max_theory, :ratio_max, :max_rel_dev); allrows=true); println()
@printf("check over %d columns: ratio of averages %.3f to %.3f; ratio of maxima %.3f to %.3f; relative SE of a variance from 999 draws %.3f\n",
    nrow(ck), minimum(ck.ratio_mean), maximum(ck.ratio_mean), minimum(ck.ratio_max), maximum(ck.ratio_max), sqrt(2 / 998))
logt("done")
