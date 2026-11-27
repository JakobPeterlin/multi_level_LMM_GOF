# Paper 0, fifth pass (17 Nov 2026, review m17; computation C4): RESET and the targeted likelihood-ratio test for the
# x₁x₂ alternative, on the data sets of the x₁x₂ runs (data/sims/paper0_oempty_pilot_x1x2RSN: hypothesis :x1x2, seeds of
# `paper` / `paper0_fixed`), replicates 1-2000, the six designs, n = 1000 and 4000. As in the benchmark (simulations1
# scripts/extraA_lib.jl, run_comparator_job): the fitted model (that of H0) by ML; RESET adds the squares and cubes of
# the centred fixed-part fitted values X β̂ of that fit (χ²₂); the LRT adds the omitted x₁x₂ (χ²₁).
#
#   julia +1.12 -t 1 --project=. scripts/paper0_review_x1x2_reset.jl part=k nparts=K
#
# Output: data/exp_pro/paper0_review/x1x2_reset/part_k.csv (design, n, rep, p_reset, p_lrt, ll0).
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, CSV, Random, Statistics
using GOFLMMSimulations: build_scenario, replicate_seed
using GOFLMM: paper_lmm, redraw!
using MixedModels: Distributions, StatsModels
using .StatsModels: term, FormulaTerm
kv = Dict(String(a) => String(b) for (a, b) in split.(ARGS, '='))
part = parse(Int, kv["part"]); nparts = parse(Int, kv["nparts"]); REPS = parse(Int, get(kv, "reps", "2000"))
OUTX = datadir("exp_pro", "paper0_review", "x1x2_reset"); mkpath(OUTX)
rows = NamedTuple[]
for d in (:single, :nested, :crossed, :finite, :three, :crossfix), n in (1000, 4000)
    base = d == :crossfix ? 20261116 : 20260925
    sc = build_scenario(d, :x1x2, n)
    lmd = paper_lmm(sc.levels, n, sc.β, sc.σ; mfit=sc.mfit)
    for r in 1:REPS
        1 + (r - 1) % nparts == part || continue
        Random.seed!(replicate_seed(base, d, n, r))
        redraw!(lmd, sc.levels)
        try
            df = GOFLMM.lmm_to_df(lmd)
            f = GOFLMM.lmm_to_formula(lmd)
            m0 = fit(MixedModel, f, df; REML=false, progress=false)          # = GOFLMM.fit(lmd): the fit of the runs
            η = modelmatrix(m0) * coef(m0); η .-= mean(η)
            df.eta2 = η .^ 2; df.eta3 = η .^ 3; df.x12 = lmd.X[:, 5]
            rhs = f.rhs isa Tuple ? f.rhs : (f.rhs,)
            mr = fit(MixedModel, FormulaTerm(f.lhs, (rhs..., term(:eta2), term(:eta3))), df; REML=false, progress=false)
            mf = fit(MixedModel, FormulaTerm(f.lhs, (rhs..., term(:x12))), df; REML=false, progress=false)
            Tr = max(2 * (loglikelihood(mr) - loglikelihood(m0)), 0.0); Tl = max(2 * (loglikelihood(mf) - loglikelihood(m0)), 0.0)
            push!(rows, (; design=String(d), n, rep=r, p_reset=Distributions.ccdf(Distributions.Chisq(2), Tr),
                p_lrt=Distributions.ccdf(Distributions.Chisq(1), Tl), ll0=loglikelihood(m0), status="ok"))
        catch err
            push!(rows, (; design=String(d), n, rep=r, p_reset=NaN, p_lrt=NaN, ll0=NaN, status=first(sprint(showerror, err), 200)))
        end
    end
end
CSV.write(joinpath(OUTX, "part_$part.csv"), DataFrame(rows))
println("part $part: ", length(rows), " rows")
