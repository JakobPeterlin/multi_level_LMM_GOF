# Paper 0, seventh pass (18 Nov 2026): a diagnostic for the excess of O and O_l under unequal error variances found by
# scripts/paper0_nongauss_runs.jl (not a test of the paper; no display uses it).
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm VECLIB_MAXIMUM_THREADS=1 julia +1.12 -t 1 --project=. scripts/paper0_nongauss_mechanism.jl [reps=200]
#
# For the data sets of replicates 1-`reps` of the non-Gaussian runs (same seeds; laws gauss and hetero; designs single,
# crossed, finite; n = 1000, 4000; ML fit) it computes the smooth functional
#     T(g) = sum_i (R y)_i (g_i - mean g)^2 / (sigma~ sqrt(n)),   sigma~ = ||R y|| / sqrt(r),
# of the projected residual R y (R = I - [X, Z][X, Z]^+ from a pivoted QR of the dense [X, Z], r its rank deficit) for
# two orderings g: the fitted values X b^ + Z u^ (the ordering of O) and the fitted fixed part X b^ (the ordering of
# O_∅ and F). R y is orthogonal to both orderings themselves (sum_i (R y)_i g_i = 0; column `max_cos` checks it), so
# T measures a dependence between the projected residuals and a nonlinear function of the ordering: with errors of
# equal variance R y and the fitted values are uncorrelated and T has mean 0 up to the estimation of the covariance
# parameters; with unequal variances Cov(R y, (I - R) y) = R S^2 (I - R) is not 0.
# Output: data/exp_pro/paper0_nongauss/mechanism.csv (design, n, law, ordering, reps, mean, se, sd, mean_over_sd, max_cos).
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, MixedModels, Random, Statistics, LinearAlgebra, Printf, DataFrames, CSV
using GOFLMMSimulations: build_scenario, replicate_seed
using GOFLMM: paper_lmm, redraw!

kv = Dict(String(a) => String(b) for (a, b) in split.(ARGS, '='))
reps = parse(Int, get(kv, "reps", "200"))
rows = NamedTuple[]
for d in (:single, :crossed, :finite), n in (1000, 4000), law in (:gauss, :hetero)
    GOFLMM.ERROR_LAW[] = law
    sc = build_scenario(d, :H0, n)
    lmd = paper_lmm(sc.levels, n, sc.β, sc.σ; mfit=sc.mfit)
    T = Dict("fitted values (O)" => Float64[], "fixed part (O_0, F)" => Float64[]); mc = 0.0
    for r in 1:reps
        Random.seed!(replicate_seed(20260925, d, n, r))
        redraw!(lmd, sc.levels)
        fm = GOFLMM.fit(lmd; REML=false, progress=false)
        cols = [lmd.X[:, 1:3]]                                  # dense [X, Z] of the fitted model
        for re in lmd.ran_efs
            refs = re.groups.refs; k = size(re.Z, 1); m = Int(re.n)
            Zl = zeros(n, k * m)
            for i in 1:n, c in 1:k
                Zl[i, (refs[i] - 1) * k + c] = re.Z[c, i]
            end
            push!(cols, Zl)
        end
        F = qr(reduce(hcat, cols), ColumnNorm())
        dg = abs.(diag(F.R)); rk = count(>(1e-10 * dg[1]), dg)
        Q = Matrix(F.Q)[:, 1:rk]
        Ry = lmd.y .- Q * (Q' * lmd.y)
        st = norm(Ry) / sqrt(n - rk)
        yh = fitted(fm); xb = lmd.X[:, 1:3] * fixef(fm)
        push!(T["fitted values (O)"], dot(Ry, (yh .- mean(yh)) .^ 2) / (st * sqrt(n)))
        push!(T["fixed part (O_0, F)"], dot(Ry, (xb .- mean(xb)) .^ 2) / (st * sqrt(n)))
        mc = max(mc, abs(dot(Ry, yh)) / (norm(Ry) * norm(yh)), abs(dot(Ry, xb)) / (norm(Ry) * norm(xb)))
    end
    for (ordering, t) in sort(collect(T); by=first, rev=true)
        push!(rows, (; design=d, n, law, ordering, reps, mean=mean(t), se=std(t) / sqrt(reps), sd=std(t), mean_over_sd=mean(t) / std(t), max_cos=mc))
        @printf("%-8s n = %4d %-6s %-20s mean %+.4f (SE %.4f), SD %.4f, mean/SD %+.3f\n", d, n, law, ordering, mean(t), std(t) / sqrt(reps), std(t), mean(t) / std(t))
    end
end
GOFLMM.ERROR_LAW[] = :gauss
out = datadir("exp_pro", "paper0_nongauss", "mechanism.csv")
CSV.write(out, DataFrame(rows))
println("wrote ", out, "; largest |cos(R y, ordering)| ", maximum(r.max_cos for r in rows))
