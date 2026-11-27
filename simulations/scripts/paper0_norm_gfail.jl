# Paper 0, third pass (17 Nov 2026): the two constructed null cases of tables/sim-limits.tex, panel (b), with the
# normalised projected marks. A port of simulations1@7a1a405 scripts/gaussian_failure.jl (same cases, seeds, B = 999,
# scales; the helper functions copied from its scripts/exact_lib.jl), which produced the stored
# stored/data/exp_pro/gaussian_failure/rates.csv. Per replicate, on the same data and draws:
#   p_G       the package's Gaussian construction with the normalised primary marks R y / σ̃ (GOFLMM.O_SCALE = :norm);
#   p_G_sigma the same with the old marks R y / σ̂ (reconstructed by GOFLMMSimulations.sigma_pvalues): must reproduce
#             the stored size_G exactly;
#   p_E       the exact rotation test of the companion paper (unchanged by the normalisation, which it is invariant
#             to): must reproduce the stored size_E exactly.
#
#   GOFLMM_PROJECTION=P1 julia +1.12 --project=. scripts/paper0_norm_gfail.jl [reps=2000] [n_p=1000]
#
# Writes data/exp_pro/paper0_norm_gfail/{pvalues.csv, rates.csv, check.txt}.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, CSV, Random, Statistics, LinearAlgebra, SparseArrays, Printf
using GOFLMMSimulations: SCALES, weights_label, sigma_pvalues

PROJECTION[] == :P1 || error("run with GOFLMM_PROJECTION=P1")
kv = Dict(Symbol(k) => v for (k, v) in split.(filter(a -> occursin('=', a), ARGS), '='; limit=2))
const REPS = parse(Int, get(kv, :reps, "2000"))
const NP = parse(Int, get(kv, :n_p, "1000"))
const OUT = datadir("exp_pro", "paper0_norm_gfail")
mkpath(OUT)
fin = [k for k in eachindex(SCALES) if isfinite(SCALES[k])]
labels_w = [weights_label(λ, true) for λ in SCALES]

## helpers, copied from simulations1@7a1a405 scripts/exact_lib.jl
"The random-effect design Z of the fitted model (sparse, N × q) in the package's observation order."
function sparse_Z(lmm)
    N = Int(lmm.N)
    q = Int(lmm.col_starts[end])
    I = Int[]; J = Int[]; V = Float64[]
    for (l, re) in enumerate(lmm.ran_efs)
        k = Int(re.groups.k)
        off = Int(lmm.col_starts[l])
        for i in 1:N
            g = re.groups.refs[i]
            for c in 1:k
                push!(I, i); push!(J, off + (g - 1) * k + c); push!(V, re.Z[c, i])
            end
        end
    end
    return sparse(I, J, V, N, q)
end

"The package's draws ξ₀ of the n_p pseudo-residuals as rows (n_p × N) of one matrix."
function xi0_rows(g)
    ws = g.ws
    N = size(ws.Ξ0, 2)
    Ξ0 = Matrix{Float64}(undef, g.n_p, N)
    for b in 1:g.n_p
        blk, m = fldmod1(b, ws.R)
        Ξ0[b, :] = @view ws.Ξ0[m, :, blk]
    end
    return Ξ0
end

"KS and CvM statistics of all rows of the mark matrix `E` for the process `pr`, with the package's conventions."
function process_statistics(E::Matrix{Float64}, pr)
    n_p, N = size(E)
    perm = pr.perm
    Es = E[:, perm]
    cs = cumsum(Es; dims=2)
    sc = 1 / sqrt(N)
    ks = Vector{Vector{Float64}}(undef, length(pr.smoothers))
    cvm = similar(ks)
    B = similar(Es)
    for (k, sm) in enumerate(pr.smoothers)
        S = sm.S
        if S isa GOFLMM.SigfMat_band
            fill!(B, 0.0)
            GOFLMM.band_part!(B, Es, pr.y, sm.λ)
            W = cs .- Es .+ B
            ks[k] = vec(maximum(abs, W; dims=2)) .* sc
            cvm[k] = vec(sqrt.(sum(abs2, W; dims=2))) .* sc
        elseif S isa GOFLMM.SigfMat_indicator
            ends = S.ends
            if length(ends) == N
                ks[k] = vec(maximum(abs, cs; dims=2)) .* sc
                cvm[k] = vec(sqrt.(sum(abs2, cs; dims=2))) .* sc
            else
                kk = zeros(n_p); ss = zeros(n_p)
                first = 1
                for last in ends
                    @inbounds for m in 1:n_p
                        a = cs[m, last]
                        kk[m] = max(kk[m], abs(a))
                        ss[m] += (last - first + 1) * a * a
                    end
                    first = last + 1
                end
                ks[k] = kk .* sc
                cvm[k] = sqrt.(ss) .* sc
            end
        else
            ks[k] = vec(maximum(abs, cs; dims=2)) .* sc
            cvm[k] = vec(sqrt.(sum(abs2, cs; dims=2))) .* sc
        end
    end
    return ks, cvm
end

mc_pvalue(T) = count(>=(T[1]), T) / length(T)

function minp_rule(Ts)
    n = length(Ts[1])
    M = ones(n)
    best, bestval = 0, Inf
    for (k, T) in enumerate(Ts)
        sv = sort(T)
        for b in 1:n
            p = (n - searchsortedfirst(sv, T[b]) + 1) / n
            M[b] = min(M[b], p)
            b == 1 && p < bestval && (bestval = p; best = k)
        end
    end
    return count(<=(M[1]), M) / n, best
end

## the cases (as in gaussian_failure.jl)
const CASES = Dict(
    :manyfixed => (label="many fixed effects", n=100, groups=20, p=20, slope=false),
    :smallr => (label="small residual dimension", n=150, groups=50, p=2, slope=true),
)

function draw_case(c, rng)
    n, m = c.n, c.groups
    subj = repeat(1:m; inner=n ÷ m)
    X = randn(rng, n, c.p - 1)
    b0 = randn(rng, m)
    y = 1.0 .+ X * ones(c.p - 1) .+ b0[subj] .+ randn(rng, n)
    if c.slope
        b1 = 0.75 .* randn(rng, m)
        y .+= b1[subj] .* X[:, 1]
    end
    df = DataFrame(y=y, subj=string.(subj))
    for j in 1:(c.p - 1)
        df[!, Symbol("x$j")] = X[:, j]
    end
    return df
end

function case_formula(c)
    xs = [Symbol("x$j") for j in 1:(c.p - 1)]
    fixed = isempty(xs) ? :(1) : Expr(:call, :+, 1, xs...)
    re = c.slope ? :((1 + x1 | subj)) : :((1 | subj))
    return eval(:(@formula(y ~ $fixed + $re)))
end

GOFLMM.O_SCALE[] = :norm
rows = DataFrame(case=String[], rep=Int[], process=String[], statistic=String[], weights=String[], p_G=Float64[], p_G_sigma=Float64[],
    p_E=Float64[], d=Float64[], r=Int[], r_package=Int[], singular=Bool[])
for (key, c) in CASES
    f = case_formula(c)
    ws = nothing
    t0 = time()
    for rep in 1:REPS
        rng = MersenneTwister(20261016 + 1000 * rep + (key == :manyfixed ? 1 : 2))
        df = draw_case(c, rng)
        fm = fit(MixedModel, f, df; REML=false, progress=false)
        Random.seed!(20261016 + 1000 * rep + (key == :manyfixed ? 3 : 4))
        g = ws === nothing ? gof(GOFLMM.LMM_P1(fm), NP, SCALES; relative=true, processes=false) : gof(ws, GOFLMM.LMM_P1(fm), SCALES; relative=true)
        ws = g
        lmm = g.lmm
        N = Int(lmm.N); σ = lmm.σ
        r = N - rank(qr([sparse(lmm.X) sparse_Z(lmm)]))
        ps = sigma_pvalues(g, GOFLMM.o_radial_factor(g))            # the old normalisation, same data and draws
        Ξ0 = xi0_rows(g)
        RΞ = GOFLMM.project_O(Ξ0, lmm)
        Ry = vec(GOFLMM.project_O(Matrix(lmm.y'), lmm))
        d = norm(Ry) / (σ * sqrt(r))
        E = (d * sqrt(r)) .* RΞ ./ sqrt.(sum(abs2, RΞ; dims=2))
        E[1, :] = Ry ./ σ
        ks, cv = process_statistics(E, g.procsO)
        for (k, w) in enumerate(labels_w), (s, (T, st)) in enumerate(((ks[k], "KS"), (cv[k], "CvM")))
            push!(rows, (c.label, rep, "O", st, w, g.p_vals[s, 2, k], ps.p_vals[s, 2, k], mc_pvalue(T), d, r, GOFLMM.o_rank(lmm), issingular(fm)))
        end
        for (s, (Ts, st)) in enumerate(((ks, "KS"), (cv, "CvM")))
            push!(rows, (c.label, rep, "O", st, "minp", g.p_minp[s, 2], ps.p_minp[s, 2], minp_rule([Ts[k] for k in fin])[1], d, r, GOFLMM.o_rank(lmm), issingular(fm)))
        end
        rep % 500 == 0 && @printf("%s: %d replicates, %.0f s\n", c.label, rep, time() - t0)
    end
end
CSV.write(joinpath(OUT, "pvalues.csv"), rows)
rates = combine(groupby(rows, [:case, :statistic, :weights]), nrow => :reps,
    :p_G => (p -> mean(p .<= 0.05)) => :size_G, :p_G_sigma => (p -> mean(p .<= 0.05)) => :size_G_sigma, :p_E => (p -> mean(p .<= 0.05)) => :size_E,
    :d => mean => :mean_d, :d => (x -> quantile(x, 0.05)) => :q05_d, :d => (x -> quantile(x, 0.95)) => :q95_d,
    :r => first => :r, :r_package => (x -> all(==(first(x)), x) ? first(x) : -1) => :r_package, :singular => mean => :singular)
CSV.write(joinpath(OUT, "rates.csv"), rates)
stored = CSV.read(projectdir("stored", "data", "exp_pro", "gaussian_failure", "rates.csv"), DataFrame)
j = innerjoin(rates, select(stored, :case, :statistic, :weights, :size_G => :size_G_stored, :size_E => :size_E_stored, :mean_d => :mean_d_stored); on=[:case, :statistic, :weights])
msg = @sprintf("%d cells (2 cases x KS, CvM x indicator, 5 scales, min-p; %d replicates): old-normalisation G identical to stored size_G in %d, exact E identical to stored size_E in %d, mean d identical in %d; r (package) = r (sparse QR) in every replicate: %s\n",
    nrow(j), REPS, count(j.size_G_sigma .== j.size_G_stored), count(j.size_E .== j.size_E_stored), count(isapprox.(j.mean_d, j.mean_d_stored; rtol=1e-12)),
    all(rows.r .== rows.r_package))
write(joinpath(OUT, "check.txt"), msg)
print(msg)
show(filter(r -> r.weights in ("indicator", "minp"), rates); allrows=true, allcols=true, truncate=0); println()
