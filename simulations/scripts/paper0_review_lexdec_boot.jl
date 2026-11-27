# Paper 0, fifth pass (17 Nov 2026, review item M2(4), computation C1): parametric-bootstrap null check of the lexdec
# tests. From the fitted model (ML) D1 or D3 (log RT) or I3 (= S3 in the data files; -1000/RT), simulate
#     y* = X β̂ + Z b* + e*,   b* = σ̂ Λ̂ u, u ~ N(0, I) (the fitted random-effect covariance),
# with errors e* (a) `gauss`: σ̂ N(0, 1); (b) `iid`: σ̂ z_k, z_k resampled with replacement from the standardised
# conditional residuals z = (r − mean r)/sd r of the fit (r = y − X β̂ − Z b̂); (c) `decile`: as (b) but resampled within
# the deciles of X β̂ (keeps heteroscedasticity and skewness along the fitted mean, but also the per-decile means of z, i.e.
# any mean misfit along X β̂); (d) `decile_c`: as (c) with z centred within each decile (heteroscedasticity and skewness
# along X β̂ without a mean misfit). Refit the same model (ML, refit!),
# test (Gaussian reference, B = 999, normalised marks with the exact r of the design, symmetric whitener of F,
# GOFLMM.O_EMPTY for O_∅) and record the p-values (CvM and KS, indicator and min-p) of F, O, O_Subject, O_Word, O0
# and the joint min-p over the projected processes (computation C2's rule).
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm VECLIB_MAXIMUM_THREADS=1 \
#     julia +1.12 -t 1 --project=. scripts/paper0_review_lexdec_boot.jl part=k nparts=K [reps=500]
#
# Replicate r of (model, scheme) is done by part 1 + (r - 1) mod K; data seed 20261117·10^6 + 10^4·model + 10^3·scheme + r
# (MersenneTwister), test draws Random.seed!(that + 7). Output: data/exp_pro/paper0_review/boot/part_k.csv.
include(joinpath(@__DIR__, "paper0_app_common.jl"))
include(joinpath(@__DIR__, "paper0_review_common.jl"))
projection_suffix() == "RSN" || error("run with GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm")
kv = Dict(String(a) => String(b) for (a, b) in split.(ARGS, '='))
part = parse(Int, kv["part"]); nparts = parse(Int, kv["nparts"]); REPS = parse(Int, get(kv, "reps", "500"))
OUTB = datadir("exp_pro", "paper0_review", "boot"); mkpath(OUTB)
df = load_app(:lexdec)
MODELS = [(1, "D1", :RT, "1"), (2, "D3", :RT, "3"), (3, "I3", :speed, "3")]
SCHEMES = [(1, "gauss"), (2, "iid"), (3, "decile"), (4, "decile_c")]
# `schemes=4` runs only (d) (added after review: (c) puts the per-decile means of z, i.e. a mean misfit along X β̂, back
# into y*; (d) centres z within each decile first, keeping the decile SD and skewness)
SEL = haskey(kv, "schemes") ? parse.(Int, split(kv["schemes"], ',')) : [1, 2, 3]
rows = NamedTuple[]
GOFLMM.O_EMPTY[] = true
for (mi, mlab, resp, k) in MODELS
    fm = fit(MixedModel, formula(resp, k), df; REML=false, progress=false, contrasts=CONTRASTS)
    ex = exact_projection(fm)
    GOFLMM.O_RANK[] = ex.r                                # the same design in every replicate: the same r
    n = nobs(fm); σ = fm.σ
    Xb = fm.X * fm.β
    res = response(fm) .- fitted(fm)
    z = (res .- mean(res)) ./ std(res)
    dec = clamp.(searchsortedlast.(Ref(quantile(Xb, 0.1:0.1:0.9)), Xb) .+ 1, 1, 10)   # decile of X β̂ (1..10)
    bydec = [findall(==(j), dec) for j in 1:10]
    zc = copy(z)                                          # (d): z centred within its decile of X β̂
    for idx in bydec
        zc[idx] .-= mean(z[idx])
    end
    labels = ["F"; "O"; ["O_" * string(rt.trm.sym) for rt in fm.reterms]; "O0"]
    for (si, sname) in SCHEMES, r in 1:REPS
        si in SEL || continue
        1 + (r - 1) % nparts == part || continue
        seed = 20261117 * 10^6 + 10^4 * mi + 10^3 * si + r
        rng = MersenneTwister(seed)
        zb = zeros(n)
        for rt in fm.reterms                                # Z b*, b* = σ̂ Λ̂ u
            kk = size(rt.z, 1); B = σ .* (Matrix(rt.λ) * randn(rng, kk, length(rt.levels)))
            for i in 1:n, j in 1:kk
                zb[i] += rt.z[j, i] * B[j, rt.refs[i]]
            end
        end
        e = sname == "gauss" ? σ .* randn(rng, n) :
            sname == "iid" ? σ .* z[rand(rng, 1:n, n)] :
            sname == "decile" ? σ .* [z[bydec[dec[i]][rand(rng, 1:length(bydec[dec[i]]))]] for i in 1:n] :
            σ .* [zc[bydec[dec[i]][rand(rng, 1:length(bydec[dec[i]]))]] for i in 1:n]
        ystar = Xb .+ zb .+ e
        m = deepcopy(fm)
        t = @elapsed begin
            refit!(m, ystar; progress=false)
            Random.seed!(seed + 7)
            g = gof(GOFLMMSimulations.projection_model(m), 1000, SCALES; relative=true, processes=false)
        end
        J = size(g.p_vals, 2); J == length(labels) || error("columns")
        jo = joint_minp(g, 2:J; s=2)                        # CvM, projected processes incl. O0, five scales
        for (j, lab) in enumerate(labels)
            push!(rows, (; model=mlab, scheme=sname, rep=r, process=lab, CvM_minp=g.p_minp[2, j], KS_minp=g.p_minp[1, j],
                CvM_ind=g.p_vals[2, j, 1], KS_ind=g.p_vals[1, j, 1], joint=jo, singular=issingular(m), t=t))
        end
    end
    GOFLMM.O_RANK[] = 0
end
CSV.write(joinpath(OUTB, SEL == [1, 2, 3] ? "part_$part.csv" : "part_$(part)_schemes$(join(SEL)).csv"), DataFrame(rows))
println("part $part: ", length(rows), " rows")
