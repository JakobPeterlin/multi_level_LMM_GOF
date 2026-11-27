# Paper 0, fifth pass (17 Nov 2026, review M2; with computation C1): how the conditional residuals of the lexdec fits D3
# (log RT) and I3 (= S3, -1000/RT) vary along X β̂: per decile of X β̂ the SD, skewness and kurtosis of the standardised
# conditional residuals and their mean with its SE (the quantities the `decile` bootstrap scheme of
# scripts/paper0_review_lexdec_boot.jl keeps; `decile_c` removes the means).
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm julia +1.12 --project=. scripts/paper0_review_lexdec_resid.jl
#
# Output: data/exp_pro/paper0_review/lexdec_resid_deciles.csv.
include(joinpath(@__DIR__, "paper0_app_common.jl"))
include(joinpath(@__DIR__, "paper0_review_common.jl"))
df = load_app(:lexdec)
skw(x) = (m = mean(x); s = std(x; corrected=false); mean((x .- m) .^ 3) / s^3)
krt(x) = (m = mean(x); s = std(x; corrected=false); mean((x .- m) .^ 4) / s^4)
rows = NamedTuple[]
for (mlab, resp, k) in (("D1", :RT, "1"), ("D3", :RT, "3"), ("I3", :speed, "3"))
    fm = fit(MixedModel, formula(resp, k), df; REML=false, progress=false, contrasts=CONTRASTS)
    Xb = fm.X * fm.β; res = response(fm) .- fitted(fm); z = (res .- mean(res)) ./ std(res)
    dec = clamp.(searchsortedlast.(Ref(quantile(Xb, 0.1:0.1:0.9)), Xb) .+ 1, 1, 10)
    for j in 1:10
        zz = z[dec .== j]
        push!(rows, (; model=mlab, decile=j, n=length(zz), mean_Xb=mean(Xb[dec .== j]), mean_z=mean(zz), se_mean_z=std(zz) / sqrt(length(zz)),
            sd=std(zz), skewness=skw(zz), kurtosis=krt(zz)))
    end
    s = filter(r -> r.model == mlab, rows)
    @printf("%s: SD of the standardised residuals by decile of X b %.3f to %.3f (ratio %.2f); skewness %.2f to %.2f; overall skewness %.2f, kurtosis %.2f\n",
        mlab, minimum(r.sd for r in s), maximum(r.sd for r in s), maximum(r.sd for r in s) / minimum(r.sd for r in s),
        minimum(r.skewness for r in s), maximum(r.skewness for r in s), skw(z), krt(z))
    println("   per-decile mean of z (SE): ", join([@sprintf("%.3f (%.3f)", r.mean_z, r.se_mean_z) for r in s], ", "))
end
CSV.write(joinpath(datadir("exp_pro", "paper0_review"), "lexdec_resid_deciles.csv"), DataFrame(rows))
