using Statistics, LinearAlgebra, Plots, StatsPlots, DataFrames, CSV, Random, MixedModels

##

Random.seed!(100)

arg1 = (50, 10, 1.0, 1.0, 0.0, true, false)
arg2 = (50, 10, 1.0, 1.0, 0.0, true, false)
arg3 = (50, 10, 0.0, 1.0, 4.0, false, false)
arg4 = (50, 10, 0.0, 1.0, 4.0, false, true)

n_perm = 3


lm = GOFLMM.thesis1(arg1...)
fm = GOFLMM.fit(lm)

lm2 = GOFLMM.thesis1(arg2...)
fm2 = GOFLMM.fit(lm2)

sum(residuals(fm) .^ 2) / sum(residuals(fm2) .^ 2)



pl1 = scatter(predict(fm), residuals(fm), color=:black, legend=false)
xaxis!(pl1, "Fitted")
yaxis!(pl1, "Residuals")
savefig(pl1, "example0.pdf")

##


gf = GOFLMM.gof(lm, 10^3, 2.0)
pl2 = GOFLMM.plot_procs(gf.procsF)

savefig(pl2, "example0_procs.pdf")
pl_0 = plot(pl1, pl2, size=(700, 300))
savefig(pl_0, "example0_both.pdf")


##
ps = GOFLMM.repeat_simulations(n_perm, 10^3, 2.0,
    GOFLMM.thesis1, arg1)

println(count(ps.p_vals_KS[:, 1] .< 0.05))






##

Random.seed!(1100)


lm3 = GOFLMM.thesis1(arg3...)
fm3 = GOFLMM.fit(lm3)

lm4 = GOFLMM.thesis1(arg4...)
fm4 = GOFLMM.fit(lm4)

pl1_3 = scatter(predict(fm), residuals(fm), color=:black, legend=false)
xaxis!(pl1_3, "Fitted")
yaxis!(pl1_3, "Residuals")
savefig(pl1_3, "example0_random.pdf")

gf3 = GOFLMM.gof(lm3, 10^3, 1.0)
pl2_3 = GOFLMM.plot_procs(gf3.procsO_ls[1])
savefig(pl2_3, "example0_random_procs.pdf")
pl_0_random = plot(pl1_3, pl2_3, size=(700, 300))
savefig(pl_0_random, "example_0_random_both.pdf")
##

ps3 = GOFLMM.repeat_simulations(n_perm, 10^3, 1.0,
    GOFLMM.thesis1, arg3)
println(count(ps3.p_vals_SS[:, 3] .< 0.05))


## 
## 
##


function sim_outro(n_reps, n_max)
    times_df = DataFrame(n=[], f_min=[], f_med=[], f_max=[], g_min=[], g_med=[], g_max=[])

    for n in 10:10:n_max
        println(n)
        ts_f = zeros(n_reps)
        ts_g = zeros(n_reps)

        for i in 1:n_reps
            lmm = GOFLMM.rok(n, 10, 1.0, 1 / 2, 1.5, true, true)
            df_i = GOFLMM.lmm_to_df(lmm)
            formula = GOFLMM.lmm_to_formula(lmm)
            ts_f[i] = @elapsed fm = MixedModels.fit(MixedModels.MixedModel, formula, df_i)
            ts_g[i] = @elapsed gf = GOFLMM.gof(fm, 10^3, 10.0^40)
        end

        push!(times_df, [n, minimum(ts_f), median(ts_f), maximum(ts_f), minimum(ts_g), median(ts_g), maximum(ts_g)])
    end

    return times_df
end



@time times_df = sim_outro(10^3, 200)
CSV.write("times_df.csv", times_df)

##

df1 = times_df
df2 = CSV.read("simulations/times_df_R.csv", DataFrame)[:, 2:end]

df_t = df1[:, 1:4]
rename!(df_t, [:n, :min, :med, :max])
df_t[!, :Function] .= "fit"
dfs = deepcopy(df_t)
df_t = df1[:, [1, 5, 6, 7]]
rename!(df_t, [:n, :min, :med, :max])
df_t[!, :Function] .= "gof"
dfs = vcat(dfs, df_t)

df_t = df2[:, 1:4]
rename!(df_t, [:n, :min, :med, :max])
df_t[!, :Function] .= "lme"
dfs = vcat(dfs, df_t)

df_t = df2[:, [1, 5, 6, 7]]
rename!(df_t, [:n, :min, :med, :max])
df_t[!, :Function] .= "lmer"
dfs = vcat(dfs, df_t)


CSV.write("times.csv", dfs)


##




ss_sim = function (arg)
    lm = GOFLMM.thesis1(arg...)
    fm = GOFLMM.fit(lm)
    return sum(residuals(fm) .^ 2)
end





##


## 

# Appendix

Random.seed!(100)


sim1 = GOFLMM.example1(100, 10, 1.0, 1 / 2, 1.5, true, true)
lmm = GOFLMM.fit(sim1)
gof = GOFLMM.gof(lmm, 10^3, 10.0^5)

pl = GOFLMM.plot(gof)
savefig(pl, "app_example_jl.pdf")


##

Random.seed!(100)
using CategoricalArrays, MixedModels

df = CSV.read("app_example_df.csv", DataFrame)
df[!, :id] = categorical(df[:, :id])

lmm = fit(LinearMixedModel, @formula(y ~ 1 + x1 + x2 + x1^2 + (1 + x1 | id)), df)
gof = GOFLMM.gof(lmm, 10^3, 10.0^5)
pl = GOFLMM.plot(gof)
savefig(pl, "app_example_jl.pdf")
