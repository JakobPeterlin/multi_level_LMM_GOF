
lm0 = GOFLMM.jakob(100, 2.0, 1 / 2, 1.22, true, true);
@time fm0 = GOFLMM.fit(lm0);
@time lm1 = GOFLMM.LMM(fm0);
@time gf = GOFLMM.gof(lm1, 10^3, 10.0^9);


##

##
Z = get_Z(lm1.ran_efs)
Zl = get_Zλ(lm1.ran_efs)

Ai = inv(Symmetric(Z' * Z))
Ali = inv(Symmetric(Zl' * Zl))
P = I - Z * Ai * Z'
Pl = I - Zl * Ali * Zl'

maximum(abs, P * (I - Pl))
maximum(abs, Pl * (I - P))

C = copy(Z')
Y = copy(C)
M = zeros(size(C, 1), size(Ai, 1))
GOFLMM.mult_P!(Y, copy(Y), copy(Y), M, copy(M), lm1)
Y2 = C * P
Y3 = C * Pl

##







using DataFrames, StatsBase, Statistics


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



@time times_df = sim_outro(10, 2000)


##


lm0 = GOFLMM.rok(99, 10, 1.0, 1 / 2, 1.5, true, true);
@benchmark fm = GOFLMM.fit(lm0)
fm = GOFLMM.fit(lm0);
@benchmark gf = GOFLMM.gof(fm, 10^3, 10.0^40)