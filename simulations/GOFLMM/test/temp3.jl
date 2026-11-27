
D1 = diagm(ones(3)) + 0.1 * ones(3, 3)
D1 *= 2.0
D2 = D1
β = 10.0 * ones(3)

arg0 = (2 * 10^3, 50, β, 1.0, [D1, D2], true, true, true, true)
arg1 = (2 * 10^3, 50, β, 1.0, [D1, D2], true, true, false, true)
arg2 = (2 * 10^3, 50, β, 1.0, [D1, D2], true, true, true, false)
arg3 = (2 * 10^3, 50, β, 1.0, [D1, D2], true, false, true, true)



n_perm = 10^4





Random.seed!(100)
ps0_P = GOFLMM.repeat_simulations(n_perm, GOFLMM.two_way_lmm, arg0)
Random.seed!(100)
ps0_P1 = GOFLMM.repeat_simulations(n_perm, GOFLMM.two_way_lmm, arg0, gof_P1)
Random.seed!(100)
ps0_P2 = GOFLMM.repeat_simulations(n_perm, GOFLMM.two_way_lmm, arg0, gof_P2)






Random.seed!(100)
ps1_P = GOFLMM.repeat_simulations(n_perm, GOFLMM.two_way_lmm, arg1)
Random.seed!(100)
ps1_P1 = GOFLMM.repeat_simulations(n_perm, GOFLMM.two_way_lmm, arg1, gof_P1)
Random.seed!(100)
ps1_P2 = GOFLMM.repeat_simulations(n_perm, GOFLMM.two_way_lmm, arg1, gof_P2)





##
Random.seed!(100)
ps2_P = GOFLMM.repeat_simulations(n_perm, GOFLMM.two_way_lmm, arg2)
Random.seed!(100)
ps2_P1 = GOFLMM.repeat_simulations(n_perm, GOFLMM.two_way_lmm, arg2, gof_P1)
Random.seed!(100)
ps2_P2 = GOFLMM.repeat_simulations(n_perm, GOFLMM.two_way_lmm, arg2, gof_P2)






##

n_perm = 10^3
Random.seed!(100)
ps3_P = GOFLMM.repeat_simulations(n_perm, GOFLMM.two_way_lmm, arg3)
Random.seed!(100)
ps3_P1 = GOFLMM.repeat_simulations(n_perm, GOFLMM.two_way_lmm, arg3, gof_P1)
Random.seed!(100)
ps3_P2 = GOFLMM.repeat_simulations(n_perm, GOFLMM.two_way_lmm, arg3, gof_P2)
