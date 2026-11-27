using AppleAccelerate, Plots, StatsPlots


##

n = 100
arg0 = (n, 20, 1.0, 0.75, 1.0, true, true)
arg1 = (n, 20, 1.0, 0.75, 1.0, false, true)
arg2 = (n, 20, 1.0, 0.75, 1.0, true, false)
arg3 = (n, 20, 1.0, 0.75, 1.0, false, false)

gof_P1 = GOFLMM.gof_P1(10^3, 10.0^9)
gof_P2 = GOFLMM.gof_P2(10^3, 10.0^9)

Random.seed!(101)
ps0_P = GOFLMM.repeat_simulations(2 * 10^3, GOFLMM.rok, arg0)
Random.seed!(101)
ps1_P = GOFLMM.repeat_simulations(2 * 10^3, GOFLMM.rok, arg1)
Random.seed!(101)
ps2_P = GOFLMM.repeat_simulations(2 * 10^3, GOFLMM.rok, arg2)
Random.seed!(101)
ps3_P = GOFLMM.repeat_simulations(2 * 10^3, GOFLMM.rok, arg3)


Random.seed!(101)
ps0_P1 = GOFLMM.repeat_simulations(2 * 10^3, GOFLMM.rok, arg0, gof_P1)
Random.seed!(101)
ps1_P1 = GOFLMM.repeat_simulations(2 * 10^3, GOFLMM.rok, arg1, gof_P1)
Random.seed!(101)
ps2_P1 = GOFLMM.repeat_simulations(2 * 10^3, GOFLMM.rok, arg2, gof_P1)
Random.seed!(101)
ps3_P1 = GOFLMM.repeat_simulations(2 * 10^3, GOFLMM.rok, arg3, gof_P1)


Random.seed!(101)
ps0_P2 = GOFLMM.repeat_simulations(2 * 10^3, GOFLMM.rok, arg0, gof_P2)
Random.seed!(101)
ps1_P2 = GOFLMM.repeat_simulations(2 * 10^3, GOFLMM.rok, arg1, gof_P2)
Random.seed!(101)
ps2_P2 = GOFLMM.repeat_simulations(2 * 10^3, GOFLMM.rok, arg2, gof_P2)
Random.seed!(101)
ps3_P2 = GOFLMM.repeat_simulations(2 * 10^3, GOFLMM.rok, arg3, gof_P2)



GOFLMM.plot(ps2_P1, :SS, :O_l)










