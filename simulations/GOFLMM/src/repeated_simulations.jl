
struct Simulations{T}
    p_vals_KS::Matrix{T}
    p_vals_SS::Matrix{T}
end



function repeat_simulations(N, sim_fun, sim_args, gof_fun=gof_P(10^3, 10.0^9))
    lmm_gof = gof_fun(sim_fun(sim_args...))
    L = size(lmm_gof.p_vals, 2)

    p_vals_KS = zeros(N, L)
    p_vals_SS = zeros(N, L)
    p_vals_KS[1, :] = lmm_gof.p_vals[1, :]
    p_vals_SS[1, :] = lmm_gof.p_vals[2, :]

    #@showprogress 
    for i in ProgressBar(2:N)
        lmm_gof = gof_fun(sim_fun(sim_args...), lmm_gof)
        p_vals_KS[i, :] = lmm_gof.p_vals[1, :]
        p_vals_SS[i, :] = lmm_gof.p_vals[2, :]
    end

    return Simulations(p_vals_KS, p_vals_SS)
end


# The test drivers accept an optional previous `GOF` whose workspace is reused.
gof_P(n_perm, λ; multiplier=:gaussian) = (x, previous=nothing) -> run_gof(LMM_P(fit(x)), n_perm, λ, previous, multiplier)
gof_P_REML(n_perm, λ) = x -> gof(LMM_P(fit(x, REML=true)), n_perm, λ)
gof_P1(n_perm, λ; multiplier=:gaussian) = (x, previous=nothing) -> run_gof(LMM_P1(fit(x)), n_perm, λ, previous, multiplier)
gof_P2(n_perm, λ; multiplier=:gaussian) = (x, previous=nothing) -> run_gof(LMM_P2(fit(x)), n_perm, λ, previous, multiplier)









function plot(ps::Simulations, statistic=:KS, process=:all)
    ps_stat = statistic == :KS ? ps.p_vals_KS : ps.p_vals_SS
    n_bins = size(ps_stat, 1) >= 5 * 10^3 ? 20 : 10
    x_bins = 0.0:1/n_bins:1.0
    n_cols = size(ps_stat, 2)
    colors = get_color_palette(:inferno, n_cols)[1:div(256, n_cols):256]

    if process == :F
        return histogram(ps_stat[:, 1], fillalpha=0.3, bins=x_bins, alpha=0.6, linecolor=colors[1], label="F")
    elseif process == :O
        return histogram(ps_stat[:, 2], fillalpha=0.3, bins=x_bins, alpha=0.6, linecolor=colors[2], label="O")

    elseif process == :O_l
        pl = histogram(ps_stat[:, 3], fillalpha=0.3, bins=x_bins, alpha=0.6, linecolor=colors[3], label=string("O_l", 1))
        for l in 2:(n_cols-2)
            histogram!(pl, ps_stat[:, l+2], fillalpha=0.3, bins=x_bins, alpha=0.6, linecolor=colors[l+2], label=string("O_l", l))
        end
        return pl
    else
        pl = histogram(ps_stat[:, 1], fillalpha=0.3, bins=x_bins, alpha=0.6, linecolor=colors[1], label="F")
        histogram!(pl, ps_stat[:, 2], fillalpha=0.3, bins=x_bins, alpha=0.6, linecolor=colors[2], label="O")

        for l in 1:(n_cols-2)
            histogram!(pl, ps_stat[:, l+2], fillalpha=0.3, bins=x_bins, alpha=0.6, linecolor=colors[l+2], label=string("O_l", l))
        end

        title!(pl, string(statistic))
        return pl
    end
end



# the p-values only: the paths of the processes are not stored
run_gof(lmm, n_perm, λ, ::Nothing, multiplier) = gof(lmm, n_perm, λ; multiplier, processes=false)

run_gof(lmm, n_perm, λ, previous::GOF, multiplier) = gof(previous, lmm)
