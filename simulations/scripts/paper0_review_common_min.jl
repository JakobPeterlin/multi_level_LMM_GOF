# Paper 0, fifth pass (17 Nov 2026): the joint minimum-p rule (computation C2), used by the review scripts.
"""
    joint_minp(g, js; s=2) -> p

The minimum-p rule over the columns (j, k), j in `js` (processes), k the finite scales, of the statistic `s` (1 KS,
2 CvM) of a test `g`: every row (observed first) gets, per column, its p-value among the n_p rows; the minimum over
the columns of the observed row is compared with the minima of the other rows. The package's per-process rule
(`GOFLMM.minp_p_vals!`) is the case of one process.
"""
function joint_minp(g, js; s=2)
    ks = GOFLMM.finite_scales(g); n_p = g.n_p
    M = ones(n_p); sv = Vector{Float64}(undef, n_p)
    for j in js, k in ks
        v = view(g.stats, s, 1:n_p, j, k); copyto!(sv, v); sort!(sv)
        @inbounds for r in 1:n_p
            M[r] = min(M[r], (n_p - searchsortedfirst(sv, v[r]) + 1) / n_p)
        end
    end
    return count(<=(M[1]), M) / n_p
end

