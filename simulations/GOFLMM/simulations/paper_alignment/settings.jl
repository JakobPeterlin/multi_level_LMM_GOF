# Data-generating settings shared by all variants (only functions present in every compared version are used).
using GOFLMM, LinearAlgebra, Random, Statistics
using GOFLMM: prealloc_lmm, update_lmm!, X_unif_1!, Xsq_unif_1!, Z_X!, Z_unif_1!, refs_ascending!, refs_random!

# one grouping level (n groups of consecutive observations), random coefficients on the first rows of D
function gen_one(N, n, β, σ, D; m=length(β), k=size(D, 1), Xf=X_unif_1!)
    lmm = prealloc_lmm(N, [n], β, σ, [D], m, [k])
    update_lmm!(lmm, Xf, [(refs_ascending!, Z_X!)])
end

# two crossed levels: level 1 consecutive groups with coefficients on X, level 2 random groups with (1, u)
function gen_two(N, n1, n2, β, σ, D1, D2; m=length(β), k1=size(D1, 1), k2=size(D2, 1))
    lmm = prealloc_lmm(N, [n1, n2], β, σ, [D1, D2], m, [k1, k2])
    update_lmm!(lmm, X_unif_1!, [(refs_ascending!, Z_X!), (refs_random!, Z_unif_1!)])
end

const β3 = [1.0, 1.0, 1.0]
settings(s1=1.0, s2=1.0, s3=1.0, bq=1.0) = [
    ("L1 size", () -> gen_one(500, 50, β3, 1.0, diagm([1.0, 0.7]))),
    ("L1 omitted random slope", () -> gen_one(500, 50, β3, 1.0, diagm([1.0, s1]); k=1)),
    ("L1 omitted quadratic fixed effect", () -> gen_one(500, 50, [1.0, 1.0, bq], 1.0, diagm([1.0, 0.7]); m=2, Xf=Xsq_unif_1!)),
    ("L2 size", () -> gen_two(1000, 25, 25, β3, 1.0, diagm([1.0, 0.7]), diagm([1.0, 0.7]))),
    ("L2 omitted level-2 slope", () -> gen_two(1000, 25, 25, β3, 1.0, diagm([1.0, 0.7]), diagm([1.0, s2]); k2=1)),
    ("L2 omitted level-1 slope", () -> gen_two(1000, 25, 25, β3, 1.0, diagm([1.0, s3]), diagm([1.0, 0.7]); k1=1)),
    ("L2 size, level 2 intercept only", () -> gen_two(1000, 25, 25, β3, 1.0, diagm([1.0, 0.7]), fill(1.0, 1, 1))),
]

function run_setting(gen, reps, seed, n_p, gof_call)
    out = Matrix{Float64}[]
    for r in 1:reps
        Random.seed!(seed + r)
        lmd = gen()
        fm = GOFLMM.fit(lmd)
        g = gof_call(GOFLMM.LMM(fm), n_p)
        push!(out, copy(g.p_vals))
    end
    return out
end

rejection(ps, α=0.05) = mean(p -> p .< α, ps)
