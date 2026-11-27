# usage: julia --project=<GOFLMM version> sim.jl <variant> <reps> <n_p>
using Serialization
include("settings.jl")
variant = ARGS[1]; reps = parse(Int, ARGS[2]); n_p = parse(Int, ARGS[3])
if variant == "new_oldOl"
    @eval GOFLMM calculate_yO_l(lmm, l) = copy(lmm.ran_efs[l].Zb)
end
gof_call = variant == "new_rad" ? ((lmm, n_p) -> gof(lmm, n_p, 1.0e9; multiplier=:rademacher)) :
           ((lmm, n_p) -> gof(lmm, n_p, 1.0e9))   # "old": its default (Rademacher); "new*": Gaussian
results = Dict{String,Vector{Matrix{Float64}}}()
for (k, (name, gen)) in enumerate(settings(1.5, 3.0, 1.5, 2.0))
    t = @elapsed results[name] = run_setting(gen, reps, 100_000 * k, n_p, gof_call)
    println(variant, "  ", rpad(name, 36), round(t; digits=1), " s"); flush(stdout)
end
serialize("results_$variant.jls", results)
println(variant, " done")
