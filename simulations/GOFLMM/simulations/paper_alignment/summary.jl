using Serialization, Statistics, Printf
variants = ["old", "new", "new_oldOl", "new_rad"]
labels = Dict("old" => "old (d940077)", "new" => "new (all changes)", "new_oldOl" => "new, old O_l ordering", "new_rad" => "new, Rademacher")
R = Dict(v => deserialize("results_$v.jls") for v in variants)
names = ["L1 size", "L1 omitted random slope", "L1 omitted quadratic fixed effect", "L2 size", "L2 omitted level-2 slope", "L2 omitted level-1 slope", "L2 size, level 2 intercept only"]
for name in names
    L = size(R["new"][name][1], 2) - 2
    procs = ["F", "O", ["O_$l" for l in 1:L]...]
    reps = length(R["new"][name])
    println("\n### ", name, "  (", reps, " replicates, rejection rate at α = 0.05; KS / CvM)")
    println(rpad("variant", 24), join([rpad(p, 14) for p in procs]))
    for v in variants
        ps = R[v][name]
        rr = mean(p -> p .< 0.05, ps)
        println(rpad(labels[v], 24), join([rpad(@sprintf("%.3f / %.3f", rr[1, j], rr[2, j]), 14) for j in 1:length(procs)]))
    end
    # O_l comparison: paired difference new vs new_oldOl, with its Monte Carlo SE
    for l in 1:L, (s, st) in ((1, "KS"), (2, "CvM"))
        a = [p[s, l+2] < 0.05 for p in R["new"][name]]
        b = [p[s, l+2] < 0.05 for p in R["new_oldOl"][name]]
        d = mean(a) - mean(b)
        se = std(a .- b) / sqrt(reps)
        @printf("   O_%d %-3s  new − old ordering: %+.3f (MC SE %.3f)\n", l, st, d, se)
    end
end
# degenerate processes: fraction of replicates where the observed O_l statistic is (numerically) zero cannot be read from p-values;
# report the p-value distribution summary for the intercept-only level
name = "L2 size, level 2 intercept only"
for v in variants
    p2 = [p[1, 4] for p in R[v][name]]
    @printf("%-24s O_2 KS p-values: mean %.3f, P(p < 0.05) %.3f, P(p == 0) %.3f\n", labels[v], mean(p2), mean(p2 .< 0.05), mean(p2 .== 0))
end
