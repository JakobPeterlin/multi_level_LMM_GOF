# Paper 0, fifth pass (17 Nov 2026, review M3; computation C2): null size of the joint minimum-p over the projected
# processes (O, O_l and O_∅; five scales; CvM and KS) on simulated data: the crossed and the three-level design under
# H0, n = 1000, replicates 1-3000 of the paper configuration (seeds of paperRSN: the same data sets and draws), ML,
# normalised marks, B = 999. Also the per-process min-p of O (must equal paperRSN on the same replicates).
#
#   GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm julia +1.12 -t 1 --project=. scripts/paper0_review_joint_null.jl part=k nparts=K
#
# Output: data/exp_pro/paper0_review/joint_null/part_k.csv.
using DrWatson
@quickactivate "GOFLMMSimulations"
using GOFLMMSimulations, GOFLMM, MixedModels, DataFrames, CSV, Random, Statistics, Printf
using GOFLMMSimulations: build_scenario, replicate_seed, SCALES, projection_model, process_labels
using GOFLMM: paper_lmm, redraw!
include(joinpath(@__DIR__, "paper0_review_common_min.jl"))
kv = Dict(String(a) => String(b) for (a, b) in split.(ARGS, '='))
part = parse(Int, kv["part"]); nparts = parse(Int, kv["nparts"])
R0 = parse(Int, get(kv, "from", "1")); R1 = parse(Int, get(kv, "to", "1000"))     # replicates R0:R1 (extended to 3000 after the first 1000)
OUTJ = datadir("exp_pro", "paper0_review", "joint_null"); mkpath(OUTJ)
GOFLMM.O_SCALE[] = :norm; GOFLMM.O_EMPTY[] = true
rows = NamedTuple[]
for d in (:crossed, :three)
    n = 1000
    sc = build_scenario(d, :H0, n)
    lmd = paper_lmm(sc.levels, n, sc.β, sc.σ; mfit=sc.mfit)
    ws = nothing
    for r in R0:R1
        1 + (r - R0) % nparts == part || continue
        Random.seed!(replicate_seed(20260925, d, n, r))
        redraw!(lmd, sc.levels)
        fm = GOFLMM.fit(lmd; REML=false, progress=false)
        lmm = projection_model(fm; projection=:P1, whitening=:symmetric)
        g = ws === nothing ? gof(lmm, 1000, SCALES; relative=true, processes=false) : gof(ws, lmm, SCALES; relative=true)
        ws = g
        J = size(g.p_vals, 2)
        push!(rows, (; design=String(d), n, rep=r, joint_CvM=joint_minp(g, 2:J; s=2), joint_KS=joint_minp(g, 2:J; s=1),
            joint_noO0_CvM=joint_minp(g, 2:(J-1); s=2), O_minp_CvM=g.p_minp[2, 2], O0_minp_CvM=g.p_minp[2, J], nproc=J - 1))
    end
end
CSV.write(joinpath(OUTJ, R0 == 1 ? "part_$part.csv" : "part_$(part)_from$(R0).csv"), DataFrame(rows))
println("part $part: ", length(rows), " rows")
