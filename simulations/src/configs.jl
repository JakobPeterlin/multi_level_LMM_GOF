## Run configurations. `smoke` is the default of `scripts/run_simulations.jl`; `paper` is the
## configuration of the paper and `reml` its REML companion; `pilot` calibrates the effect sizes;
## `timing` measures the cost of the paper configuration (see `scripts/timing.jl`); `paper_v1` is
## the configuration of the first run (2026-09-27: λ = ∞ and λ = 5, 2000 replicates), kept to
## re-analyse its results in data/sims/paper_v1.
#
# Fields
#   name        results go to data/sims/<name>, figures to plots/<name>, tables to tables/<name>
#   ns          numbers of observations n (x axis of the power curves)
#   reps        replicates per scenario and n
#   n_p         processes per test, the observed one included: B = n_p − 1 secondary processes
#   chunk       replicates per result file (the unit of work and of resumption)
#   designs     designs to run; hypotheses[design] the hypotheses of each
#   λs          smoothing scales per design, all applied to the same fitted model and the same
#               secondary processes of a replicate: Inf = indicator weights; with `relative`,
#               a finite value is a multiplier c and the process ordered by the values y uses
#               λ = c / I, I the central 90% range of y (a smoothing window of width I / c)
#   relative    see λs
#   adaptive    also record the data-driven scales: `adaptive`, the maximum over the finite
#               scales of the statistics standardized by their standard deviation over all n_p
#               processes (GOFLMM's `p_adapt`), and `minp`, the smallest Monte Carlo p-value over
#               the finite scales (`p_minp`), both calibrated by the same rule applied to the
#               secondary processes
#   effects     effect sizes, see DEFAULT_EFFECTS
#   reml        REML instead of ML
#   seed        base seed; the seed of a replicate is a function of (seed, design, n, replicate)
#   workers     worker processes; threads: Julia (and Accelerate) threads per worker
#   mem_budget  GiB for the running jobs together (estimated by `job_memory`); leave a few GiB
#               for the system (the defaults are for the 64 GB, 16-core machine of the study)

"The smoothing scales of the paper: indicator weights (Inf) and the multipliers c of λ = c / I."
const SCALES = [Inf, 1.0, 2.0, 10.0, 100.0, 1000.0]

const CONFIGS = Dict{String,NamedTuple}(
    "smoke" => (
        name="smoke",
        ns=[200, 400],
        reps=4,
        n_p=100,
        chunk=2,
        designs=DESIGNS,
        hypotheses=HYPOTHESES,
        λs=Dict(d => SCALES for d in DESIGNS),
        relative=true,
        adaptive=true,
        effects=DEFAULT_EFFECTS,
        reml=false,
        seed=20260925,
        workers=4,
        threads=1,
        mem_budget=24.0,
    ),
    "pilot" => (
        name="pilot",
        ns=[250, 1000, 4000, 16000],
        reps=100,
        n_p=500,
        chunk=25,
        designs=DESIGNS,
        hypotheses=HYPOTHESES,
        λs=Dict(d => SCALES for d in DESIGNS),
        relative=true,
        adaptive=true,
        effects=DEFAULT_EFFECTS,
        reml=false,
        seed=20260925,
        workers=8,
        threads=2,
        mem_budget=48.0,
    ),
    "paper" => (
        name="paper",
        ns=[250, 500, 1000, 2000, 4000, 8000, 16000, 32000],
        reps=5000,
        n_p=1000,
        chunk=100,
        designs=DESIGNS,
        hypotheses=HYPOTHESES,
        λs=Dict(d => SCALES for d in DESIGNS),
        relative=true,
        adaptive=true,
        effects=DEFAULT_EFFECTS,
        reml=false,
        seed=20260925,
        workers=8,
        threads=2,
        mem_budget=48.0,
    ),
)

# the REML companion of the paper configuration: size and the main alternatives, four sizes
CONFIGS["reml"] = merge(CONFIGS["paper"], (name="reml", ns=[250, 1000, 4000, 16000], reps=1000, chunk=50,
    hypotheses=Dict(d => filter(in((:H0, :fixed, :slope1, :slope2)), HYPOTHESES[d]) for d in DESIGNS), reml=true))

# the first run of the study (results in data/sims/paper_v1): λ = ∞ and the absolute λ = 5
CONFIGS["paper_v1"] = merge(CONFIGS["paper"], (name="paper_v1", reps=2000,
    λs=Dict(d => d == :finite ? [Inf] : [Inf, 5.0] for d in DESIGNS), relative=false, adaptive=false,
    workers=8, threads=1, mem_budget=24.0))

# optional largest size, run separately into the same results (analyse with `paper`): about
# 20 GiB per job in the first implementation; 1000 replicates
CONFIGS["paper_xl"] = merge(CONFIGS["paper"], (name="paper", ns=[128000], reps=1000, chunk=25))

# the paper's grid, B and scales with a few H0 replicates, on the paper's workers: its timings are
# extrapolated to the paper configuration by `estimate_runtime`
CONFIGS["timing"] = merge(CONFIGS["paper"], (name="timing", reps=8, chunk=8,
    hypotheses=Dict(d => [:H0] for d in DESIGNS)))

# the benchmark against named-alternative tests (scripts/benchmark.jl, src/named_tests.jl): the
# paper's tests on the first 1000 of the paper's replicates (same seeds, B and scales) of the nested
# and crossed designs at n = 1000 and 4000, plus the Wald test of x₁² and the likelihood-ratio tests
# of an additional random slope per level, computed on the same data sets in a second pass
CONFIGS["benchmark"] = merge(CONFIGS["paper"], (name="benchmark", ns=[1000, 4000], reps=1000, chunk=100,
    designs=[:nested, :crossed],
    hypotheses=Dict(d => [:H0, :fixed, :slope1, :slope2] for d in (:nested, :crossed)),
    workers=16, threads=1))

# Paper 0 (16 Nov 2026; run with GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric, results in data/sims/paper0_*RS):
# `paper0_fixed`: the crossed design with 10 items at every n (n grows, the number of items does not);
# `paper0_fixed_reml`: its null under REML. New base seed 20261116 (the ancestor study used 20260925).
CONFIGS["paper0_fixed"] = merge(CONFIGS["paper"], (name="paper0_fixed", ns=[250, 1000, 4000, 16000], reps=2000, chunk=100,
    designs=[:crossfix], hypotheses=Dict(:crossfix => HYPOTHESES[:crossfix]), λs=Dict(:crossfix => SCALES),
    seed=20261116, workers=4, threads=2, mem_budget=24.0))
CONFIGS["paper0_fixed_reml"] = merge(CONFIGS["paper0_fixed"], (name="paper0_fixed_reml", reps=1000, chunk=50,
    hypotheses=Dict(:crossfix => [:H0]), reml=true))
# the null of `paper0_fixed` alone, into the same result folder (used to extend H0 at n = 8000 and 16 000)
CONFIGS["paper0_fixed_h0"] = merge(CONFIGS["paper0_fixed"], (hypotheses=Dict(:crossfix => [:H0]),))
# reproduction of stored cells of the ancestor study (paperRS, base seed 20260925): the H0 cells at n = 250 and 500
CONFIGS["paper0_repro"] = merge(CONFIGS["paper"], (name="paper0_repro", ns=[250, 500],
    hypotheses=Dict(d => [:H0] for d in DESIGNS), workers=8, threads=1, mem_budget=24.0))

"""
    get_config(name; overrides...)

The configuration `name` with fields replaced by `overrides`, e.g.
`get_config("paper"; reps=10, name="paper_test")`.
"""
function get_config(name::AbstractString; overrides...)
    haskey(CONFIGS, name) || throw(ArgumentError("unknown configuration \"$name\"; available: $(join(sort(collect(keys(CONFIGS))), ", "))"))
    config = merge(CONFIGS[name], NamedTuple(overrides))
    haskey(config, :projection) && return config
    # the residual projection of the O-type processes (GOFLMM_PROJECTION); under :P1 the results
    # go to their own folders (name suffix "R"), so that both constructions can be kept
    return merge(config, (projection=PROJECTION[], whitening=WHITENING[], oscale=OSCALE[], name=config.name * projection_suffix()))
end

"All (design, hypothesis) pairs of a configuration."
scenarios(config) = [(d, h) for d in config.designs for h in config.hypotheses[d]]


## Labels of the smoothing scales (the `weights` column of the results)

"""
    weights_label(λ, relative)

The label of a smoothing scale in the results: `"indicator"` for λ = ∞, `"c=10"` for the relative
multiplier 10 (λ = 10 / I), `"λ=5"` for the absolute scale 5; the data-driven scales are
`"adaptive"` (standardized maximum) and `"minp"` (smallest p-value).
"""
weights_label(λ, relative::Bool) = isinf(λ) ? "indicator" : (relative ? "c=" : "λ=") * @sprintf("%g", λ)

"Sort key of the labels: indicator, data-driven, then the scales in increasing order."
function weights_rank(w::AbstractString)
    w == "indicator" && return 0.0
    w == "adaptive" && return 1.0
    w == "minp" && return 1.5
    return 2.0 + parse(Float64, split(w, '=')[2]) / 1e9
end

"The data-driven scales of the results (labels)."
const ADAPTIVE_WEIGHTS = ("adaptive", "minp")

"The labels present in `ws`, in display order."
weights_order(ws) = sort(unique(ws); by=weights_rank)

"The labels of a configuration (the data-driven scale included if `adaptive`), in display order."
function weights_of(config, design=first(config.designs))
    ws = [weights_label(λ, config.relative) for λ in config.λs[design]]
    config.adaptive && any(isfinite, config.λs[design]) && append!(ws, collect(ADAPTIVE_WEIGHTS))
    return weights_order(ws)
end
