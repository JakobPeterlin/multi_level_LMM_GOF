"""
    GOFLMMSimulations

Simulation study for "Residual-process goodness-of-fit tests for linear mixed models with
multiple levels of random effects". Designs and hypotheses are in `scenarios.jl`, run
configurations (smoke, pilot, paper) in `configs.jl`, the runner in `runner.jl`, and the
summaries and LaTeX tables in `analysis.jl` and `tables.jl`, the stored summaries (CSV files
that replace the raw results once a run is analysed) in `summaries.jl`, the data examples in
`application.jl`. The figures (`plots.jl`) need
Makie and are loaded by `scripts/analyse.jl` only, so that the workers stay light.
"""
module GOFLMMSimulations

using DrWatson, GOFLMM, MixedModels, DataFrames, JLD2, CSV, Random, Statistics, LinearAlgebra,
    Printf, Dates, Distributed, RDatasets, Downloads, CategoricalArrays
using GOFLMM: LevelDesign, paper_lmm, redraw!

export DESIGNS, HYPOTHESES, CONFIGS, get_config, scenarios, build_scenario, jobs, run_config,
    run_job, collect_pvalues, rejection_rates, estimate_runtime, make_tables, load_dataset, run_application,
    APPLICATIONS, named_tests_job, collect_named, named_rates, projected_residuals,
    has_raw, run_requested, read_summary, null_pvalue_ecdf, run_provenance,
    PROJECTION, WHITENING, OSCALE, projection_model, projection_suffix

"""
The residual projection of the O-type processes used by the scripts: `:P` (the projection
`I − Z Z⁺` off the random-effect design, the construction of the first version of the paper) or
`:P1` (`R`, the projection onto `col[X, Z]^⊥`, the package's `LMM_P1`; the construction of the
restructured paper). Set from the environment variable `GOFLMM_PROJECTION` (`P` or `P1`) when the
module is loaded; a configuration may carry an explicit `projection` field instead.
"""
const PROJECTION = Ref{Symbol}(:P)
"""
The whitener of the fixed-part process: `:cholesky` (the structured factor of the one-level
implementation, `F_C`) or `:symmetric` (the symmetric root `V̂^{-1/2}` of the theory, the paper's
`F` since the round-8 revision). Set from the environment variable `GOFLMM_WHITENING`; under
`:symmetric` the result folders carry the suffix `S` after the projection's.
"""
const WHITENING = Ref{Symbol}(:cholesky)
"""
Paper 0 (17 Nov 2026): the normalisation of the primary marks of the O-type processes, `:sigma` (`R y / σ̂`, the
default and the construction of every stored result) or `:norm` (`R y / σ̃`, `σ̃ = ‖R y‖ / √r`, `r = rank R`; the
secondary processes and `F` unchanged). Set from the environment variable `GOFLMM_OSCALE` (`sigma` or `norm`) when
the module is loaded, and passed to the package (`GOFLMM.O_SCALE`); under `:norm` the result folders carry the
suffix `N` after the others'.
"""
const OSCALE = Ref{Symbol}(:sigma)

function __init__()
    PROJECTION[] = Symbol(get(ENV, "GOFLMM_PROJECTION", "P"))
    PROJECTION[] in (:P, :P1) || throw(ArgumentError("GOFLMM_PROJECTION must be P or P1, got $(PROJECTION[])"))
    WHITENING[] = Symbol(get(ENV, "GOFLMM_WHITENING", "cholesky"))
    WHITENING[] in (:cholesky, :symmetric) || throw(ArgumentError("GOFLMM_WHITENING must be cholesky or symmetric, got $(WHITENING[])"))
    OSCALE[] = Symbol(get(ENV, "GOFLMM_OSCALE", "sigma"))
    OSCALE[] in (:sigma, :norm) || throw(ArgumentError("GOFLMM_OSCALE must be sigma or norm, got $(OSCALE[])"))
    GOFLMM.O_SCALE[] = OSCALE[]
end

"The package model of a fitted `LinearMixedModel` with the residual projection `projection` and the fixed-part whitener `whitening`."
function projection_model(fm; projection::Symbol=PROJECTION[], whitening::Symbol=WHITENING[])
    projection == :P && return GOFLMM.LMM(fm; whitening)
    projection == :P1 && return GOFLMM.LMM_P1(fm; whitening)
    throw(ArgumentError("projection must be :P or :P1, got :$projection"))
end

"Suffix of the result folders: \"\" for `:P`, \"R\" for `:P1`, plus \"S\" for the symmetric-root whitener and \"N\" for the normalised O-type marks (`OSCALE`), so that the results of the constructions are kept apart."
projection_suffix(projection::Symbol=PROJECTION[], whitening::Symbol=WHITENING[], oscale::Symbol=OSCALE[]) =
    (projection == :P1 ? "R" : "") * (whitening == :symmetric ? "S" : "") * (oscale == :norm ? "N" : "")

include("scenarios.jl")
include("configs.jl")
include("runner.jl")
include("named_tests.jl")
include("analysis.jl")
include("summaries.jl")
include("tables.jl")
include("application.jl")

end
