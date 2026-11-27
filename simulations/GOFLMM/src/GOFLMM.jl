
module GOFLMM
export gof, plot, LMM_P, LMM_P1, LMM_P2, repeat_simulations, ProcessF, ProcessO

using LinearAlgebra, Random, MixedModels, DataFrames, CategoricalArrays, Statistics, ProgressBars, Plots, LaTeXStrings, Graphs
using LoopVectorization: @turbo
# Apple's Accelerate BLAS/LAPACK is used unless GOFLMM_ACCELERATE=0 (then Julia's OpenBLAS stays).
if get(ENV, "GOFLMM_ACCELERATE", "1") != "0"
    using AppleAccelerate
end



import Base.show, Base.display, Base.*, LinearAlgebra.mul!, Base.similar, Base.broadcast!, Base.getindex, Base.fill!, Base.copy, Base.Matrix
import Plots.plot

include("matrixZ_l.jl")
include("linalg.jl")
include("random_effects.jl")
include("nestedness.jl")
include("cholPivoted.jl")
include("BlockDiagonalMatrix.jl")
include("blockkernels.jl")
include("SCBlockedCholesky.jl")
include("sqrtfactor.jl")
include("principal_root.jl")
include("lmm.jl")
include("simulate.jl")
include("simulate_paper.jl")
include("auxilia.jl")
include("smoothing.jl")
include("sig_diff_mat.jl")
include("pipeline.jl")


include("processes.jl")
include("gof.jl")
include("oscale.jl")                 # paper 0 option (vendored copy only): normalised primary O-type marks
include("repeated_simulations.jl")
include("plotting.jl")


function __init__()
    check_randn()
end
end
