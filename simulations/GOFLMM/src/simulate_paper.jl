## Data-generating designs of the simulation study in the paper (Section "Simulation study").
#
# Covariates x₁, x₂ ~ U(0, 1), independent across observations. The full fixed design is
# X = [1, x₁, x₂, x₁²]; the quadratic column is last so that it can be left out of the fit
# (`mfit = 3`). Level l has random coefficients on the columns `zcols` of X, intercept first
# and slope last, so that the slope can be left out of the fit (`kfit = 1`). As everywhere
# in this file the random coefficients are b_{l,g} = D_l z with z ~ N(0, I), i.e. `D_l` is a
# square-root factor (standard deviations for diagonal `D_l`), and ε ~ N(0, σ² I).
#
# Group assignments are deterministic and balanced, so that every group is observed:
#   :blocks   – groups of consecutive observations (subjects, clusters),
#   :cyclic   – observation j belongs to group mod(j − 1, m) + 1 (crossed with :blocks;
#               with m groups of blocks of size m every pair occurs exactly once),
#   :shuffled – a random permutation of the :cyclic assignment (crossed, random pairs),
#   :nested   – groups of consecutive groups of the level `parent` (exact nesting).


"""
    LevelDesign(name, ngroups, refs, zcols, D; kfit=length(zcols), omit=false, parent=0)

One grouping level of a simulation design: `ngroups` groups assigned by `refs`
(`:blocks`, `:cyclic`, `:shuffled` or `:nested`, the latter within level `parent`),
random coefficients on the columns `zcols` of the fixed design with square-root factor
`D`. The fitted model uses the first `kfit` random coefficients, or none of the level if
`omit`.
"""
struct LevelDesign
    name::Symbol
    ngroups::Int
    refs::Symbol
    zcols::Vector{Int}
    D::Matrix{Float64}
    kfit::Int
    omit::Bool
    parent::Int
end

function LevelDesign(name, ngroups, refs, zcols, D; kfit=length(zcols), omit=false, parent=0)
    refs in (:blocks, :cyclic, :shuffled, :nested) ||
        throw(ArgumentError("unknown group assignment :$refs"))
    size(D) == (length(zcols), length(zcols)) ||
        throw(DimensionMismatch("D must be $(length(zcols)) × $(length(zcols))"))
    1 <= kfit <= length(zcols) || throw(ArgumentError("kfit must be in 1:$(length(zcols))"))
    refs == :nested && parent < 1 && throw(ArgumentError(":nested needs a parent level"))
    return LevelDesign(Symbol(name), Int(ngroups), refs, collect(Int, zcols), Matrix{Float64}(D), kfit, omit, parent)
end



"""
    paper_lmm(levels, N, β, σ; mfit=length(β))

Preallocate and draw a data set from the design `levels` (a vector of
[`LevelDesign`](@ref)) with `N` observations, fixed effects `β` on `[1, x₁, x₂, x₁²]`
(the first `length(β)` of these columns) and error standard deviation `σ`. The fitted
model uses the first `mfit` fixed-effect columns. Redraw with [`redraw!`](@ref).
"""
function paper_lmm(levels::AbstractVector{LevelDesign}, N, β, σ; mfit=length(β))
    length(β) <= 5 || throw(ArgumentError("at most 5 fixed-effect columns [1, x₁, x₂, x₁², x₁x₂]"))   # paper 0 pilot: 5th column x₁x₂
    all(lv -> lv.ngroups <= N, levels) || throw(ArgumentError("more groups than observations"))
    Ds = [lv.D for lv in levels]
    lmm = prealloc_lmm(N, [lv.ngroups for lv in levels], Float64.(β), Float64(σ), Ds, mfit,
        [lv.kfit for lv in levels], [lv.omit for lv in levels])
    return redraw!(lmm, levels)
end



"Draw a new data set of the design `levels` into the preallocated `lmm`."
function redraw!(lmm::LMM_Data, levels::AbstractVector{LevelDesign})
    funs = [(refs_design!(lv), Z_cols!(lv.zcols)) for lv in levels]
    return update_lmm!(lmm, X_paper!, funs)
end



"The columns `[1, x₁, x₂, x₁²]` (as many as `X` has) with x₁, x₂ ~ U(0, 1)."
function X_paper!(lmm)
    X = lmm.X
    p = size(X, 2)
    rand!(X)
    X[:, 1] .= 1.0

    if p >= 4
        @views X[:, 4] .= X[:, 2] .^ 2
    end

    if p >= 5                                   # paper 0, O_∅ pilot (17 Nov 2026): the interaction x₁x₂ (data only)
        @views X[:, 5] .= X[:, 2] .* X[:, 3]
    end

    return X
end



"Random-effect design from the columns `cols` of the fixed design."
Z_cols!(cols) = (lmm, ran_ef) -> copyto!(ran_ef.Z, view(lmm.X, :, cols)')



function refs_design!(lv::LevelDesign)
    lv.refs == :blocks && return refs_balanced_blocks!
    lv.refs == :cyclic && return refs_cyclic!
    lv.refs == :shuffled && return refs_shuffled!
    return (ran_ef, lmm) -> refs_nested!(ran_ef, lmm, lmm.ran_efs[lv.parent])
end



"Blocks of consecutive observations whose sizes differ by at most one."
function refs_balanced_blocks!(ran_ef, lmm)
    N, m = Int(lmm.N), Int(ran_ef.n)

    for j = 1:N
        ran_ef.groups.refs[j] = div((j - 1) * m, N) + 1
    end
end



"Observation `j` in group `mod(j − 1, m) + 1`."
function refs_cyclic!(ran_ef, lmm)
    m = Int(ran_ef.n)

    for j = 1:Int(lmm.N)
        ran_ef.groups.refs[j] = mod(j - 1, m) + 1
    end
end



"A random permutation of the cyclic assignment: balanced, crossed at random."
function refs_shuffled!(ran_ef, lmm)
    refs_cyclic!(ran_ef, lmm)
    shuffle!(ran_ef.groups.refs)
end



"Consecutive groups of the level `parent` merged into `ran_ef.n` groups (exact nesting)."
function refs_nested!(ran_ef, lmm, parent)
    m, m_p = Int(ran_ef.n), Int(parent.n)
    m <= m_p || throw(ArgumentError("a nested level needs at most as many groups as its parent"))

    for j = 1:Int(lmm.N)
        ran_ef.groups.refs[j] = div((parent.groups.refs[j] - 1) * m, m_p) + 1
    end
end
