## The processes F, O and O_l: their ordering values, the weights of every smoothing scale, and (if
## stored) their paths. The marks are computed block by block (pipeline.jl).


"""
The weights of one smoothing scale of a process: the absolute scale `λ` (`INDICATOR_SCALE` for
the exact indicator weights), the `SigfMat`, and the chunks and band ends of the quintic band
(empty for indicator weights; equal-value block ends are held by `SigfMat_indicator`).
"""
struct Smoother{T}
    λ::T
    S::SigfMat{T}
    chunks::Vector{UnitRange{Int}}
    rend::Vector{Int32}
end


"The weights of the sorted thresholds `v` with the absolute smoothing scale `λ`."
function Smoother(v::Vector{T}, λ::T) where {T}
    S = SigfMat(v, λ)
    band = S isa SigfMat_band
    chunks = band ? threshold_chunks(v, inv(λ)) : UnitRange{Int}[]
    rend = band ? band_ends(v, λ) : Int32[]
    return Smoother{T}(λ, S, chunks, rend)
end


is_band(sm::Smoother) = sm.S isa SigfMat_band


"""
    ordering_interval(v)

The interval `I` of the sorted ordering values `v` that relative smoothing scales refer to: the
central 90% range (the 5% to 95% quantiles), or the full range when the central range is zero.
"""
function ordering_interval(v::AbstractVector{T}) where {T}
    N = length(v)
    N == 0 && return zero(T)
    q(p) = v[clamp(ceil(Int, p * N), 1, N)]
    I = q(0.95) - q(0.05)
    return I > 0 ? I : v[end] - v[1]
end


"""
    absolute_scale(v, λ, relative)

The absolute smoothing scale of the sorted ordering values `v`: `λ` itself (an infinite `λ` or
`λ ≥ INDICATOR_SCALE` give the indicator weights) or, if `relative`, `λ / I` with
`I = ordering_interval(v)`, i.e. a smoothing window of width `I / λ` (indicator weights if `I = 0`).
"""
function absolute_scale(v::AbstractVector{T}, λ::Real, relative::Bool) where {T}
    λ > 0 || throw(ArgumentError("the smoothing scales must be positive, got $λ"))
    (isfinite(λ) && λ < INDICATOR_SCALE) || return T(INDICATOR_SCALE)
    relative || return T(λ)
    I = ordering_interval(v)
    return I > 0 ? T(min(λ / I, INDICATOR_SCALE)) : T(INDICATOR_SCALE)
end


"The weights of every smoothing scale of `λs` for the sorted thresholds `v`."
smoothers(v::Vector{T}, λs, relative::Bool) where {T} = [Smoother(v, absolute_scale(v, λ, relative)) for λ in λs]



mutable struct ProcessF{T}
    y::Vector{T}                        # ordering values, sorted (the thresholds)
    e::Vector{T}                        # observed y minus the ordering values, in the order of the observations
    W::Array{T,3}                       # N × n_p × n_λ: the processes at the thresholds (empty unless stored)
    smoothers::Vector{Smoother{T}}      # the weights of every smoothing scale
    perm::Vector{Int32}                 # the observations in the order of y
end




mutable struct ProcessO{T}
    y::Vector{T}
    e::Vector{T}
    W::Array{T,3}
    smoothers::Vector{Smoother{T}}
    perm::Vector{Int32}
end




mutable struct ProcessO_l{T}
    y::Vector{T}
    e::Vector{T}
    W::Array{T,3}
    smoothers::Vector{Smoother{T}}
    perm::Vector{Int32}
    l::Int32
end





Process{T} = Union{ProcessF{T},ProcessO{T},ProcessO_l{T}} where {T}





"The fields of a process ordered by `y_fun(lmm, l)` with the smoothing scales `λs`; the paths are stored if `store`."
function Process(lmm::LMM{T}, n_p, y_fun, l, λs, relative::Bool, store::Bool) where {T}
    y, e, perm, sms = ordering(lmm, y_fun, l, λs, relative)
    W = store ? Array{T,3}(undef, length(y), n_p, length(sms)) : Array{T,3}(undef, 0, 0, 0)
    return (y, e, W, sms, perm)
end



"The sorted ordering values, the residuals, the sort permutation and the weights of a process."
function ordering(lmm::LMM{T}, y_fun, l, λs, relative::Bool) where {T}
    y = y_fun(lmm, l)
    e = lmm.y - y
    perm = Vector{Int32}(sortperm(y))
    v = y[perm]
    return (v, e, perm, smoothers(v, λs, relative))
end


"Set the smoothing scales `λs` of a process (same model)."
function set_weights!(pr::Process{T}, λs, relative::Bool) where {T}
    pr.smoothers = smoothers(pr.y, λs, relative)
    return ensure_paths!(pr)
end


"Reallocate the stored paths of a process when the number of smoothing scales changed."
function ensure_paths!(pr::Process{T}) where {T}
    if stores_paths(pr) && size(pr.W, 3) != length(pr.smoothers)
        pr.W = Array{T,3}(undef, size(pr.W, 1), size(pr.W, 2), length(pr.smoothers))
    end

    return pr
end



"Rebind a process to a new model of the same size (and the smoothing scales `λs`), reusing its paths."
function reset!(pr::Process{T}, lmm::LMM{T}, y_fun, l, λs, relative::Bool) where {T}
    pr.y, pr.e, pr.perm, pr.smoothers = ordering(lmm, y_fun, l, λs, relative)
    return ensure_paths!(pr)
end


reset!(pr::ProcessF{T}, lmm, λs, relative::Bool) where {T} = reset!(pr, lmm, calculate_yF, 0, λs, relative)

reset!(pr::ProcessO{T}, lmm, λs, relative::Bool) where {T} = reset!(pr, lmm, calculate_yO, 0, λs, relative)

reset!(pr::ProcessO_l{T}, lmm, λs, relative::Bool) where {T} = reset!(pr, lmm, calculate_yO_l, pr.l, λs, relative)


ProcessF(lmm, n_p, λs, relative::Bool=false, store::Bool=true) = ProcessF(Process(lmm, n_p, calculate_yF, 0, λs, relative, store)...)



ProcessO(lmm, n_p, λs, relative::Bool=false, store::Bool=true) = ProcessO(Process(lmm, n_p, calculate_yO, 0, λs, relative, store)...)


ProcessO_l(lmm, n_p, l::Int32, λs, relative::Bool=false, store::Bool=true) =
    ProcessO_l(Process(lmm, n_p, calculate_yO_l, l, λs, relative, store)..., l)



"Whether the paths of the process are stored."
stores_paths(pr::Process) = !isempty(pr.W)


"""
    paths(pr, k=1)

The paths (`N × n_p`, column 1 the observed process, at the sorted thresholds `pr.y`) of the `k`th
smoothing scale of a process whose paths were stored (`gof(…; processes=true)`).
"""
function paths(pr::Process, k::Integer=1)
    stores_paths(pr) || throw(ArgumentError("the processes were not stored: run gof(…; processes=true)"))
    return view(pr.W, :, :, k)
end


"The absolute smoothing scales of a process (`INDICATOR_SCALE` for the indicator weights)."
scales(pr::Process) = [sm.λ for sm in pr.smoothers]




function calculate_yF(lmm, _)
    y = lmm.X * lmm.β
    return canonicalize_duplicate_fits!(y, transpose(lmm.X), lmm.β)
end



function calculate_yO(lmm, _)
    y = calculate_yF(lmm, 0)

    for ran_ef in lmm.ran_efs
        y += ran_ef.Zb
    end

    return y
end


"The paper's ordering for `O_l`: fixed-effect fit plus the BLUP contribution of level `l`, `Xβ̂ + Z_l b̂_l`; `l = 0` (paper 0, `O_EMPTY`): `Xβ̂`, the ordering of `F`, for `O_∅`."
function calculate_yO_l(lmm, l)
    l == 0 && return calculate_yF(lmm, 0)
    return calculate_yF(lmm, 0) + lmm.ran_efs[l].Zb
end
