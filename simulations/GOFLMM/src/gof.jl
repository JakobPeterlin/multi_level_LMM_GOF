mutable struct GOF{T}
    lmm::LMM{T}
    n_p::Int
    multiplier::Symbol

    procsF::ProcessF{T}
    procsO::ProcessO{T}
    procsO_ls::Vector{ProcessO_l{T}}
    λs::Vector{T}                       # the smoothing scales as requested (Inf: indicator weights)
    relative::Bool                      # λs are multipliers of 1/I, I the ordering interval of each process

    ws::Workspace{T}
    plan::ModelPlan{T}
    stats::Array{T,4}                   # 2 × nb R × (2 + L) × n_λ: KS and CvM of every replicate, process and scale
    p_vals::Array{T,3}                  # 2 × (2 + L) × n_λ: the p-values (rows KS, CvM) of every scale
    p_adapt::Matrix{T}                  # 2 × (2 + L): the p-values of the data-driven scale (NaN without finite scales)
    k_adapt::Matrix{Int}                # 2 × (2 + L): index into λs of the scale selected for the observed process
    p_minp::Matrix{T}                   # 2 × (2 + L): the p-values of the min-p data-driven scale (NaN without finite scales)
    k_minp::Matrix{Int}                 # 2 × (2 + L): index into λs of the scale with the smallest p-value of the observed process
end




## GOF


"""
Run the test (see pipeline.jl): draw the secondary processes, reduce the pseudo-residuals of every
block of replicates, solve in the random-effect space, and form the marks, processes and
statistics of every block and smoothing scale; then the p-values of every scale and of the
data-driven scale.
"""
function gof!(gof::GOF{T}) where {T}
    ws = gof.ws
    lmm = gof.lmm

    if gof.multiplier == :gaussian
        draw_gaussian!(ws.Ξ0, ws.Ξ1, gof.n_p)
    else
        draw_signs!(ws.Ξ0, gof.n_p)
        sqrt_factor_terms!(ws, gof.plan, lmm)
    end

    reduce_u!(ws, gof.plan, lmm)
    solve_q!(ws, gof.plan, lmm)
    sweep_processes!(gof)
    calculate_p_vals!(gof)
    adaptive_p_vals!(gof)
    minp_p_vals!(gof)

    return gof
end




"Fit the simulated model `lmm_data` by ML and test it (see `gof(lmm, n_p, λ)`)."
function gof(lmm_data::LMM_Data{T}, n_p, λ, LMM_T=LMM_P; whitening=:cholesky, kwargs...) where {T}
    return gof(LMM_T(fit(lmm_data; progress=false); whitening), n_p, λ; kwargs...)
end




"""
    gof(lmm, n_p, λ; multiplier=:gaussian, processes=true, relative=false)

For a MixedModels fit or simulated LMM_Data, choose whitening=:symmetric
for the manuscript's principal-root F, or whitening=:cholesky for the
historical F_C (the compatibility default). For an already constructed
LMM, select this in its constructor instead. The choices need not give
the same fitted F paths. Both use the same O projection and Gaussian
pseudo-outcome law.

Goodness-of-fit test with `n_p` secondary processes and the smoothing scale `λ`, or the smoothing
scales of the vector `λ` (an infinite scale, or `λ ≥ 1e9`, gives the indicator processes).

`multiplier = :gaussian` (default) generates the paper's pseudo-outcomes
`Xβ̂ + σ̂ V̂^{1/2} ξ`, `ξ ~ N(0, I)`. `multiplier = :rademacher` generates the
wild-bootstrap pseudo-outcomes `Xβ̂ + V̂^{1/2} (R ⊙ V̂^{-1/2} ê)` with
independent random signs `R`. In both cases the fixed effects are re-estimated
by GLS with the fitted covariance held fixed.

With `relative = true` the scales are multipliers `c`: the process ordered by the values `y`
uses `λ = c / I`, with `I` the central 90% range of `y` ([`ordering_interval`](@ref)), i.e. a
smoothing window of width `I / c`.

The result holds, for every scale `k`, the p-values `p_vals[:, :, k]` (rows KS, CvM; columns
`F`, `O`, `O_1`, …, `O_L`) and the statistics of all secondary processes (`stats`). Over the
finite scales it also selects the smoothing scale from the data: for every statistic and process,
the statistics of the observed and the secondary processes are standardized by their standard
deviation over all `n_p` processes and maximized over the scales; `p_adapt` holds the Monte Carlo
p-values of these maxima and `k_adapt` the index of the scale attaining the observed maximum.
Because the standardization is symmetric in the `n_p` processes, the observed and the secondary
maxima are exchangeable under the null hypothesis, and no correction for the number of scales
is needed. A second data-driven scale, `p_minp` with the selected index `k_minp`, combines the
scales by the smallest Monte Carlo p-value (Tippett): every process gets, at every finite scale,
its p-value among the `n_p` processes, and the minimum over the scales is calibrated in the same
way; this equalizes the scales under the null hypothesis, where each p-value is uniform.

With `processes = true` the paths of all processes are kept (`paths(g.procsF, k)` etc.,
`N × n_p` per scale, needed by `plot`); `processes = false` computes only the statistics and
p-values, with a fraction of the memory.
"""
function gof(lmm::MixedModels.LinearMixedModel, n_p, λ, LMM_T=LMM_P; whitening=:cholesky, kwargs...)
    return gof(LMM_T(lmm; whitening), n_p, λ; kwargs...)
end


function gof(lmm::LMM{T}, n_p, λ; multiplier::Symbol=:gaussian, processes::Bool=true, relative::Bool=false) where {T}
    return gof!(prepare_gof(lmm, n_p, λ, multiplier, processes, relative))
end



"""
    gof(gof::GOF, lmm)

Run the test for a new model, reusing the workspace of `gof` when the
dimensions (observations, random-effect columns, levels, replicates) agree;
otherwise a fresh workspace is allocated.
"""
function gof(gof::GOF{T}, lmm::LMM{T}) where {T}
    if same_dimensions(gof, lmm)
        return gof!(reset!(gof, lmm))
    else
        return gof!(prepare_gof(lmm, gof.n_p, gof.λs, gof.multiplier, stores_processes(gof), gof.relative))
    end
end



"""
    gof(gof::GOF, lmm, λ; relative=gof.relative)

As `gof(gof, lmm)`, with the smoothing scale(s) `λ`. The workspace does not depend on the scales, so
one workspace serves all smoothing scales (tests with several scales need the memory of one).
"""
function gof(gof::GOF{T}, lmm::LMM{T}, λ; relative::Bool=gof.relative) where {T}
    gof.λs = scales_vector(T, λ)
    gof.relative = relative
    return GOFLMM.gof(gof, lmm)
end



scales_vector(::Type{T}, λ::Real) where {T} = [T(λ)]


function scales_vector(::Type{T}, λs::AbstractVector) where {T}
    isempty(λs) && throw(ArgumentError("at least one smoothing scale is needed"))
    allunique(λs) || throw(ArgumentError("the smoothing scales must be distinct, got $λs"))
    return T[T(λ) for λ in λs]
end



stores_processes(gof::GOF) = stores_paths(gof.procsF)



function same_dimensions(gof::GOF{T}, lmm::LMM{T}) where {T}
    return lmm.N == gof.lmm.N && lmm.L == gof.lmm.L && length(gof.procsO_ls) == lmm.L + O_EMPTY[] &&
        size(lmm.chol_B, 1) == size(gof.lmm.chol_B, 1) &&
        (!(lmm isa LMM_P2) || !isempty(gof.ws.MO))
end



"""
Rebind the workspace to a new model of the same dimensions. For the same model (other smoothing
scales), only the weights of the processes are updated.
"""
function reset!(gof::GOF{T}, lmm::LMM{T}) where {T}
    procs = (gof.procsF, gof.procsO, gof.procsO_ls...)

    if lmm === gof.lmm
        foreach(pr -> set_weights!(pr, gof.λs, gof.relative), procs)
    else
        gof.lmm = lmm
        foreach(pr -> reset!(pr, lmm, gof.λs, gof.relative), procs)
        gof.plan = ModelPlan(lmm, size(gof.ws.Ξ1, 1), gof.multiplier)
    end

    return allocate_results!(gof)
end


"(Re)allocate the statistics and p-values when the number of smoothing scales changed."
function allocate_results!(gof::GOF{T}) where {T}
    n_λ = length(gof.λs)

    if size(gof.stats, 4) != n_λ
        gof.stats = zeros(T, 2, size(gof.ws.Ξ1, 1), length(gof.procsO_ls) + 2, n_λ)     # paper 0: + O_∅ (oscale.jl)
        gof.p_vals = zeros(T, 2, length(gof.procsO_ls) + 2, n_λ)
    end

    return gof
end




##




function prepare_gof(lmm::LMM{T}, n_p, λ, multiplier::Symbol=:gaussian, processes::Bool=true, relative::Bool=false) where {T}
    multiplier in (:gaussian, :rademacher) ||
        throw(ArgumentError("multiplier must be :gaussian or :rademacher, got :$multiplier"))
    λs = scales_vector(T, λ)
    procF = ProcessF(lmm, n_p, λs, relative, processes)
    procO = ProcessO(lmm, n_p, λs, relative, processes)
    procO_ls = [ProcessO_l(lmm, n_p, l, λs, relative, processes) for l = Int32.(O_EMPTY[] ? [1:lmm.L; 0] : 1:lmm.L)]   # paper 0: l = 0 is O_∅
    ws = Workspace{T}(Int(lmm.N), size(lmm.chol_B, 1), n_p, Int(lmm.L), lmm isa LMM_P2)
    n_pp = size(ws.Ξ1, 1)
    plan = ModelPlan(lmm, n_pp, multiplier)
    L2 = length(procO_ls) + 2

    return GOF(lmm, n_p, multiplier, procF, procO, procO_ls, λs, relative, ws, plan,
        zeros(T, 2, n_pp, L2, length(λs)), zeros(T, 2, L2, length(λs)), fill(T(NaN), 2, L2), zeros(Int, 2, L2),
        fill(T(NaN), 2, L2), zeros(Int, 2, L2))
end



## Test statistics


"""
The paper's Monte Carlo p-values `(1 + #{b ≤ B : T#_b ≥ T})/(B + 1)`, `B = n_p − 1`, of the KS and CvM
statistics of every process and smoothing scale: replicate 1 is the observed process, so counting
over all `n_p` replicates includes the 1.
"""
function calculate_p_vals!(gof::GOF{T}) where {T}
    stats = gof.stats
    n_p = gof.n_p

    for k in axes(gof.p_vals, 3), id in axes(gof.p_vals, 2), s in 1:2
        t = stats[s, 1, id, k]
        gof.p_vals[s, id, k] = count(x -> x >= t, view(stats, s, 1:n_p, id, k)) / n_p
    end

    return gof.p_vals
end


"Indices into `λs` of the finite smoothing scales, over which the data-driven scale is selected."
finite_scales(gof::GOF) = findall(λ -> isfinite(λ) && λ < INDICATOR_SCALE, gof.λs)


"""
The data-driven smoothing scale: for every statistic and process, the statistics of the observed and
the secondary processes are divided by their standard deviation over all `n_p` processes and
maximized over the finite scales; the Monte Carlo p-value of the observed maximum goes to
`p_adapt` and the index of the scale attaining it to `k_adapt` (`NaN` and 0 without finite scales).
"""
function adaptive_p_vals!(gof::GOF{T}) where {T}
    ks = finite_scales(gof)
    fill!(gof.p_adapt, T(NaN))
    fill!(gof.k_adapt, 0)
    isempty(ks) && return gof.p_adapt
    n_p = gof.n_p
    stats = gof.stats
    M = Vector{T}(undef, n_p)

    for id in axes(gof.p_adapt, 2), s in 1:2
        fill!(M, zero(T))
        best = 0
        bestval = T(-Inf)

        for k in ks
            v = view(stats, s, 1:n_p, id, k)
            sd = std(v)
            (isfinite(sd) && sd > 0) || continue

            @inbounds for r in 1:n_p
                M[r] = max(M[r], v[r] / sd)
            end

            if v[1] / sd > bestval
                bestval = v[1] / sd
                best = k
            end
        end

        gof.p_adapt[s, id] = count(x -> x >= M[1], M) / n_p
        gof.k_adapt[s, id] = best
    end

    return gof.p_adapt
end


"""
The min-p data-driven scale: at every finite scale, the p-value of every process among the `n_p`
processes (`#{r' : T_r' ≥ T_r} / n_p`); the minimum over the scales of the observed process is
compared with the minima of the secondary processes (`p_minp`), and the scale attaining the
observed minimum goes to `k_minp` (the first one in `λs` if several).
"""
function minp_p_vals!(gof::GOF{T}) where {T}
    ks = finite_scales(gof)
    fill!(gof.p_minp, T(NaN))
    fill!(gof.k_minp, 0)
    isempty(ks) && return gof.p_minp
    n_p = gof.n_p
    stats = gof.stats
    M = Vector{T}(undef, n_p)
    sv = Vector{T}(undef, n_p)

    for id in axes(gof.p_minp, 2), s in 1:2
        fill!(M, one(T))
        best = 0
        bestval = T(Inf)

        for k in ks
            v = view(stats, s, 1:n_p, id, k)
            copyto!(sv, v)
            sort!(sv)

            @inbounds for r in 1:n_p
                p = (n_p - searchsortedfirst(sv, v[r]) + 1) / n_p
                M[r] = min(M[r], p)
                r == 1 && p < bestval && (bestval = p; best = k)
            end
        end

        gof.p_minp[s, id] = count(x -> x <= M[1], M) / n_p
        gof.k_minp[s, id] = best
    end

    return gof.p_minp
end



## Printing and plotting


"The names of the columns of the p-values: `F`, `O`, `O_1`, …, `O_L`."
process_names(gof::GOF) = ["F"; "O"; [pr.l == 0 ? "O0" : "O_$(pr.l)" for pr in gof.procsO_ls]]


"A label of the `k`th smoothing scale."
function scale_label(gof::GOF, k::Integer)
    λ = gof.λs[k]
    (isfinite(λ) && λ < INDICATOR_SCALE) || return "λ = ∞"
    return gof.relative ? "λ = $(λ)/I" : "λ = $(λ)"
end


function show(gof::GOF)
    names = process_names(gof)
    println("The result of the goodness of fit test with ", gof.n_p, " processes per test \n")

    for k in axes(gof.p_vals, 3)
        println("p values (KS, CvM), ", scale_label(gof, k), ": ")

        for (id, nm) in enumerate(names)
            println(nm, ": ", round.(gof.p_vals[:, id, k]; digits=5))
        end
    end

    if !isempty(finite_scales(gof))
        println("p values (KS, CvM), data-driven λ [selected scale]: ")

        for (id, nm) in enumerate(names)
            sel = [k > 0 ? scale_label(gof, k) : "-" for k in gof.k_adapt[:, id]]
            println(nm, ": ", round.(gof.p_adapt[:, id]; digits=5), "  [", join(sel, ", "), "]")
        end

        println("p values (KS, CvM), data-driven λ by min-p [selected scale]: ")

        for (id, nm) in enumerate(names)
            sel = [k > 0 ? scale_label(gof, k) : "-" for k in gof.k_minp[:, id]]
            println(nm, ": ", round.(gof.p_minp[:, id]; digits=5), "  [", join(sel, ", "), "]")
        end
    end
end

display(gof::GOF) = show(gof)


"Plot the `O` and `F` processes of the `k`th smoothing scale (stored paths only)."
function plot(gof::GOF; k::Integer=1)
    stores_processes(gof) || throw(ArgumentError("the processes were not stored: run gof(…; processes=true)"))
    pO = plot_procs(gof.procsO, k)
    pO1, pO2 = round.(gof.p_vals[:, 2, k]; digits=3)
    tO = string("\$p^O_{KS} = ", pO1, ", \\; p^O_{CVM} = ", pO2, "\$")
    title!(pO, LaTeXString(tO), titlefont=font(12, "Computer Modern"))
    pF = plot_procs(gof.procsF, k)
    pF1, pF2 = round.(gof.p_vals[:, 1, k]; digits=3)
    tF = string("\$p^F_{KS} = ", pF1, ", \\; p^F_{CVM} = ", pF2, "\$")
    title!(pF, LaTeXString(tF), titlefont=font(12, "Computer Modern"))
    return plot(pO, pF, size=(800, 300))
end
