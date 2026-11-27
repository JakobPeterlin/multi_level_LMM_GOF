


p(x) = muladd(-x^3, muladd(muladd(6.0, x, -15.0), x, 10.0), 1.0)

"Scales at or above this sentinel request exact indicator weights, not a narrow quintic."
const INDICATOR_SCALE = 1.0e9

"Last index of each equal-value block of sorted thresholds `v`."
function tie_ends(v::AbstractVector)
    ends = Int32[]
    for j in eachindex(v)
        (j == lastindex(v) || v[j] != v[j+1]) && push!(ends, j)
    end
    return ends
end

"Exact indicator weights on sorted thresholds, with all equal thresholds accumulated together."
struct SigfMat_indicator{T}
    ends::Vector{Int32}
end



struct SigfMat_intercept{T}
end

struct SigfMat_dense{T}
    λ::Base.RefValue{T}
    v::Vector{T}
    L::Matrix{T}
end

struct SigfMat_sparse{T}
    λ::Base.RefValue{T}
    v::Vector{T}
    L::Matrix{T}
    U::Matrix{T}
    n_M::Base.RefValue{Int}
end


SigfMat{T} = Union{SigfMat_indicator{T}, SigfMat_intercept{T},
    SigfMat_dense{T},
    SigfMat_sparse{T},
    SigfMat_band{T}
}


function SigfMat(v::Vector{T}, λ::T) where {T}
    λ > 0 || throw(ArgumentError("the smoothing scale must be positive, got $λ"))
    λ >= INDICATOR_SCALE && return SigfMat_indicator{T}(tie_ends(v))
    n = calculate_n(v, λ)
    λ = convert(T, λ)

    if n <= 1
        return SigfMat_intercept{T}()
    else
        return SigfMat_band(Ref(λ), copy(v))
    end
end


function update!(S::SigfMat_intercept{T}) where {T}
    return S
end


function update!(S::SigfMat_dense{T}) where {T}
    i0 = 0
    n = size(S.L, 1)
    λ::T = S.λ[]
    v = S.v

    Threads.@threads for j in 1:n
        v_j = v[j+i0]
        @inbounds @simd for i in j:n
            S.L[i, j] = max(zero(T), p(λ * (v[i+i0] - v_j)))
        end
    end

    return S
end


function update!(S::SigfMat_intercept{T}, v::Vector{T}, λ=nothing) where {T}
    return S
end

update!(S::SigfMat_indicator) = S
function update!(S::SigfMat_indicator, v::Vector, λ=nothing)
    empty!(S.ends)
    append!(S.ends, tie_ends(v))
    return S
end







function update!(S::SigfMat_sparse{T}, i0::Int=1, i1::Int=S.n_M[]) where {T}
    i0 = i0 - 1
    n = i1 - i0
    L = S.L
    U = S.U
    λ = S.λ[]
    v = S.v

    Threads.@threads for j in 1:n
        v_j = v[j+i0]
        @inbounds @simd for i in j:n
            L[i, j] = max(zero(T), p(λ * (v[i+i0] - v_j)))
        end

        @inbounds @simd for i in j:n
            L[i, j] = max(zero(T), p(λ * (v[i+i0] - v_j)))
        end

        for i in 1:min(j, length(v) - i1)
            U[i, j] = max(zero(T), p(λ * (v[i+i1] - v_j)))
        end
    end

    return S
end



function update!(S::SigfMat_dense{T}, v::Vector{T}, λ=S.λ) where {T}
    S.λ[] = λ
    copyto!(S.v, v)
    update!(S)
end




function update!(S::SigfMat_sparse{T}, v::Vector{T}, λ=S.λ[], i0=1, i1=S.n_M[], n_M=S.n_M[]) where {T}
    S.λ[] = λ
    S.n_M[] = n_M
    copyto!(S.v, v)
    update!(S, i0, i1)
end







function mult!(W, _, E, S::SigfMat_intercept{T}) where {T}
    tiled_transpose!(W, E)
    return cumsum_cols!(W)
end

function mult!(W, _, E, S::SigfMat_indicator{T}) where {T}
    @inbounds for m in axes(E, 1)
        a = zero(T)
        first = 1
        for last in S.ends
            for j in first:last
                a += E[m, j]
            end
            for j in first:last
                W[j, m] = a
            end
            first = last + 1
        end
    end
    return W
end

function mult!(W, E_temp, E, S::SigfMat_dense{T}) where {T}
    tiled_transpose!(W, E)
    cumsum_cols_skip1!(W)
    # `S.L` is lower triangular: `E_temp = E * L` as a TRMM (half the flops of a GEMM)
    copyto!(E_temp, E)
    rmul!(E_temp, LowerTriangular(S.L))
    return transpose_add!(W, E_temp)
end


function mult!(W, E_temp, E, S::SigfMat_sparse{T}) where {T}
    tiled_transpose!(W, E)
    cumsum_cols_skip1!(W)

    n_M = S.n_M[]
    n_v = length(S.v)
    i0 = 1
    i1 = S.n_M[]

    mul!(view(E_temp, :, i0:i1), view(E, :, i0:i1), view(S.L, :, 1:n_M))
    mul!(view(E_temp, :, i0:i1), view(E, :, (i0+n_M):(i1+n_M)), view(S.U, :, 1:n_M), one(T), one(T))

    for i in 1:(ceil(Int, (size(E, 2) - 1) / n_M)-1)
        i0 += n_M
        i1 += n_M

        if i1 < n_v
            update!(S, i0, i1)
            mul!(view(E_temp, :, i0:i1), view(E, :, i0:i1), view(S.L, :, 1:n_M))

            i3 = i0 + n_M
            i4 = min(n_v, (i1 + n_M))

            j = i4 - i3 + 1
            if j == n_M
                mul!(view(E_temp, :, i0:i1), view(E, :, i3:i4), view(S.U, :, 1:n_M), one(T), one(T))
            else
                mul!(view(E_temp, :, i0:i1), view(E, :, i3:i4), view(S.U, 1:j, 1:n_M), one(T), one(T))
            end
        else
            i1 = size(E, 2)
            j = i1 - i0 + 1
            update!(S, S.v, S.λ[], i0, i1)
            mul!(view(E_temp, :, i0:i1), view(E, :, i0:i1), view(S.L, 1:j, 1:j))
        end
    end

    return transpose_add!(W, E_temp)
end


function SigfMat_dense(λ::T, v::Vector{T}) where {T}
    n = length(v)
    L = zeros(n, n)
    return SigfMat_dense(Ref(λ), v, L)
end



function SigfMat_sparse(λ::T, v::Vector{T}, n) where {T}
    L = zeros(n, n)
    U = zeros(n, n)
    return SigfMat_sparse(Ref(λ), v, L, U, Ref(n))
end





# Assume that y is sorted

function calculate_λ(y, n, n_y)
    diff_max = y[min(n, n_y)] - y[1]

    if n_y > n
        for i = 1:(n_y-n)
            diff_max = max(diff_max, y[i+n] - y[i])
        end
    end

    return 1 / diff_max
end



"Largest number of consecutive sorted thresholds spanning less than `1/λ` (the band width); `y` sorted."
function calculate_n(y, λ)
    n_y = length(y)
    n_min = isempty(y) ? 0 : 1
    j = 1

    @inbounds for i = 1:(n_y-1)
        j = max(j, i)

        # Match band_ends' boundary predicate, including floating-point rounding.
        while j < n_y && λ * (y[j+1] - y[i]) < 1
            j += 1
        end

        n_min = max(n_min, j - i + 1)
    end

    return n_min
end








