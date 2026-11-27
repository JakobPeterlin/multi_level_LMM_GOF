## Exact O(N · n_p) evaluation of the smoothed processes.
##
## With thresholds `v_1 ≤ … ≤ v_N` (the sorted ordering values) and marks
## `e_i`, the smoothed process at `t = v_j` is
##
##     W(v_j) = Σ_{i<j} e_i + Σ_{i ≥ j, λ(v_i − v_j) < 1} e_i p(λ(v_i − v_j)),
##
## with the quintic weight `p(x) = 1 − 10x³ + 15x⁴ − 6x⁵`. Since `p` is a
## polynomial of degree five, the band sum is a combination of the six moment
## sums `S_a(j) = Σ_{i∈band(j)} e_i w_i^a`, `w_i = λ(v_i − c)`, which are
## maintained by a two-pointer sweep. The centre `c` is reset for every chunk
## of thresholds of width `1/λ`, so that `0 ≤ w_i < 2` throughout and no
## cancellation occurs. This replaces the dense `N × N` product used before
## (`SigfMat_dense`, kept for testing) at a cost linear in `N`.


"Coefficients of the quintic weight by power of `x`."
const QUINTIC = (1.0, 0.0, 0.0, -10.0, 15.0, -6.0)

"`binomial(m, a)` for `0 ≤ a ≤ m ≤ 5`."
const BINOM5 = ntuple(m -> ntuple(a -> binomial(m - 1, a - 1), 6), 6)



"The smoothing operator in banded form: the smoothing scale and the sorted thresholds."
struct SigfMat_band{T}
    λ::Base.RefValue{T}
    v::Vector{T}
end



update!(S::SigfMat_band{T}) where {T} = S


function update!(S::SigfMat_band{T}, v::Vector{T}, λ=S.λ[]) where {T}
    S.λ[] = λ
    copyto!(S.v, v)
    return S
end



"Chunks `[j0, j1]` of consecutive thresholds with `v[j1] − v[j0] ≤ δ`."
function threshold_chunks(v::Vector{T}, δ::T) where {T}
    chunks = UnitRange{Int}[]
    j0 = 1
    n = length(v)

    while j0 <= n
        j1 = j0

        while j1 < n && v[j1+1] - v[j0] <= δ
            j1 += 1
        end

        push!(chunks, j0:j1)
        j0 = j1 + 1
    end

    return chunks
end



# Coefficients `coef_a` with `p(w − d) = Σ_a coef_a w^a` for the quintic weight.
@inline function shifted_coefficients(d::T) where {T}
    md = -d
    powers = (one(T), md, md^2, md^3, md^4, md^5)
    return ntuple(a -> begin
            acc = zero(T)
            for m in a:6
                acc += QUINTIC[m] * BINOM5[m][a] * powers[m-a+1]
            end
            acc
        end, 6)
end



# `S[:, a] += E[:, i] * w^(a-1)` for `a = 1..6`, or with the opposite sign, in one pass over `E[:, i]`.
@inline function add_moments!(S::Matrix{T}, E::AbstractMatrix{T}, i::Int, w::T, sign::T) where {T}
    n = size(E, 1)
    c1, c2, c3, c4, c5, c6 = sign, sign * w, sign * w^2, sign * w^3, sign * w^4, sign * w^5

    @turbo for r in 1:n
        e = E[r, i]
        S[r, 1] = muladd(e, c1, S[r, 1])
        S[r, 2] = muladd(e, c2, S[r, 2])
        S[r, 3] = muladd(e, c3, S[r, 3])
        S[r, 4] = muladd(e, c4, S[r, 4])
        S[r, 5] = muladd(e, c5, S[r, 5])
        S[r, 6] = muladd(e, c6, S[r, 6])
    end

    return S
end



"""
    band_part!(B, E, v, λ)

`B[:, j] = Σ_{i ≥ j, λ(v_i − v_j) < 1} E[:, i] p(λ(v_i − v_j))` for sorted `v`, in parallel over chunks.
"""
function band_part!(B::AbstractMatrix{T}, E::AbstractMatrix{T}, v::Vector{T}, λ::T) where {T}
    n = size(E, 1)
    N = length(v)
    δ = inv(λ)
    chunks = threshold_chunks(v, δ)

    Threads.@threads for chunk in chunks
        S = zeros(T, n, 6)
        j0 = first(chunk)
        c = v[j0]
        r = j0 - 1  # last index currently in the band

        for j in chunk
            # drop `j − 1`, which left the band
            if j > j0
                add_moments!(S, E, j - 1, λ * (v[j-1] - c), -one(T))
            end

            # add the indices that entered the band
            while r < N && λ * (v[r+1] - v[j]) < one(T)
                r += 1
                add_moments!(S, E, r, λ * (v[r] - c), one(T))
            end

            k1, k2, k3, k4, k5, k6 = shifted_coefficients(λ * (v[j] - c))

            @turbo for m in 1:n
                B[m, j] = k1 * S[m, 1] + k2 * S[m, 2] + k3 * S[m, 3] + k4 * S[m, 4] + k5 * S[m, 5] + k6 * S[m, 6]
            end
        end
    end

    return B
end



function mult!(W, E_temp, E, S::SigfMat_band{T}) where {T}
    tiled_transpose!(W, E)
    cumsum_cols_skip1!(W)
    band_part!(E_temp, E, S.v, S.λ[])
    return transpose_add!(W, E_temp)
end
