





function ftranspose!(At, A)
    Threads.@threads for j = 1:size(A, 2)
        for i = 1:size(A, 1)
            At[j, i] = A[i, j]
        end
    end

    return At
end








function sub!(Y, X)
    Threads.@threads for j = 1:size(Y, 2)
        @turbo for i = 1:size(Y, 1)
            Y[i, j] -= X[i, j]
        end
    end

    return Y
end




function add!(Y::Matrix{T}, X::Matrix{T}) where {T}
    Threads.@threads for j = 1:size(Y, 2)
        @turbo for i = 1:size(Y, 1)
            Y[i, j] += X[i, j]
        end
    end

    return Y
end



function add_by_cols!(X::Matrix{T}, v::Vector{T}) where {T}
    Threads.@threads for j = 1:size(X, 2)
        v_j = v[j]

        @turbo for i = 1:size(X, 1)
            X[i, j] += v_j
        end
    end

    return X
end





function sc_mult!(v, C)
    @turbo for i = 1:length(v)
        v[i] *= C
    end

    return v
end

















function mult_blocks!(Y, A, B::MatrixZ_l{T}) where {T}
    Threads.@threads for k in 1:length(B.col_ranges)
        mul!(view(Y, :, B.col_ranges[k]), view(A, :, B.row_ranges[k]), B.Zs[k])
    end

    return Y
end




function mult_Tblocks!(Y, A, B::MatrixZ_l{T}) where {T}
    Threads.@threads for k in 1:length(B.col_ranges)
        mul!(view(Y, :, B.row_ranges[k]), view(A, :, B.col_ranges[k]), B.Zs[k]')
    end

    return Y
end





function diag_add!(A, α, stop_k=size(A, 1))
    @inbounds @simd for i in 1:stop_k
        A[i, i] += α
    end

    return A
end



"Columns per random stream of the threaded generators (fixed, so that the draws do not depend on the number of threads)."
const RNG_CHUNK = 256

"Consecutive ranges of `size` columns covering `1:n`."
fixed_chunks(n, size=RNG_CHUNK) = [i:min(i + size - 1, n) for i in 1:size:n]

"One seed per column chunk, drawn sequentially from the task's random number generator."
chunk_seeds(chunks) = rand(UInt64, length(chunks))


"""
    threaded_randn!(A)

Fill `A` with independent standard normal draws, in parallel over column chunks. Every chunk of
`RNG_CHUNK` columns has its own `Xoshiro` stream seeded from the task's generator, so the result
depends on the seed of the calling task only, not on the number of threads.
"""
function threaded_randn!(A::AbstractMatrix)
    chunks = fixed_chunks(size(A, 2))
    seeds = chunk_seeds(chunks)
    n = size(A, 1)

    Threads.@threads for c in eachindex(chunks)
        if A isa StridedMatrix{Float64}
            randn_columns!(A, Xoshiro(seeds[c]), chunks[c], n)
        else
            randn!(Xoshiro(seeds[c]), view(A, :, chunks[c]))
        end
    end

    return A
end
