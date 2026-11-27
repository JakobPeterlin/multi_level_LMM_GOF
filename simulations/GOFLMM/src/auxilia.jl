


"Matrices with at most this many entries are permuted serially (no thread launch)."
const SERIAL_LIMIT = 2^14


function add!(v, u)
    @assert size(v) == size(u) "Sizes do not match!"
    @turbo for i = 1:length(v)
        v[i] += u[i]
    end

    return v
end








function fill_cols_mat!(M, v)
    Threads.@threads for j = 1:size(M, 2)
        v_j = v[j]

        @inbounds for i = 1:size(M, 1)
            M[i, j] = v_j
        end
    end

    return M
end












function permute_rows!(A2, A, perm)
    Threads.@threads for j in axes(A, 2)
        @inbounds for i in axes(A, 1)
            A2[i, j] = A[perm[i], j]
        end
    end

    return A2
end







function permute_cols!(M2, M, perm, stop_j=size(M, 2), stop_i=size(M, 1))
    if stop_i * stop_j <= SERIAL_LIMIT
        @inbounds for j in 1:stop_j
            p_j = perm[j]

            for i in 1:stop_i
                M2[i, j] = M[i, p_j]
            end
        end
    else
        Threads.@threads for j in 1:stop_j
            p_j = perm[j]

            @inbounds for i in 1:stop_i
                M2[i, j] = M[i, p_j]
            end
        end
    end

    return M2
end








function permute_cols_fill_cols!(M2, M, perm, stop_j)
    if size(M, 1) * stop_j <= SERIAL_LIMIT
        @inbounds for j in 1:stop_j
            p_j = perm[j]

            for i in axes(M, 1)
                M2[i, j] = M[i, p_j]
            end
        end
    else
        Threads.@threads for j in 1:stop_j
            p_j = perm[j]

            @inbounds for i in axes(M, 1)
                M2[i, j] = M[i, p_j]
            end
        end
    end

    if stop_j < size(M, 2)
        M2[:, (stop_j+1):end] .= zero(eltype(M))
    end

    return M2
end




function invpermute_cols!(M2, M, perm)
    if length(M) <= SERIAL_LIMIT
        @inbounds for j = 1:size(M, 2)
            p_j = perm[j]

            @turbo for i = 1:size(M, 1)
                M2[i, p_j] = M[i, j]
            end
        end
    else
        Threads.@threads for j = 1:size(M, 2)
            p_j = perm[j]

            @turbo for i = 1:size(M, 1)
                M2[i, p_j] = M[i, j]
            end
        end
    end

    return M2
end





function invpermute_cols_fill_cols!(M2, M, perm, stop_j)
    if size(M, 1) * stop_j <= SERIAL_LIMIT
        @inbounds for j in 1:stop_j
            p_j = perm[j]

            if p_j <= stop_j
                for i in axes(M, 1)
                    M2[i, p_j] = M[i, j]
                end
            else
                for i in axes(M, 1)
                    M2[i, p_j] = 0.0
                end
            end
        end
    else
        Threads.@threads for j in 1:stop_j
            p_j = perm[j]

            if p_j <= stop_j
                @inbounds for i in axes(M, 1)
                    M2[i, p_j] = M[i, j]
                end
            else
                @inbounds for i in axes(M, 1)
                    M2[i, p_j] = 0.0
                end
            end
        end
    end

    if stop_j < size(M, 2)
        M2[:, (stop_j+1):end] .= 0.0
    end

    return M2
end





















function invpermuteadd_cols!(M2, M, perm)
    if length(M) <= SERIAL_LIMIT
        @inbounds for j = 1:size(M, 2)
            p_j = perm[j]

            @turbo for i = 1:size(M, 1)
                M2[i, p_j] += M[i, j]
            end
        end
    else
        Threads.@threads for j = 1:size(M, 2)
            p_j = perm[j]

            @turbo for i = 1:size(M, 1)
                M2[i, p_j] += M[i, j]
            end
        end
    end

    return M2
end













function transpose_permuted_cols!(M2, M, perm)
    Threads.@threads for j = 1:size(M2, 2)
        p_j = perm[j]

        @inbounds for i = 1:size(M2, 1)
            M2[i, j] = M[p_j, i]
        end
    end

    return M2
end




function addtranspose_invpermute_cols!(M2, M, perm)
    Threads.@threads for j = 1:size(M, 2)
        p_j = perm[j]

        @turbo for i = 1:size(M, 1)
            M2[p_j, i] += M[i, j]
        end
    end

    return M2
end






function fix_rank_0cols!(M, rank)
    if rank < size(M, 2)
        M[:, (rank+1):end] .= 0
    end

    return M
end






function cumsum_cols!(E)
    Threads.@threads for j in axes(E, 2)
        a = zero(eltype(E))

        @inbounds for i in 1:size(E, 1)
            a += E[i, j]
            E[i, j] = a
        end
    end

    return E
end



function cumsum_cols_skip1!(E)
    Threads.@threads for j in axes(E, 2)
        a = E[1, j]
        b = zero(eltype(E))
        E[1, j] = zero(eltype(E))

        @inbounds for i in 2:size(E, 1)
            b = E[i, j]
            E[i, j] = a
            a += b
        end
    end

    return E
end




function cumsum_rows!(E2, E, j0=0)
    n = size(E, 1)

    for j in (1+j0):n
        @inbounds @simd for i in 1:n
            E2[i, j] = E2[i, j-1] + E[i, j-j0]
        end
    end

    return E2
end







function fast_transpose!(E, E2)
    Threads.@threads for j in 1:size(E, 2)
        @inbounds @simd for i in 1:size(E, 1)
            E[i, j] = E2[j, i]
        end
    end

    return E
end



"`E += E2ᵀ`, in tiles of `TRANSPOSE_TILE²` (see [`tiled_transpose!`](@ref)), in parallel over the column tiles of `E`."
function transpose_add!(E, E2)
    n, m = size(E)

    Threads.@threads for tj in 1:cld(m, TRANSPOSE_TILE)
        j0 = (tj - 1) * TRANSPOSE_TILE + 1
        j1 = min(m, j0 + TRANSPOSE_TILE - 1)

        for i0 in 1:TRANSPOSE_TILE:n
            i1 = min(n, i0 + TRANSPOSE_TILE - 1)

            @turbo for j in j0:j1, i in i0:i1
                E[i, j] += E2[j, i]
            end
        end
    end

    return E
end




## UnitRanges for BlockDiagonalMatrix 



function is_contained(r1::UnitRange, r2::UnitRange)
    return first(r1) >= first(r2) && last(r1) <= last(r2)
end


adjust_nested(r1::UnitRange, r2::UnitRange) = r1 .- (first(r2) - 1)

next_range(r::UnitRange{T}, s::T) where {T} = (last(r)+one(T)):(last(r)+s)


## For creating diagonal DBlock in SCBC 

Diag(M::Vector{Matrix{T}}) where {T} = Diagonal([b[1] for b in M])
Diag(M) = Diagonal(M)

function add_identity!(M::Union{Matrix{T},Diagonal{T,Vector{T}}}) where {T}
    for j in axes(M, 2)
        M[j, j] += one(T)
    end

    return M
end
