## Threaded kernels for the block-structured right-multiplications used by
## the Schur-complement blocked Cholesky (SCBC) and by the Z-blocks.
##
## All processes are stored as `n_p × N` matrices (replicates in rows), so
## every structured operation is a right-multiplication of column slabs.
## For the many small blocks of a nested design, BLAS calls and per-call
## thread launches dominate; these kernels loop over the blocks in
## parallel and use `@turbo` loops for small blocks, `mul!` (Accelerate)
## for large ones.


"Blocks with at most this many columns use the explicit SIMD kernel; larger blocks use `mul!`."
const SMALL_BLOCK = 16

"A dense column-major matrix or a view of one: the process matrices and their column slabs."
DenseSlab{T} = Union{Matrix{T},SubArray{T,2,Matrix{T}}}


"""
    BlockOperator{T}

A block-diagonal right-multiplication: `A[:, ranges[b]] * mats[b]` for every
block `b`. The blocks may have different sizes and may be rank-deficient.
"""
struct BlockOperator{T}
    mats::Vector{Matrix{T}}
    ranges::Vector{UnitRange{Int32}}
    kmax::Int
end


function BlockOperator(mats::Vector{Matrix{T}}, ranges) where {T}
    ranges32 = [UnitRange{Int32}(r) for r in ranges]
    kmax = maximum(length, ranges32; init=0)
    return BlockOperator{T}(mats, ranges32, kmax)
end



"Split `1:n` into at most `k` contiguous chunks of nearly equal length."
function chunk_ranges(n, k)
    n == 0 && return UnitRange{Int}[]
    k = max(1, min(k, n))
    bounds = round.(Int, range(0, n; length=k + 1))
    return [(bounds[c]+1):bounds[c+1] for c in 1:k]
end



"The matrix `G` with `op(X) = X * G`, obtained by applying `op` to the identity."
function operator_matrix(op!, k::Int, ::Type{T}) where {T}
    G = Matrix{T}(I, k, k)
    temp = similar(G)
    return op!(G, temp)
end



# In-place right-multiplication of one column slab by a small dense matrix,
# `A[:, r] ← A[:, r] * G`, using `buf` (at least `size(A, 1) × length(r)`) as scratch.
@inline function slab_mul!(A::AbstractMatrix{T}, r::UnitRange{Int32}, G::Matrix{T}, buf::Matrix{T}) where {T}
    n = size(A, 1)
    k = length(r)
    r0 = first(r) - one(Int32)

    if k > SMALL_BLOCK
        B = view(buf, 1:n, 1:k)
        copyto!(B, view(A, :, r))
        mul!(view(A, :, r), B, G)
        return A
    end

    @inbounds for jj in 1:k
        @turbo for m in 1:n
            buf[m, jj] = A[m, r0+jj]
        end
    end

    @inbounds for jj in 1:k
        cj = r0 + jj

        @turbo for m in 1:n
            A[m, cj] = zero(T)
        end

        for ii in 1:k
            g = G[ii, jj]
            iszero(g) && continue

            @turbo for m in 1:n
                A[m, cj] = muladd(buf[m, ii], g, A[m, cj])
            end
        end
    end

    return A
end



"""
    apply_blocks!(A, op::BlockOperator)

In place: `A[:, r_b] ← A[:, r_b] * G_b` for every block `b` of `op`, in parallel over blocks.
"""
function apply_blocks!(A::AbstractMatrix{T}, op::BlockOperator{T}) where {T}
    nb = length(op.mats)
    nb == 0 && return A
    n = size(A, 1)
    chunks = chunk_ranges(nb, Threads.nthreads())

    Threads.@threads for c in eachindex(chunks)
        buf = Matrix{T}(undef, n, op.kmax)

        for b in chunks[c]
            slab_mul!(A, op.ranges[b], op.mats[b], buf)
        end
    end

    return A
end



"""
    apply_blocks!(C, A, op::BlockOperator)

Out of place: `C[:, r_b] = A[:, r_b] * G_b`. `C` must not alias `A`.
"""
function apply_blocks!(C::AbstractMatrix{T}, A::AbstractMatrix{T}, op::BlockOperator{T}) where {T}
    n = size(A, 1)

    Threads.@threads for b in eachindex(op.mats)
        G = op.mats[b]
        r = op.ranges[b]
        k = length(r)

        if k > SMALL_BLOCK
            mul!(view(C, :, r), view(A, :, r), G)
            continue
        end

        r0 = first(r) - one(Int32)

        @inbounds for jj in 1:k
            cj = r0 + jj

            @turbo for m in 1:n
                C[m, cj] = zero(T)
            end

            for ii in 1:k
                g = G[ii, jj]
                iszero(g) && continue
                ai = r0 + ii

                @turbo for m in 1:n
                    C[m, cj] = muladd(A[m, ai], g, C[m, cj])
                end
            end
        end
    end

    return C
end



## Diagonal blocks: column scalings


"Threaded `C = A * Diagonal(d)`; `C` may alias `A`."
function scale_cols!(C::AbstractMatrix{T}, A::AbstractMatrix{T}, d::AbstractVector{T}) where {T}
    n = size(A, 1)

    Threads.@threads for j in axes(A, 2)
        d_j = d[j]

        @turbo for m in 1:n
            C[m, j] = A[m, j] * d_j
        end
    end

    return C
end



"Threaded `C = α * A * Diagonal(d) + β * C`."
function scale_cols_add!(C::AbstractMatrix{T}, A::AbstractMatrix{T}, d::AbstractVector{T}, α::T, β::T) where {T}
    n = size(A, 1)

    if iszero(β)
        Threads.@threads for j in axes(A, 2)
            g = α * d[j]

            @turbo for m in 1:n
                C[m, j] = A[m, j] * g
            end
        end
    elseif isone(β)
        Threads.@threads for j in axes(A, 2)
            g = α * d[j]

            @turbo for m in 1:n
                C[m, j] = muladd(A[m, j], g, C[m, j])
            end
        end
    else
        Threads.@threads for j in axes(A, 2)
            g = α * d[j]

            @turbo for m in 1:n
                C[m, j] = muladd(A[m, j], g, β * C[m, j])
            end
        end
    end

    return C
end



## Right-multiplication by the structured off-diagonal blocks of the SCBC
## factor: `C = α * A * M + β * C` with `M` diagonal, block-diagonal
## (possibly rectangular blocks, possibly adjoint blocks) or dense.


block_mul!(C, A, M::Diagonal{T,Vector{T}}, α::T, β::T) where {T} =
    scale_cols_add!(C, A, M.diag, α, β)

block_mul!(C, A, M::Adjoint{T,Diagonal{T,Vector{T}}}, α::T, β::T) where {T} =
    scale_cols_add!(C, A, parent(M).diag, α, β)

block_mul!(C, A, M::Matrix{T}, α::T, β::T) where {T} = mul!(C, A, M, α, β)

block_mul!(C, A, M::Adjoint{T,Matrix{T}}, α::T, β::T) where {T} = mul!(C, A, M, α, β)



function block_mul!(C, A, B::BlockDiagonalMatrix{T}, α::T, β::T) where {T}
    Threads.@threads for k in 1:B.n
        mul!(view(C, :, B.j_ranges[k]), view(A, :, B.i_ranges[k]), B.blocks[k], α, β)
    end

    return C
end



## Products with the block-diagonal random-effect designs, with the group
## permutation applied on the fly (no permuted copy of the process matrix).


"""
    blocks_mul!(M, X, Z::MatrixZ_l, perm)

`M[:, cols_k] = X[:, perm[rows_k]] * Z_k` for every group `k`, in parallel over groups.
"""
function blocks_mul!(M::AbstractMatrix{T}, X::AbstractMatrix{T}, Z::MatrixZ_l{T}, perm::Vector{Int}) where {T}
    n = size(X, 1)

    Threads.@threads for k in 1:Z.n
        Z_k = Z.Zs[k]
        rows = Z.row_ranges[k]
        cols = Z.col_ranges[k]
        r0 = first(rows) - 1

        @inbounds for (jj, cj) in enumerate(cols)
            @turbo for m in 1:n
                M[m, cj] = zero(T)
            end

            for ii in 1:length(rows)
                z = Z_k[ii, jj]
                iszero(z) && continue
                xi = perm[r0+ii]

                @turbo for m in 1:n
                    M[m, cj] = muladd(X[m, xi], z, M[m, cj])
                end
            end
        end
    end

    return M
end



"""
    blocks_mul_t!(X, M, Z::MatrixZ_l, perm)

`X[:, perm[rows_k]] += M[:, cols_k] * Z_kᵀ` for every group `k`, in parallel over groups.
"""
function blocks_mul_t!(X::AbstractMatrix{T}, M::AbstractMatrix{T}, Z::MatrixZ_l{T}, perm::Vector{Int}) where {T}
    n = size(X, 1)

    Threads.@threads for k in 1:Z.n
        Z_k = Z.Zs[k]
        rows = Z.row_ranges[k]
        cols = Z.col_ranges[k]
        r0 = first(rows) - 1

        @inbounds for ii in 1:length(rows)
            xi = perm[r0+ii]

            for (jj, cj) in enumerate(cols)
                z = Z_k[ii, jj]
                iszero(z) && continue

                @turbo for m in 1:n
                    X[m, xi] = muladd(M[m, cj], z, X[m, xi])
                end
            end
        end
    end

    return X
end



## Tiled, threaded transpose `B = Aᵀ`.


const TRANSPOSE_TILE = 64


function tiled_transpose!(B::AbstractMatrix{T}, A::AbstractMatrix{T}) where {T}
    nA, mA = size(A)
    @assert size(B) == (mA, nA)
    nt = cld(mA, TRANSPOSE_TILE)

    Threads.@threads for tj in 1:nt
        j0 = (tj - 1) * TRANSPOSE_TILE + 1
        j1 = min(mA, j0 + TRANSPOSE_TILE - 1)

        for i0 in 1:TRANSPOSE_TILE:nA
            i1 = min(nA, i0 + TRANSPOSE_TILE - 1)

            @turbo for j in j0:j1, i in i0:i1
                B[j, i] = A[i, j]
            end
        end
    end

    return B
end
