


struct DiagonalDBlock{T}
    M::Diagonal{T,Vector{T}}
    invM::Diagonal{T,Vector{T}}
    sqrtM::Diagonal{T,Vector{T}}
    invsqrtM::Diagonal{T,Vector{T}}
    range::UnitRange{Int32}
end



struct BlockDiagonalDBlock{T}
    M::BlockDiagonalMatrix{T}
    chol_M::Vector{CholPivoted{T}}
    range::UnitRange{Int32}
    # the exact `k×k` matrices applied by the pivoted-Cholesky routines, one per block
    solv_op::BlockOperator{T}
    multL_op::BlockOperator{T}
    multU_op::BlockOperator{T}
    rdivL_op::BlockOperator{T}
    rdivU_op::BlockOperator{T}
end


struct DenseDBlock{T}
    M::Matrix{T}
    chol_M::CholPivoted{T}
    range::UnitRange{Int32}
end



struct DiagonalSBlock{T}
    M::Diagonal{T,Vector{T}}
    i_range::UnitRange{Int32}
    j_range::UnitRange{Int32}
end



struct BlockDiagonalSBlock{T}
    M::BlockDiagonalMatrix{T}
    i_range::UnitRange{Int32}
    j_range::UnitRange{Int32}
end



struct DenseSBlock{T}
    M::Matrix{T}
    i_range::UnitRange{Int32}
    j_range::UnitRange{Int32}
end


DBlock{T} = Union{BlockDiagonalDBlock{T},DiagonalDBlock{T},DenseDBlock{T}}
SBlock{T} = Union{BlockDiagonalSBlock{T},DenseSBlock{T},DiagonalSBlock{T}}

BlockDiagonalBlock{T} = Union{BlockDiagonalDBlock{T},BlockDiagonalSBlock{T}}
DiagonalBlock{T} = Union{DiagonalDBlock{T},DiagonalSBlock{T}}
DenseBlock{T} = Union{DenseDBlock{T},DenseSBlock{T}}


Mat{T} = Union{Diagonal{T,Vector{T}},BlockDiagonalMatrix{T},Matrix{T}}

struct SCBC{T}
    dblocks::Vector{DBlock{T}}
    sblocks::Vector{SBlock{T}}
    inv_sblocks::Vector{SBlock{T}}
end




function get_ij_th_SCB_index(i, j)
    i1 = max(i, j) - 1
    j1 = min(i, j)

    return div(i1 * (i1 - 1), 2) + j1
end






function SCBC(ran_efs::Vector{RandomTerm{T}}, nestedness, block_fun=block_A) where {T}
    dblocks = DBlock{T}[]
    sblocks = SBlock{T}[]
    sblocks0 = SBlock{T}[]
    sblocks2 = SBlock{T}[]
    L = length(ran_efs)
    off_i = 0
    d_nested = true

    for i in 1:L
        off_j = 0
        for j in 1:(i-1)
            sblock = prepare_SBlock(i, j, ran_efs, nestedness, dblocks, off_i, off_j, block_fun)
            push!(sblocks, sblock)
            push!(sblocks0, deepcopy(sblock))
            push!(sblocks2, deepcopy(sblock))
            off_j += ran_efs[j].groups.k * ran_efs[j].groups.n
        end


        compute_SBlocks!(i, sblocks, sblocks2, sblocks0, dblocks)
        push!(dblocks, DBlock(i, ran_efs, dblocks, sblocks2, sblocks, sblocks0, off_i, d_nested, block_fun))
        off_i += ran_efs[i].groups.k * ran_efs[i].groups.n

        if d_nested && i < L
            d_nested = d_nested & nestedness[i+1, i]
        end
    end

    compute_invSBlocks!(sblocks2, sblocks, L)
    finalize_sblocks!(sblocks, L)
    return SCBC(dblocks, sblocks, sblocks2)
end





block_A(j, ran_efs, l) = ran_efs[l].Zmat[j]' * ran_efs[l].Zmat[j]

block_A(k, ran_efs, l1, l2) = ran_efs[l1].Z[:, k]' * ran_efs[l2].Z[:, k]

block_A(r_i::UnitRange, j, ran_efs, l1, l2) = nested_product(ran_efs[l1].Zmat[r_i], ran_efs[l2].Zmat[j])

block_A(i, r_j::UnitRange, ran_efs, l1, l2) = nested_product(ran_efs[l1].Zmat[i], ran_efs[l2].Zmat[r_j])



"""
    nested_product(fine, coarse)

`BlockDiagonal(fine)ᵀ coarse` for the per-group designs `fine` of the fine groups nested in one
group of a coarser level, whose rows are the rows of the coarse group's design `coarse`, in order
(aligned levels): one small product per fine group, without the dense block-diagonal matrix.
`nested_product(coarse, fine)` is `coarseᵀ BlockDiagonal(fine)`.
"""
function nested_product(fine::AbstractVector{Matrix{T}}, coarse::Matrix{T}) where {T}
    k = size(first(fine), 2)
    out = zeros(T, length(fine) * k, size(coarse, 2))
    r = 0

    # a few coefficients and observations per group: plain loops, not one BLAS call per group
    for (g, Z_g) in enumerate(fine)
        n_g = size(Z_g, 1)
        r + n_g <= size(coarse, 1) || throw(DimensionMismatch("the fine groups have more rows than the coarse group"))

        @inbounds for b in axes(coarse, 2), a in 1:k
            acc = zero(T)

            for i in 1:n_g
                acc = muladd(Z_g[i, a], coarse[r+i, b], acc)
            end

            out[(g-1)*k+a, b] = acc
        end

        r += n_g
    end

    r == size(coarse, 1) || throw(DimensionMismatch("the fine groups do not cover the rows of the coarse group"))
    return out
end

nested_product(coarse::Matrix{T}, fine::AbstractVector{Matrix{T}}) where {T} = Matrix(nested_product(fine, coarse)')




function block_A(block, k, ran_efs, l1, l2)
    @inbounds for j in axes(block, 2)
        z_jk = ran_efs[l2].Z[j, k]
        @simd for i in axes(block, 1)
            block[i, j] += ran_efs[l1].Z[i, k] * z_jk
        end
    end

    return block
end






block_B(j, ran_efs, l) = (ran_efs[l].Zλmat[j]' * ran_efs[l].Zλmat[j])


block_B(r_i::UnitRange, j, ran_efs, l1, l2) = nested_product(ran_efs[l1].Zλmat[r_i], ran_efs[l2].Zλmat[j])

block_B(i, r_j::UnitRange, ran_efs, l1, l2) = nested_product(ran_efs[l1].Zλmat[i], ran_efs[l2].Zλmat[r_j])




function block_B(block, k, ran_efs, l1, l2)
    @inbounds for j in axes(block, 2)
        z_jk = ran_efs[l2].Zλ[j, k]
        @simd for i in axes(block, 1)
            block[i, j] += ran_efs[l1].Zλ[i, k] * z_jk
        end
    end

    return block
end




block_S(j, ran_efs, l) = add_identity!(block_B(j, ran_efs, l))


block_S(r_i::UnitRange, j, ran_efs, l1, l2) = block_B(r_i::UnitRange, j, ran_efs, l1, l2)

block_S(i, r_j::UnitRange, ran_efs, l1, l2) = block_B(i, r_j::UnitRange, ran_efs, l1, l2)




block_S(block, k, ran_efs, l1, l2) = block_B(block, k, ran_efs, l1, l2)











function DBlock(j, ran_efs, dblocks, sblocks2, sblocks, sblocks0, offset, d_nestedned, block_fun=block_A)
    if d_nestedned
        if ran_efs[j].groups.k == 1 && all(i -> typeof(dblocks[i]) <: DiagonalDBlock, 1:(j-1))
            M = Diagonal([block_fun(i, ran_efs, j)[1] for i in 1:ran_efs[j].groups.n])
            return DiagonalDBlock(j, sblocks, sblocks0, offset, M)
        else
            M = BlockDiagonalMatrix([block_fun(i, ran_efs, j) for i in 1:ran_efs[j].groups.n], j, ran_efs)
            return BlockDiagonalDBlock(j, sblocks, sblocks0, offset, M)
        end
    else
        M = Matrix(BlockDiagonalMatrix([block_fun(i, ran_efs, j) for i in 1:ran_efs[j].groups.n]))
        return DenseDBlock(j, sblocks, sblocks0, offset, M)
    end
end









function DiagonalDBlock(j, sblocks::Vector{SBlock{T}}, sblocks0, offset, M) where {T}

    if j > 1
        for i in 1:(j-1)
            ij = get_ij_th_SCB_index(i, j)
            mul!(M, sblocks[ij].M, sblocks0[ij].M', -one(T), one(T))
        end
    end

    d_min = maximum(M.diag) * 10^(-12)
    diag = [x < d_min ? zero(T) : x for x in M.diag]
    inv_diag = [x == 0 ? zero(T) : 1 / x for x in diag]

    M = Diagonal(diag)
    inv_M = Diagonal(inv_diag)
    sqrt_M = Diagonal(sqrt.(diag))
    sqrt_inv_M = Diagonal(sqrt.(inv_diag))
    range = UnitRange{Int32}(axes(M, 1) .+ offset)
    return DiagonalDBlock(M, inv_M, sqrt_M, sqrt_inv_M, range)
end






function BlockDiagonalMatrix(blocks, j, ran_efs::Vector{RandomTerm{T}}) where {T}
    if j == 1
        return BlockDiagonalMatrix(blocks)
    else
        j0 = findfirst(ran_ef -> ran_ef.groups.k != 1, ran_efs)
        i_n_min = findmin(i -> ran_efs[i].groups.n, j0:j)[2] + j0 - 1

        if i_n_min == j
            return BlockDiagonalMatrix(blocks)
        else
            blocks0 = Matrix{T}[]
            i2 = 0
            j2 = 0
            k_j1 = 0

            for k_i in 1:ran_efs[i_n_min].groups.n
                i2 += size(ran_efs[i_n_min].Zmat.Zs[k_i], 1)
                k_j2 = k_j1

                while k_j2 < ran_efs[j].groups.n && (j2 + size(ran_efs[j].Zmat.Zs[k_j2+1], 1)) <= i2
                    k_j2 += 1
                    j2 += size(ran_efs[j].Zmat.Zs[k_j2], 1)
                end

                n_k_j = (k_j2 - k_j1) * ran_efs[j].groups.k
                push!(blocks0, zeros(T, n_k_j, n_k_j))
                k_j1 = k_j2
            end

            return copyto!(BlockDiagonalMatrix(blocks0), blocks)
        end
    end
end








function BlockDiagonalDBlock(j, sblocks::Vector{SBlock{T}}, sblocks0, offset, M) where {T}
    if j > 1
        for i in 1:(j-1)
            ij = get_ij_th_SCB_index(i, j)
            mul!(M, sblocks[ij].M, sblocks0[ij].M', -one(T), one(T))
        end
    end

    chols = [CholPivoted(Symmetric(block)) for block in M.blocks]
    range = UnitRange{Int32}((Int32(1):last(last(M.i_ranges))) .+ offset)
    return BlockDiagonalDBlock(M, chols, range, block_operators(chols, M.i_ranges)...)
end



"The five per-block operator matrices of a block-diagonal D-block, from its pivoted Cholesky factors."
function block_operators(chols::Vector{CholPivoted{T}}, ranges) where {T}
    ks = [length(r) for r in ranges]
    solv_mats = [operator_matrix((G, temp) -> solv!(G, temp, C), k, T) for (C, k) in zip(chols, ks)]
    multL_mats = [operator_matrix((G, temp) -> multL!(G, temp, C), k, T) for (C, k) in zip(chols, ks)]
    multU_mats = [operator_matrix((G, temp) -> multU!(G, temp, C), k, T) for (C, k) in zip(chols, ks)]
    rdivL_mats = [operator_matrix((G, temp) -> rdivL!(temp, G, C), k, T) for (C, k) in zip(chols, ks)]
    rdivU_mats = [operator_matrix((G, temp) -> rdivU!(temp, G, C), k, T) for (C, k) in zip(chols, ks)]

    return (BlockOperator(solv_mats, ranges), BlockOperator(multL_mats, ranges),
        BlockOperator(multU_mats, ranges), BlockOperator(rdivL_mats, ranges),
        BlockOperator(rdivU_mats, ranges))
end










function DenseDBlock(j, sblocks, sblocks0, offset, M::Matrix{T}) where {T}
    if j > 1
        for i in 1:(j-1)
            ij = get_ij_th_SCB_index(i, j)
            mul!(M, sblocks[ij].M, sblocks0[ij].M', -one(T), one(T))
        end
    end

    chol = CholPivoted(Symmetric(M))
    range = UnitRange{Int32}(axes(M, 1) .+ offset)
    return DenseDBlock(M, chol, range)
end




"""
    sblock_nested(i, j, nestedness)

Whether the off-diagonal block `(i, j)`, `j < i`, of the blocked Cholesky factor keeps the
block-diagonal pattern of level `j` nested in level `i`. The Schur-complement updates add the
products of the blocks `(i, k)` and `(k, j)` (or `(j, k)`) for every other `k < i`; these are
block diagonal in the groups of level `i` only if level `k` lies in the nesting chain as well.
With a crossed level `k` in between (e.g. subject ⊂ cluster, both crossed with item) the
block fills in and must be dense.
"""
function sblock_nested(i, j, nestedness)
    nestedness[i, j] || return false

    for k in 1:(i-1)
        k == j && continue
        nestedness[i, k] && (k < j ? nestedness[j, k] : nestedness[k, j]) || return false
    end

    return true
end



function prepare_SBlock(i, j, ran_efs, nestedness, dblocks, off_i, off_j, block_fun)

    if sblock_nested(i, j, nestedness)
        if all(db -> typeof(db) <: DiagonalDBlock, dblocks) && ran_efs[i].groups.refs == ran_efs[j].groups.refs
            return prepare_DiagonalSBlock(i, j, ran_efs, off_i, off_j, block_fun)
        else
            return prepare_BlockDiagonalSBlock(i, j, ran_efs, off_i, off_j, block_fun)
        end
    end

    return prepare_DenseSBlock(i, j, ran_efs, off_i, off_j, block_fun)
end




function prepare_DiagonalSBlock(i, j, ran_efs, off_i, off_j, block_fun)
    diag = [block_fun(k, ran_efs, i, j) for k in 1:size(ran_efs[i].Z, 1)]
    M = Diagonal(diag)
    i_range = UnitRange{Int32}(off_i .+ (1:size(M, 1)))
    j_range = UnitRange{Int32}(off_j .+ (1:size(M, 2)))
    return DiagonalSBlock(M, i_range, j_range)
end




function prepare_BlockDiagonalSBlock(l_A, l_B, ran_efs::Vector{RandomTerm{T}}, off_i, off_j, block_fun) where {T}
    blocks = Matrix{T}[]

    if ran_efs[l_A].groups.n > ran_efs[l_B].groups.n
        calculate_blocks_along_A!(blocks, l_A, l_B, ran_efs, block_fun)
    else
        calculate_blocks_along_B!(blocks, l_A, l_B, ran_efs, block_fun)
    end

    M = BlockDiagonalMatrix(blocks)
    i_range = Int32(1 + off_i):Int32(last(last(M.i_ranges)) + off_i)
    j_range = Int32(1 + off_j):Int32(last(last(M.j_ranges)) + off_j)
    return BlockDiagonalSBlock(M, i_range, j_range)
end



"""
    nested_group_ranges(fine, coarse)

For aligned nested levels (see `aligned`), the consecutive range of groups of `fine` (a
`MatrixZ_l`) within each group of `coarse`, found from the cumulative numbers of rows of the
per-group designs (groups may have different sizes).
"""
function nested_group_ranges(fine, coarse)
    ranges = UnitRange{Int}[]
    k = 1
    end_fine = 0
    end_coarse = 0

    for kc in 1:coarse.n
        end_coarse += size(coarse[kc], 1)
        k0 = k

        while k <= fine.n && end_fine + size(fine[k], 1) <= end_coarse
            end_fine += size(fine[k], 1)
            k += 1
        end

        end_fine == end_coarse || throw(ArgumentError("the nested levels are not aligned"))
        push!(ranges, k0:(k-1))
    end

    return ranges
end



"Blocks of a block-diagonal S-block; level `l_A` is the finer one (more groups)."
function calculate_blocks_along_A!(blocks, l_A, l_B, ran_efs::Vector{RandomTerm{T}}, block_fun) where {T}
    for (k_B, r_A) in enumerate(nested_group_ranges(ran_efs[l_A].Zmat, ran_efs[l_B].Zmat))
        push!(blocks, block_fun(r_A, k_B, ran_efs, l_A, l_B))
    end

    return blocks
end



"Blocks of a block-diagonal S-block; level `l_B` is the finer one."
function calculate_blocks_along_B!(blocks, l_A, l_B, ran_efs::Vector{RandomTerm{T}}, block_fun) where {T}
    for (k_A, r_B) in enumerate(nested_group_ranges(ran_efs[l_B].Zmat, ran_efs[l_A].Zmat))
        push!(blocks, block_fun(k_A, r_B, ran_efs, l_A, l_B))
    end

    return blocks
end




@inline function prepare_DenseSBlock(l_A, l_B, ran_efs::Vector{RandomTerm{T}}, off_i, off_j, block_fun) where {T}
    ran_ef_A = ran_efs[l_A]
    ran_ef_B = ran_efs[l_B]
    refs_A = ran_ef_A.groups.refs
    M = zeros(T, ran_ef_A.groups.ncols, ran_ef_B.groups.ncols)

    Threads.@threads for b_j in 1:ran_ef_B.groups.n
        col_range = ran_ef_B.groups.col_ranges[b_j]

        for k in ran_ef_B.groups.indexes[b_j]
            row_range = ran_ef_A.groups.col_ranges[refs_A[k]]
            block_fun(view(M, row_range, col_range), k, ran_efs, l_A, l_B)
        end
    end

    i_range = Int32(1 + off_i):Int32(size(M, 1) + off_i)
    j_range = Int32(1 + off_j):Int32(size(M, 2) + off_j)
    return DenseSBlock(M, i_range, j_range)
end





function compute_SBlocks!(i, sblocks, sblocks2, sblocks0, dblocks::Vector{DBlock{T}}) where {T}
    # mul with Li^T
    for j in (i-1):-1:1
        ij = get_ij_th_SCB_index(i, j)
        for k in 1:(j-1)
            ik = get_ij_th_SCB_index(i, k)
            kj = get_ij_th_SCB_index(k, j)
            mul!(sblocks[ij].M, sblocks0[ik].M, sblocks[kj].M', -one(T), one(T))
        end
    end

    #solve with A_D
    for j in 1:(i-1)
        ij = get_ij_th_SCB_index(i, j)
        solv!(sblocks[ij].M, sblocks2[ij].M, dblocks[j])
    end

    #mul with Li
    for j in 1:(i-1)
        ij = get_ij_th_SCB_index(i, j)
        for k in (j+1):(i-1)
            ik = get_ij_th_SCB_index(i, k)
            kj = get_ij_th_SCB_index(k, j)
            mul!(sblocks[ij].M, sblocks[ik].M, sblocks[kj], -one(T), one(T))
        end
    end
end







function compute_invSBlocks!(inv_sblocks, sblocks, L)
    for i in 1:L
        for j in 1:(i-1)
            ij = get_ij_th_SCB_index(i, j)
            M = inv_sblocks[ij].M
            copyto!(M, sblocks[ij].M)
            broadcast!(-, M, M)
        end
    end
end





function compute_invSBlocks!(i, inv_sblocks, temp_sblocks, sblocks::Vector{SBlock{T}}) where {T}
    for j in 1:(i-1)
        ij = get_ij_th_SCB_index(i, j)
        M = inv_sblocks[ij].M
        copyto!(M, sblocks[ij].M)
        broadcast!(-, M, M)
    end
end












function mul!(result, M, dblock::BlockDiagonalBlock{T}, α=one(T), β=zero(T)) where {T}
    return mul!(result, M, dblock.M, α, β)
end


function mul!(result, M, dblock::DiagonalBlock{T}, α=one(T), β=zero(T)) where {T}
    return mul!(result, M, dblock.M, α, β)
end

function mul!(result, M, dblock::DenseBlock{T}, α=one(T), β=zero(T)) where {T}
    return mul!(result, M, dblock.M, α, β)
end



function solv!(block, temp_block, dblock::BlockDiagonalDBlock{T}) where {T}
    solv!(block, temp_block, dblock.M, dblock.chol_M)
end


function solv!(block::DenseSlab{T}, temp_block, dblock::BlockDiagonalDBlock{T}) where {T}
    return apply_blocks!(block, dblock.solv_op)
end


function solv!(block, temp_block, dblock::DiagonalDBlock{T}) where {T}
    copyto!(temp_block, block)
    mul!(block, temp_block, dblock.invM)
end


function solv!(block::DenseSlab{T}, temp_block, dblock::DiagonalDBlock{T}) where {T}
    return scale_cols!(block, block, dblock.invM.diag)
end

function solv!(block, temp_block, dblock::DenseDBlock{T}) where {T}
    return solv!(block, temp_block, dblock.chol_M)
end











function multL!(C, temp, dblock::DiagonalDBlock{T}) where {T}
    copyto!(temp, C)
    return mul!(C, temp, dblock.sqrtM)
end


function multL!(C::DenseSlab{T}, temp, dblock::DiagonalDBlock{T}) where {T}
    return scale_cols!(C, C, dblock.sqrtM.diag)
end


function multL!(C, temp, dblock::BlockDiagonalDBlock{T}) where {T}
    return multL!(C, temp, dblock.M, dblock.chol_M)
end


function multL!(C::DenseSlab{T}, temp, dblock::BlockDiagonalDBlock{T}) where {T}
    return apply_blocks!(C, dblock.multL_op)
end


function multL!(C, temp, dblock::DenseDBlock{T}) where {T}
    return multL!(C, temp, dblock.chol_M)
end








function rdivL!(result, A, dblock::DiagonalDBlock{T}) where {T}
    return mul!(result, A, dblock.invsqrtM)
end


function rdivL!(result::DenseSlab{T}, A::DenseSlab{T}, dblock::DiagonalDBlock{T}) where {T}
    return scale_cols!(result, A, dblock.invsqrtM.diag)
end


function rdivL!(result, A, dblock::BlockDiagonalDBlock{T}) where {T}
    return rdivL!(result, A, dblock.M, dblock.chol_M)
end


function rdivL!(result::DenseSlab{T}, A::DenseSlab{T}, dblock::BlockDiagonalDBlock{T}) where {T}
    return apply_blocks!(result, A, dblock.rdivL_op)
end


function rdivL!(result, A, dblock::DenseDBlock{T}) where {T}
    return rdivL!(result, A, dblock.chol_M)
end











function multU!(C, temp, dblock::DiagonalDBlock{T}) where {T}
    copyto!(temp, C)
    return mul!(C, temp, dblock.sqrtM)
end


function multU!(C::DenseSlab{T}, temp, dblock::DiagonalDBlock{T}) where {T}
    return scale_cols!(C, C, dblock.sqrtM.diag)
end


function multU!(C, temp, dblock::BlockDiagonalDBlock{T}) where {T}
    return multU!(C, temp, dblock.M, dblock.chol_M)
end


function multU!(C::DenseSlab{T}, temp, dblock::BlockDiagonalDBlock{T}) where {T}
    return apply_blocks!(C, dblock.multU_op)
end


function multU!(C, temp, dblock::DenseDBlock{T}) where {T}
    return multU!(C, temp, dblock.chol_M)
end








function rdivU!(result, A, dblock::DiagonalDBlock{T}) where {T}
    return mul!(result, A, dblock.invsqrtM)
end


function rdivU!(result::DenseSlab{T}, A::DenseSlab{T}, dblock::DiagonalDBlock{T}) where {T}
    return scale_cols!(result, A, dblock.invsqrtM.diag)
end


function rdivU!(result, A, dblock::BlockDiagonalDBlock{T}) where {T}
    return rdivU!(result, A, dblock.M, dblock.chol_M)
end


function rdivU!(result::DenseSlab{T}, A::DenseSlab{T}, dblock::BlockDiagonalDBlock{T}) where {T}
    return apply_blocks!(result, A, dblock.rdivU_op)
end


function rdivU!(result, A, dblock::DenseDBlock{T}) where {T}
    return rdivU!(result, A, dblock.chol_M)
end





















function finalize_sblocks!(sblocks::Vector{SBlock{T}}, L) where {T}
    if L > 2
        for i in 3:L
            for j in 1:(i-1)
                ij = get_ij_th_SCB_index(i, j)
                M = sblocks[ij].M

                for k in (j+1):(i-1)
                    ik = get_ij_th_SCB_index(i, k)
                    kj = get_ij_th_SCB_index(k, j)
                    mul!(M, sblocks[ik].M, sblocks[kj].M, one(T), one(T))
                end
            end
        end
    end
end







## Multiplication etc. with decompostion









function mult!(C, A, B::SCBC{T}) where {T}
    L = length(B.dblocks)
    copyto!(C, A)

    for i in L:-1:2
        for j in 1:(i-1)
            B_ij = B.sblocks[get_ij_th_SCB_index(i, j)]
            block_mul!(view(C, :, B_ij.j_range), view(A, :, B_ij.i_range), B_ij.M, one(T), one(T))
        end
    end

    for i in 1:L
        B_ii = B.dblocks[i]
        block_mul!(view(A, :, B_ii.range), view(C, :, B_ii.range), B_ii.M, one(T), zero(T))
    end

    copyto!(C, A)

    for i in 2:L
        for j in 1:(i-1)
            B_ij = B.sblocks[get_ij_th_SCB_index(i, j)]
            block_mul!(view(C, :, B_ij.i_range), view(A, :, B_ij.j_range), B_ij.M', one(T), one(T))
        end
    end

    return C
end




function solv!(C, A, B::SCBC{T}) where {T}
    L = length(B.dblocks)
    copyto!(A, C)

    for i in 2:L
        for j in 1:(i-1)
            B_ij = B.inv_sblocks[get_ij_th_SCB_index(i, j)]
            block_mul!(view(A, :, B_ij.i_range), view(C, :, B_ij.j_range), B_ij.M', one(T), one(T))
        end
    end


    for i in 1:L
        B_ii = B.dblocks[i]
        solv!(view(A, :, B_ii.range), view(C, :, B_ii.range), B_ii)
    end

    copyto!(C, A)

    for i in L:-1:2
        for j in 1:(i-1)
            B_ij = B.inv_sblocks[get_ij_th_SCB_index(i, j)]
            block_mul!(view(C, :, B_ij.j_range), view(A, :, B_ij.i_range), B_ij.M, one(T), one(T))
        end
    end

    return C
end





function multL!(C, temp, B::SCBC{T}) where {T}
    L = length(B.dblocks)
    copyto!(temp, C)

    for i in L:-1:2
        for j in 1:(i-1)
            B_ij = B.sblocks[get_ij_th_SCB_index(i, j)]
            block_mul!(view(C, :, B_ij.j_range), view(temp, :, B_ij.i_range), B_ij.M, one(T), one(T))
        end
    end

    for i in 1:L
        B_ii = B.dblocks[i]
        multL!(view(C, :, B_ii.range), view(temp, :, B_ii.range), B_ii)
    end

    return C
end






function rdivL!(result, A, B::SCBC{T}) where {T}
    L = length(B.dblocks)


    for i in 1:L
        B_ii = B.dblocks[i]
        rdivL!(view(result, :, B_ii.range), view(A, :, B_ii.range), B_ii)
    end

    copyto!(A, result)

    for i in L:-1:2
        for j in 1:(i-1)
            B_ij = B.inv_sblocks[get_ij_th_SCB_index(i, j)]
            block_mul!(view(result, :, B_ij.j_range), view(A, :, B_ij.i_range), B_ij.M, one(T), one(T))
        end
    end

    return result
end
































function multU!(C, temp, B::SCBC{T}) where {T}
    L = length(B.dblocks)

    for i in 1:L
        B_ii = B.dblocks[i]
        multU!(view(C, :, B_ii.range), view(temp, :, B_ii.range), B_ii)
    end

    copyto!(temp, C)

    for i in 2:L
        for j in 1:(i-1)
            B_ij = B.sblocks[get_ij_th_SCB_index(i, j)]
            block_mul!(view(C, :, B_ij.i_range), view(temp, :, B_ij.j_range), B_ij.M', one(T), one(T))
        end
    end

    return C
end






function rdivU!(result, A, B::SCBC{T}) where {T}
    L = length(B.dblocks)
    copyto!(result, A)

    for i in 2:L
        for j in 1:(i-1)
            B_ij = B.inv_sblocks[get_ij_th_SCB_index(i, j)]
            block_mul!(view(A, :, B_ij.i_range), view(result, :, B_ij.j_range), B_ij.M', one(T), one(T))
        end
    end


    for i in 1:L
        B_ii = B.dblocks[i]
        rdivU!(view(result, :, B_ii.range), view(A, :, B_ii.range), B_ii)
    end

    return result
end















calculate_A(ran_efs::Vector{RandomTerm{T}}, nestedness) where {T} = SCBC(ran_efs::Vector{RandomTerm{T}}, nestedness, block_A)


calculate_B(ran_efs::Vector{RandomTerm{T}}, nestedness) where {T} = SCBC(ran_efs::Vector{RandomTerm{T}}, nestedness, block_B)


calculate_S(ran_efs::Vector{RandomTerm{T}}, nestedness) where {T} = SCBC(ran_efs::Vector{RandomTerm{T}}, nestedness, block_S)



Base.size(decomp::SCBC{T}, i) where {T} = (i == 1) || (i == 2) ? last(last(decomp.dblocks).range) : 0##
## Matrix J








function prepare_for_J(decomp::SCBC{T}) where {T}
    dmats::Vector{Mat{T}} = [similar(b.M) for b in decomp.dblocks]
    smats::Vector{Mat{T}} = [deepcopy(b.M) for b in decomp.sblocks]
    L = length(dmats)

    for i in 1:L
        fill!(dmats[i], zero(T))
        add_identity!(dmats[i])
        multU!(dmats[i], deepcopy(dmats[i]), decomp.dblocks[i])

        for j in 1:(i-1)
            ij = get_ij_th_SCB_index(i, j)
            multL!(smats[ij], similar(smats[ij]), decomp.dblocks[j])
        end
    end

    return (dmats, smats)
end









# Not used by the package: the factor of `J` built here is wrong for more than one
# grouping level. The square-root factors of `V` are in sqrtfactor.jl.
function SCBC_J(ran_efs::Vector{RandomTerm{T}}, decomp::SCBC{T}) where {T}
    dblocks = DBlock{T}[]
    sblocks = SBlock{T}[]
    sblocks0 = SBlock{T}[]
    sblocks2 = SBlock{T}[]

    dmats, smats = prepare_for_J(decomp)
    L = length(ran_efs)
    off_i = 0

    for i in 1:L
        off_j = 0
        for j in 1:(i-1)
            sblock = prepare_SBlock(i, j, off_i, off_j, dmats, smats)
            push!(sblocks, sblock)
            push!(sblocks0, deepcopy(sblock))
            push!(sblocks2, deepcopy(sblock))
            off_j += ran_efs[j].groups.k * ran_efs[j].groups.n
        end


        compute_SBlocks!(i, sblocks, sblocks2, sblocks0, dblocks)
        push!(dblocks, DBlock(i, sblocks, sblocks0, off_i, dmats, smats))
        off_i += ran_efs[i].groups.k * ran_efs[i].groups.n
    end

    compute_invSBlocks!(sblocks2, sblocks, L)
    finalize_sblocks!(sblocks, L)
    return SCBC(dblocks, sblocks, sblocks2)
end










function DBlock(i, sblocks, sblocks0, offset, dmats::Vector{Mat{T}}, smats::Vector{Mat{T}}) where {T}
    L = length(dmats)
    M::Mat{T} = i < L ? smats[get_ij_th_SCB_index(i, L)]' * smats[get_ij_th_SCB_index(i, L)] : dmats[i] * dmats[i]'
    add_identity!(M)

    if i < L
        for j in (L-1):-1:(i+1)
            ij = get_ij_th_SCB_index(i, j)
            mul!(M, smats[ij]', smats[ij], one(T), one(T))
        end

        mul!(M, dmats[i], dmats[i]', one(T), one(T))
    end


    if typeof(M) == Diagonal{T,Vector{T}}
        return DiagonalDBlock(i, sblocks, sblocks0, offset, M)
    elseif typeof(M) == BlockDiagonalMatrix{T}
        return BlockDiagonalDBlock(i, sblocks, sblocks0, offset, M)
    elseif typeof(M) == Matrix{T}
        return DenseDBlock(i, sblocks, sblocks0, offset, M)
    end
end













SBlock(M::Diagonal{T,Vector{T}}, i_range, j_range) where {T} = DiagonalSBlock(M, i_range, j_range)

SBlock(M::BlockDiagonalMatrix{T}, i_range, j_range) where {T} = BlockDiagonalSBlock(M, i_range, j_range)

SBlock(M::Matrix{T}, i_range, j_range) where {T} = DenseSBlock(M, i_range, j_range)






function prepare_SBlock(i, j, off_i, off_j, dmats::Vector{Mat{T}}, smats::Vector{Mat{T}}) where {T}
    L = length(dmats)
    M::Mat{T} = max(i, j) < L ? smats[get_ij_th_SCB_index(i, L)]' * smats[get_ij_th_SCB_index(j, L)] : i == L ? dmats[i] * smats[get_ij_th_SCB_index(j, L)] : smats[get_ij_th_SCB_index(i, L)]' * dmats[j]'

    if max(i, j) < L
        for k in (L-1):-1:(max(i, j)+1)
            ik = get_ij_th_SCB_index(i, k)
            jk = get_ij_th_SCB_index(j, k)
            mul!(M, smats[ik]', smats[jk], one(T), one(T))
        end

        if i > j
            jk = get_ij_th_SCB_index(j, i)
            mul!(M, dmats[i], smats[jk], one(T), one(T))
        else
            ik = get_ij_th_SCB_index(i, j)
            mul!(M, smats[ik]', smats[jk], one(T), one(T))
        end
    end

    i_range = Int32(off_i + 1):Int32(off_i + size(M, 1))
    j_range = Int32(off_j + 1):Int32(off_j + size(M, 2))

    return SBlock(M, i_range, j_range)
end




## Mostly just for testing 



function get_L(decomp::SCBC{T}, n_b=length(decomp.dblocks)) where {T}
    n = last(decomp.dblocks[n_b].range)
    L = diagm(ones(T, n))

    for i in 1:n_b

        for j in 1:(i-1)
            ij = get_ij_th_SCB_index(i, j)
            sblock = decomp.sblocks[ij]
            L[sblock.i_range, sblock.j_range] = Matrix(sblock.M)
        end
    end

    return L
end




function get_Li(decomp::SCBC{T}, n_b=length(decomp.dblocks)) where {T}
    n = last(decomp.dblocks[n_b].range)
    Li = diagm(ones(T, n))

    for i in 1:n_b

        for j in 1:(i-1)
            ij = get_ij_th_SCB_index(i, j)
            sblock = decomp.inv_sblocks[ij]
            Li[sblock.i_range, sblock.j_range] = Matrix(sblock.M)
        end
    end

    return Li
end





function get_D(decomp::SCBC{T}) where {T}
    n = last(last(decomp.dblocks).range)
    D = zeros(T, n, n)

    for dblock in decomp.dblocks
        D[dblock.range, dblock.range] = Matrix(dblock.M)
    end

    return D
end


function Base.Matrix(decomp::SCBC{T}) where {T}
    L = get_L(decomp)
    D = get_D(decomp)
    return L * D * L'
end