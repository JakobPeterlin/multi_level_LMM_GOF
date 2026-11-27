


struct DiagonalDBlock{T}
    M::Diagonal{T,Vector{T}}
    invM::Diagonal{T,Vector{T}}
    sqrtM::Diagonal{T,Vector{T}}
    invsqrtM::Diagonal{T,Vector{T}}
    block_range::UnitRange{Int32}
end



struct BlockDiagonalDBlock{T}
    M::BlockDiagonalMatrix{T}
    chol_M::Vector{CholPivoted{T}}
    block_range::UnitRange{Int32}
end


struct DenseDBlock{T}
    M::Matrix{T}
    chol_M::CholPivoted{T}
    block_range::UnitRange{Int32}
end



struct DiagonalSBlock{T}
    M::Diagonal{T,Vector{T}}
    i_block_range::UnitRange{Int32}
    j_block_range::UnitRange{Int32}
end



struct BlockDiagonalSBlock{T}
    M::BlockDiagonalMatrix{T}
    i_block_range::UnitRange{Int32}
    j_block_range::UnitRange{Int32}
end



struct DenseSBlock{T}
    M::Matrix{T}
    i_block_range::UnitRange{Int32}
    j_block_range::UnitRange{Int32}
end


DBlock{T} = Union{BlockDiagonalDBlock{T},DiagonalDBlock{T},DenseDBlock{T}}
SBlock{T} = Union{BlockDiagonalSBlock{T},DenseSBlock{T},DiagonalSBlock{T}}

BlockDiagonalBlock{T} = Union{BlockDiagonalDBlock{T},BlockDiagonalSBlock{T}}
DiagonalBlock{T} = Union{DiagonalDBlock{T},DiagonalSBlock{T}}
DenseBlock{T} = Union{DenseDBlock{T},DenseSBlock{T}}




struct SCBDecomposition{T}
    dblocks::Vector{DBlock{T}}
    sblocks::Vector{SBlock{T}}
    inv_sblocks::Vector{SBlock{T}}
end




function get_ij_th_SCB_index(i, j, L)
    i1 = max(i, j) - 1
    j1 = min(i, j) - 1

    return j1 * (L - 1) - div(j1 * (j1 + 1), 2) + i1
end






function SCBDecomposition(ran_efs::Vector{RandomTerm{T}}, nestedness, block_fun) where {T}
    dblocks = DBlock{T}[]
    sblocks = SBlock{T}[]
    sblocks2 = SBlock{T}[]
    temp_sblocks = SBlock{T}[]
    L = length(ran_efs)
    off_j = 0
    d_nested = true

    for j in 1:L
        push!(dblocks, DBlock(j, ran_efs, dblocks, sblocks, sblocks2, temp_sblocks, off_j, d_nested, block_fun))
        off_i = off_j

        for i in (j+1):L
            off_i += ran_efs[i-1].groups.k * ran_efs[i-1].groups.n
            sblock, temp = SBlock(i, j, ran_efs, nestedness, dblocks, off_i, off_j, block_fun)
            push!(sblocks, sblock)
            push!(sblocks2, deepcopy(sblock))
            push!(temp_sblocks, temp)
        end

        if d_nested && j < L
            d_nested = d_nested & nestedness[j+1, j]
        end

        off_j += ran_efs[j].groups.k * ran_efs[j].groups.n
    end

    for j in 2:L, i in 2:L
        #calculate_invsblock!(i, j, length(ran_efs), sblocks2, sblocks)
    end

    return SCBDecomposition(dblocks, sblocks, sblocks2)
end





block_A(j, ran_efs, l) = ran_efs[l].Zmat[j]' * ran_efs[l].Zmat[j]

block_A(r_i::UnitRange, j, ran_efs, l1, l2) = Matrix(BlockDiagonalMatrix(ran_efs[l1].Zmat[r_i]))' * ran_efs[l2].Zmat[j]

block_A(i, r_j::UnitRange, ran_efs, l1, l2) = ran_efs[l1].Zmat[i]' * Matrix(BlockDiagonalMatrix(ran_efs[l2].Zmat[r_j]))

block_A(k, ran_efs, l1, l2) = ran_efs[l1].Z[:, k] * ran_efs[l2].Z[:, k]'

block_S(i, ran_efs, l) = block_A(i, ran_efs, l) + I

block_S(i, j, ran_efs, l1, l2) = block_A(i, j, ran_efs, l1, l2)

block_S(k, ran_efs, l1, l2) = block_A(k, ran_efs, l1, l2)





function DBlock(j, ran_efs, dblocks, sblocks, sblocks2, temp_sblocks, offset, d_nestedned, block_fun=block_A)
    if d_nestedned
        if ran_efs[j].groups.k == 1 && all(x -> typeof(dblocks[j]) <: DiagonalDblock, 1:(j-1))
            return DiagonalDBlock(j, ran_efs, dblocks, sblocks, sblocks2, temp_sblocks, offset, block_fun)
        else
            return BlockDiagonalDBlock(j, ran_efs, dblocks, sblocks, sblocks2, temp_sblocks, offset, block_fun)
        end
    else
        return DenseDBlock(j, ran_efs, dblocks, sblocks, sblocks2, temp_sblocks, offset, block_fun)
    end
end









function DiagonalDBlock(j, ran_efs::Vector{RandomTerm{T}}, dblocks::Vector{DBlock{T}}, sblocks::Vector{SBlock{T}}, _, temp_sblocks::Vector{SBlock{T}}, offset, block_fun) where {T}
    M = Diagonal([block_fun(ran_efs[j]) for i in 1:ran_efs[j].groups.n])

    if j > 1
        L = length(ran_efs)
        for i in 1:(j-1)
            k = get_ij_th_SCB_index(i, j, L)
            mul!(sblocks2[k].M, sblocks[k].M, dblocks[i].M)
            mul!(M, sblocks2[k].M, sblocks[k].M', -one(T), one(T))
        end
    end

    d_min = maximum(diag) * 10^(-12)
    inv_diag = [x > d_min ? 0 : x for x in M.diag]

    inv_M = Diagonal(inv_diag)
    sqrt_M = Diagonal(sqrt.(M.diag))
    sqrt_inv_M = Diagonal(sqrt.(inv_diag))
    range = UnitRange{Int32}(axes(M, 1) .+ offset)
    return DiabonalDBlock(M, inv_M, sqrt_M, sqrt_inv_M, range)
end






function BlockDiagonalMatrix(blocks, j, ran_efs::Vector{RandomTerm{T}}) where {T}
    if j == 1
        return BlockDiagonalMatrix(blocks)
    else
        i_n_min = findmin(i -> ran_efs[i].groups.n, 1:j)[2]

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









function BlockDiagonalDBlock(j, ran_efs::Vector{RandomTerm{T}}, dblocks::Vector{DBlock{T}}, sblocks::Vector{SBlock{T}}, sblocks2::Vector{SBlock{T}}, temp_sblocks::Vector{SBlock{T}}, offset, block_fun) where {T}
    blocks = [block_fun(i, ran_efs, j) for i in 1:ran_efs[j].groups.n]
    M = BlockDiagonalMatrix(blocks, j, ran_efs)

    if j > 1
        L = length(ran_efs)
        for i in 1:(j-1)
            k = get_ij_th_SCB_index(i, j, L)
            mul!(sblocks2[k].M, sblocks[k].M, dblocks[i].M)
            mul!(M, sblocks2[k].M, sblocks[k].M', -one(T), one(T))
        end
    end

    chols = [CholPivoted(Symmetric(block)) for block in M.blocks]
    range = UnitRange{Int32}((Int32(1):last(last(M.i_ranges))) .+ offset)
    return BlockDiagonalDBlock(M, chols, range)
end










function DenseDBlock(j, ran_efs::Vector{RandomTerm{T}}, dblocks::Vector{DBlock{T}}, sblocks::Vector{SBlock{T}}, sblocks2::Vector{SBlock{T}}, temp_sblocks::Vector{SBlock{T}}, offset, block_fun) where {T}
    M = Matrix(BlockDiagonalMatrix([block_fun(i, ran_efs, j) for i in 1:ran_efs[j].groups.n]))
    if j > 1
        L = length(ran_efs)
        for i in 1:(j-1)
            k = get_ij_th_SCB_index(i, j, L)
            mul!(sblocks2[k].M, sblocks[k].M, dblocks[i].M)
            mul!(M, sblocks2[k].M, sblocks[k].M', -one(T), one(T))
        end
    end

    chol = CholPivoted(Symmetric(M))
    range = UnitRange{Int32}(axes(M, 1) .+ offset)
    return DenseDBlock(M, chol, range)
end




function SBlock(i, j, ran_efs, nestedness, dblocks, off_i, off_j, block_fun)
    if nestedness[i, j]
        if typeof(dblocks[j]) == DiagonalDBlock && ran_efs[i].groups.k == 1 && ran_efs[j].refs == ran_efs[i].refs
            return DiagonalSBlock(i, j, ran_efs, dblocks, off_i, off_j, block_fun)
        else
            return BlockDiagonalSBlock(i, j, ran_efs, dblocks, off_i, off_j, block_fun)
        end
    end

    return DenseSBlock(i, j, ran_efs, dblocks, off_i, off_j, block_fun)
end


function DiagonalSBlock(i, j, ran_efs, dblocks, off_i, off_j, block_fun)
    diag = [block_fun(k, k, ran_efs, i, j) for k in 1:ran_efs[j].groups.groups.n]
    M = Diagonal(M)
    M2 = copy(M)
    solv!(M, M2, dblocks[j])
    r_i = UnitRange{Int32}(off_i .+ (1:size(M, 1)))
    r_i = UnitRange{Int32}(off_j .+ (1:size(M, 2)))
    D = DiagonalSBlock(M, r_i, r_j)
    D2 = DiagonalSBlock(M2, r_i, r_j)

    return D, D2
end




function BlockDiagonalSBlock(l_A, l_B, ran_efs::Vector{RandomTerm{T}}, dblocks, off_i, off_j, block_fun) where {T}
    blocks = Matrix{T}[]

    if ran_efs[l_A].groups.n > ran_efs[l_B].groups.n
        calculate_blocks_along_A!(blocks, l_A, l_B, ran_efs, block_fun)
    else
        calculate_blocks_along_B!(blocks, l_A, l_B, ran_efs, block_fun)
    end

    M = BlockDiagonalMatrix(blocks)
    M2 = deepcopy(M)
    solv!(M, M2, dblocks[l_B])
    i_range = Int32(1 + off_i):Int32(last(last(M.i_ranges)) + off_i)
    j_range = Int32(1 + off_j):Int32(last(last(M.j_ranges)) + off_j)
    B = BlockDiagonalSBlock(M, i_range, j_range)
    B2 = BlockDiagonalSBlock(M2, i_range, j_range)
    return B, B2
end



function calculate_blocks_along_A!(blocks, l_A, l_B, ran_efs::Vector{RandomTerm{T}}, block_fun) where {T}
    r_A = (1-size(ran_efs[l_A].Zmat[1], 1)):0
    r_B = (1-size(ran_efs[l_B].Zmat[1], 1)):0
    k_A = 1

    for k_B in 1:ran_efs[l_B].groups.n
        r_B = r_B .+ size(ran_efs[l_B].Zmat[k_B], 1)
        k_A0 = k_A
        r_A = r_A .+ size(ran_efs[l_A].Zmat[k_A0], 1)

        while k_A0 < ran_efs[l_A].groups.n && is_contained(r_A .+ size(ran_efs[l_A].Zmat[k_A0+1], 1), r_B)
            k_A0 += 1
            r_A = r_A .+ size(ran_efs[l_A].Zmat[k_A0], 1)
        end

        block = block_fun(k_A:k_A0, k_B, ran_efs, l_A, l_B)
        k_A = k_A0 + 1
        push!(blocks, block)
    end

    return blocks
end



function calculate_blocks_along_B!(blocks, l_A, l_B, ran_efs::Vector{RandomTerm{T}}, block_fun) where {T}
    r_A = (1-size(ran_efs[l_A].Zmat[1], 1)):0
    r_B = (1-size(ran_efs[l_B].Zmat[1], 1)):0
    k_B = 1

    for k_A in 1:ran_efs[l_A].groups.n
        r_A = r_A .+ size(ran_efs[l_A].Zmat[k_A], 1)
        k_B0 = k_B
        r_B = r_B .+ size(ran_efs[l_B].Zmat[k_B0], 1)

        while k_B0 < ran_efs[l_B].groups.n && is_contained(r_B .+ size(ran_efs[l_B].Zmat[k_B0+1], 1), r_A)
            k_B0 += 1
            r_B = r_B .+ size(ran_efs[l_B].Zmat[k_B0], 1)
        end

        block = block_fun(k_A, k_B:k_B0, ran_efs, l_A, l_B)
        k_B = k_B0 + 1
        push!(blocks, block)
    end

    return blocks
end




function DenseSBlock(l_A, l_B, ran_efs::Vector{RandomTerm{T}}, dblocks, off_i, off_j, block_fun) where {T}
    ran_ef_A = ran_efs[l_A]
    ran_ef_B = ran_efs[l_B]
    refs_A = ran_ef_A.groups.refs
    refs_B = ran_ef_B.groups.refs
    M = zeros(T, ran_ef_A.groups.ncols, ran_ef_B.groups.ncols)

    for k in axes(ran_ef_A.Z, 2)
        row_range = ran_ef_A.groups.col_ranges[levelcode(refs_A[k])]
        col_range = ran_ef_B.groups.col_ranges[levelcode(refs_B[k])]
        M[row_range, col_range] += block_fun(k, ran_efs, l_A, l_B)
    end

    M2 = deepcopy(M)
    solv!(M, M2, dblocks[l_B])
    i_range = Int32(1 + off_i):Int32(size(M, 1) + off_i)
    j_range = Int32(1 + off_j):Int32(size(M, 2) + off_j)
    B = DenseSBlock(M, i_range, j_range)
    B2 = DenseSBlock(M2, i_range, j_range)
    return B, B2
end







function calculate_invsblock!(i, j, L, inv_sblocks, sblocks)
    ij_index = get_ij_th_SCB_index(i, j, L)
    M = inv_sblocks[ij_index].M
    copyto!(M, sblocks[ij_index].M)
    broadcast!(-, M, M)

    for k in (j+1):(i-1)
        i1 = get_ij_th_SCB_index(i, k, L)
        i2 = get_ij_th_SCB_index(k, j, L)
        mul!(M, sblocks[i1].M, inv_sblocks[i2])
    end

    return M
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


function solv!(block, _, dblock::DiagonalDBlock{T}) where {T}
    mul!(block, dblock.invM)
end

function solv!(block, temp_block, dblock::DenseDBlock{T}) where {T}
    return solv!(block, temp_block, dblock.chol_M)
end





function rdivL(result, M, dblock::BlockDiagonalDBlock{T}, α=one(T), β=zero(T)) where {T}
    return rdivL(result, M, dblock.M, α, β)
end


function rdivL(result, M, dblock::DiagonalDBlock{T}, α=one(T), β=zero(T)) where {T}
    return mul!(result, M, dblock.inv_sqrtM, α, β)
end

function rdivL(result, M, dblock::DenseDBlock{T}, α=one(T), β=zero(T)) where {T}
    return rdivL(result, M, dblock, α, β)
end




function rdivL(result, M, dblock::BlockDiagonalDBlock{T}, α=one(T), β=zero(T)) where {T}
    return rdivL(result, M, dblock.M, α, β)
end


function rdivL(result, M, dblock::DiagonalDBlock{T}, α=one(T), β=zero(T)) where {T}
    return mul!(result, M, dblocksqrt_M, α, β)
end

function rdivL(result, M, dblock::DenseDBlock{T}, α=one(T), β=zero(T)) where {T}
    return rdivL(result, M, dblock, α, β)
end









## Mostly for testing 




function get_D(decomp::SCBDecomposition{T}) where {T}
    n = last(last(decomp.dblocks).block_range)
    D = zeros(T, n, n)

    for dblock in decomp.dblocks
        D[dblock.block_range, dblock.block_range] = Matrix(dblock.M)
    end

    return D
end




function get_L(decomp::SCBDecomposition{T}) where {T}
    n = last(last(decomp.dblocks).block_range)
    L = diagm(ones(T, n))

    for sblock in decomp.sblocks
        L[sblock.i_block_range, sblock.j_block_range] = Matrix(sblock.M)
    end

    return L
end





function get_Li(decomp::SCBDecomposition{T}) where {T}
    n = last(last(decomp.inv_sblocks).block_range)
    Li = diagm(ones(T, n))

    for inv_sblock in decomp.inv_sblocks
        Li[inv_sblock.i_block_range, inv_sblock.j_block_range] = Matrix(inv_sblock.M)
    end

    return Li
end


