

struct BlockDiagonalMatrix{T}
    blocks::Union{Vector{Matrix{T}},Vector{Adjoint{T,Matrix{T}}}}
    i_ranges::Vector{UnitRange{Int32}}
    j_ranges::Vector{UnitRange{Int32}}
    n::Int
end







function BlockDiagonalMatrix(blocks)
    i1 = Int32(1)
    i2 = Int32(size(first(blocks), 1))
    j1 = Int32(1)
    j2 = Int32(size(first(blocks), 2))
    i_mult = [i1:i2]
    j_mult = [j1:j2]

    for block in blocks[2:end]
        i1 = i2 + Int32(1)
        i2 += Int32(size(block, 1))
        j1 = j2 + Int32(1)
        j2 += Int32(size(block, 2))
        push!(i_mult, i1:i2)
        push!(j_mult, j1:j2)
    end

    return BlockDiagonalMatrix(blocks, i_mult, j_mult, length(blocks))
end



function Base.size(A::BlockDiagonalMatrix{T}, i=0) where {T}
    if i == 1
        return last(last(A.i_ranges))
    elseif i == 2
        return last(last(A.j_ranges))
    else
        return (last(last(A.i_ranges)), last(last(A.j_ranges)))
    end
end




BlockDiagonalMatrix(M::BlockDiagonalMatrix{T}) where {T} = M





@inline function LinearAlgebra.mul!(C::Union{Matrix,SubArray},
    A::Union{Matrix,SubArray},
    B::BlockDiagonalMatrix{T}, α=one(T), β=zero(T)) where {T}
    for (k, block) in enumerate(B.blocks)
        i_range = B.i_ranges[k]
        j_range = B.j_ranges[k]
        mul!(view(C, :, j_range), view(A, :, i_range), block, α, β)
    end

    return C
end




@inline function LinearAlgebra.mul!(C::Union{Matrix,SubArray},
    A::BlockDiagonalMatrix{T},
    B::Union{Matrix,SubArray,Adjoint{T,Matrix{T}}}, α=one(T), β=zero(T)) where {T}
    for (k, block) in enumerate(A.blocks)
        i_range = A.i_ranges[k]
        j_range = A.j_ranges[k]
        mul!(view(C, i_range, :), block, view(B, j_range, :), α, β)
    end

    return C
end





@inline function LinearAlgebra.mul!(C::Diagonal{T,Vector{T}},
    A::BlockDiagonalMatrix{T},
    B::BlockDiagonalMatrix{T}, α=one(T), β=zero(T)) where {T}

    for k in 1:B.n
        c = A.blocks[k] * B.blocks[k]
        C.diag[k] = α * c[1] + β * C.diag[k]
    end

    return C
end














@inline function LinearAlgebra.mul!(C::BlockDiagonalMatrix{T},
    A::Diagonal{T,Vector{T}},
    B::BlockDiagonalMatrix{T},
    α=one(T), β=zero(T)) where {T}

    for k in 1:C.n
        mul!(C.blocks[k], view(A, C.i_ranges[k], C.j_ranges[k]), B.blocks[k], α, β)
    end

    return C
end











@inline function LinearAlgebra.mul!(C::Matrix{T},
    A::Diagonal{T,Vector{T}},
    B::BlockDiagonalMatrix{T},
    α=one(T), β=zero(T)) where {T}

    for k in 1:B.n
        mul!(view(C, B.i_ranges[k], B.j_ranges[k]), view(A, B.i_ranges[k], B.i_ranges[k]), B.blocks[k], α, β)
    end

    return C
end























"We assume that A is nested in B or vice-versa and that C has appropriate structure."
@inline function LinearAlgebra.mul!(C::Union{Matrix,SubArray},
    A::BlockDiagonalMatrix{T},
    B::Union{Matrix,SubArray},
    α=one(T), β=zero(T)) where {T}
    for (k, block) in enumerate(A.blocks)
        i_range = A.i_ranges[k]
        j_range = A.j_ranges[k]
        mul!(view(C, i_range, :), block, view(B, j_range, :), α, β)
    end

    return C
end


"We assume that the blocks of A are nested in the blocks of C."
@inline function LinearAlgebra.mul!(C::BlockDiagonalMatrix{T},
    A::BlockDiagonalMatrix{T},
    B::Union{Matrix,SubArray},
    α=one(T), β=zero(T)) where {T}
    for (k, block) in enumerate(A.blocks)
        i_range = A.i_ranges[k]
        j_range = A.j_ranges[k]
        mul!(view(C, i_range, :), block, view(B, j_range, :), α, β)
    end

    return C
end




@inline function LinearAlgebra.mul!(C::BlockDiagonalMatrix{T}, A::BlockDiagonalMatrix{T}, B::Diagonal{T,Vector{T}}, α=one(T), β=zero(T)) where {T}
    for k in 1:C.n
        r_i = A.j_ranges[k]
        mul!(C.blocks[k], A.blocks[k], view(B, r_i, r_i), α, β)
    end

    return C
end






















"We assume that A is nested in B or vice-versa and that C has the same structure as the parent."
@inline function LinearAlgebra.mul!(C::BlockDiagonalMatrix{T}, A::BlockDiagonalMatrix{T}, B::BlockDiagonalMatrix{T}, α=one(T), β=zero(T)) where {T}
    k_A = 1
    k_B = 1

    if A.n < B.n
        while k_A <= A.n
            while k_B <= B.n && is_contained(B.i_ranges[k_B], A.j_ranges[k_A])
                r_j = adjust_nested(B.i_ranges[k_B], A.j_ranges[k_A])
                r_jC = adjust_nested(B.j_ranges[k_B], C.j_ranges[k_A])
                mul!(view(C.blocks[k_A], :, r_jC), view(A.blocks[k_A], :, r_j), B.blocks[k_B], α, β)
                k_B += 1
            end

            k_A += 1
        end
    else
        while k_B <= B.n
            while k_A <= A.n && is_contained(A.j_ranges[k_A], B.i_ranges[k_B])
                r_i = adjust_nested(A.j_ranges[k_A], B.i_ranges[k_B])
                r_iC = adjust_nested(A.i_ranges[k_A], C.i_ranges[k_B])
                mul!(view(C.blocks[k_B], r_iC, :), A.blocks[k_A], view(B.blocks[k_B], r_i, :), α, β)
                k_A += 1
            end

            k_B += 1
        end
    end

    return C
end















"We assume that A is nested in B or vice-versa."
@inline function LinearAlgebra.mul!(C::Union{Matrix,SubArray}, A::BlockDiagonalMatrix{T}, B::BlockDiagonalMatrix{T}, α=one(T), β=zero(T)) where {T}
    k_A = 1
    k_B = 1

    if A.n < B.n
        while k_A <= A.n
            while k_B <= B.n && is_contained(B.i_ranges[k_B], A.j_ranges[k_A])
                r_j = adjust_nested(B.i_ranges[k_B], A.j_ranges[k_A])
                mul!(view(C, A.i_ranges[k_A], B.j_ranges[k_B]), view(A.blocks[k_A], :, r_j), B.blocks[k_B], α, β)
                k_B += 1
            end

            k_A += 1
        end
    else
        while k_B <= B.n
            while k_A <= A.n && is_contained(A.j_ranges[k_A], B.i_ranges[k_B])
                r_i = adjust_nested(A.j_ranges[k_A], B.i_ranges[k_B])
                mul!(view(C, A.i_ranges[k_A], B.j_ranges[k_B]), A.blocks[k_A], view(B.blocks[k_B], r_i, :), α, β)
                k_A += 1
            end

            k_B += 1
        end
    end

    return C
end












"We assume that one of matrices is nested in the other one and that their dimensions are such that we can multiply them."
function mult_result(A::BlockDiagonalMatrix{T}, B::BlockDiagonalMatrix{T}) where {T}

    if A.n < B.n
        k_B1 = Int32(1)
        j_ranges = UnitRange{Int32}[]

        for k_A in 1:A.n
            k_B2 = k_B1

            while k_B2 < B.n && is_contained(B.i_ranges[k_B2+1], A.j_ranges[k_A])
                k_B2 += Int32(1)
            end

            push!(j_ranges, first(B.j_ranges[k_B1]):last(B.j_ranges[k_B2]))
            k_B1 = k_B2 + Int32(1)
        end

        i_ranges = A.i_ranges
        blocks = zerosblocks_from_ranges(T, i_ranges, j_ranges)
        return BlockDiagonalMatrix(blocks, i_ranges, j_ranges, length(blocks))
    else
        k_A1 = Int32(1)
        i_ranges = UnitRange{Int32}[]
        for k_B in 1:B.n
            k_A2 = k_A1

            while k_A2 < A.n && is_contained(A.j_ranges[k_A2+1], B.i_ranges[k_B])
                k_A2 += Int32(1)
            end

            push!(i_ranges, first(A.i_ranges[k_A1]):last(A.i_ranges[k_A2]))
            k_A1 = k_A2 + Int32(1)
        end

        j_ranges = B.j_ranges
        blocks = zerosblocks_from_ranges(T, i_ranges, j_ranges)
        return BlockDiagonalMatrix(blocks, i_ranges, j_ranges, length(blocks))
    end
end



function zerosblocks_from_ranges(T, i_ranges, j_ranges)
    return [zeros(T, length(i_ranges[k]), length(j_ranges[k])) for k in eachindex(i_ranges)]
end



function Base.similar(A::BlockDiagonalMatrix{T}) where {T}
    blocks = zerosblocks_from_ranges(T, A.i_ranges, A.j_ranges)
    return BlockDiagonalMatrix(blocks, A.i_ranges, A.j_ranges, A.n)
end


function *(A::BlockDiagonalMatrix{T}, B::BlockDiagonalMatrix{T}) where {T}
    C = mult_result(A, B)
    return mul!(C, A, B)
end






"We assume that A is nested in B or vice-versa and that C has the same structure as the parent. We also assume that chols correspond to the blocks of B."
@inline function solv!(C::BlockDiagonalMatrix{T}, A::BlockDiagonalMatrix{T}, B::BlockDiagonalMatrix{T}, chols::Vector{CholPivoted{T}}) where {T}
    k_A = 1
    k_B = 1

    if A.n <= B.n
        while k_A <= A.n
            while k_B <= B.n && is_contained(B.i_ranges[k_B], A.j_ranges[k_A])
                r_j = adjust_nested(B.i_ranges[k_B], A.j_ranges[k_A])
                solv!(view(C.blocks[k_A], :, r_j), view(A.blocks[k_A], :, r_j), chols[k_B])
                k_B += 1
            end

            k_A += 1
        end
    else
        temp = zeros(T, maximum(length.(C.i_ranges)), maximum(length.(C.j_ranges)))

        while k_B <= B.n
            k_A2 = k_A
            fill!(temp, zero(T))

            while k_A2 <= A.n && is_contained(A.j_ranges[k_A2], B.i_ranges[k_B])
                r_i = adjust_nested(A.i_ranges[k_A2], A.i_ranges[k_A])
                r_j = adjust_nested(A.j_ranges[k_A2], A.j_ranges[k_A])
                copyto!(view(C.blocks[k_B], r_i, r_j), A.blocks[k_A2])
                k_A2 += 1
            end

            r_i = 1:size(C.blocks[k_B], 1)
            r_j = 1:size(C.blocks[k_B], 2)
            solv!(C.blocks[k_B], view(temp, r_i, r_j), chols[k_B])
            k_A += 1

            k_B += 1
        end
    end

    return C
end





@inline function solv!(C, A, B::BlockDiagonalMatrix{T}, chols::Vector{CholPivoted{T}}) where {T}
    for k in 1:B.n
        r_j = B.i_ranges[k]
        solv!(view(C, :, r_j), view(A, :, r_j), chols[k])
    end

    return C
end




"We assume that the block structures are fully compatible - B is nested in C == A."
function multL!(C::BlockDiagonalMatrix{T}, A::BlockDiagonalMatrix{T}, B::BlockDiagonalMatrix{T}, chols::Vector{CholPivoted{T}}) where {T}
    k_C = 1
    k_B = 1

    while k_C <= C.n
        range_C = C.j_ranges[k_C]

        while (k_B <= B.n) && is_contained(B.j_ranges[k_B], range_C)
            j_range = adjust_nested(B.j_ranges[k_B], C.j_ranges[k_C])
            multL!(view(C.blocks[k_C], :, j_range), view(A.blocks[k_C], :, j_range), chols[k_B])
            k_B += 1
        end

        k_C += 1
    end


    return C
end








@inline function multL!(C, temp, B::BlockDiagonalMatrix{T}, chols::Vector{CholPivoted{T}}) where {T}
    for k in 1:B.n
        r_j = B.i_ranges[k]
        multL!(view(C, :, r_j), view(temp, :, r_j), chols[k])
    end

    return C
end




@inline function multU!(C, temp, B::BlockDiagonalMatrix{T}, chols::Vector{CholPivoted{T}}) where {T}
    for k in 1:B.n
        r_j = B.i_ranges[k]
        multU!(view(C, :, r_j), view(temp, :, r_j), chols[k])
    end

    return C
end

function multU!(C::BlockDiagonalMatrix{T}, temp::BlockDiagonalMatrix{T}, B::BlockDiagonalMatrix{T}, chols::Vector{CholPivoted{T}}) where {T}
    for i in 1:length(chols)
        multU!(C.blocks[i], temp.blocks[i], chols[i])
    end


    return C
end






"We assume that the block structures are fully compatible."
function rdivL!(C::BlockDiagonalMatrix{T}, A::BlockDiagonalMatrix{T}, B::BlockDiagonalMatrix{T}, chols::Vector{CholPivoted{T}}) where {T}
    for k in 1:C.n
        rdivL!(C.blocks[k], A.blocks[k], chols[k])
    end

    return C
end









@inline function rdivL!(C, A, B::BlockDiagonalMatrix{T}, chols::Vector{CholPivoted{T}}) where {T}
    for k in 1:B.n
        r_j = B.i_ranges[k]
        rdivL!(view(C, :, r_j), view(A, :, r_j), chols[k])
    end

    return C
end





@inline function rdivU!(C, A, B::BlockDiagonalMatrix{T}, chols::Vector{CholPivoted{T}}) where {T}
    for k in 1:B.n
        r_j = B.i_ranges[k]
        rdivU!(view(C, :, r_j), view(A, :, r_j), chols[k])
    end

    return C
end














function Base.Matrix(A::BlockDiagonalMatrix{T}) where {T}
    M = zeros(T, size(A))
    copyto!(M, A)
    return M
end



function Base.Matrix(M::Vector{Matrix{T}}) where {T}
    return Matrix(BlockDiagonalMatrix(M))
end


function Base.copyto!(M::Matrix{T}, A::BlockDiagonalMatrix{T}) where {T}

    for k in 1:A.n
        M[A.i_ranges[k], A.j_ranges[k]] = A.blocks[k]
    end

    return M
end

"We assume that blocks are nested in M."
function Base.copyto!(A::BlockDiagonalMatrix{T}, blocks::Vector{Matrix{T}}) where {T}
    i1, j1 = 1, 1
    i2, j2 = 0, 0
    k_B = 1

    for k_A in 1:A.n

        while k_B <= length(blocks) && is_contained(i1:i2+size(blocks[k_A], 1), A.i_ranges[k_A])
            i2 += size(blocks[k_A], 1)
            j2 += size(blocks[k_A], 2)
            i_r = adjust_nested(i1:i2, A.i_ranges[k_A])
            j_r = adjust_nested(j1:j2, A.j_ranges[k_A])
            copyto!(view(A.blocks[k_A], i_r, j_r), blocks[k_B])
            i1 = i2 + 1
            j1 = j2 + 1
            k_B += 1
        end
    end

    return A
end




function Base.copyto!(A::BlockDiagonalMatrix{T}, B::BlockDiagonalMatrix{T}) where {T}
    return copyto!(A, B.blocks)
end






function Base.adjoint(A::BlockDiagonalMatrix{T}) where {T}
    blocks = map(adjoint, A.blocks)
    return BlockDiagonalMatrix(blocks, A.j_ranges, A.i_ranges, A.n)
end



function Base.broadcast!(fun, A::BlockDiagonalMatrix{T}, B::BlockDiagonalMatrix{T}) where {T}
    for i in 1:A.n
        broadcast!(fun, A.blocks[i], B.blocks[i])
    end

    return A
end



## For DBlocks


function add_identity!(M::BlockDiagonalMatrix{T}) where {T}
    for B in M.blocks
        add_identity!(B)
    end

    return M
end



function fill!(M::BlockDiagonalMatrix{T}, a::T) where {T}
    fill!.(M.blocks, a)
end



function Base.copy(M::BlockDiagonalMatrix{T}) where {T}
    return BlockDiagonalMatrix{T}(copy(M.blocks), M.i_ranges, M.j_ranges, M.n)
end