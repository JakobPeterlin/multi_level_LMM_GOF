





struct GroupIndexes
    n::Int32
    k::Int32
    ns::Vector{Int32}
    refs::Vector{Int32}
    indexes::Vector{Vector{Int32}}
    col_ranges::Vector{UnitRange{Int32}}
    ncols::Int32
    perm::Vector{Int}
end




struct RandomTerm{T}
    groups::GroupIndexes
    Z::Matrix{T}
    λ::LowerTriangular{T,Matrix{T}}
    b::Matrix{T}
    Zb::Vector{T}

    Zmat::MatrixZ_l{T}
    Zλmat::MatrixZ_l{T}

    Zλ::Matrix{T}
end




function indexes_i(ran_ef, i)
    return ran_ef.groups.indexes[i]
end








"Integer group codes of a grouping vector (categorical arrays are converted to level codes)."
to_refs(refs::AbstractVector{<:Integer}) = Vector{Int32}(refs)
to_refs(refs::CategoricalArray) = Int32.(levelcode.(refs))
to_refs(refs::AbstractVector) = Int32.(levelcode.(categorical(refs)))


function GroupIndexes(refs::AbstractVector, n, k, perm=sortperm(refs))
    refs = to_refs(refs)
    indexes = [Int32[] for i = 1:n]

    for (i, r_i) in enumerate(refs)
        push!(indexes[r_i], i)
    end

    ns = length.(indexes)
    col_ranges = [(1+(i-1)*k):(i*k) for i = 1:n]
    return GroupIndexes(n, k, ns, refs, indexes, col_ranges, n * k, perm)
end




function update_groups!(groups::GroupIndexes, refs, k)
    new_groups = GroupIndexes(refs, length(groups.ns), k)

    copyto!(groups.ns, new_groups.ns)
    copyto!(groups.refs, new_groups.refs)
    copyto!(groups.indexes, new_groups.indexes)
    copyto!(groups.col_ranges, new_groups.col_ranges)
end



function RandomTerm(n, refs, Z, λ, b, col_start, perm=sortperm(refs))
    refs = to_refs(refs)
    λ = LowerTriangular(Matrix(λ))
    k = size(Z, 1)
    groups = GroupIndexes(refs, n, k, perm)
    Zb = calculate_Zb(b, Z, groups)

    if perm != sortperm(refs)
        refs = refs[perm]
        Zb = Zb[perm]
        Z = Z[:, perm]
        perm = sortperm(refs)
        groups = GroupIndexes(refs, n, k, perm)
    end

    z = MatrixZ_l([Matrix(Z[:, groups.indexes[i]]') for i = 1:groups.n], col_start)
    zλ = calculate_zλ(z, λ)
    Zλ = calculate_matrix_Zλ(copy(Z), zλ, groups)

    return RandomTerm(groups, Z, λ, b, Zb, z, zλ, Zλ)
end





"""
    canonicalize_duplicate_fits!(y, Z, coefficients, refs=nothing)

Give exactly repeated predictor columns one reproducible fitted value. `y` initially
contains the BLAS product; columns that have no exact duplicate keep those bits.
For grouped coefficients, a duplicate must also have the same group reference.
Only duplicate groups are evaluated in fixed coefficient order, so BLAS blocking
cannot split a structural tie. No tolerance or rounding of predictor values is used.
"""
function canonicalize_duplicate_fits!(y, Z, coefficients, refs=nothing)
    N = size(Z, 2)
    N < 2 && return y

    # A single globally unique predictor proves that all complete columns are
    # unique. This is the usual continuous-design case in the simulation study.
    for j in axes(Z, 1)
        column = view(Z, j, :)
        all(x -> isequal(x, first(column)), column) && continue
        allunique(column) && return y
        break
    end

    first_occurrence = Dict{Any,Int}()
    @inbounds for i in axes(Z, 2)
        group = refs === nothing ? 0 : refs[i]
        key = (group, ntuple(j -> Z[j, i], size(Z, 1)))
        previous = get(first_occurrence, key, 0)
        if previous == 0
            first_occurrence[key] = i
        else
            if previous > 0
                value = zero(eltype(y))
                for j in axes(Z, 1)
                    coefficient = refs === nothing ? coefficients[j] : coefficients[j, group]
                    value = value + Z[j, i] * coefficient
                end
                y[previous] = value
                first_occurrence[key] = -previous
            end
            y[i] = y[abs(previous)]
        end
    end
    return y
end


function calculate_Zb(b, Z, groups::GroupIndexes)
    Zb = zeros(size(Z, 2))

    for i = 1:groups.n
        indexes_i = groups.indexes[i]
        mul!(view(Zb, indexes_i), view(Z, :, indexes_i)', view(b, :, i))
    end

    return canonicalize_duplicate_fits!(Zb, Z, b, groups.refs)
end






function RandomTerm(lmm::LinearMixedModel, i, col_start, perm=sortperm(lmm.reterms[i].refs))
    retrm = lmm.reterms[i]
    n = length(retrm.levels)
    λ = LowerTriangular(Matrix(retrm.λ))
    return RandomTerm(n, retrm.refs, retrm.z, λ, lmm.b[i], col_start, perm)
end











function calculate_zλ(z::MatrixZ_l{T}, λ) where {T}
    zλ = deepcopy(z)

    for i in 1:z.n
        mul!(zλ.Zs[i], z.Zs[i], λ)
    end

    return zλ
end



function calculate_matrix_Zλ(Zλ, zλ, groups)
    for i in 1:groups.n
        Zλ[:, groups.indexes[i]] = zλ.Zs[i]'
    end

    return Zλ
end
