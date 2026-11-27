
function is_nested(g1::GroupIndexes, g2::GroupIndexes)
    if g1.n < g2.n
        return false
    end

    for i1 in 1:g1.n
        indexes_i1 = g1.indexes[i1]
        i2 = g2.refs[first(indexes_i1)]

        for k in indexes_i1
            if g2.refs[k] != i2
                return false
            end
        end
    end

    return true
end



function construct_DG(levels::Vector{GroupIndexes})
    L = length(levels)
    DG = zeros(Bool, L, L)

    for l1 in 1:L
        g1 = levels[l1]
        for l2 in (1:L)[Not(l1)]
            DG[l2, l1] = is_nested(g1, levels[l2])
        end
    end

    return DG
end



function get_equal_levels(DG)
    L = size(DG, 1)
    remaining = collect(1:L)
    equals = Vector{Int}[]

    while length(remaining) > 0
        i = first(remaining)
        i_equals = [i]
        deleteat!(remaining, 1)
        j = 0

        while j < length(remaining)
            j += 1
            l_j = remaining[j]
            if DG[i, l_j] & DG[l_j, i]
                push!(i_equals, l_j)
                deleteat!(remaining, j)
                j -= 1
            end
        end

        push!(equals, i_equals)
    end

    return equals
end



function equals_DAG(levels, DG)
    wts = [(l.k * l.n)^2 for l in levels] # to reorder equals (k^l s may differ)
    levels_perm = sortperm(wts, rev=true)
    wts = wts[levels_perm]
    DG = DG[levels_perm, levels_perm]
    equals = get_equal_levels(DG)
    levels_to_keep = Int[]

    for l_eq in equals
        push!(levels_to_keep, first(l_eq))

        if length(l_eq) > 1
            wts[first(l_eq)] += sum(l_eq[2:end])
        end
    end

    DG = DG[levels_to_keep, levels_to_keep]
    wts = wts[levels_to_keep]

    return DG, levels_perm, wts, equals
end



function remove_longest_path!(DAG, W, wts)
    fw = floyd_warshall_shortest_paths(DAG, W)
    D = zeros(length(wts))

    for i in eachindex(D)
        D[i] = -minimum(fw.dists[:, i]) + wts[i]
    end

    j_max = findmax(D)[2]
    m_path = [j_max]
    i_max = findmin(fw.dists[:, j_max])[2]
    parent = fw.parents[i_max, j_max]

    while parent != 0
        push!(m_path, parent)
        parent = fw.parents[i_max, parent]
    end

    rem_vertices!(DAG, m_path, keep_order=true)
    return m_path
end



function optimal_levels_perm(levels::Vector{GroupIndexes})
    DG0 = construct_DG(levels)
    DG, levels_perm, wts, equals = equals_DAG(levels, DG0)
    DAG = SimpleDiGraph(DG)
    W = -diagm(wts) * DG
    optimal_perm = Int[]
    vertices_remaining = collect(1:length(wts))

    while length(vertices_remaining) > 0
        if DAG.ne > 0
            m_path = remove_longest_path!(DAG, view(W, vertices_remaining, vertices_remaining), wts)
            append!(optimal_perm, vertices_remaining[m_path])
            m_path_sorted = sort!(m_path)
            deleteat!(vertices_remaining, m_path_sorted)
            deleteat!(wts, m_path_sorted)

        else
            v_max = argmax(wts)       # no nesting left: the heaviest remaining level next
            push!(optimal_perm, vertices_remaining[v_max])
            deleteat!(vertices_remaining, v_max)
            deleteat!(wts, v_max)

        end
    end

    opt_perm = levels_perm[reduce(vcat, equals[optimal_perm])]
    return opt_perm, DG0[opt_perm, opt_perm]
end




"""
    aligned(fine, coarse)

Whether the observations of the level-sorted designs of a nested pair coincide row by row:
the groups of `fine`, concatenated in code order, list the same observations in the same order
as the groups of `coarse`. The block-diagonal blocks of the blocked Cholesky factor multiply
the per-group designs of the two levels and are only valid for aligned pairs.
"""
aligned(fine::GroupIndexes, coarse::GroupIndexes) = reduce(vcat, fine.indexes) == reduce(vcat, coarse.indexes)


"""
    calculate_nestedness(ran_efs)

The nesting graph of the levels (`nestedness[i, j]`: level `j` nested in level `i`) as used for
the block structure of the blocked Cholesky factors: a nested pair whose observations are not
aligned (see [`aligned`](@ref)) is treated as crossed, i.e. its blocks are dense. `extract_LMM`
orders the observations so that nested levels of a fitted model are aligned.
"""
function calculate_nestedness(ran_efs::Vector{RandomTerm{T}}) where {T}
    groups = [ranef.groups for ranef in ran_efs]
    DG = construct_DG(groups)

    for i in axes(DG, 1), j in axes(DG, 2)
        if i != j && DG[i, j] && !aligned(groups[j], groups[i])
            DG[i, j] = false
        end
    end

    return DG
end


"Codes of the groups of `refs` (values in `1:n`) in the order of their first appearance."
function first_appearance(refs, n)
    code = zeros(Int32, n)
    c = Int32(0)

    for r in refs
        if code[r] == 0
            c += one(Int32)
            code[r] = c
        end
    end

    all(>(0), code) || throw(ArgumentError("a grouping level has groups without observations"))
    return code
end


"""
    nested_order(refs, ns) -> (obs, codes)

An order `obs` of the observations and new group codes (`codes[l][old] = new`) under which the
nested levels are aligned: the levels that take part in a nesting relation are sorted from
the coarsest to the finest (by their codes in the order of first appearance), and their groups
are then numbered in the order of first appearance. Levels without nesting keep their codes.
Data whose nested levels are already sorted this way (e.g. groups of consecutive observations)
keep `obs = 1:N` and their codes.
"""
function nested_order(refs::Vector{<:AbstractVector{<:Integer}}, ns)
    L = length(refs)
    N = length(first(refs))
    codes = [collect(Int32, 1:ns[l]) for l in 1:L]
    DG = construct_DG([GroupIndexes(refs[l], ns[l], 1) for l in 1:L])
    S = [l for l in 1:L if any(m -> m != l && (DG[l, m] || DG[m, l]), 1:L)]
    isempty(S) && return collect(1:N), codes

    canonical = Dict(l => first_appearance(refs[l], ns[l])[refs[l]] for l in S)
    obs = collect(1:N)

    for l in reverse(sort(S; by=l -> ns[l]))       # stable sorts, finest level first
        obs = obs[sortperm(view(canonical[l], obs); alg=MergeSort)]
    end

    for l in S
        codes[l] = first_appearance(view(refs[l], obs), ns[l])
    end

    return obs, codes
end
