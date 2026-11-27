
struct MatrixZ_l{T}
    n::Int
    Zs::Vector{Matrix{T}}
    row_ranges::Vector{UnitRange{Int}}
    col_ranges::Vector{UnitRange{Int}}
end


function MatrixZ_l(Zs::Vector{Matrix{T}}, col_start) where {T}
    n = length(Zs)
    row_ranges = Vector{UnitRange{Int}}(undef, n)
    col_ranges = Vector{UnitRange{Int}}(undef, n)

    i = 0
    j = col_start

    for (k, Z) in enumerate(Zs)
        s_k = size(Z)
        i2 = i + s_k[1]
        j2 = j + s_k[2]
        row_ranges[k] = (i+1):(i2)
        col_ranges[k] = (j+1):(j2)
        i = i2
        j = j2
    end

    return MatrixZ_l(n, Zs, row_ranges, col_ranges)
end



struct MatrixD{T}
    Ds::Vector{Matrix{T}}
    ns::Vector{Int}
    ks::Vector{Int}
end





Base.getindex(Z::MatrixZ_l{T}, i) where {T} = Z.Zs[i]
