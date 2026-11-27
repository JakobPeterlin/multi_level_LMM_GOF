
function get_Z(ranefs)
    Z = Matrix(BlockDiagonalMatrix(ranefs[1].Zmat.Zs))
    Z = Z[invperm(ranefs[1].groups.perm), :]

    for l in 2:length(ranefs)
        Z_l = Matrix(BlockDiagonalMatrix(ranefs[l].Zmat.Zs))
        Z_l = Z_l[invperm(ranefs[l].groups.perm), :]
        Z = [Z Z_l]
    end

    return Z
end




function get_Zλ(ranefs)
    Zλ = Matrix(BlockDiagonalMatrix(ranefs[1].Zλmat.Zs))
    Zλ = Zλ[invperm(ranefs[1].groups.perm), :]

    for l in 2:length(ranefs)
        Zλ_l = Matrix(BlockDiagonalMatrix(ranefs[l].Zλmat.Zs))
        Zλ_l = Zλ_l[invperm(ranefs[l].groups.perm), :]
        Zλ = [Zλ Zλ_l]
    end

    return Zλ
end







function calc_beta(lmm)
    Zs = get_Z(lmm)
    V = get_V(lmm)
    V0i = inv(V)
    βh = ((lmm.X' * V0i * lmm.X) \ (lmm.X' * V0i * lmm.y))
    return βh
end











function get_V(lmm)
    Z1, λ1 = get_Zλ_l(lmm, 1)
    Zλ = Z1 * λ1

    if length(lmm.reterms) > 1
        for l in 2:length(lmm.reterms)
            Z_l, λ_l = get_Zλ_l(lmm, l)
            Zλ = [Zλ (Z_l * λ_l)]
        end
    end
    V = I + Zλ * Zλ'
    return V
end



function get_Zb_l(lmm, l)
    V = get_V(lmm)
    Z, D = get_ZD_l(lmm, l)
    e = lmm.y - lmm.X * lmm.β

    return Z * D * Z' * (V \ e)
end





function get_b_l(lmm, l)
    V = get_V(lmm)
    Z, D = get_ZD_l(lmm, l)
    e = lmm.y - lmm.X * lmm.β

    return D * Z' * (V \ e)
end



extract_b(lmm, l) = reshape(lmm.b[l], (:, 1))


##



function calculate_D(ran_efs::Vector{GOFLMM.RandomTerm{T}}) where {T}
    n_D = 0

    for ran_ef in ran_efs
        n_D += ran_ef.groups.ncols
    end

    D = zeros(T, n_D, n_D)
    return calculate_D!(D, ran_efs)
end



function calculate_D!(D, ran_efs)
    for (l, ran_ef) in enumerate(ran_efs)
        for i in 1:ran_ef.groups.n
            mult_range = ran_ef.Zmat.col_ranges[i]
            D[mult_range, mult_range] = ran_ef.λ * ran_ef.λ'
        end
    end

    return D
end


##


function calculate_A_test(ranefs)
    Z = get_Z(ranefs)
    return Z' * Z
end




function calculate_S_test(ranefs)
    Zλ = get_Zλ(ranefs)
    return I + Zλ' * Zλ
end

