

struct CholPivoted{T}
    L::LowerTriangular{T,Matrix{T}}
    U::UpperTriangular{T,Matrix{T}}
    L_orig::LowerTriangular{T,Matrix{T}}
    perm::Vector{Int}
    invperm::Vector{Int}
    rank::Int
end



function CholPivoted(F::CholeskyPivoted{T,Matrix{T}}) where {T}
    U_full = Matrix(F.U)
    L = LowerTriangular(Matrix(transpose(U_full[1:F.rank, 1:F.rank])))
    U = UpperTriangular(U_full[1:F.rank, 1:F.rank])
    L_orig = clean_L_orig!(LowerTriangular(Matrix(transpose(U_full))), F.rank)
    return CholPivoted(L, U, L_orig, F.p, invperm(F.p), F.rank)
end





function CholPivoted(M::Symmetric{T,Matrix{T}}) where {T}
    return CholPivoted(cholesky(M, Val(true), check=false, tol=-1.0))
end





function multL!(A, temp, C::CholPivoted{T}) where {T}
    permute_cols!(temp, A, C.perm, C.rank)
    mul!(view(A, :, 1:C.rank), view(temp, :, 1:C.rank), C.L)
    return A
end




function multU!(A, temp, C::CholPivoted{T}) where {T}
    #fill!(temp, zero(T))
    mul!(view(temp, :, 1:C.rank), view(A, :, 1:C.rank), C.U)
    invpermute_cols_fill_cols!(A, temp, C.perm, C.rank)
    return A
end




@inline function rdivL!(result, A, C::CholPivoted{T}) where {T}
    rdiv!(view(A, :, 1:C.rank), C.L)
    permute_cols!(result, A, C.invperm, size(result, 2))
    return result
end



@inline function rdivU!(result, A, C::CholPivoted{T}) where {T}
    permute_cols_fill_cols!(result, A, C.perm, C.rank)
    rdiv!(view(result, :, 1:C.rank), C.U)
    return result
end


function solv!(E, E2, C::CholPivoted{T}) where {T}
    rdivU!(E2, E, C)
    rdivL!(E, E2, C)
    return E
end



##





function extract_nnz_ltriag(L, nnzs, n2)
    L2 = LowerTriangular(zeros(n2, n2))

    @inbounds for j2 in 1:n2
        j = nnzs[j2]

        for i2 in j2:n2
            i = nnzs[i2]
            L2.data[i2, j2] = L.data[i, j]
        end
    end

    return L2
end





function copy_nnz_ltriag!(L, L2, nnzs, n2)
    fill!(L.data, 0.0)

    @inbounds for j2 in 1:n2
        j = nnzs[j2]

        for i2 in j2:n2
            i = nnzs[i2]
            L.data[i, j] = L2.data[i2, j2]
        end
    end

    return L
end





function mypinv!(L::LowerTriangular{T,Matrix{T}}) where {T}
    nnzs = findall(diag(L) .>= (10.0^(-14) * maximum(diag(L))))
    n = size(L, 1)
    n2 = length(nnzs)


    if n == n2
        return inv(L)
    else
        L2 = extract_nnz_ltriag(L, nnzs, n2)
        return copy_nnz_ltriag!(L, inv(L2), nnzs, n2)
    end
end




function clean_L_orig!(L_orig, rank)
    L_mat = L_orig.data
    n = size(L_mat, 1)

    @inbounds for i1 in (rank+1):n
        for i2 in 1:n
            L_mat[i1, i2] = 0.0
        end
    end

    return L_orig
end