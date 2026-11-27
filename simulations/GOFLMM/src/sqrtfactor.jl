## Cholesky square-root factors of the relative covariance V = I + Zλ Zλᵀ.
##
## With the Cholesky factor RᵀR = S = I + ZλᵀZλ (positive definite, so no
## pivoting and no rank decisions are needed, also for singular λ̂),
##
##     A = I + Zλ (I + R)⁻¹ Zλᵀ,              AᵀA = V,
##     B = A⁻¹ = I − Zλ R⁻¹ (I + Rᵀ)⁻¹ Zλᵀ,   BᵀVB = I.
##
## (M = (I + R)⁻¹ solves M + Mᵀ + MᵀZλᵀZλM = I, which is AᵀA = V: with
## P = I + R the condition reads P + Pᵀ + RᵀR − I = PᵀP. B follows from the
## Woodbury identity, since M⁻¹ + ZλᵀZλ = I + R + ZλᵀZλ = (I + Rᵀ) R.)
##
## Both are applied from the right to the rows of the process matrices:
## X ↦ X A = X + ((X Zλ) (I + R)⁻¹) Zλᵀ. R comes from the model's blocked
## factorization S = L D Lᵀ (`chol_S`, see SCBlockedCholesky.jl): R = G Lᵀ with
## G block diagonal, Gⱼ the Cholesky factor of the D-block of level j. G Lᵀ is
## upper triangular with a positive diagonal, so it is the Cholesky factor of S.
## The blocks of L, L⁻¹ and D keep the structure of the levels (block diagonal
## for nested levels, dense for crossed ones), so every product costs as much
## as the blocks that are stored; no q × q matrix is formed.



## The Cholesky factor Gⱼ of a D-block, GⱼᵀGⱼ = Dⱼ. Dⱼ ⪰ I (a Schur complement of
## S ⪰ I), so Gⱼ is well conditioned and I + Gⱼ is triangular with diagonal > 1.


"`G = √D` of a diagonal D-block: all operators are column scalings."
struct DiagonalGFactor{T}
    g::Vector{T}                     # G = Gᵀ
    ginv::Vector{T}                  # G⁻¹
    igi::Vector{T}                   # (I + G)⁻¹ = (I + Gᵀ)⁻¹
    range::UnitRange{Int}
end


"The Cholesky factors of the blocks of a block-diagonal D-block, as block operators."
struct BlockGFactor{T}
    G::BlockOperator{T}
    Gt::BlockOperator{T}             # Gᵀ
    Ginv::BlockOperator{T}           # G⁻¹
    IGinv::BlockOperator{T}          # (I + G)⁻¹
    IGtinv::BlockOperator{T}         # (I + Gᵀ)⁻¹
    range::UnitRange{Int}
end


"The Cholesky factor `G` of a dense D-block and `I + G`, for triangular products and solves."
struct DenseGFactor{T}
    G::UpperTriangular{T,Matrix{T}}
    IG::UpperTriangular{T,Matrix{T}}
    range::UnitRange{Int}
end


GFactor{T} = Union{DiagonalGFactor{T},BlockGFactor{T},DenseGFactor{T}}



function GFactor(d::DiagonalDBlock{T}) where {T}
    g = sqrt.(d.M.diag)
    return DiagonalGFactor(g, inv.(g), inv.(one(T) .+ g), UnitRange{Int}(d.range))
end


function GFactor(d::BlockDiagonalDBlock{T}) where {T}
    Gs = [cholesky(Symmetric(Matrix(b))).U for b in d.M.blocks]
    IGs = [UpperTriangular(Matrix(G) + I) for G in Gs]
    op(mats) = BlockOperator(mats, d.M.i_ranges)
    return BlockGFactor(op([Matrix(G) for G in Gs]), op([Matrix(G') for G in Gs]), op([Matrix(inv(G)) for G in Gs]),
        op([Matrix(inv(IG)) for IG in IGs]), op([Matrix(inv(IG')) for IG in IGs]), UnitRange{Int}(d.range))
end


function GFactor(d::DenseDBlock{T}) where {T}
    G = cholesky(Symmetric(d.M)).U
    return DenseGFactor(G, UpperTriangular(Matrix(G) + I), UnitRange{Int}(d.range))
end



## X ← X op, in place, for the column slab X of the level of the factor

mul_G!(X, f::DiagonalGFactor) = scale_cols!(X, X, f.g)
mul_G!(X, f::BlockGFactor) = apply_blocks!(X, f.G)
mul_G!(X, f::DenseGFactor) = rmul!(X, f.G)

mul_Gt!(X, f::DiagonalGFactor) = scale_cols!(X, X, f.g)
mul_Gt!(X, f::BlockGFactor) = apply_blocks!(X, f.Gt)
mul_Gt!(X, f::DenseGFactor) = rmul!(X, f.G')

rdiv_G!(X, f::DiagonalGFactor) = scale_cols!(X, X, f.ginv)
rdiv_G!(X, f::BlockGFactor) = apply_blocks!(X, f.Ginv)
rdiv_G!(X, f::DenseGFactor) = rdiv!(X, f.G)

rdiv_IG!(X, f::DiagonalGFactor) = scale_cols!(X, X, f.igi)
rdiv_IG!(X, f::BlockGFactor) = apply_blocks!(X, f.IGinv)
rdiv_IG!(X, f::DenseGFactor) = rdiv!(X, f.IG)

rdiv_IGt!(X, f::DiagonalGFactor) = scale_cols!(X, X, f.igi)
rdiv_IGt!(X, f::BlockGFactor) = apply_blocks!(X, f.IGtinv)
rdiv_IGt!(X, f::DenseGFactor) = rdiv!(X, f.IG')



"""
    SqrtFactor{T}

The square-root factor `A` (`AᵀA = V`) and the whitening `B = A⁻¹` of
`V = I + Zλ Zλᵀ`, through the Cholesky factor `R = G Lᵀ` of
`S = I + ZλᵀZλ = L D Lᵀ = RᵀR`, from the model's blocked factorization `chol_S`:

    R = [G₁  G₁L₂₁ᵀ  G₁L₃₁ᵀ  …]      Gⱼ the Cholesky factor of the D-block Dⱼ of level j,
        [ 0    G₂    G₂L₃₂ᵀ  …]      Lᵢⱼ the blocks of L (block diagonal for nested levels,
        [ 0    0       G₃    …]      dense for crossed ones).

`A = I + Zλ (I + R)⁻¹ Zλᵀ` and `B = I − Zλ R⁻¹ (I + Rᵀ)⁻¹ Zλᵀ` are applied by block
substitution over the levels (see [`apply_A!`](@ref), [`apply_B!`](@ref)).
"""
struct SqrtFactor{T}
    chol::SCBC{T}                    # S = L D Lᵀ
    G::Vector{GFactor{T}}            # Gⱼ, GⱼᵀGⱼ = Dⱼ, one per level
end


SqrtFactor(chol::SCBC{T}) where {T} = SqrtFactor{T}(chol, GFactor{T}[GFactor(d) for d in chol.dblocks])



"""
`M2 = M (I + R)⁻¹`, so that `X A = X + (X Zλ) M2-map Zλᵀ` (see [`SqrtFactor`](@ref)).
`M` is overwritten.

`I + R` is block upper triangular with diagonal blocks `I + Gⱼ`, so `M2 (I + R) = M` is
solved from the first level to the last: `M2ⱼ = (Mⱼ − Σᵢ₍<ⱼ₎ (M2ᵢ Gᵢ) Lⱼᵢᵀ) (I + Gⱼ)⁻¹`.
`M2ᵢ Gᵢ` is kept in the columns of level `i` of `M`, which are not needed any more.
"""
function apply_A!(M2, M, F::SqrtFactor{T}) where {T}
    L = length(F.G)

    for j in 1:L
        f = F.G[j]
        M2_j = view(M2, :, f.range)
        copyto!(M2_j, view(M, :, f.range))

        for i in 1:(j-1)
            L_ji = F.chol.sblocks[get_ij_th_SCB_index(j, i)]
            block_mul!(M2_j, view(M, :, L_ji.j_range), L_ji.M', -one(T), one(T))
        end

        rdiv_IG!(M2_j, f)

        if j < L
            M_j = view(M, :, f.range)
            copyto!(M_j, M2_j)
            mul_G!(M_j, f)
        end
    end

    return M2
end



"""
`M2 = −M R⁻¹ (I + Rᵀ)⁻¹`, so that `X B = X + (X Zλ) M2-map Zλᵀ` (see [`SqrtFactor`](@ref)).
`M` is overwritten.

`Y = M R⁻¹ = M L⁻ᵀ G⁻¹` uses the stored blocks of `L⁻¹` (as `rdivU!` of the blocked
factorization). `I + Rᵀ = I + L Gᵀ` is block lower triangular with diagonal blocks `I + Gⱼᵀ`,
so `Z (I + Rᵀ) = Y` is solved from the last level to the first:
`Zⱼ = (Yⱼ − (Σᵢ₍>ⱼ₎ Zᵢ Lᵢⱼ) Gⱼᵀ) (I + Gⱼᵀ)⁻¹`.
"""
function apply_B!(M2, M, F::SqrtFactor{T}) where {T}
    C = F.chol
    L = length(F.G)
    copyto!(M2, M)

    for i in 2:L, j in 1:(i-1)
        Linv_ij = C.inv_sblocks[get_ij_th_SCB_index(i, j)]
        block_mul!(view(M2, :, Linv_ij.i_range), view(M, :, Linv_ij.j_range), Linv_ij.M', one(T), one(T))
    end

    for f in F.G
        rdiv_G!(view(M2, :, f.range), f)
    end

    for j in L:-1:1
        f = F.G[j]
        M2_j = view(M2, :, f.range)

        if j < L
            P_j = view(M, :, f.range)        # Σᵢ₍>ⱼ₎ Zᵢ Lᵢⱼ Gⱼᵀ
            fill!(P_j, zero(T))

            for i in (j+1):L
                L_ij = C.sblocks[get_ij_th_SCB_index(i, j)]
                block_mul!(P_j, view(M2, :, L_ij.i_range), L_ij.M, one(T), one(T))
            end

            mul_Gt!(P_j, f)
            sub!(M2_j, P_j)
        end

        rdiv_IGt!(M2_j, f)
    end

    return lmul!(-one(T), M2)
end
