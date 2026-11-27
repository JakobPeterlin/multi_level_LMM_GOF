


struct LMM_P{T}
    y::Vector{T}
    X::Matrix{T}

    β::Vector{T}
    σ::T

    ran_efs::Vector{RandomTerm{T}}
    N::Int32
    L::Int32
    col_starts::Vector{Int32}
    nestedness::Matrix{Bool}

    H::CholPivoted{T}
    chol_A::SCBC{T}
    chol_B::SCBC{T}
    chol_S::SCBC{T}
    sqrtV::Union{SqrtFactor{T},PrincipalRootFactor{T}}
end

struct LMM_P1{T}
    y::Vector{T}
    X::Matrix{T}

    β::Vector{T}
    σ::T

    ran_efs::Vector{RandomTerm{T}}
    N::Int32
    L::Int32
    col_starts::Vector{Int32}
    nestedness::Matrix{Bool}

    H::CholPivoted{T}
    chol_A::SCBC{T}
    chol_B::SCBC{T}
    chol_S::SCBC{T}
    sqrtV::Union{SqrtFactor{T},PrincipalRootFactor{T}}
    XtP::Matrix{T}
    cholXtPX::CholPivoted{T}
end



struct LMM_P2{T}
    y::Vector{T}
    X::Matrix{T}

    β::Vector{T}
    σ::T

    ran_efs::Vector{RandomTerm{T}}
    N::Int32
    L::Int32
    col_starts::Vector{Int32}
    nestedness::Matrix{Bool}

    H::CholPivoted{T}
    chol_A::SCBC{T}
    chol_B::SCBC{T}
    chol_S::SCBC{T}
    sqrtV::Union{SqrtFactor{T},PrincipalRootFactor{T}}

    XHi::Matrix{T}
    chol_C::CholPivoted{T}
end


LMM{T} = Union{LMM_P{T},LMM_P1{T},LMM_P2{T}} where {T}



"""
    extract_LMM(lmm)

The data and estimates of a fitted model in the package's representation. The observations
are reordered and the groups of nested levels renumbered ([`nested_order`](@ref)) so that
nested levels are aligned and their blocks of the blocked Cholesky factors are block
diagonal; the tests do not depend on the order of the observations (up to the Monte Carlo
draws). Nested pairs that cannot be aligned are treated as crossed.
"""
function extract_LMM(lmm::LinearMixedModel, reorder_refs=false)
    # reordering the levels (`optimal_levels_perm`) is not implemented: it would also reorder
    # the columns of the p-values
    reorder_refs && throw(ArgumentError("reorder_refs = true is not implemented"))

    L = length(lmm.reterms)
    refs = [rt.refs for rt in lmm.reterms]
    ns = [length(rt.levels) for rt in lmm.reterms]
    ks = [size(rt.z, 1) for rt in lmm.reterms]
    obs, codes = nested_order(refs, ns)

    y = Vector(lmm.y)[obs]
    # MixedModels stores feterm.x in pivoted order already. Applying feterm.piv
    # again selects the wrong columns when X is rank deficient. fullrankx and
    # fixef use the same pivoted, truncated order; with an identity pivot these
    # give exactly the previous X and β, without changing their arithmetic.
    X = MixedModels.fullrankx(lmm)[obs, :]
    β = fixef(lmm)
    σ = lmm.σ
    col_starts = cumsum([0; ks .* ns])

    ran_efs = map(1:L) do l
        rt = lmm.reterms[l]
        b = similar(lmm.b[l])
        b[:, codes[l]] = lmm.b[l]                   # column of group `old` to `codes[l][old]`
        RandomTerm(ns[l], codes[l][refs[l][obs]], rt.z[:, obs], LowerTriangular(Matrix(rt.λ)), b, col_starts[l])
    end

    nestedness = calculate_nestedness(ran_efs)
    return (y, X, β, σ, col_starts, ran_efs, nestedness)
end




LMM(lmm::LinearMixedModel, reorder_refs=false; whitening=:cholesky) = LMM_P(lmm, reorder_refs; whitening)


LMM_P(lmm::LinearMixedModel, reorder_refs=false; whitening=:cholesky) = LMM_P(extract_LMM(lmm, reorder_refs)...; whitening)

LMM(y, X, β, σ, col_starts, ran_efs::Vector{RandomTerm{T}}; whitening=:cholesky) where {T} =
    LMM_P(y, X, β, σ, col_starts, ran_efs::Vector{RandomTerm{T}}; whitening)

LMM_P1(lmm::LinearMixedModel, reorder_refs=false; whitening=:cholesky) = LMM_P1(extract_LMM(lmm, reorder_refs)...; whitening)

LMM_P2(lmm::LinearMixedModel, reorder_refs=false; whitening=:cholesky) = LMM_P2(extract_LMM(lmm, reorder_refs)...; whitening)




"""
The structures shared by all model types: the blocked pivoted Cholesky
factorizations of `ZᵀZ` (the paper's projection `Q = I − Z (ZᵀZ)⁺ Zᵀ` off the
random-effect design), of `ZλᵀZλ` and of `I + ZλᵀZλ` (for `V⁻¹`), the
Cholesky square-root factors of `V` (see [`SqrtFactor`](@ref)), and the
pivoted Cholesky factor of `H = XᵀV⁻¹X`.
"""
function prepare_commonLMM(X, ran_efs, nestedness; whitening=:cholesky)
    chol_A = calculate_A(ran_efs, nestedness)
    chol_B = calculate_B(ran_efs, nestedness)
    chol_S = calculate_S(ran_efs, nestedness)
    whitening in (:cholesky,:symmetric) || throw(ArgumentError("whitening must be :cholesky or :symmetric"))
    sqrtV = whitening == :symmetric ? PrincipalRootFactor(ran_efs) : SqrtFactor(chol_S)
    H = calculate_H(X, ran_efs, chol_B, chol_S)

    return chol_A, chol_B, chol_S, sqrtV, H
end


function LMM_P(y, X, β, σ, col_starts, ran_efs::Vector{RandomTerm{T}}, nestedness::Matrix{Bool}=calculate_nestedness(ran_efs); whitening=:cholesky) where {T}
    chol_A, chol_B, chol_S, sqrtV, H = prepare_commonLMM(X, ran_efs, nestedness; whitening)

    return LMM_P(y, X, β, σ, ran_efs, Int32(length(y)), Int32(length(ran_efs)), Int32.(col_starts), nestedness, H, chol_A, chol_B, chol_S, sqrtV)
end





function LMM_P1(y, X, β, σ, col_starts, ran_efs::Vector{RandomTerm{T}}, nestedness=calculate_nestedness(ran_efs); whitening=:cholesky) where {T}
    chol_A, chol_B, chol_S, sqrtV, H = prepare_commonLMM(X, ran_efs, nestedness; whitening)

    X1 = copy(X')
    X2 = copy(X1)
    X3 = copy(X1)

    M1 = zeros(T, size(X1, 1), col_starts[end])
    M2 = similar(M1)
    mult_P0!(X1, X2, X3, M1, M2, ran_efs, chol_A)
    C = CholPivoted(Symmetric(X1 * X))

    return LMM_P1(y, X, β, σ, ran_efs, Int32(length(y)), Int32(length(ran_efs)), Int32.(col_starts), nestedness, H, chol_A, chol_B, chol_S, sqrtV, X1, C)
end





function LMM_P2(y, X, β, σ, col_starts, ran_efs::Vector{RandomTerm{T}}, nestedness=calculate_nestedness(ran_efs); whitening=:cholesky) where {T}
    chol_A, chol_B, chol_S, sqrtV, H = prepare_commonLMM(X, ran_efs, nestedness; whitening)

    XHi = solv!(copy(X), copy(X), H)
    B = Matrix(chol_B)
    M = zeros(T, size(X, 2), size(B, 1))
    multZλ!(M, copy(X'), ran_efs, X')
    M2 = diagm(ones(T, size(X, 2)))
    solv!(M2, copy(M2), H)
    M2 = -2 * M2 + XHi' * XHi
    C = B + M' * M2 * M
    chol_C = CholPivoted(Symmetric(C))

    return LMM_P2(y, X, β, σ, ran_efs, Int32(length(y)), Int32(length(ran_efs)), Int32.(col_starts), nestedness, H, chol_A, chol_B, chol_S, sqrtV, XHi, chol_C)
end







function calculate_H(X, ran_efs::Vector{RandomTerm{T}}, chol_B, chol_S) where {T}
    X1 = copy(Matrix(X'))
    X2 = copy(X1)
    X3 = copy(X1)
    M = zeros(size(X, 2), size(chol_B, 1))
    M2 = copy(M)
    mult_Vi!(X1, X2, X3, M, M2, ran_efs, chol_S)
    H = Symmetric(X1 * X)
    return CholPivoted(Symmetric(H))
end












function multZλ!(M, X2, lmm::LMM{T}, X) where {T}
    multZλ!(M, X2, lmm.ran_efs, X)
end



function multZλt!(X, X2, lmm::LMM{T}, M) where {T}
    multZλt!(X, X2, lmm.ran_efs, M)
end







function multQλ!(M, X2, M2, lmm::LMM{T}, X) where {T}
    return multQλ!(M, X2, M2, lmm.ran_efs, lmm.chol_B, X)
end




function multQλt!(X, X2, M2, lmm::LMM{T}, M) where {T}
    return multQλt!(X, X2, M2, lmm.ran_efs, lmm.chol_B, M)
end













function multZλ!(M::Matrix{T}, X2::Matrix{T}, ran_efs::Vector{RandomTerm{T}}, X) where {T}
    for ran_ef in ran_efs
        blocks_mul!(M, X, ran_ef.Zλmat, ran_ef.groups.perm)
    end

    return M
end



function multZλt!(X::Matrix{T}, X2::Matrix{T}, ran_efs::Vector{RandomTerm{T}}, M) where {T}
    fill!(X, zero(eltype(X)))

    for ran_ef in ran_efs
        blocks_mul_t!(X, M, ran_ef.Zλmat, ran_ef.groups.perm)
    end

    return X
end












function multQλ!(M, X2, M2, ran_efs::Vector{RandomTerm{T}}, C::SCBC{T}, X) where {T}
    multZλ!(M2, X2, ran_efs, X)
    rdivU!(M, M2, C)
    return M
end




function multQλt!(X, X2, M2, ran_efs::Vector{RandomTerm{T}}, C::SCBC{T}, M) where {T}
    rdivL!(M2, M, C)
    multZλt!(X, X2, ran_efs, M2)
    return X
end






















function mult_Vi!(X, X2, X3, M, M2, lmm::LMM{T}) where {T}
    mult_Vi!(X, X2, X3, M, M2, lmm.ran_efs, lmm.chol_S)
end



function mult_Vi!(X, X2, X3, M, M2, ran_efs::Vector{RandomTerm{T}}, chol_S::SCBC{T}) where {T}
    multZλ!(M, X3, ran_efs, X)
    solv!(M, M2, chol_S)
    multZλt!(X2, X3, ran_efs, M)
    sub!(X, X2)
    return X
end













function get_fitted!(X, X2, X3, M, M2, M3, lmm)
    mult_Vi!(X, X2, X3, M, M2, lmm)
    S1 = view(M2, :, 1:size(lmm.X, 2))
    S2 = view(M3, :, 1:size(lmm.X, 2))
    mul!(S1, X, lmm.X)
    solv!(S1, S2, lmm.H)
    mul!(X, S1, lmm.X')
    return X
end
















"`X ← X A` with the square-root factor `A` of `V`, `AᵀA = V` (see [`SqrtFactor`](@ref))."
function mult_V05!(X, X2, X3, M, M2, M3, lmm::LMM{T}) where {T}
    multZλ!(M, X2, lmm.ran_efs, X)
    apply_A!(M2, M, lmm.sqrtV)
    multZλt!(X2, X2, lmm.ran_efs, M2)
    add!(X, X2)
    return X
end



"`X ← X B` with the whitening `B = A⁻¹`, `BᵀVB = I` (see [`SqrtFactor`](@ref))."
function mult_Vi05!(X, X2, X3, M, M2, M3, lmm::LMM{T}) where {T}
    multZλ!(M, X2, lmm.ran_efs, X)
    apply_B!(M2, M, lmm.sqrtV)
    multZλt!(X2, X2, lmm.ran_efs, M2)
    add!(X, X2)
    return X
end



"""
The paper's Gaussian pseudo-residuals `r# = σ̂ V̂^{1/2} ξ`, one per row of `E`,
generated in law as `σ̂ (ξ₀ + Zλ ξ₁)` with independent standard normal
`ξ₀ ∈ ℝᴺ` and `ξ₁ ∈ ℝ^q`; the covariance is `σ̂² (I + Zλ Zλᵀ) = σ̂² V̂`.
"""
function gaussian_pseudo_residuals!(E, E2, M, lmm::LMM{T}) where {T}
    threaded_randn!(E)
    threaded_randn!(M)
    multZλt!(E2, E2, lmm.ran_efs, M)
    add!(E, E2)
    lmul!(lmm.σ, E)
    return E
end




"`X ← X Q` with the projection `Q = I − Z (ZᵀZ)⁺ Zᵀ` off the random-effect design `Z`."
function mult_P0!(X, X2, X3, M, M2, ran_efs, chol_A)
    multZ!(M, X3, ran_efs, X)
    solv!(M, M2, chol_A)
    multZt!(X2, X3, ran_efs, M)
    sub!(X, X2)
    return X
end





function mult_P!(X, X2, X3, M, M2, lmm::LMM_P{T}) where {T}
    return mult_P0!(X, X2, X3, M, M2, lmm.ran_efs, lmm.chol_A)
end




function mult_P!(X, X2, X3, M, M2, lmm::LMM_P1{T}) where {T}
    m = size(lmm.X, 2)
    mult_P0!(X, X2, X3, M, M2, lmm.ran_efs, lmm.chol_A)
    copyto!(X3, X)
    mul!(view(X2, :, 1:m), X3, lmm.XtP')
    solv!(view(X2, :, 1:m), view(X3, :, 1:m), lmm.cholXtPX)
    mul!(X3, view(X2, :, 1:m), lmm.XtP)
    sub!(X, X3)
    return X
end



function mult_P!(X, X2, X3, M, M2, lmm::LMM_P2{T}) where {T}
    m = size(lmm.X, 2)
    S = view(M, :, 1:m)
    copyto!(X2, X)

    # mult with (I - XH^-1X')Z
    mul!(S, X2, lmm.XHi)
    mul!(X2, S, lmm.X', -one(T), one(T))

    # mult ZC^{-1}Z^T
    multZλ!(M, X3, lmm, X2)
    solv!(M, M2, lmm.chol_C)
    multZλt!(X2, X3, lmm, M)

    # mult with (I - XH^{-1}X')Z
    mul!(S, X2, lmm.XHi)
    mul!(X2, S, lmm.X', -one(T), one(T))

    sub!(X, X2)
    return X
end







function get_Z(ran_efs::Vector{RandomTerm{T}}, col_starts) where {T}
    Z = zeros(T, size(ran_efs[1].Z, 2), col_starts[end])

    for (l, ran_ef) in enumerate(ran_efs)
        get_Z_l!(Z, ran_ef, col_starts[l])
    end

    return Z
end



function get_Z_l!(Z, ran_ef::RandomTerm{T}, start) where {T}
    N = size(ran_ef.Z, 2)
    n = ran_ef.groups.n
    k = size(ran_ef.Z, 1)

    for i in 1:ran_ef.groups.n
        col_range = (((i-1)*k+1):(i*k)) .+ start
        indexes_i = ran_ef.groups.indexes[i]
        Z[indexes_i, col_range] = ran_ef.Z[:, indexes_i]'
    end

    return Z
end
























function multZ!(M::Matrix{T}, X2::Matrix{T}, ran_efs::Vector{RandomTerm{T}}, X) where {T}
    for ran_ef in ran_efs
        blocks_mul!(M, X, ran_ef.Zmat, ran_ef.groups.perm)
    end

    return M
end



function multZt!(X::Matrix{T}, X2::Matrix{T}, ran_efs::Vector{RandomTerm{T}}, M) where {T}
    fill!(X, zero(eltype(X)))

    for ran_ef in ran_efs
        blocks_mul_t!(X, M, ran_ef.Zmat, ran_ef.groups.perm)
    end

    return X
end
