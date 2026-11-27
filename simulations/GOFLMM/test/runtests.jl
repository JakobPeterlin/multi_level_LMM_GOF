using Test, LinearAlgebra, Random, Statistics, MixedModels, CategoricalArrays, DataFrames
using GOFLMM


using GOFLMM: add!, sub!, classic_lmm, three_way_lmm, fit, GroupIndexes, is_nested, construct_DG, get_equal_levels, optimal_levels_perm, RandomTerm, CholPivoted, solv!, multZλ!, multZλt!, LMM, mult_P!, calculate_n, SigfMat_intercept, SigfMat_dense, SigfMat_sparse, SigfMat_band, update!, mult!, get_fitted!, two_way_lmm, mult_Vi!, mult_Vi05!, SCBC, BlockDiagonalMatrix, block_S, multL!, rdivL!, multU!, rdivU!, LMM_P1, LMM_P2, multQλ!, multQλt!, get_L, get_D, mult_V05!, prepare_commonLMM, calculate_yF, calculate_yO, calculate_yO_l, gaussian_pseudo_residuals!, gof, nested_two_level_lmm, sblock_nested, LevelDesign, paper_lmm, redraw!

include("test_functions.jl")

##

@testset "linalg.jl" begin
    X = rand(10^2, 202)
    X2 = copy(X)
    Y = rand(10^2, 202)
    Y2 = copy(Y)

    sub!(Y, X)
    @test Y == Y2 - X2

    Y3 = copy(Y)
    add!(Y, X)
    @test Y == Y3 + X
end

@testset "indexes_from_refs" begin
    refs = [1, 1, 2, 1, 3, 3, 2]
    indxs = [1, 2, 3, 5, 8, 6, 7]
end

@testset "simulate.jl" begin
    Random.seed!(100)
    lm1 = classic_lmm(10, 1, [1.0, 0.0], 0.0, 0.0)
    @test lm1.y == lm1.X[:, 1]

    lm2 = classic_lmm(10^3, 10, [1.0, 1.0], 0.25, 0.25)
    fm2 = fit(lm2)

    @test maximum(abs.(fm2.beta .- 1)) < 0.2
    @test abs(fm2.lambda[1][1] - 1) < 1
    @test abs(fm2.sigma - 0.25) < 0.05

    β = [1.0, 1.0, 2.0]
    lm3 = classic_lmm(10^3, 10, β, 0.25, [0.5 0; 0 0.5])
    fm3 = fit(lm3)
    A = fm3.lambda[1] * fm3.sigma
    D = A * A'
    @test maximum(D - 0.5 * I) < 1.0

    D1 = [1.0 0.5; 0.5 0.8]
    D2 = [0.8 0; 0 0.8]
    D3 = 3.0
    Ds = [D1, D2, D3]
    lm4 = three_way_lmm(10^3, 10, β, 0.25, Ds, true, true, true)
    fm4 = fit(lm4)
    fA2 = fm4.lambda[2] * fm4.sigma
    fD2 = fA2 * fA2'
    @test maximum(abs.(diag(D2) - diag(fD2))) < 2.0
end

@testset "Nestedness" begin
    g0 = GroupIndexes(collect(1:8), 8, 1)
    g1 = GroupIndexes([3, 3, 2, 2, 4, 4, 1, 1], 4, 1)
    g2 = GroupIndexes([1, 1, 1, 1, 2, 2, 3, 3], 3, 1)
    g3 = GroupIndexes([1, 1, 1, 1, 2, 2, 2, 3], 3, 2)
    g4 = GroupIndexes([4, 4, 1, 1, 2, 2, 2, 3], 4, 1)
    g5 = GroupIndexes([1, 1, 1, 1, 2, 2, 2, 2], 2, 1)
    g6 = GroupIndexes([1, 1, 1, 1, 2, 2, 2, 2], 2, 2)
    g7 = GroupIndexes([5, 4, 1, 1, 2, 2, 2, 3], 5, 5)

    @test all([is_nested(g0, g1), is_nested(g1, g2)])
    @test !any([is_nested(g1, g0), is_nested(g2, g3), is_nested(g1, g3)])

    DG = Bool.([0 0 0 0 0 1 1 0
        1 0 0 0 0 1 1 0
        1 1 0 0 0 1 1 1
        1 0 0 0 1 1 1 0
        1 0 0 0 0 1 1 0
        1 0 0 0 0 0 1 0
        1 0 0 0 0 1 0 0
        1 1 1 0 0 1 1 0])

    @test construct_DG([g0, g1, g2, g3, g4, deepcopy(g0), deepcopy(g0), deepcopy(g2)]) == DG

    @test get_equal_levels(DG) == [[1, 6, 7], [2], [3, 8], [4], [5]]

    perm = [1, 8, 5, 4, 7, 6, 2, 3]
    nestedness = [0 0 0 0 0 0 0 0
        1 0 0 0 0 0 0 0
        1 1 0 0 0 0 0 0
        1 1 1 0 0 0 0 0
        1 1 1 1 0 1 1 1
        1 1 1 1 1 0 1 1
        1 0 0 0 0 0 0 0
        1 0 0 0 0 0 1 0]

    op = optimal_levels_perm([g0, g1, g2, g3, g4, g5, g6, g7])
    @test op == (perm, nestedness)

    # crossed levels only (no nesting edges): the levels by decreasing number of coefficients
    c1 = GroupIndexes([1, 2, 3, 1, 2, 3], 3, 1)
    c2 = GroupIndexes([1, 1, 2, 2, 1, 2], 2, 1)
    c3 = GroupIndexes([1, 2, 1, 2, 1, 2], 2, 2)
    op, DGc = optimal_levels_perm([c1, c2, c3])
    @test op == [c3.k * c3.n > c1.k * c1.n ? 3 : 1, c3.k * c3.n > c1.k * c1.n ? 1 : 3, 2]
    @test !any(DGc)

end

@testset "SCBC" begin



    Random.seed!(101)

    refs1 = sort(reduce(vcat, [vcat(collect(1:2:19), collect(2:2:20)) for i in 1:10]))
    refs2 = sort([j for i in 1:20 for j in 1:10])
    refs3 = rand(1:10, 200)
    refs4 = rand(1:10, 200)

    S1 = rand(3, 3)
    λ1 = LowerTriangular(I + S1 * S1')
    λ2 = LowerTriangular(diagm(ones(2)))
    λ3 = LowerTriangular(ones(1, 1))
    λ4 = λ1

    Z1 = rand(3, 200)
    Z2 = rand(2, 200)
    Z3 = rand(1, 200)
    Z4 = rand(3, 200)

    b1 = rand(3, 20)
    b2 = rand(2, 10)
    b3 = rand(1, 10)
    b4 = rand(3, 10)

    ranef1 = RandomTerm(20, refs1, Z1, λ1, b1, 0)
    ranef2 = RandomTerm(10, refs2, Z2, λ2, b2, 60)
    ranef3 = RandomTerm(10, refs3, Z3, λ3, b3, 80)
    ranef4 = RandomTerm(10, refs4, Z4, λ4, b4, 90)

    nestedness = zeros(Bool, 4, 4)
    nestedness[1, 2] = true
    nestedness[2, 1] = true
    decomp = SCBC([ranef1, ranef2, ranef3, ranef4], nestedness)

    ##

    L = get_L(decomp)
    D = get_D(decomp)
    At = calculate_A_test([ranef1, ranef2, ranef3, ranef4])
    Ad = L * D * L'

    @test maximum(abs, At - Ad) < 10^(-12)

    C = rand(10^3, 120)
    A = copy(C)
    Ct = A * At
    mult!(C, A, decomp)
    @test maximum(abs, Ct - C) < 10^(-12)

    C = rand(10^3, 120)
    A = copy(C)
    A0 = copy(C)
    Ct = A * inv(At)
    solv!(C, A, decomp)
    @test maximum(abs, Ct - C) < 10^(-12)

    ##

    decomp = SCBC([ranef1, ranef2, ranef3, ranef4], nestedness, block_S)
    L = get_L(decomp)
    D = get_D(decomp)
    St = calculate_S_test([ranef1, ranef2, ranef3, ranef4])
    Sd = L * D * L'
    @test maximum(abs, St - Sd) < 10^(-12)

    A0 = rand!(A)
    A = copy(A0)
    C = similar(A)

    multL!(A, C, decomp)
    rdivL!(C, A, decomp)

    @test maximum(abs, C - A0) < 10^(-12)

    copyto!(A, A0)

    multU!(A, C, decomp)
    rdivU!(C, A, decomp)

    @test maximum(abs, C - A0) < 10^(-12)


    A0 = rand!(A)
    A = copy(A0)
    C = similar(A)
    solv!(A0, similar(A0), decomp)
    rdivU!(C, A, decomp)
    rdivL!(A, C, decomp)
    @test maximum(abs, A - A0) < 10^(-12)


    ##

    R = St - St + I
    multU!(R, copy(R), decomp)
    Jt = R * R' + I

    decomp_J = GOFLMM.SCBC_J([ranef1, ranef2, ranef3, ranef4], decomp)
    LJ = get_L(decomp_J)
    DJ = get_D(decomp_J)
    Jd = LJ * DJ * LJ'
    @test maximum(abs, Jt - Jd) < 10^(-13)


    ################################################################################

    Random.seed!(101)

    refs1 = sort([j for i in 1:5 for j in 1:40])
    refs2 = sort([j for i in 1:10 for j in 1:20])
    refs3 = sort([j for i in 1:20 for j in 1:10])
    refs4 = sort([j for i in 1:20 for j in 1:10])
    refs5 = rand(1:10, 200)

    S1 = rand(1, 1)
    λ1 = LowerTriangular(I + S1 * S1')
    λ2 = copy(λ1)
    λ3 = LowerTriangular(diagm(ones(3)))
    λ4 = LowerTriangular(ones(1, 1))
    λ5 = copy(λ3)

    Z1 = rand(1, 200)
    Z2 = rand(1, 200)
    Z3 = rand(3, 200)
    Z4 = rand(1, 200)
    Z5 = rand(3, 200)

    b1 = rand(1, 40)
    b2 = rand(1, 20)
    b3 = rand(3, 10)
    b4 = rand(1, 10)
    b5 = rand(3, 10)

    ranef1 = RandomTerm(40, refs1, Z1, λ1, b1, 0)
    ranef2 = RandomTerm(20, refs2, Z2, λ2, b2, 40)
    ranef3 = RandomTerm(10, refs3, Z3, λ3, b3, 60)
    ranef4 = RandomTerm(10, refs4, Z4, λ4, b4, 90)
    ranef5 = RandomTerm(10, refs5, Z5, λ5, b5, 100)

    nestedness = zeros(Bool, 5, 5)
    nestedness[1:4, 1:4] .= 1

    decomp = SCBC([ranef1, ranef2, ranef3, ranef4, ranef5], nestedness)

    L = get_L(decomp)
    D = get_D(decomp)
    At = calculate_A_test([ranef1, ranef2, ranef3, ranef4, ranef5])
    Ad = L * D * L'

    @test maximum(abs, At - Ad) < 10^(-14)

    C = rand(10^3, 130)
    A = copy(C)
    Ct = A * At
    mult!(C, A, decomp)
    @test maximum(abs, Ct - C) < 10^(-12)

    C = rand(10^3, 130)
    A = copy(C)
    Ct = A * inv(At)
    solv!(C, A, decomp)
    @test maximum(abs, Ct - C) < 10^(-12)

    decomp = SCBC([ranef1, ranef2, ranef3, ranef4, ranef5], nestedness, block_S)
    L = get_L(decomp)
    D = get_D(decomp)
    St = calculate_S_test([ranef1, ranef2, ranef3, ranef4, ranef5])
    Sd = L * D * L'
    @test maximum(abs, St - Sd) < 10^(-12)

    A0 = rand!(A)
    A = copy(A0)
    C = similar(A)

    multL!(A, C, decomp)
    rdivL!(C, A, decomp)

    @test maximum(abs, C - A0) < 10^(-12)

    copyto!(A, A0)

    multU!(A, C, decomp)
    rdivU!(C, A, decomp)

    @test maximum(abs, C - A0) < 10^(-12)

    A0 = rand!(A)
    A = copy(A0)
    C = similar(A)
    solv!(A0, similar(A0), decomp)
    rdivU!(C, A, decomp)
    rdivL!(A, C, decomp)
    @test maximum(abs, A - A0) < 10^(-12)
    ##

    R = St - St + I
    multU!(R, copy(R), decomp)
    Jt = R * R' + I

    decomp_J = GOFLMM.SCBC_J([ranef1, ranef2, ranef3, ranef4, ranef5], decomp)
    LJ = get_L(decomp_J)
    DJ = get_D(decomp_J)
    Jd = LJ * DJ * LJ'
    @test maximum(abs, Jt - Jd) < 10^(-13)


    ################################################################################
    ################################################################################

    Random.seed!(101)

    refs1 = sort([j for i in 1:5 for j in 1:40])
    refs2 = sort([j for i in 1:10 for j in 1:20])
    refs3 = sort([j for i in 1:20 for j in 1:10])
    refs4 = rand(1:10, 200)

    λ1 = LowerTriangular(ones(1, 1))
    λ2 = copy(λ1)
    λ3 = LowerTriangular(diagm(ones(3)))
    λ4 = LowerTriangular(diagm(ones(3)))

    Z1 = rand(1, 200)
    Z2 = zeros(1, 200)
    Z3 = rand(3, 200)
    Z3[3, :] = Z3[2, :]
    Z4 = rand(3, 200)
    Z4[3, :] = Z4[2, :]

    b1 = rand(1, 40)
    b2 = rand(1, 20)
    b3 = rand(3, 10)
    b4 = rand(3, 10)

    ranef1 = RandomTerm(40, refs1, Z1, λ1, b1, 0)
    ranef2 = RandomTerm(20, refs2, Z2, λ2, b2, 40)
    ranef3 = RandomTerm(10, refs3, Z3, λ3, b3, 60)
    ranef4 = RandomTerm(10, refs4, Z4, λ4, b4, 90)

    nestedness = zeros(Bool, 4, 4)
    nestedness[1:3, 1:3] .= 1

    decomp = SCBC([ranef1, ranef2, ranef3, ranef4], nestedness)

    ##

    L = get_L(decomp)
    D = get_D(decomp)
    At = calculate_A_test([ranef1, ranef2, ranef3, ranef4])
    Ad = L * D * L'

    @test maximum(abs, At - Ad) < 10^(-12)

    C = rand(10^3, 120)
    A = copy(C)
    Ct = A * At
    mult!(C, A, decomp)
    @test maximum(abs, Ct - C) < 10^(-12)

    C0 = rand(10^3, 120)
    Ct = C0 * At
    C = copy(Ct)
    C2 = copy(C)
    solv!(C, C2, decomp)
    C = C * At
    @test maximum(abs, Ct - C) < 10^(-12)

    decomp = SCBC([ranef1, ranef2, ranef3, ranef4], nestedness, block_S)
    L = get_L(decomp)
    D = get_D(decomp)
    St = calculate_S_test([ranef1, ranef2, ranef3, ranef4])
    Sd = L * D * L'
    @test maximum(abs, St - Sd) < 10^(-12)

    A0 = rand!(A)
    A = copy(A0)
    C = similar(A)

    multL!(A, C, decomp)
    rdivL!(C, A, decomp)

    @test maximum(abs, C - A0) < 10^(-12)

    copyto!(A, A0)

    multU!(A, C, decomp)
    rdivU!(C, A, decomp)

    @test maximum(abs, C - A0) < 10^(-12)

    A0 = rand!(A)
    A = copy(A0)
    C = similar(A)
    solv!(A0, similar(A0), decomp)
    rdivU!(C, A, decomp)
    rdivL!(A, C, decomp)
    @test maximum(abs, A - A0) < 10^(-12)

    ## 


    R = St - St + I
    multU!(R, copy(R), decomp)
    Jt = R * R' + I

    decomp_J = GOFLMM.SCBC_J([ranef1, ranef2, ranef3, ranef4], decomp)
    LJ = get_L(decomp_J)
    DJ = get_D(decomp_J)
    Jd = LJ * DJ * LJ'
    @test maximum(abs, Jt - Jd) < 10^(-13)

end










################################################################################
################################################################################
################################################################################

@testset "multiplication with Z, P, Vi and Vi05" begin
    Random.seed!(7)
    b1 = ones(2, 2)
    D1 = diagm(ones(2))
    λ1 = cholesky(D1).L
    Z1 = ones(2, 7)
    Z1[1, 2] = 2.0
    Z1[1, 5] = 2.0

    Z2 = ones(1, 7)
    copyto!(Z2, 1:7)
    b2 = ones(1, 2)
    λ2 = LowerTriangular(ones(1, 1))

    refs1 = CategoricalArrays.categorical([1, 1, 1, 2, 2, 2, 2])
    refs2 = CategoricalArrays.categorical([1, 2, 1, 2, 1, 2, 2])

    ran_ef1 = RandomTerm(2, refs1, Z1, λ1, b1, 0)
    ran_ef2 = RandomTerm(2, refs2, Z2, λ2, b2, 4)
    ran_efs = [ran_ef1, ran_ef2]
    starts = Int32.([0, 4, 6])

    ZT = [
        1 1 0 0 1 0
        2 1 0 0 0 2
        1 1 0 0 3 0
        0 0 1 1 0 4
        0 0 2 1 5 0
        0 0 1 1 0 6
        0 0 1 1 0 7
    ]


    #Placeholder matrix and vector
    M = rand(7, 3)
    v = rand(7)

    lmm = LMM(v, M, copy(v), 1.0, starts, ran_efs)

    A = ZT' * ZT
    QT = ZT * inv(sqrt(Symmetric(A)))
    DT = calculate_D(ran_efs)
    V = I + ZT * DT * ZT'
    Vi = Matrix(inv(Symmetric(V)))
    P = I - QT * QT'
    Zλ = get_Zλ(lmm.ran_efs)
    Qλ = Zλ * sqrt(inv(Symmetric(Zλ' * Zλ)))


    ## Z

    X = rand(10, 7)
    Y = zeros(10, 6)
    multZλ!(Y, copy(X), lmm, X)
    @test maximum(abs, Y - X * ZT) < 10^(-13)

    X2 = rand(10, 6)
    Y2 = zeros(10, 7)
    multZλt!(Y2, copy(Y2), lmm, X2)
    @test maximum(abs, X2 * ZT' - Y2) < 10^(-13)

    ## Qλ

    X = diagm(ones(7))
    Y = zeros(7, 6)
    multQλ!(Y, similar(X), similar(Y), lmm, X)
    X2 = diagm(ones(6))
    Y2 = zeros(6, 7)
    multQλt!(Y2, similar(Y2), similar(X2), lmm, X2)

    @test maximum(abs, (I - Y * Y2) * ZT) < 10^(-13)


    ##V05: rows are multiplied from the right, so the row law needs AᵀA = V
    A = Matrix{Float64}(I, 7, 7)
    temp = zeros(7, 6)
    mult_V05!(A, copy(A), copy(A), temp, copy(temp), copy(temp), lmm)
    @test maximum(abs, V - A' * A) < 10^(-12)

    ##Vi05: the whitening BᵀVB = I, and B = A⁻¹
    B = Matrix{Float64}(I, 7, 7)
    temp = zeros(7, 6)
    mult_Vi05!(B, copy(B), copy(B), temp, copy(temp), copy(temp), lmm)
    @test maximum(abs, inv(V) - B * B') < 10^(-12)
    @test maximum(abs, B' * V * B - I) < 10^(-12)
    @test maximum(abs, B * A - I) < 10^(-12)




    ## Vi
    X = rand(8, 7)
    X2 = similar(X)
    temp = rand(8, 6)
    temp2 = rand(8, 6)
    Y = X * Vi
    mult_Vi!(X, X2, copy(X), temp, temp2, lmm)
    @test maximum(X - Y) < 10^(-9)



    ## P
    Y = X * P
    mult_P!(X, X2, copy(X), temp, temp2, lmm)
    @test maximum(abs, X - Y) < 10^(-9)

    ## P1 


    rand!(X)
    lmm = LMM_P2(v, M, copy(v), 1.0, starts, ran_efs)
    Xm = lmm.X
    MZ = (I - Xm * inv(Xm' * Vi * Xm) * Xm') * ZT
    Y = X - X * MZ * pinv(MZ' * MZ) * MZ'
    mult_P!(X, X2, copy(X), temp, temp2, lmm)
    @test maximum(abs, X - Y) < 10^(-8)

    ## P2

    rand!(X)
    lmm = LMM_P2(v, M, copy(v), 1.0, starts, ran_efs)
    Xm = lmm.X
    MZ = (I - Xm * inv(Xm' * Vi * Xm) * Xm') * ZT
    Y = X - X * MZ * pinv(MZ' * MZ) * MZ'
    mult_P!(X, X2, copy(X), temp, temp2, lmm)
    @test maximum(abs, X - Y) < 10^(-9)
end






"The matrix `A` with `f!(X) = X A`, for an operator with the `mult_V05!` signature."
function row_operator(f!, lmm)
    N = Int(lmm.N)
    nA = size(lmm.chol_B, 1)
    return f!(Matrix{Float64}(I, N, N), zeros(N, N), zeros(N, N), zeros(N, nA), zeros(N, nA), zeros(N, nA), lmm)
end


"The blocked square-root factor applies `(I + R)⁻¹` and `−R⁻¹(I + Rᵀ)⁻¹` with `R` the Cholesky factor of `I + ZλᵀZλ`."
function test_sqrt_factor_is_cholesky(lmm, Zλ)
    R = cholesky(Symmetric(I + Zλ' * Zλ)).U
    M = rand(17, size(R, 1))
    M2 = similar(M)
    @test maximum(abs, GOFLMM.apply_A!(M2, copy(M), lmm.sqrtV) - M / (I + R)) < 10^(-10)
    @test maximum(abs, GOFLMM.apply_B!(M2, copy(M), lmm.sqrtV) + M / R / (I + R')) < 10^(-10)
end



@testset "paper operators: Q from the design, Cholesky square-root factors, Gaussian pseudo-residuals, O_l ordering" begin
    Random.seed!(21)

    ## Q = I − Z Z⁺ from the design, also when a fitted covariance factor is singular
    Z1 = ones(2, 7)
    Z1[1, 2] = 2.0
    Z1[1, 5] = 2.0
    Z2 = ones(1, 7)
    copyto!(Z2, 1:7)
    refs1 = [1, 1, 1, 2, 2, 2, 2]
    refs2 = [1, 2, 1, 2, 1, 2, 2]
    λ1 = LowerTriangular([1.0 0.0; 1.0 0.0])        # rank one: col(Zλ) ⊊ col(Z)
    λ2 = LowerTriangular(ones(1, 1))
    ran_efs = [RandomTerm(2, refs1, Z1, λ1, ones(2, 2), 0), RandomTerm(2, refs2, Z2, λ2, ones(1, 2), 4)]
    lmm = LMM(rand(7), rand(7, 2), rand(2), 1.0, Int32.([0, 4, 6]), ran_efs)
    Zd = get_Z(lmm.ran_efs)
    Zλ = get_Zλ(lmm.ran_efs)
    X = Matrix{Float64}(I, 7, 7)
    mult_P!(X, similar(X), similar(X), zeros(7, 6), zeros(7, 6), lmm)
    @test maximum(abs, X - (I - Zd * pinv(Zd))) < 10^(-10)
    @test maximum(abs, (I - Zd * pinv(Zd)) - (I - Zλ * pinv(Zλ))) > 0.01   # the design projection differs
    V = I + Zλ * Zλ'                                   # square-root factors with a singular λ
    A = row_operator(mult_V05!, lmm)
    B = row_operator(mult_Vi05!, lmm)
    @test maximum(abs, A' * A - V) < 10^(-12)
    @test maximum(abs, B' * V * B - I) < 10^(-12)

    ## fitted one-level, nested and crossed models: square-root factors, projection and ordering
    D1 = diagm([1.0, 0.7, 0.5])
    D2 = diagm([0.8, 0.6, 0.4])
    for lmd in (classic_lmm(60, 8, [1.0, 2.0, 0.5], 1.0, D1, true),
        nested_two_level_lmm(100, 20, 4, [1.0, 2.0, 0.5], 1.0, [D1, D2]),
        two_way_lmm(80, 6, [1.0, 2.0, 0.5], 1.0, [D1, D2], true, true, true, true))
        lmm = LMM(fit(lmd))
        N = Int(lmm.N)
        nA = size(lmm.chol_B, 1)
        Zλ = get_Zλ(lmm.ran_efs)
        Zd = get_Z(lmm.ran_efs)
        V = I + Zλ * Zλ'
        A = row_operator(mult_V05!, lmm)
        B = row_operator(mult_Vi05!, lmm)
        @test maximum(abs, A' * A - V) < 10^(-10)
        @test maximum(abs, B' * V * B - I) < 10^(-10)
        @test maximum(abs, B * A - I) < 10^(-10)
        test_sqrt_factor_is_cholesky(lmm, Zλ)
        X = Matrix{Float64}(I, N, N)
        mult_P!(X, similar(X), similar(X), zeros(N, nA), zeros(N, nA), lmm)
        @test maximum(abs, X - (I - Zd * pinv(Zd))) < 10^(-10)
        for l in 1:lmm.L
            @test calculate_yO_l(lmm, l) ≈ lmm.X * lmm.β + lmm.ran_efs[l].Zb
        end
    end

    ## Gaussian pseudo-residuals have covariance σ̂² V (Monte Carlo)
    lmm = LMM(fit(two_way_lmm(80, 6, [1.0, 2.0, 0.5], 1.0, [D1, D2], true, true, true, true)))
    N = Int(lmm.N)
    nA = size(lmm.chol_B, 1)
    Zλ = get_Zλ(lmm.ran_efs)
    V = I + Zλ * Zλ'
    R = 40_000
    E = zeros(R, N)
    gaussian_pseudo_residuals!(E, similar(E), zeros(R, nA), lmm)
    @test maximum(abs, (E' * E) / R - lmm.σ^2 * V) < 0.05 * maximum(lmm.σ^2 * V)

    ## both multipliers run and give p-values in [0, 1]
    for multiplier in (:gaussian, :rademacher)
        g = gof(lmm, 200, 1.0e9; multiplier)
        @test all(0 .<= g.p_vals .<= 1)
    end
end




@testset "three levels, nested and crossed: fill-in of the blocked Cholesky factor" begin
    Random.seed!(31)

    ## subject ⊂ cluster, both crossed with item, in the order MixedModels uses (subject, item,
    ## cluster): the block (cluster, subject) is nested but fills in through the crossed item level
    N = 120
    ref_subject = [div(j - 1, 5) + 1 for j in 1:N]          # 24 subjects of 5
    ref_cluster = [div(s - 1, 6) + 1 for s in ref_subject]  # 4 clusters of 6 subjects
    ref_item = [mod(j - 1, 7) + 1 for j in 1:N]             # 7 items, crossed
    ran_efs = [RandomTerm(24, ref_subject, rand(2, N), LowerTriangular([1.0 0.0; 0.3 0.8]), rand(2, 24), 0),
        RandomTerm(7, ref_item, rand(1, N), LowerTriangular(fill(0.7, 1, 1)), rand(1, 7), 48),
        RandomTerm(4, ref_cluster, rand(2, N), LowerTriangular([0.9 0.0; 0.2 0.5]), rand(2, 4), 55)]
    nestedness = construct_DG([rt.groups for rt in ran_efs])
    @test nestedness[3, 1] && !nestedness[3, 2] && !nestedness[2, 1]
    @test !sblock_nested(3, 1, nestedness)                  # dense because of the item level
    @test sblock_nested(2, 1, [false false false; true false false; true true false])   # a nesting chain stays block diagonal
    @test sblock_nested(3, 1, [false false false; true false false; true true false])

    decomp = SCBC(ran_efs, nestedness)
    L = get_L(decomp)
    D = get_D(decomp)
    At = calculate_A_test(ran_efs)
    @test maximum(abs, At - L * D * L') < 10^(-10)

    C = rand(300, size(At, 1))
    Ct = C * At                                             # before: mult! uses its 2nd argument as workspace
    mult!(C, copy(C), decomp)
    @test maximum(abs, Ct - C) < 10^(-10)

    C = rand(300, size(At, 1))
    Ct = C / At
    solv!(C, copy(C), decomp)
    @test maximum(abs, Ct - C) < 10^(-8)

    decomp = SCBC(ran_efs, nestedness, block_S)
    St = calculate_S_test(ran_efs)
    @test maximum(abs, St - get_L(decomp) * get_D(decomp) * get_L(decomp)') < 10^(-10)

    ## the fitted three-level model of the simulation study: square-root factors and projection
    D1 = [1.0 0.0; 0.0 0.8]
    D2 = [0.9 0.0; 0.0 0.6]
    levels = [LevelDesign(:subject, 30, :blocks, [1, 2], D1),
        LevelDesign(:cluster, 5, :nested, [1, 3], D2; parent=1),
        LevelDesign(:item, 12, :shuffled, [1], fill(0.7, 1, 1))]
    lmd = paper_lmm(levels, 300, [1.0, 1.0, 1.0], 1.0)
    lmm = LMM(fit(lmd; progress=false))
    @test lmm.L == 3
    N = Int(lmm.N)
    nA = size(lmm.chol_B, 1)
    Zλ = get_Zλ(lmm.ran_efs)
    Zd = get_Z(lmm.ran_efs)
    V = I + Zλ * Zλ'
    A = row_operator(mult_V05!, lmm)
    B = row_operator(mult_Vi05!, lmm)
    @test maximum(abs, A' * A - V) < 10^(-10)
    @test maximum(abs, B' * V * B - I) < 10^(-10)
    @test maximum(abs, B * A - I) < 10^(-10)
    test_sqrt_factor_is_cholesky(lmm, Zλ)
    X = Matrix{Float64}(I, N, N)
    mult_P!(X, similar(X), similar(X), zeros(N, nA), zeros(N, nA), lmm)
    @test maximum(abs, X - (I - Zd * pinv(Zd))) < 10^(-10)
    g = gof(lmm, 100, 1.0e9)
    @test size(g.p_vals) == (2, 5, 1) && all(0 .<= g.p_vals .<= 1)
end




@testset "nested levels with arbitrary labels and observation order (real-data layout)" begin
    Random.seed!(51)

    # children nested in schools, strongly unbalanced (small schools next to large ones), labels
    # unrelated to the schools, rows shuffled
    school_of_child = reduce(vcat, [fill(s, m) for (s, m) in enumerate([1, 20, 2, 15, 1, 10, 3, 5, 3])])
    sizes = rand(2:6, 60)
    child = reduce(vcat, [fill(c, sizes[c]) for c in 1:60])
    N = length(child)
    rows = randperm(N)
    child = child[rows]
    x = rand(N)
    school = school_of_child[child]
    y = 1 .+ x .+ randn(9)[school] .+ randn(60)[child] .+ 0.7 .* randn(60)[child] .* x .+ randn(N)
    labels = shuffle(["c$(rand(100:999))_$c" for c in 1:60])
    df = DataFrame(y=y, x=x, child=labels[child], school=string.("s", school))
    fm = MixedModels.fit(MixedModel, @formula(y ~ 1 + x + (1 + x | child) + (1 | school)), df; progress=false)
    lmm = LMM(fm)

    # the pair is aligned by extract_LMM, so the block-diagonal path is used
    @test lmm.nestedness[2, 1]
    N = Int(lmm.N)
    nA = size(lmm.chol_B, 1)
    Zλ = get_Zλ(lmm.ran_efs)
    Zd = get_Z(lmm.ran_efs)
    V = I + Zλ * Zλ'
    A = row_operator(mult_V05!, lmm)
    B = row_operator(mult_Vi05!, lmm)
    @test maximum(abs, A' * A - V) < 10^(-10)
    @test maximum(abs, B' * V * B - I) < 10^(-10)
    X = Matrix{Float64}(I, N, N)
    mult_P!(X, similar(X), similar(X), zeros(N, nA), zeros(N, nA), lmm)
    @test maximum(abs, X - (I - Zd * pinv(Zd))) < 10^(-10)

    # the model is the fitted one, in another order: fitted values and BLUP contributions agree
    @test sort(lmm.y) == sort(df.y)
    @test sort(lmm.X * lmm.β + lmm.ran_efs[1].Zb + lmm.ran_efs[2].Zb) ≈ sort(fitted(fm))

    # the p-values do not depend on the labels of the groups
    df2 = transform(df, :child => ByRow(c -> "k" * reverse(c)) => :child)
    fm2 = MixedModels.fit(MixedModel, @formula(y ~ 1 + x + (1 + x | child) + (1 | school)), df2; progress=false)
    Random.seed!(7)
    g1 = gof(lmm, 500, 1.0e9)
    Random.seed!(7)
    g2 = gof(LMM(fm2), 500, 1.0e9)
    @test maximum(abs, g1.p_vals - g2.p_vals) <= 2 / 500

    # hand-built terms that are nested but not aligned are treated as crossed (dense blocks)
    refs_c = [3, 1, 2, 3, 1, 2, 4, 4]
    refs_s = [2, 1, 1, 2, 1, 1, 2, 2]
    terms = [RandomTerm(4, refs_c, rand(1, 8), LowerTriangular(ones(1, 1)), rand(1, 4), 0),
        RandomTerm(2, refs_s, rand(1, 8), LowerTriangular(ones(1, 1)), rand(1, 2), 4)]
    @test construct_DG([t.groups for t in terms])[2, 1]
    @test !GOFLMM.calculate_nestedness(terms)[2, 1]
    decomp = SCBC(terms, GOFLMM.calculate_nestedness(terms))
    @test maximum(abs, calculate_A_test(terms) - get_L(decomp) * get_D(decomp) * get_L(decomp)') < 10^(-12)
end




"""
Serial reference of the package's random streams: one Xoshiro stream per chunk of `RNG_CHUNK`
columns, seeded sequentially from the task's generator (after `Random.seed!(seed)` unless
`seed === nothing`).
"""
function reference_draws(fill_chunk!, nrow, ncol, seed=nothing)
    seed === nothing || Random.seed!(seed)
    chunks = GOFLMM.fixed_chunks(ncol)
    seeds = rand(UInt64, length(chunks))
    A = zeros(nrow, ncol)

    for (s, r) in zip(seeds, chunks)
        fill_chunk!(Xoshiro(s), view(A, :, r))
    end

    return A
end

reference_randn!(rng, V) = randn!(rng, V)
reference_signs!(rng, V) = foreach(j -> rand!(rng, view(V, :, j), (-1.0, 1.0)), axes(V, 2))


@testset "threaded random draws do not depend on the number of threads" begin
    # the copy of `randn` with the generator state in registers is used (and equals `randn`)
    @test GOFLMM.check_randn() && GOFLMM.FAST_RANDN[]

    A = zeros(7, 2 * GOFLMM.RNG_CHUNK + 13)
    Random.seed!(5)
    GOFLMM.threaded_randn!(A)
    @test A == reference_draws(reference_randn!, size(A)..., 5)

    # the draws of the test in blocks of rows: ξ₀ (n_p × N), then ξ₁ (n_p × q), and the signs
    n_p, N, q = 70, 2 * GOFLMM.RNG_CHUNK + 13, GOFLMM.RNG_CHUNK + 5
    R = 32
    nb = cld(n_p, R)
    Ξ0 = zeros(R, N, nb)
    Ξ1 = zeros(nb * R, q)
    Random.seed!(7)
    GOFLMM.draw_gaussian!(Ξ0, Ξ1, n_p)
    Random.seed!(7)
    ξ0 = reference_draws(reference_randn!, n_p, N)
    ξ1 = reference_draws(reference_randn!, n_p, q)
    @test all(Ξ0[mod1(r, R), j, cld(r, R)] == ξ0[r, j] for r in 1:n_p, j in 1:N)
    @test Ξ1[1:n_p, :] == ξ1 && all(iszero, Ξ1[(n_p+1):end, :])
    @test all(iszero, Ξ0[(n_p-(nb-1)*R+1):R, :, nb])          # padding rows

    Random.seed!(8)
    GOFLMM.draw_signs!(Ξ0, n_p)
    S = reference_draws(reference_signs!, n_p, N, 8)
    @test all(Ξ0[mod1(r, R), j, cld(r, R)] == S[r, j] for r in 1:n_p, j in 1:N)
end




@testset "simulation designs of the paper (simulate_paper.jl)" begin
    Random.seed!(41)
    D = [1.0 0.0; 0.0 0.5]
    levels = [LevelDesign(:subject, 33, :blocks, [1, 2], D; kfit=1),
        LevelDesign(:cluster, 7, :nested, [1, 3], D; parent=1),
        LevelDesign(:item, 9, :cyclic, [1], fill(0.5, 1, 1); omit=true)]
    lmd = paper_lmm(levels, 250, [1.0, 1.0, 1.0, 2.0], 1.0; mfit=3)
    refs = [re.groups.refs for re in lmd.ran_efs]

    # balanced, non-empty groups; exact nesting; the crossed level is cyclic
    for (l, m) in enumerate((33, 7, 9))
        counts = [count(==(g), refs[l]) for g in 1:m]
        @test all(>(0), counts) && maximum(counts) - minimum(counts) <= 1 + (l == 2) * 250 ÷ 33
    end
    @test all(length(unique(refs[2][refs[1].==s])) == 1 for s in 1:33)
    @test refs[3] == [mod(j - 1, 9) + 1 for j in 1:250]

    # the fixed design is [1, x₁, x₂, x₁²] and the response is generated from it
    @test all(lmd.X[:, 1] .== 1) && lmd.X[:, 4] ≈ lmd.X[:, 2] .^ 2

    # the fitted model drops x₁², the slope of level 1 and the whole level 3
    fm = fit(lmd; progress=false)
    @test size(fm.X, 2) == 3
    @test [length(rt.cnames) for rt in fm.reterms] == [1, 2]
    @test Set(string(rt.trm.sym) for rt in fm.reterms) == Set(["I1", "I2"])

    # redraw! gives new data of the same design
    y0 = copy(lmd.y)
    redraw!(lmd, levels)
    @test lmd.y != y0 && all(lmd.X[:, 1] .== 1)

    @test_throws ArgumentError LevelDesign(:a, 3, :unknown, [1], ones(1, 1))
    @test_throws ArgumentError LevelDesign(:a, 3, :nested, [1], ones(1, 1))
    @test_throws DimensionMismatch LevelDesign(:a, 3, :blocks, [1, 2], ones(1, 1))
end




@testset "SigfMat tests" begin
    E = rand(10, 10)
    W = similar(E)
    E_temp = copy(E)
    @test calculate_n([1.0, 2.0, 3.0, 5.0, 5.1], 0.5) == 2
    @test calculate_n([1.0, 2.0, 3.0, 5.0, 5.1], 0.49) == 3
    v = collect(0.2:0.2:2.0)

    ## Intercept 

    sf_i = SigfMat_intercept{Float64}()
    mult!(W, E_temp, E, sf_i)

    E3 = copy(E')
    for j in axes(E3, 2), i in 2:size(E3, 1)
        E3[i, j] += E3[i-1, j]
    end

    @test maximum(abs, W - E3) < 10^(-8)

    ## Dense 
    sf_d = SigfMat_dense(1.0, v)
    update!(sf_d)
    @test length(unique(round.(diag(sf_d.L, -1), digits=14))) == 1
    @test union(round.(diag(sf_d.L, 1), digits=14)) == [0.0]
    @test union(round.(diag(sf_d.L, -5), digits=14)) == [0.0]

    M_L = copy(sf_d.L)
    for j in 1:10, i in 1:j
        M_L[i, j] = 1.0
    end

    mult!(W, E_temp, E, sf_d)
    @test maximum(abs, W' - E * M_L) < 10^(-9)

    # Sparse 
    sf_s = SigfMat_sparse(1.0, v, 4)
    update!(sf_s)
    mult!(W, E_temp, E, sf_s)
    @test maximum(abs, W' - E * M_L) < 10^(-9)

    # Banded moment sweep against the dense product, wide and narrow bands, ties included
    Random.seed!(3)
    for (N, n_p, λ) in ((300, 7, 0.02), (300, 7, 1.0), (1000, 5, 5.0), (200, 3, 1.0e6))
        vv = sort(5 .* randn(N))
        vv[10:12] .= vv[10]
        EE = randn(n_p, N)
        WW = zeros(N, n_p)
        ET = similar(EE)
        sd = SigfMat_dense(λ, vv)
        update!(sd)
        mult!(WW, ET, EE, sd)
        W2 = zeros(N, n_p)
        mult!(W2, similar(EE), EE, SigfMat_band(Ref(λ), copy(vv)))
        @test maximum(abs, WW - W2) < 10^(-9) * max(1.0, maximum(abs, WW))
    end
end


##

@testset "gof.jl" begin

    β = [1.0, 1.0, 2.0]
    D1 = [1.0 0.5; 0.5 0.8]
    D2 = [0.8 0; 0 0.8]
    D3 = [3.0 0.0 1.0; 0.0 4.0 1.0; 1.0 1.0 8.0]
    Ds = [D1, D2, D3]
    lm4 = three_way_lmm(10^3, 10, β, 0.25, Ds, true, true, true)
    fm4 = fit(lm4)

    lmm4 = LMM(fm4)

    lmm_gof = gof(lmm4, 200, 0.5)
    @test size(lmm_gof.p_vals) == (2, 5, 1) && all(0 .<= lmm_gof.p_vals .<= 1)

    # Monte Carlo p-values (1 + #{T# ≥ T})/(B + 1) with B = n_p − 1 = 199
    @test all(p -> p >= 1 / 200 && isinteger(round(200p; digits=8)), lmm_gof.p_vals)

    # show labels the columns F, O, O_1, … in this order
    out = mktemp() do path, io
        redirect_stdout(() -> show(lmm_gof), io)
        flush(io)
        read(path, String)
    end
    @test occursin("F: $(round.(lmm_gof.p_vals[:, 1]; digits=5))", out)
    @test occursin("O: $(round.(lmm_gof.p_vals[:, 2]; digits=5))", out)
    @test occursin("O_3: $(round.(lmm_gof.p_vals[:, 5]; digits=5))", out)

    # the simulated data can be tested directly (fitted by ML); same p-values for the same seed
    Random.seed!(3)
    g1 = gof(lm4, 100, 1.0e9)
    Random.seed!(3)
    g2 = gof(LMM(fit(lm4; progress=false)), 100, 1.0e9)
    @test g1 isa GOFLMM.GOF && g1.p_vals == g2.p_vals

    # three_way_lmm drops the last random coefficient of the level with ran_l = false
    lm5 = three_way_lmm(600, 10, β, 0.25, Ds, true, true, true, false, true)
    @test [re.k for re in lm5.ran_efs] == [2, 1, 3]
    @test [length(rt.cnames) for rt in fit(lm5; progress=false).reterms] |> sort == [1, 2, 3]

end




@testset "the fitting" begin

    b1 = ones(2, 2)
    D1 = [2 1; 1 2]
    λ1 = cholesky(D1).L
    Z1 = ones(2, 7)
    Z1[1, 2] = 2.0
    Z1[1, 5] = 2.0

    Z2 = ones(1, 7)
    b2 = ones(1, 2)
    λ2 = LowerTriangular(ones(1, 1))

    refs1 = CategoricalArrays.categorical([1, 1, 1, 2, 2, 2, 2])
    refs2 = CategoricalArrays.categorical([1, 2, 1, 2, 1, 2, 2])

    ran_ef1 = RandomTerm(2, refs1, Z1, λ1, b1, 0)
    ran_ef2 = RandomTerm(2, refs2, Z2, λ2, b2, 4)
    ran_efs = [ran_ef1, ran_ef2]

    ZT = [
        1 1 0 0 1 0
        2 1 0 0 0 1
        1 1 0 0 1 0
        0 0 1 1 0 1
        0 0 2 1 1 0
        0 0 1 1 0 1
        0 0 1 1 0 1
    ]

    X = rand(7, 3)
    β = ones(3)
    y = X * β

    for ran_ef in ran_efs
        for i = 1:ran_ef.groups.n
            indexes_li = ran_ef.groups.indexes[i]
            λ = ran_ef.λ
            y[indexes_li] += ran_ef.Z[:, indexes_li]' * λ * randn(size(λ, 2))
        end
    end

    y += randn(7)

    starts = Int32.([0, 4, 6])
    nestedness = construct_DG([r.groups for r in ran_efs])
    chol_A, chol_B, chol_S, sqrtV, H = prepare_commonLMM(X, ran_efs, nestedness)

    lmm = LMM_P(y, X, β, 1.0, ran_efs, Int32(7), Int32(2), starts, nestedness, H, chol_A, chol_B, chol_S, sqrtV)
    D = calculate_D(lmm.ran_efs)

    V = I + ZT * D * ZT'
    Vi = Matrix(inv(Symmetric(V)))

    ## H 
    pi = invperm(H.perm)
    H0 = cholesky(Symmetric(lmm.X' * Vi * lmm.X))
    @test maximum(H0.L * H0.L' - H.L[pi, :] * H.L[pi, :]') < 10^(-9)

    ## yh

    yh0 = X * inv(H0) * (X' * Vi * lmm.y)
    Y0 = [lmm.y'; lmm.y']
    t1 = zeros(2, 6)
    t2 = zeros(2, 6)
    t3 = zeros(2, 6)
    yh = get_fitted!(copy(Y0), similar(Y0), copy(Y0), t1, t2, t3, lmm)
    @test maximum(abs, yh[1, :][:] - yh0[:]) < 10^(-9)

end

## Multi-level tests

@testset "two level multiplications" begin

    β = [-1.0; 2.0; 2.0; 2.0]
    D0 = diagm([0.8, 0.8, 1.8]) * 2
    Ds = [D0, D0]
    N = 50
    n = 4
    k = size(D0, 1)
    K_t = k * n * 2

    arg0 = (N, n, β, 0.5, Ds, true, true, true, true)
    lm0 = two_way_lmm(arg0...)
    fm0 = fit(lm0)
    lfm0 = LMM(fm0)


    D1 = kron(diagm(ones(n)), fm0.λ[1] * fm0.λ[1]')
    D2 = kron(diagm(ones(n)), fm0.λ[2] * fm0.λ[2]')
    Zs = get_Zλ(lfm0.ran_efs)
    k_t = size(D1, 1) + size(D2, 1)
    Ds = zeros(K_t, K_t)
    Ds[1:(k*n), 1:(k*n)] = D1
    Ds[(k*n+1):K_t, (k*n+1):K_t] = D2

    ## Z and Z^T

    X = rand(K_t, K_t)
    Y = rand(k_t, N)
    Y2 = X * Zs'
    multZλt!(Y, copy(Y), lfm0.ran_efs, X)
    @test maximum(abs.(Y - Y2)) < 10^(-9)

    ##

    X = diagm(ones(50))
    Y = rand(50, K_t)
    Y2 = X * Zs
    multZλ!(Y, copy(X), lfm0.ran_efs, X)
    @test maximum(abs.(Y - Y2)) < 10^(-9)

end




@testset "process kernels: orderings, cumulative sums and the smoothing band" begin
    Random.seed!(11)
    N, R = 400, 32
    y = 3 .* rand(N)
    y[5:7] .= y[5]                                             # ties
    E = randn(R, N)                                            # marks, in the order of the observations
    perm = Int32.(sortperm(y))
    v = y[perm]
    Esorted = E[:, perm]

    # The prefix kernel itself; exact indicators with ties use indicator_stats! below.
    ks, ss, W = zeros(R), zeros(R), zeros(R, N)
    GOFLMM.cumsum_stats!(ks, ss, W, E, perm)
    Wref = zeros(N, R)
    mult!(Wref, similar(Esorted), Esorted, SigfMat_intercept{Float64}())
    @test maximum(abs, W - Wref') < 10^(-12)
    @test ks ≈ vec(maximum(abs, Wref; dims=1)) && ss ≈ vec(sum(abs2, Wref; dims=1))
    GOFLMM.cumsum_stats!(ks, ss, GOFLMM.EMPTY_W, E, perm)
    @test ks ≈ vec(maximum(abs, Wref; dims=1))

    # quintic weights: the register sweep on sub-blocks of 8 rows against the dense product
    for λ in (0.5, 2.0, 15.0)
        sd = SigfMat_dense(λ, copy(v))
        update!(sd)
        Wd = zeros(N, R)
        mult!(Wd, similar(Esorted), Esorted, sd)
        chunks = GOFLMM.threshold_chunks(v, 1 / λ)
        rend = GOFLMM.band_ends(v, λ)
        Es = GOFLMM.gather_sorted!(zeros(8, N, R ÷ 8), E, perm)
        W3 = zeros(8, N, R ÷ 8)

        for g in 1:(R÷8)
            GOFLMM.band_sweep!(view(W3, :, :, g), view(Es, :, :, g), 0, v, λ, chunks, rend, Val(GOFLMM.BAND_REGISTERS))
        end

        Wb = reduce(vcat, [W3[:, :, g] for g in 1:(R÷8)])
        @test maximum(abs, Wb - Wd') < 10^(-9) * max(1.0, maximum(abs, Wd))
        GOFLMM.sub_block_stats!(ks, ss, W3)
        @test ks ≈ vec(maximum(abs, Wd; dims=1)) && ss ≈ vec(sum(abs2, Wd; dims=1))
        @test all(j -> λ * (v[rend[j]] - v[j]) < 1 && (rend[j] == N || λ * (v[rend[j]+1] - v[j]) >= 1), 1:N)
    end

    # the quintic coefficients in closed form
    for d in (0.0, 0.37, 1.0, 1.9)
        @test collect(GOFLMM.quintic_coefficients(d)) ≈ collect(GOFLMM.shifted_coefficients(d)) atol = 10^(-12)
    end
end




"""
The test computed densely from its definition: the same random draws (`reference_draws`), the
pseudo-outcomes, the GLS refit, the marks `e# B` and `e# P_O` (`P_O` of the model type, dense), the
processes with the weights of `SigfMat`, their statistics and p-values.
"""
function reference_gof(lmm, n_p, λ, multiplier, seed)
    N = Int(lmm.N)
    q = size(lmm.chol_B, 1)
    Random.seed!(seed)
    yh = lmm.X * lmm.β
    eh = lmm.y - yh
    Zλ = get_Zλ(lmm.ran_efs)
    A = row_operator(mult_V05!, lmm)
    B = row_operator(mult_Vi05!, lmm)
    PO = mult_P!(Matrix{Float64}(I, N, N), zeros(N, N), zeros(N, N), zeros(N, q), zeros(N, q), lmm)

    if multiplier == :gaussian
        ξ0 = reference_draws(reference_randn!, n_p, N)
        ξ1 = reference_draws(reference_randn!, n_p, q)
        Y = lmm.σ .* (ξ0 .+ ξ1 * Zλ') .+ yh'
    else
        S = reference_draws(reference_signs!, n_p, N)
        Y = (S .* (eh' * B)) * A .+ yh'
    end

    Vi = inv(I + Zλ * Zλ')
    fitted = Y * Vi * lmm.X * inv(lmm.X' * Vi * lmm.X) * lmm.X'
    E = Y - fitted
    E[1, :] = eh
    EF = E * B ./ (lmm.σ * sqrt(N))
    EO = E * PO ./ (lmm.σ * sqrt(N))
    orderings = [(calculate_yF(lmm, 0), EF); (calculate_yO(lmm, 0), EO); [(calculate_yO_l(lmm, l), EO) for l in 1:lmm.L]]

    Ws = map(orderings) do (y, Em)
        perm = sortperm(y)
        v = y[perm]
        # Mathematical weights, independent of the production selector and kernels.
        K = [v[i] <= v[j] ? 1.0 :
             (λ >= GOFLMM.INDICATOR_SCALE ? 0.0 :
              (λ * (v[i] - v[j]) < 1 ? GOFLMM.p(λ * (v[i] - v[j])) : 0.0))
             for i in 1:N, j in 1:N]

        Matrix((Em[:, perm] * K)')
    end

    p_vals = zeros(2, length(Ws))

    for (k, W) in enumerate(Ws)
        ks = vec(maximum(abs, W; dims=1))
        cvm = vec(sqrt.(sum(abs2, W; dims=1)))
        p_vals[:, k] = [count(>=(ks[1]), ks), count(>=(cvm[1]), cvm)] ./ n_p
    end

    return Ws, p_vals
end




@testset "the blocked test against its dense definition" begin
    Random.seed!(61)
    D2 = [1.0 0.0; 0.0 0.6]
    designs = (
        [LevelDesign(:subject, 30, :blocks, [1, 2], D2)],
        [LevelDesign(:subject, 40, :blocks, [1, 2], D2), LevelDesign(:cluster, 8, :nested, [1, 3], D2; parent=1)],
        [LevelDesign(:subject, 15, :blocks, [1, 2], D2), LevelDesign(:item, 14, :cyclic, [1, 3], D2)],
        [LevelDesign(:subject, 25, :blocks, [1, 2], D2), LevelDesign(:cluster, 5, :nested, [1, 3], D2; parent=1),
            LevelDesign(:item, 9, :shuffled, [1], fill(0.7, 1, 1))])

    for (k, levels) in enumerate(designs), LMM_T in (LMM, LMM_P1, LMM_P2)
        lmd = paper_lmm(levels, 200, [1.0, 1.0, 1.0], 1.0)
        lmm = LMM_T(fit(lmd; progress=false))

        for λ in (1.0e9, 2.0), multiplier in (:gaussian, :rademacher)
            LMM_T != LMM && multiplier == :rademacher && continue
            n_p = 45                                           # two blocks, the second padded
            seed = 1000k + round(Int, λ) % 97
            Ws, p_ref = reference_gof(lmm, n_p, λ, multiplier, seed)
            Random.seed!(seed)
            g = gof(lmm, n_p, λ; multiplier)
            procs = [g.procsF, g.procsO, g.procsO_ls...]
            @test maximum(maximum(abs, GOFLMM.paths(pr, 1) - W) / maximum(abs, W) for (pr, W) in zip(procs, Ws)) < 10^(-9)
            @test g.p_vals[:, :, 1] == p_ref

            # the statistics without the stored paths, and a reused workspace
            Random.seed!(seed)
            @test gof(lmm, n_p, λ; multiplier, processes=false).p_vals[:, :, 1] == p_ref
            Random.seed!(seed)
            @test gof(g, lmm, λ).p_vals[:, :, 1] == p_ref
        end
    end

    # a workspace reused for another model and smoothing scale gives the fresh results
    lmm1 = LMM(fit(paper_lmm(designs[2], 200, [1.0, 1.0, 1.0], 1.0); progress=false))
    lmm2 = LMM(fit(paper_lmm(designs[2], 200, [1.0, 1.0, 1.0], 1.0); progress=false))
    g = gof(lmm1, 64, 1.0e9; processes=false)
    Random.seed!(3)
    p_reused = copy(gof(g, lmm2, 2.0).p_vals)
    Random.seed!(3)
    @test gof(lmm2, 64, 2.0; processes=false).p_vals == p_reused
    @test_throws ArgumentError plot(g)
end




@testset "BlockDiagonalMatrix" begin
    ## mul!
    A = rand(8, 8)
    C1 = zeros(8, 10)
    C2 = zeros(8, 8)
    B1 = BlockDiagonalMatrix([rand(4, 5), rand(4, 5)])
    B2 = BlockDiagonalMatrix([rand(2, 2), rand(2, 2), rand(2, 2), rand(2, 2)])
    C3 = deepcopy(B1)
    B3 = BlockDiagonalMatrix([rand(3, 3), rand(2, 3), rand(3, 3), rand(2, 3)])
    C4 = GOFLMM.mult_result(B1, B3)

    mul!(C1, A, B1)
    @test maximum(abs, C1 - A * Matrix(B1)) < 10^(-12)

    mul!(C2, A, B2)
    @test maximum(abs, C2 - A * Matrix(B2)) < 10^(-12)

    mul!(C3, B2, B1)
    @test maximum(abs, Matrix(C3) - Matrix(B2) * Matrix(B1)) < 10^(-12)

    mul!(C4, B1, B3)
    @test maximum(abs, Matrix(C4) - Matrix(B1) * Matrix(B3)) < 10^(-12)

    ## solv!
    A = BlockDiagonalMatrix([rand(6, 6), rand(3, 3)])
    C = deepcopy(A)
    symblocks = [rand(3, 3) for i in 1:3]
    symblocks = [I + A * A' for A in symblocks]
    B = BlockDiagonalMatrix(symblocks)
    chols = [CholPivoted(Symmetric(A)) for A in symblocks]
    chol0 = CholPivoted(Symmetric(Matrix(B)))
    C0 = Matrix(C)

    solv!(C, A, B, chols)
    solv!(C0, copy(C0), chol0)
    @test maximum(abs, C0 - Matrix(C)) < 10^(-12)

    A = BlockDiagonalMatrix([rand(3, 3), rand(3, 3), rand(2, 2), rand(2, 1)])
    C = GOFLMM.mult_result(A, B)
    C0 = Matrix(A)
    solv!(C0, copy(C0), chol0)

    solv!(C, A, B, chols)

    @test maximum(abs, C0 - Matrix(C)) < 10^(-12)

    A = rand(12, 9)
    A0 = copy(A)
    C = copy(A)
    C0 = copy(C)

    solv!(C, A, B, chols)
    solv!(C0, A0, chol0)
    @test maximum(abs, C0 - Matrix(C)) < 10^(-12)


    ## adjoint

    @test maximum(abs, Matrix(C') - Matrix(C)') < 10^(-14)

end




@testset "several smoothing scales and the data-driven scale" begin
    Random.seed!(71)
    D2 = [1.0 0.0; 0.0 0.6]
    levels = [LevelDesign(:subject, 40, :blocks, [1, 2], D2), LevelDesign(:cluster, 8, :nested, [1, 3], D2; parent=1)]
    lmm = LMM(fit(paper_lmm(levels, 200, [1.0, 1.0, 1.0], 1.0); progress=false))
    n_p = 45
    λs = [Inf, 2.0, 15.0]

    # one call with several scales equals one call per scale (the same draws, the same kernels)
    Random.seed!(3)
    g = gof(lmm, n_p, λs)
    @test size(g.p_vals) == (2, 4, 3) && size(g.stats) == (2, 64, 4, 3)
    @test GOFLMM.scales(g.procsF) == [1.0e9, 2.0, 15.0] && GOFLMM.scales(g.procsO_ls[2]) == [1.0e9, 2.0, 15.0]

    for (k, λ) in enumerate(λs)
        Random.seed!(3)
        gk = gof(lmm, n_p, λ)
        @test g.p_vals[:, :, k] == gk.p_vals[:, :, 1]
        @test g.stats[:, :, :, k] == gk.stats[:, :, :, 1]

        for (pr, prk) in zip([g.procsF, g.procsO, g.procsO_ls...], [gk.procsF, gk.procsO, gk.procsO_ls...])
            @test GOFLMM.paths(pr, k) == GOFLMM.paths(prk, 1)
        end
    end

    # relative scales: λ = c / I per process, I the central 90% range of its ordering values
    cs = [Inf, 2.0, 10.0, 100.0, 1000.0]
    Random.seed!(4)
    gr = gof(lmm, n_p, cs; relative=true, processes=false)
    @test gr.relative && size(gr.p_vals) == (2, 4, 5)

    for pr in [gr.procsF, gr.procsO, gr.procsO_ls...]
        I = GOFLMM.ordering_interval(pr.y)
        @test I > 0 && I == pr.y[190] - pr.y[10]
        @test GOFLMM.scales(pr) == [1.0e9; cs[2:end] ./ I]
    end

    IF = GOFLMM.ordering_interval(gr.procsF.y)

    for k in 2:5                           # the F process at the matching absolute scale
        Random.seed!(4)
        ga = gof(lmm, n_p, cs[k] / IF; processes=false)
        @test gr.p_vals[:, 1, k] == ga.p_vals[:, 1, 1]
    end

    @test GOFLMM.ordering_interval([2.0, 2.0, 2.0]) == 0.0 && GOFLMM.ordering_interval(Float64[]) == 0.0
    @test GOFLMM.absolute_scale([1.0, 1.0], 10.0, true) == 1.0e9           # a zero interval: indicator weights
    @test GOFLMM.absolute_scale([0.0, 1.0], Inf, true) == 1.0e9 && GOFLMM.absolute_scale([0.0, 1.0], 3.0, false) == 3.0
    @test_throws ArgumentError GOFLMM.absolute_scale([0.0, 1.0], -1.0, false)

    # the data-driven scale against a plain computation from the statistics
    ks = 2:5

    for id in 1:4, s in 1:2
        T = [gr.stats[s, r, id, k] for r in 1:n_p, k in ks]
        sd = [std(T[:, j]) for j in axes(T, 2)]
        Z = T ./ sd'
        M = vec(maximum(Z; dims=2))
        @test gr.p_adapt[s, id] == count(>=(M[1]), M) / n_p
        @test gr.k_adapt[s, id] == ks[argmax(Z[1, :])]
    end

    @test all(p -> 1 / n_p <= p <= 1, gr.p_adapt)

    # the min-p data-driven scale against a plain computation from the statistics
    for id in 1:4, s in 1:2
        T = [gr.stats[s, r, id, k] for r in 1:n_p, k in ks]
        P = [count(>=(T[r, j]), T[:, j]) / n_p for r in 1:n_p, j in axes(T, 2)]
        M = vec(minimum(P; dims=2))
        @test gr.p_minp[s, id] == count(<=(M[1]), M) / n_p
        @test gr.k_minp[s, id] == ks[argmin(P[1, :])]
        @test all(p -> 1 / n_p <= p <= 1, P)
    end

    @test all(p -> 1 / n_p <= p <= 1, gr.p_minp)

    # without finite scales there is no data-driven p-value
    g∞ = gof(lmm, n_p, Inf; processes=false)
    @test size(g∞.p_vals) == (2, 4, 1) && all(isnan, g∞.p_adapt) && all(iszero, g∞.k_adapt)
    @test all(isnan, g∞.p_minp) && all(iszero, g∞.k_minp)

    # a reused workspace with another number of scales, with and without a new model
    Random.seed!(5)
    g2 = gof(g, lmm, cs; relative=true)
    @test size(g2.p_vals, 3) == 5 && g2.relative && size(GOFLMM.paths(g2.procsF, 5)) == (200, n_p)
    Random.seed!(5)
    @test g2.p_vals == gof(lmm, n_p, cs; relative=true).p_vals
    # show lists every scale and the data-driven one (before the workspace is reused below)
    out = mktemp() do path, io
        redirect_stdout(() -> show(g2), io)
        flush(io)
        read(path, String)
    end
    @test occursin("λ = ∞", out) && occursin("λ = 1000.0/I", out) && occursin("data-driven", out)
    @test occursin("F: $(round.(g2.p_vals[:, 1, 1]; digits=5))", out)
    @test occursin("O_2: $(round.(g2.p_adapt[:, 4]; digits=5))", out)
    @test occursin("min-p", out) && occursin("O_2: $(round.(g2.p_minp[:, 4]; digits=5))", out)

    lmm2 = LMM(fit(paper_lmm(levels, 200, [1.0, 1.0, 1.0], 1.0); progress=false))
    Random.seed!(6)
    g3 = gof(g2, lmm2, [Inf, 3.0]; relative=false)
    Random.seed!(6)
    @test g3.p_vals == gof(lmm2, n_p, [Inf, 3.0]).p_vals && !g3.relative
    @test_throws ArgumentError gof(lmm, n_p, [2.0, 2.0])
    @test_throws ArgumentError gof(lmm, n_p, Float64[])

end

include("implemented_statistics.jl")
