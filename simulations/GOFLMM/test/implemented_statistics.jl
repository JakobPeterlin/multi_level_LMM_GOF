# Also runnable alone, from simulations/: julia +1.12 --project=. GOFLMM/test/implemented_statistics.jl
using Test, LinearAlgebra, Random, GOFLMM

# Independent mathematical weight matrix: never calls the selector or an accumulation kernel.
function definition_weights(v, λ)
    [x <= t ? 1.0 : (λ >= GOFLMM.INDICATOR_SCALE ? 0.0 :
     (λ * (x - t) < 1 ? 1 - 10 * (λ * (x-t))^3 + 15 * (λ * (x-t))^4 - 6 * (λ * (x-t))^5 : 0.0))
     for x in v, t in v]
end

@testset "exact indicators, tied pairs and empirical multiplicities" begin
    rng = MersenneTwister(1701)
    for v in ([0.0], [0.0, 0.0], [0.0, 0.0, 1.0, 2.0, 2.0],
              fill(3.0, 6), [0.0, 1e-12, 2.0], [0.0, 1.0, 2.0])
        N, R = length(v), 8
        E = randn(rng, R, N)
        perm = Int32.(1:N)
        sm = GOFLMM.Smoother(v, GOFLMM.INDICATOR_SCALE)
        @test sm.S isa GOFLMM.SigfMat_indicator
        @test GOFLMM.SigfMat(v, Inf) isa GOFLMM.SigfMat_indicator
        expected = E * definition_weights(v, Inf)
        ks, ss, W = zeros(R), zeros(R), zeros(R, N)
        for target in (W, GOFLMM.EMPTY_W)
            GOFLMM.indicator_stats!(ks, ss, target, E, perm, sm.S.ends)
            @test ks ≈ vec(maximum(abs, expected; dims=2))
            @test ss ≈ vec(sum(abs2, expected; dims=2))
        end
        @test W ≈ expected
        Wmult = zeros(N, R)
        GOFLMM.mult!(Wmult, similar(E), E, sm.S)
        @test Wmult ≈ expected'
        # Permuting the observations (and their marks) preserves threshold values/statistics.
        π = randperm(rng, N)
        y, Ep = v[π], E[:, π]
        sorted = Int32.(sortperm(y))
        GOFLMM.indicator_stats!(ks, ss, W, Ep, sorted, GOFLMM.tie_ends(y[sorted]))
        @test W ≈ expected
    end
    # The invalid intermediate prefix is 100; the only threshold value is 1, counted twice.
    E = repeat([100.0 -99.0], 8, 1)
    ks, ss, W = zeros(8), zeros(8), zeros(8, 2)
    GOFLMM.indicator_stats!(ks, ss, W, E, Int32[1, 2], Int32[2])
    @test ks == ones(8) && ss == fill(2.0, 8) && W == ones(8, 2)
    # Strictly different thresholds remain different even when separated by less than 1e-9.
    v = [0.0, 1e-12]
    GOFLMM.indicator_stats!(ks, ss, W, E, Int32[1, 2], GOFLMM.tie_ends(v))
    @test ks == fill(100.0, 8) && W[:, 1] == fill(100.0, 8)
end

@testset "finite quintic selector and fitted-grid statistics" begin
    rng = MersenneTwister(1702)
    for v in (Float64[], [0.0], [0.0, 0.5, 2.0], [0.0, 0.0, 2.0],
              [0.0, 1.0, 2.0], [0.0, 0.2, 0.2, 0.7, 2.0]), λ in (0.5, 1.0, 2.0, 15.0)
        nmax = isempty(v) ? 0 : maximum(sum(λ * (v[j] - v[i]) < 1 for j in i:length(v)) for i in eachindex(v))
        @test GOFLMM.calculate_n(v, λ) == nmax
        isempty(v) && continue
        N, R = length(v), 8
        E = randn(rng, R, N)
        expected = E * definition_weights(v, λ)
        sm = GOFLMM.Smoother(v, λ)
        @test GOFLMM.is_band(sm) == (nmax > 1)
        W, ks, ss = zeros(R, N), zeros(R), zeros(R)
        if GOFLMM.is_band(sm)
            GOFLMM.band_sweep!(W, E, 0, v, λ, sm.chunks, sm.rend, Val(GOFLMM.BAND_REGISTERS))
            GOFLMM.sub_block_stats!(ks, ss, reshape(W, 8, N, 1))
        else
            GOFLMM.cumsum_stats!(ks, ss, W, E, Int32.(1:N))
        end
        @test W ≈ expected atol=1e-11
        @test ks ≈ vec(maximum(abs, expected; dims=2)) atol=1e-11
        @test ss ≈ vec(sum(abs2, expected; dims=2)) atol=1e-11
        # Root-sum storage equals sqrt(N) times the raw empirical-measure root statistic.
        @test sqrt.(ss) ≈ sqrt(N) .* sqrt.(vec(sum(abs2, expected; dims=2)) ./ N) atol=1e-11
    end
end

@testset "invalid smoothing scales" begin
    for λ in (NaN, -Inf, 0.0, -1.0)
        @test_throws ArgumentError GOFLMM.absolute_scale([0.0, 1.0], λ, false)
        @test_throws ArgumentError GOFLMM.SigfMat([0.0, 1.0], λ)
    end
end
