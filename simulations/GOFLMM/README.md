# GOFLMM

[![Stable](https://img.shields.io/badge/docs-stable-blue.svg)](https://JakobPeterlin.github.io/GOFLMM.jl/stable)
[![Dev](https://img.shields.io/badge/docs-dev-blue.svg)](https://JakobPeterlin.github.io/GOFLMM.jl/dev)
[![Build Status](https://github.com/JakobPeterlin/GOFLMM.jl/workflows/CI/badge.svg)](https://github.com/JakobPeterlin/GOFLMM.jl/actions)
[![Coverage](https://codecov.io/gh/JakobPeterlin/GOFLMM.jl/branch/master/graph/badge.svg)](https://codecov.io/gh/JakobPeterlin/GOFLMM.jl)

Goodness-of-fit tests for linear mixed models by residual-marked empirical
processes (`F`, `O`, `O_l`) with a residual bootstrap of the process law.
This is the `paper` branch: the state of the package used by `paper.tex`,
without the later multiple-testing/multivariate experiments.

## Requirements

* Julia 1.12 (the committed `Manifest.toml` was resolved with 1.12.7).
  Julia 1.13.0 has an intermittent garbage-collector bug in multithreaded
  runs ([JuliaLang/julia#63217](https://github.com/JuliaLang/julia/issues/63217));
  if you must use 1.13.0, start Julia with `--gcthreads=1`.
* macOS on Apple silicon: BLAS/LAPACK are forwarded to Apple's Accelerate
  through `AppleAccelerate.jl` (set `GOFLMM_ACCELERATE=0` to stay on
  OpenBLAS). On other platforms the package runs on OpenBLAS.
* Start Julia with threads, e.g. `julia +1.12 -t auto --project=.`; all
  block operations are threaded.

```julia
using Pkg; Pkg.instantiate()
```

## Usage

```julia
using GOFLMM, MixedModels
fm = fit(MixedModel, @formula(y ~ 1 + x + (1 + x | g)), df)
g = gof(fm, 1000, 1.0e9)              # 1000 secondary processes, indicator weights
g = gof(fm, 1000, 1.0)                # quintic smoothing with λ = 1
g = gof(fm, 1000, 1.0; multiplier=:rademacher) # wild bootstrap instead of Gaussian multipliers
g.p_vals                              # 2 × (2 + L): rows KS / CvM, columns F, O, O_1, …, O_L
plot(g)
g = gof(fm, 1000, 1.0e9; processes=false)  # p-values only: the paths are not stored (no plot)
g = gof(fm, 1000, [Inf, 1, 2, 10, 100, 1000]; relative=true)  # several scales, λ = c/I, and the data-driven λ
g.p_vals[:, :, k]                     # the p-values of the k-th scale (Inf: indicator weights)
g.p_adapt                             # 2 × (2 + L): the data-driven λ, selected over the finite scales
g.k_adapt                             # the index (into the scales) selected for the observed process
g.p_minp, g.k_minp                    # the same by the smallest Monte Carlo p-value over the scales (Tippett)
GOFLMM.paths(g.procsO, k)             # N × n_p paths of the O process at the k-th scale (column 1 observed)
```

Several smoothing scales are evaluated in one call on the same secondary processes; the
pseudo-outcomes, the whitening and the ordering are computed once, and only the smoothing
sweep and the statistics are repeated per scale. With `relative = true` the finite scales
are multipliers `c`: a process ordered by the values `y` uses `λ = c / I`, with `I` the
central 90% range of `y` (the 5% to 95% quantiles; the full range when that is zero), i.e. a
smoothing window of width `I / c`; an infinite scale is the indicator weights.

The data-driven scale maximizes, for every statistic and process, the statistic standardized
by its standard deviation over all `n_p` processes (the observed one included) over the finite
scales; `p_adapt` is the Monte Carlo p-value of the observed maximum among the maxima of the
secondary processes. Because the standardization is symmetric in the `n_p` processes, the
observed and the secondary maxima are exchangeable under the null hypothesis, so the
procedure needs no correction for the number of scales; its p-value is exact in the same sense
as the single-scale p-values. `p_minp` combines the scales by the smallest Monte Carlo p-value
instead: every process gets, at every finite scale, its p-value among the `n_p` processes, and
the minimum over the scales is calibrated in the same way, which puts the scales on an equal
footing under the null hypothesis.

`gof(fm, n_p, λ, LMM_P1)` and `gof(fm, n_p, λ, LMM_P2)` use the two
alternative projections for the `O` processes.

For repeated simulations, `gof(previous::GOF, lmm)` reuses the workspace of a
previous run when the dimensions agree; `repeat_simulations` does this
automatically. `gof(previous, lmm, λ)` changes the smoothing scale(s) (for the same
model only the weights are recomputed). Simulations that need the p-values only
should pass `processes=false`: the paths of the `2 + L` processes (`N × n_p`
each) are then neither written nor allocated.

## Relation to the paper

* Secondary processes (paper, Section 4): the pseudo-outcomes are
  `Xβ̂ + σ̂ V̂^{1/2} ξ` with `ξ ~ N(0, I)` (`multiplier=:gaussian`, the default),
  generated in law as `σ̂(ξ₀ + Zλ̂ ξ₁)`; the fixed effects are re-estimated by
  GLS with the fitted covariance held fixed. `multiplier=:rademacher` gives the
  wild bootstrap `Xβ̂ + A(R ⊙ Bê)` with random signs `R` instead.
* `O_l` processes order the observations by `Xβ̂ + Z_l b̂_l`, as in the paper
  (and `O` by `Xβ̂ + Σ_l Z_l b̂_l`).
* The projection for `O` and `O_l` is `Q = I − Z(ZᵀZ)⁺Zᵀ` off the random-effect
  design `Z` (not off `col(Zλ̂)`), so it does not depend on the fitted
  covariance and is unaffected by singular fits.
* The `F` marks use the whitening `B = I − Zλ̂R⁻¹(I + Rᵀ)⁻¹Zλ̂ᵀ` with the blocked
  Cholesky factor `RᵀR = I + Zλ̂ᵀZλ̂`; it satisfies `BV̂Bᵀ = I` exactly but is not
  the symmetric `V̂^{-1/2}` (the paper's theory uses only `BV̂Bᵀ = I`).
* The smoothed processes are evaluated at the observed thresholds.
* `p_vals` are the paper's Monte Carlo p-values `(1 + #{b : T(W#_b) ≥ T(W)})/(B + 1)`
  with `B = n_p − 1` secondary processes.
* `LMM_P2` (the alternative projection `P₂`) still uses `(I − XH⁻¹Xᵀ)Zλ̂`
  rather than the paper's `RG` with `R = I − XH⁻¹XᵀV̂⁻¹`.

## Implementation notes

* Every model operation on the `n_p × N` matrix of the replicates is a
  right-multiplication that acts on each replicate (row) separately, so the test
  is evaluated in blocks of 32 replicates (`pipeline.jl`): a first sweep over the
  blocks forms the pseudo-residuals and reduces them to the random-effect space
  (`u Z`) and to a few `N × p` directions, the solves with the blocked Cholesky
  factors run on the `n_p × q` matrices of all replicates, and a second sweep
  forms the marks of `F` and `O` of a block and, while they are in the cache,
  orders, sums or smooths them into every process and its KS and CvM
  statistics. No `n_p × N` matrix other than the random draws is streamed
  through memory, and the fitted values need no pass of their own: with
  `V⁻¹ = BBᵀ`, the GLS refit is a rank-`p` correction with the precomputed
  `BᵀX`, `QX` (`e#B = uB − C(XᵀB)`, `e#Q = uQ − C(XᵀQ)`). The results equal those of the
  unblocked computation up to rounding (the p-values are identical).
* The block-diagonal factors of the Schur-complement blocked Cholesky
  (`SCBlockedCholesky.jl`) are applied by precomputed per-group matrices with
  a threaded SIMD kernel (`blockkernels.jl`); large blocks use `mul!`.
* The inner loops of the kernels use LoopVectorization's `@turbo`. (`@turbo`
  loop nests must not contain two sibling inner loops with different trip
  counts: LoopVectorization 0.12 silently truncates the second one.)
* The square-root factor and the whitening of `V̂` (`sqrtfactor.jl`) use the
  Cholesky factor `R = G Lᵀ` of the positive-definite `I + Zλ̂ᵀZλ̂`, taken from
  the model's blocked factorization `L D Lᵀ` (`chol_S`), with `G` the Cholesky
  factors of the D-blocks. `(I + R)⁻¹` and `R⁻¹(I + Rᵀ)⁻¹` are applied by block
  substitution over the levels with the blocks as they are stored (block
  diagonal for nested levels, dense for crossed ones), so the cost follows the
  structure of the levels. (The earlier `SCBC_J` route is wrong for more than one level and is no
  longer used; the blocked factor of `Zλ̂ᵀZλ̂` itself, `chol_B`, can be
  inaccurate for singular fits in crossed designs and is only used by `LMM_P2`.)
* The random-effect design products apply the group permutation on the fly.
* The smoothed process is computed exactly in `O(N · n_p)` by a moment sweep
  over the smoothing band (`smoothing.jl`) instead of an `N × N` product; the
  blocked sweep keeps the six moments of 8 replicates in SIMD registers
  (`band_sweep!`).
* Random draws (Gaussian pseudo-outcomes, Rademacher signs) are generated per
  fixed chunk of 256 columns, each with its own `Xoshiro` stream seeded from the
  calling task's generator: after `Random.seed!(s)` the p-values are identical
  for any number of threads. The normal draws use a copy of `randn` with the
  generator state in registers (`randn_step`), checked at load time to give
  exactly the numbers of `randn` (otherwise `randn` itself is used).
* Nested levels need their per-group designs to line up row by row (the
  block-diagonal blocks of the factor). `extract_LMM` therefore orders the
  observations coarse-to-fine and renumbers the groups of nested levels
  (`nested_order`), so that data with arbitrary group labels and row order
  (real data) are handled; nested pairs that cannot be aligned are treated as
  crossed (dense blocks). Groups of a level may have different sizes.
* With three or more levels, a nested pair of levels with a crossed level
  between them (in MixedModels' term order) fills in the corresponding block of
  the Schur-complement factor, which is then stored dense (`sblock_nested`).
* `simulate_paper.jl` holds the data-generating designs of the paper's
  simulation study (`LevelDesign`, `paper_lmm`, `redraw!`); the study itself is
  in the separate simulations project.

## Tests

```sh
JULIA_LOAD_PATH="@:@stdlib" julia +1.12 --project=. -t auto test/runtests.jl
```

(`Pkg.test()` currently fails to resolve the `Test` stdlib against the local
registry snapshot; running the file directly works.)
