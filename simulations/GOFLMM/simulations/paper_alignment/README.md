# Paper-alignment simulations

Size and power of the `F`, `O` and `O_l` tests before and after aligning the
package with the paper (Gaussian multipliers, `O_l` ordering `Xβ̂ + Z_l b̂_l`,
`Q = I − Z(ZᵀZ)⁺Zᵀ` from the design, Cholesky square-root factors of `V̂`).

* 1000 replicates per setting, `n_p = 500` secondary processes, indicator
  weights (`λ = 1e9`), rejection rates at `α = 0.05` for KS / CvM.
* Settings (`settings.jl`, called as `settings(1.5, 3.0, 1.5, 2.0)`): one
  grouping level with `N = 500`, 50 groups; two crossed levels with
  `N = 1000`, 25 × 25 groups; size and misspecification (omitted random
  slopes, omitted quadratic fixed effect).
* Variants:
  * `old`: commit `d940077` (Rademacher multipliers, `O_l` ordered by
    `Z_l b̂_l`, projection off `col(Zλ̂)`);
  * `new`: this branch after the alignment;
  * `new_oldOl`: this branch with the old `O_l` ordering `Z_l b̂_l` patched in;
  * `new_rad`: this branch with `multiplier=:rademacher`.

Run (each variant from this directory, the old one against a worktree of
`d940077`):

```sh
julia +1.12 -t auto --project=<GOFLMM checkout> sim.jl new 1000 500   # writes results_new.jls
julia +1.12 --project=<GOFLMM checkout> summary.jl > results.txt
```

`results.txt` holds the output. Summary:

* The `O_l` ordering `Xβ̂ + Z_l b̂_l` never loses power significantly and
  gains a lot where the omitted term belongs to level `l`: `O_1`, omitted
  random slope, +0.14 / +0.12; `O_2`, omitted level-1 slope in the crossed
  design, +0.57 / +0.68 (Monte Carlo SE ≤ 0.02).
* In crossed designs the old `F` test was badly conservative (size
  0.003 / 0.006), because of the wrong square-root factor of `V̂`, and the
  old `O_2` was liberal when level 2 is fitted with a random intercept only
  (0.103 / 0.137 under the null; the same inflation shows up as apparent
  "power" 0.140 / 0.187 in the omitted level-2 slope setting). After the
  alignment all sizes are within Monte Carlo error of 0.05, except the
  intercept-only `O_2`, which is slightly conservative (0.036 / 0.039).
* With one grouping level the old `O` test was liberal with Rademacher
  multipliers (0.071 / 0.068); with Gaussian multipliers it is 0.055 / 0.057.
