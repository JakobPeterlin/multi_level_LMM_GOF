Vendored from GOFLMM.jl, branch `perf/fused-pipeline` (the row-blocked evaluation of the test,
uncommitted working tree of 2026-10-04 on top of `paper` commit b6463519abe5a97c922a40fde3cc4502591d6dc3),
plus the extension of 2026-10-04 made here and copied back to that working tree: several
smoothing scales per test on the same secondary processes, scales relative to the ordering
interval of each process (`relative=true`, λ = c/I) and the data-driven scale (`p_adapt`).
The two copies are identical apart from this file (.DS_Store and .vscode are not included).

History: exported from commit e67af4e (2026-09-25) and fixed here; the fixes were committed to
the paper branch as 5366b6c and e20e1d8. Updated to 4c664d0 (2026-09-26): the square-root factor
from the blocked Cholesky factor and one-pass KS/CvM statistics. Updated to e23ed66 (2026-09-27):
@turbo kernels, tiled transpose_add!, one-pass moment updates. Updated to b646351 (2026-09-27):
gof(gof, lmm, λ), one test workspace for all λ. The p-values are unchanged. Updated to the
fused pipeline and extended (2026-10-04): the indicator-weight p-values of the smoke test are
identical to those of the first implementation (same seeds, same draws).

Updated 2026-10-11 from the revalidated copy `../paper1_B/numerical/GOFLMM` (the package state
behind the paper's application tables): `random_effects.jl` and `processes.jl` evaluate exactly
repeated design rows (and repeated random-design rows within a group) in one fixed coefficient
order (`canonicalize_duplicate_fits!`), so that identical rows receive identical fitted values and
structural ties are not split by BLAS blocking (unique rows keep the previous arithmetic);
`pipeline.jl` uses the unchanged prefix kernel when there are no ties; `lmm.jl` takes the fixed
design from `MixedModels.fullrankx` (correct for rank-deficient X, identical otherwise) and accepts
`whitening = :cholesky` (default, the F_C of the paper) or `:symmetric` (the principal root,
`principal_root.jl`); `gof.jl` passes the keyword through. Checked with `scripts/check_vendored.jl`:
the kb07 p-values of the package now reproduce `data/exp_pro/application/kb07.csv` in all 144
nondegenerate cells (before the port, 6 cells differed because the eight F cell means were split
into 10–13 floating-point values), and replicates of the paper configuration are bit-identical to
the stored chunks.

Paper 0 (third simulation pass, 17 Nov 2026; this copy only, not upstream): two options for the reruns of paper 0.
`src/oscale.jl` (new, included after `gof.jl`) defines `O_SCALE` (`:sigma`, the default and the construction of every
earlier result, or `:norm`), `O_RANK`, `SKIP_F`, `o_rank`, `o_radial_factor` and `o_primary_scale`; `pipeline.jl`
has two one-line hooks in `sweep_processes!`: (1) the primary marks of the O-type processes are scaled by
`o_primary_scale(s1, …)`, which returns the old `s1 = 1/(σ̂ √N)` unchanged under `:sigma` (bit-identical results:
`paper0_repro` with the option off reproduces 640 of 640 stored cells) and `√r / (‖R ê‖ √N)` under `:norm`, i.e. the
primary marks `R y / σ̃`, `σ̃ = ‖R y‖ / √r`, with norm `√r`; the secondary processes, `F` and the p-value rules are
unchanged, so every observed O-type statistic is the old one divided by `d = ‖R ê‖ / (σ̂ √r)` and the p-values of every
scale, the min-p and the `adaptive` rule follow from these statistics; (2) with `SKIP_F[] = true` the statistics of
`F` are skipped (an O-only test; its F results are meaningless). `r = o_rank(lmm)` = N − rank ZᵀZ − rank XᵀQX from the
pivoted Cholesky factors with a relative tolerance `O_RANK_RTOL = 1e-10` (the ranks stored in the factors count
rounding-level pivots of Schur blocks that vanish exactly, e.g. nested intercepts: wrong in 38 of 64 test fits);
checked against the exact n − rank[X, Z] (SVD) in 192 fits of the simulation designs (n ≤ 4000). `O_RANK[] > 0`
overrides it. Checks: `../scripts/paper0_norm_check.jl` (log `../logs/paper0_norm_check.log`).

Paper 0, O_∅ pilot (17 Nov 2026; this copy only): `GOFLMM.O_EMPTY` (`src/oscale.jl`, default `false`). With `true`,
`prepare_gof` appends to `procsO_ls` a `ProcessO_l` with `l = 0` whose ordering is `calculate_yO_l(lmm, 0) =
calculate_yF(lmm, 0) = Xβ̂` (the ordering of `F`, equal fitted values as tie blocks as for `F`): the process O_∅ (label
`O0`), the marks of `O` (under either `O_SCALE`) ordered by the fitted fixed part; it is the last column of `stats`,
`p_vals`, `p_adapt`, `p_minp`. `allocate_results!`, `same_dimensions` and `process_names` count it; nothing else
changes. With `false` the package is unchanged (the option-off reproduction `paper0_repro_sigma2RS`: 640 of 640 stored
cells); with `true` the other columns are unchanged (pilot: 2 144 000 of 2 144 000 O, O_l and F p-values equal to the
reruns' on the same replicates). `simulate_paper.jl`: `paper_lmm` accepts a fifth fixed-effect column, filled with x₁x₂
by `X_paper!` (used only by the pilot's alternative `:x1x2`; four-column designs unchanged).
Fourth pass (17 Nov 2026, O_∅ full run): `GOFLMM.ONLY_O0` (`src/oscale.jl`, default `false`), a third one-line hook in
`sweep_processes!`: with `O_EMPTY[] = ONLY_O0[] = true` only the statistics of the last process (O_∅) are computed
(the other columns are then meaningless and are not written by the runner, config field `o0only`). O_∅ p-values and
selected scales of O0-only runs equal those of runs with every process on the common replicates.

Paper 0, seventh pass (18 Nov 2026; this copy only): `GOFLMM.ERROR_LAW` (`src/oscale.jl`, default `:gauss`) and
`draw_errors!(ϵ, X)`; one-line hook in `update_random!` (`src/simulate.jl`): `randn!(lmm.ϵ)` became
`draw_errors!(lmm.ϵ, lmm.X)`, which under `:gauss` is the same call `randn!(ϵ)` (same random stream: law `:gauss` run
through the hook reproduces the stored p-values of replicates 1-2000 of `paperRSN` and `paper0_oemptyRSN`,
`../data/exp_pro/paper0_nongauss/control_check.txt`). Other laws of the errors of the simulated data (before the
multiplication by σ; random effects stay Gaussian): `:t5` (Student t with 5 degrees of freedom divided by √(5/3)),
`:chisq4` ((χ²₄ − 4)/√8), both from standard Gaussian draws, and `:hetero` (Gaussian with standard deviation
0.75 + 0.25 (x₁ + x₂), columns 2 and 3 of the fixed design). Runner config field `errorlaw`; `run_job` sets the option
before the data are drawn and resets it to `:gauss` when the job ends.
