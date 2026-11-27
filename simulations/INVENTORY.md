# Inventory of the stored simulation results (ancestor repository `simulations1`, commit 7a1a405)

Source: `../simulations1` at commit 7a1a405 (working
tree clean on 16 Nov 2026). Raw replicates were not kept; only the summaries in `data/exp_pro/` and
`tables/`. Read on 16 Nov 2026 for paper 0.

## How the reference was established (read from the code, not from names)

* **Gaussian construction (what paper 0 defines).** `src/runner.jl::run_job` fits the model and calls
  `gof(projection_model(fm), n_p, λs; relative=true)` of the vendored package. The package
  (`GOFLMM/src/pipeline.jl`, header and `draw_gaussian!`) forms the pseudo-outcomes
  `y# = Xβ̂ + σ̂(ξ₀ + ξ₁ Zλ̂ᵀ)` with standard Gaussian `ξ₀` (observation level) and `ξ₁` (random-effect
  level), refits the fixed effects by GLS at the fitted covariance parameters, and forms the marks of
  `F` (whitened residuals) and of the projected processes from the secondary residuals: this is the
  simulated Gaussian construction with `B = n_p − 1 = 999` secondary processes. Every result produced
  through `run_job` or directly through `gof(...)` uses it.
* **Exact rotation test (paper 1).** `scripts/exact_lib.jl`, `scripts/exact1_lib.jl`,
  `scripts/pcompare_lib.jl` and `scripts/gaussian_failure.jl` replace the secondary marks by
  `c + d √r Rξ_b/‖Rξ_b‖` (radial normalisation, Theorem 4 of paper 1). Their files carry a
  `calibration` column (`gauss`/`exact`/`perm`) or `size_G`/`size_E` columns; the Gaussian columns of
  those files are the package's construction on the same draws.
* **Mark projection.** `GOFLMM_PROJECTION=P1` builds the model with `LMM_P1`, i.e. R marks,
  `R = I − [X,Z][X,Z]⁺`; folder suffix `R`. Default `P` = `I − ZZ⁺` (no suffix).
* **Whitener of F.** `GOFLMM_WHITENING=symmetric` uses the symmetric root `V̂^{-1/2}`; suffix `S`. The
  default `cholesky` is the structured Cholesky-type factor `F_C`.
* **Statistics correction.** The window-selector / tied-indicator correction is dated 2026-10-05; the
  vendored package was updated to the revalidated sources on 2026-10-11 (`GOFLMM/VENDORED.md`). Every
  `R`/`RS` set below was run 2026-10-16 or later (provenance files), i.e. after the correction.

## Stored sets

| set | content | designs × hypotheses | n | reps | marks / whitener | after correction | reference | used in paper 0 |
|---|---|---|---|---|---|---|---|---|
| `data/exp_pro/paperRS/` | rejection rates of F, O, O_l; KS, CvM; indicator, c = 1,2,10,100,1000, `adaptive`, `minp`; singular share; selected scales; timings | single (4 hyp.), nested (7), crossed (7), finite = 5 centres fixed (4), three (6) | 250·2^k, k = 0..7 (to 32 000) | 5000 per cell, ML, B = 999 | R / symmetric, **except** three-level design at n = 16 000 and 32 000, whose chunks were copied from `paperR` (F there is F_C; verified: all 96 F cells of `three` at these n equal `paperR`; O-type cells equal by construction) | yes (run 16–18 Oct 2026) | **Gaussian** | yes: size, power, scales (main source) |
| `data/exp_pro/remlRS/` | same files for REML | single, nested, crossed, finite, three × {H0, fixed, slope1, slope2 where defined} | 250, 1000, 4000, 16 000 | 1000, REML, B = 999 | R / symmetric (genuine at all n, F cells differ from `remlR`) | yes (18 Oct 2026) | **Gaussian** | yes: REML size and power |
| `data/exp_pro/paperR/`, `remlR/` | as above with F_C | as above | as above | as above | R / Cholesky | yes | Gaussian | `paperR`: yes since the second pass (copied to `stored/`): the whitener comparison F_C against F (`tables/sim-whitener.tex`) and the identity check of the P-mark study; `remlR`: no |
| `data/exp_pro/paper`, `paper_corrected`, `reml`, `reml_corrected` | first study | as above | as above | 5000 / 1000 | P / Cholesky | `paper`: no; `_corrected`: yes | Gaussian | `paper_corrected`: yes since the second pass (copied to `stored/`): R against P marks (`tables/sim-marks.tex`); the others no |
| `data/exp_pro/extraARS/lrt_rates.csv` | targeted LRT (naive χ² and boundary mixture), RESET (χ²₂), and F, O, O_1, O_2 CvM (indicator, min-p) on the same replicates | nested, crossed × H0, fixed, slope1, slope2 | 250, 1000, 4000, 16 000 | 2000, ML | R / symmetric (O columns differ from the P-mark file `extraA/lrt_rates.csv`, so R marks; produced by queue of commit 775b287, 18 Oct 2026; no provenance row for this study) | yes | **Gaussian** | yes: benchmark |
| `tables/benchmarkRS/benchmark_rates_{gof,named}.csv` | F, O, O_l all scales/rules; Wald z-test of x₁² and boundary-corrected LRT of an added random slope per level | nested, crossed × H0, fixed, slope1, slope2 | 1000, 4000 | 1000 (first 1000 seeds of the paper; `paper_crosscheck.csv`: recomputed p-values identical to the paper chunks) | R / symmetric | yes (18 Oct 2026) | **Gaussian** | yes: benchmark (Wald, slope LRT) |
| `data/exp_pro/extraARS/localisation.csv` | joint decisions of F, O, O_l (CvM; indicator, min-p) | nested, crossed, three × all hyp. | 1000, 4000, 16 000 | 5000 | R / symmetric (three at 16 000 with F_C, as paperRS) | yes | **Gaussian** | stored copy only (not displayed; paper 1 has the exact-test version) |
| `data/exp_pro/extraARS/robust_rates.csv`, `stress_rates.csv` | non-Gaussian errors / random effects; unbalanced crossing, weak slopes, near-zero components | see README of simulations1 | | 2000 | R / symmetric | yes | Gaussian | no (non-Gaussian errors are paper 2; stress not required) |
| `data/exp_pro/gaussian_failure/rates.csv` | two constructed null cases: many fixed effects (n = 100, p = 20) and small residual dimension (n = 150, r = 50); sizes of O with G and E calibration on the same draws | – | 100, 150 | 2000, ML, B = 999 | R / (O only) | yes (committed 20 Oct 2026) | **Gaussian (size_G) and exact (size_E)**, both columns | yes: limits display (labelled) |
| `data/exp_pro/exact/`, `exact1/`, `exact1j/`, `exact1w/`, `exactF/`, `pcompare/`, `rewrite_rotation/` | exact-test studies of paper 1 | 5 designs (+ intercept-only designs, error laws) | 250, 1000, 4000 | 1000 / 500 | P or R | yes | **exact** (Gaussian columns on the first 1000 paper seeds duplicate paperRS) | no (paper 1) |
| `data/exp_pro/factorialRS/` | few-profile crossed factorial | 56×32, 112×64 | 1792, 7168 | 1000 | R / symmetric | yes | Gaussian | no (displayed in paper 1 SI with exact tests) |
| `data/exp_pro/leverage/` | group-size experiment under non-Gaussian errors | – | 16 000 | 1000 | R / symmetric | yes | Gaussian | no (paper 2) |
| `data/exp_pro/whitener/` | F_C vs F | nested, crossed | 250–4000 | 1000/300 | R | yes | Gaussian | no (paper 1 SI) |
| `data/exp_pro/applicationR/radon.csv` | radon, four models, all scales | – | 12 448 | – | R / Cholesky | yes | Gaussian | as reproduction target for the new radon run (O-type columns) |
| `data/exp_pro/applicationRS/` | kb07, egsingle | – | – | – | R / symmetric | yes | Gaussian (kb07 also exact) | no (companion applications) |
| `pilot*`, `smoke*`, `paper_v1`, `size_check` | history | | | | P | partly before | Gaussian | no |

## Decisions for paper 0

* **Second evidence pass (16 Nov 2026).** `paper_corrected` (P marks) and `paperR` (F_C) were added to `stored/`
  (checksums appended to `stored/SHA256SUMS`). Same data sets and secondary draws as `paperRS`: all three are the
  configuration `paper` of `simulations1/src/configs.jl:71-89` (base seed 20260925, line 84) with the replicate seed
  of `src/runner.jl:12`, set before every replicate (`runner.jl:68`) and before the data are drawn (`runner.jl:71`); the
  marks and the whitener are chosen only after the fit (`GOFLMM_PROJECTION`, `GOFLMM_WHITENING`, suffixes `R`, `S`);
  `paper_corrected` is the statistics-corrected revalidation of `paper` (`revalidation_summary.toml`: configuration
  "paper", 1 120 000 replicates checked). Verified on the summaries: replicate counts and singular shares agree in all
  224 (design, hypothesis, n) cells; the F rates of `paper_corrected` and `paperR` (F_C in both, F independent of the
  marks) agree in all 3584 cells; the O-type rates of `paperR` and `paperRS` agree in all 10 496 cells. The `adaptive`
  rule of the 2023 paper (stored in `paperRS`) is now shown as a column of `tables/sim-scales.tex`.

* **Used as stored** (copied to `stored/` with SHA-256 in `stored/SHA256SUMS`): `paperRS`
  (size, power, scale comparison at every n), `remlRS` (REML), `extraARS/lrt_rates.csv` and
  `tables/benchmarkRS` (benchmark), `gaussian_failure/rates.csv` (limits; both references, labelled).
* **Recomputed from summaries** (by `scripts/paper0_displays.jl`): size summaries per design and n,
  power by process, min-p vs single scales; nothing at the level of replicates.
* **New runs** (this folder, base seed 20261116 unless stated):
  1. `paper0_repro` (seed of the ancestor study, 20260925): the H0 cells of all five designs at
     n = 250 and 500, 5000 replicates, to show that the vendored code reproduces the stored paperRS
     rates, and to obtain sizes among singular and nonsingular fits for R marks and the symmetric
     whitener (the stored `extraA/singular_size.csv` is P marks / F_C only).
  2. `paper0_fixed` and `paper0_fixed_reml`: a crossed design in which the number of items stays at
     10 while n grows (the stored `finite` design keeps 5 centres but is nested and intercept-only at
     that level).
  3. Radon application with R marks and the symmetric whitener (stored run used F_C). Replaced on 17 Nov 2026 by
     the lexical decision application (section "Application data" below); the radon results and displays are kept
     but are input nowhere in the manuscript.
* **Overlap with paper 1.** Paper 1 shows the exact tests on the first 1000 replicates of the same
  seeds (designs, n = 250/1000/4000), the same constructed failure cases (its Figure
  `exact-calibration`, Table S-gaussian-failure) and the benchmark with exact F/O columns but the
  same Wald and slope-LRT columns (computed on the same replicates). Paper 0 reports the Gaussian
  reference only; the limits display and the named-test columns coincide with paper 1 and say so.

## Third pass (17 Nov 2026): normalised projected marks

The author's decision of 17 Nov 2026: the primary marks of every projected (O-type) process are `R y / σ̃`,
`σ̃ = ‖R y‖ / √r`, `r = rank R = n − rank[X, Z]`, instead of `R y / σ̂`; the secondary processes (simulated
Gaussian construction) and `F` are unchanged. Every observed O-type statistic is the old one divided by the radial
factor `d = ‖R y‖ / (σ̂ √r)`. Implemented as the option `GOFLMM_OSCALE=norm` of the vendored copy (default `sigma`
= the old test; `GOFLMM/VENDORED.md`); result folders carry the suffix `N`.

* **Reruns (new, `data/exp_pro/*RSN`)**, same configurations and seeds as the stored sets, so the same data sets and
  secondary draws: `paperRSN` (configuration `paper`, base seed 20260925), `remlRSN` (`reml`), `paper0_fixedRSN`
  and `paper0_fixed_remlRSN` (base seed 20261116). Cheap cells (n ≤ 2000; REML and the 10-item design n ≤ 1000)
  were run with every process (F with the symmetric root), the others O-only (F statistics skipped, Cholesky-type
  whitener, which the projected processes do not depend on), because the symmetric root dominates the cost of the
  five-centre, three-level and 10-item designs at large n (`data/exp_pro/paper0_norm_check/timing_split.csv`).
  Every replicate also records the p-values of the old normalisation (column `p_sigma`), recomputed on the same
  statistics; their rates (`rejection_rates_sigma.csv`) are compared cell by cell with the stored sets
  (`reference_check.txt`), and the paired differences new − old are in `paired_diff.csv`.
* **F in the displays** comes from the stored sets (`paperRS`, `remlRS`, `paper0_fixedRS`, `paper0_fixed_remlRS`):
  F does not involve the projected marks; the reruns reproduce it exactly where they computed it.
* **Benchmark** (`extraARS/lrt_rates.csv`): produced by `simulations1` `scripts/extraA.jl lrt` (`extraA_lib.jl`,
  `run_comparator_job`): the paper's tests on replicates 1–2000 of the paper configuration's seeds (nested and
  crossed, H0, x₁², slope 1, slope 2; n = 250, 1000, 4000, 16 000), the model refitted from a formula. Its O-type
  columns are taken from replicates 1–2000 of `paperRSN` (`bench_rates.csv`): with the old marks those replicates
  reproduce the stored O-type and F columns exactly in all 32 cells (`bench_check.txt`), so the formula refit of the
  benchmark and the paper's fit agree; LRT and RESET columns stay stored.
* **Constructed null cases** (`gaussian_failure/rates.csv`): rerun by `scripts/paper0_norm_gfail.jl` (port of the
  ancestor's script) into `data/exp_pro/paper0_norm_gfail/`; old G and E reproduce the stored file in 28 of 28 cells.
* **Checks**: in every rerun cell with the stored replicate count the old-normalisation rates equal the stored ones
  (`paperRSN` 7424/7424, `remlRSN` 4096/4096, `paper0_fixedRSN` 944/944, `paper0_fixed_remlRSN` 224/224), F identical
  in all 2048 cells where it was recomputed; the option off reproduces 640/640 `paperRS` cells
  (`paper0_repro_sigmaRS`).
* **Replicates** (O-type): H0 as stored (5000 ML, 1000 REML; 10-item design as in the second pass); alternatives
  5000 at n ≤ 4000, 2000 at 8000 and 16 000, 2000–3000 at 32 000 (only those shown in a display); REML as stored.
  Cells in no display were not rerun (`RESULTS_FOR_TEXT.md`, third pass).
* **Not rerun**: `paper_corrected` (P marks) and `paperR` (F_C) — `tables/sim-marks.tex` keeps the old
  normalisation in both columns and says so; `tables/sim-whitener.tex` concerns F only; the radon application.

## Application data (17 Nov 2026): lexical decision, not from the ancestor study

The application of paper 0 (Section 6, S7.5) uses new data, not a stored result of `simulations1`; the full record
is `APPLICATION.md` (screening of candidate data sets, choice, provenance and licence, models, checks, displays).

* **Raw data** (`data/exp_raw/languageR/`): `languageR_1.6.tar.gz` downloaded from
  `https://cran.r-project.org/src/contrib/languageR_1.6.tar.gz` on 2026-11-17 08:22 UTC (SHA-256
  `37e3e283…3640f974`; MD5 equal to CRAN's PACKAGES entry), and the data sets `lexdec.csv` (1659 × 28, SHA-256
  `fa43e8aa…6444056e`) and `beginningReaders.csv` (7923 × 13, the runner-up, screened and not chosen) exported from
  the tarball's `.rda` files with base R 4.5.1. `SOURCE.txt` holds the full checksums and the export command. Licence
  GPL (≥ 2) for code and data, so the files are redistributed with that notice.
* **Origin** (package help page): "Data collected with Jen Hay, University of Canterbury, Christchurch, New Zealand,
  2004"; mixed-model analysis in Baayen (2008), Section 7.1, whose model sequence the paper tests.
* **Scripts** (`scripts/`): `paper0_app_common.jl` (loader `load_app`, exact projection, df = rank(R B), p-value
  rules, LRT mixtures), `paper0_app_screen.jl` (screening sets br1–br5, lex1–lex3), `paper0_app_main.jl` (final fits
  and tests with the normalised marks, LRTs, Box–Cox profile, paths; writes `app_check.txt`), `paper0_app_vhat.jl`
  (secondary variances v̂ of Algorithm 1), `paper0_app_displays.jl` (displays). R screening scripts with their output
  in `data/exp_pro/paper0_app/screen_*.{R,txt}` (lme4 1.1.37).
* **Outputs** (`data/exp_pro/paper0_app/`): `app_{descriptives,fits,tests,df,lrt,boxcox,paths}.csv`, `app_vhat.csv`,
  `app_vhat_check.csv`, `app_check.txt`, `app_display_numbers.txt`, `screen_{br1..br5,lex1..lex3}_{fits,tests,df,lrt}.csv`;
  logs `logs/paper0_app_{main,screen,vhat}.log`.
* **Displays** (paper0/): `tables/app-lexdec.tex`, `app-lexdec-sensitivity.tex`, `app-lexdec-full.tex`,
  `app-lexdec-vhat.tex`, `figures/app-lexdec-paths.pdf`.

## Fourth pass (17 Nov 2026): O_∅

New runs only (nothing stored is replaced): the process O_∅ (projected marks ordered by Xβ̂; column `O0`) on the
seeds of `paperRSN`, `paper0_fixedRSN`, `remlRSN`, `paper0_fixed_remlRSN` — H0 at every n (ML 5000, REML 1000), the
fixed-part alternatives of the displays (5000 at n ≤ 4000, 2000 above) — and the extra alternative x₁x₂ (every process,
5000, other data sets). Summaries in `data/exp_pro/paper0_oempty/` (O_∅ paired with O, O_l, F per replicate;
`check.txt`: O_∅ of the O_∅-only runs = O_∅ of the pilot in 896 000 of 896 000 p-values). Pilot (1000 replicates; H0
3000) in `data/exp_pro/paper0_oempty_pilot/`.

## Fifth pass (17 Nov 2026, late): review computations

New results only, in `data/exp_pro/paper0_review/`: lexdec parametric bootstrap under the fitted D1, D3, I3 with four
error schemes (`boot_rates.csv`), joint min-p and exact-draw p-values for every lexdec fit (`lexdec_joint_exact.csv`),
the joint rule's null size on the crossed and three-level designs (`joint_null_rates.csv`, paperRSN seeds), RESET and the
targeted LRT for x₁x₂ (`x1x2_reset_rates.csv`, the x₁x₂ data sets), the 2023 procedure in the one-level design
(`lmm2023_rates.csv`, raw `data/sims/paper0_lmm2023`, paperRSN seeds), residual heteroscedasticity along Xβ̂
(`lexdec_resid_deciles.csv`), the paths of F and O_∅ of D3 with pointwise bands of the secondary paths
(`lexdec_paths_F_O0.csv`, `lexdec_paths_check.txt`; figure `figures/app-lexdec-paths-F-O0.pdf`). Labels: the data files keep S1–S3 for the −1000/RT models (I1–I3 in the displays).

## Seventh pass (18 Nov 2026): null rates with non-Gaussian errors

New runs only (nothing stored is replaced): H0 of the one-level, crossed and five-centre designs at n = 250, 1000, 4000,
replicates 1–2000 of the seeds of `paperRSN` (configuration `paper`, base seed 20260925), every process (F with the
symmetric root, O, O_l, O_∅), with the errors of the data Gaussian (the control: the same replicates as `paperRSN` /
`paper0_oemptyRSN`, whose p-values it reproduces), t₅/√(5/3), (χ²₄ − 4)/√8 or Gaussian with standard deviation
0.75 + 0.25 (x₁ + x₂) (`GOFLMM.ERROR_LAW`, runner field `errorlaw`); Gaussian random effects. Conditional extension:
n = 16 000, replicates 1–1000, for the one-level and five-centre designs with unequal variances. Raw chunks
`data/sims/paper0_nongauss_<law>RSN` (git-ignored); summaries in `data/exp_pro/paper0_nongauss/` (`rates.csv`,
`cells.csv`, `failures.csv`, `control_check.{txt,csv}`, `moments.csv`, `paired_hetero.csv`, `summary.txt`,
`timing*.csv`, `mechanism.csv`); display `tables/sim-nongauss.tex` (`scripts/paper0_nongauss_table.jl`). The stored
ancestor summary `extraARS/robust_rates.csv` (non-Gaussian errors, paper 2) was not read or used.

## Eighth pass (18 Nov 2026): displays without F (TEST version)

Decision of the author (18 Nov 2026): paper 0 has the projected processes only; the whitened fixed-part process `F` moves
to another manuscript. Consequences for this inventory (nothing stored or run earlier was deleted or changed):

* **No longer read by any display**: every `F` row of the stored sets (`stored/data/exp_pro/paperRS`, `remlRS`) and of the
  new runs (`data/exp_pro/paper0_fixedRS`, `paper0_fixed_remlRS`, `paper0_reproRS`, the `F` rows of the `*RSN` reruns, of
  `paper0_oempty/{paired,rates_x1x2}.csv`, of `paper0_nongauss/rates.csv`, of `paper0_app/app_tests.csv`, of
  `paper0_review/lexdec_paths_F_O0.csv`), the `F` columns of `extraARS/lrt_rates.csv` (its LRT and RESET columns are still
  used), and the whole set `stored/data/exp_pro/paperR` (F_C; it served `tables/sim-whitener.tex` and an identity check).
* **Still used as stored**: `paperRS` and `paper_corrected` (O and the factor processes with the marks divided by σ̂:
  `tables/sim-marks.tex`), `extraARS/lrt_rates.csv` (LRT, RESET, replicate counts and singular shares of the benchmark),
  `gaussian_failure/rates.csv` (through its rerun `paper0_norm_gfail`).
* **New run** `data/sims/paper0_oempty_benchRSN` (raw chunks, git-ignored): O_∅ alone under slope 1 and slope 2 omitted,
  nested and crossed designs, n = 250, 1000, 4000, 16 000, replicates 1–2000 of the seeds of `paper` (base 20260925), ML,
  B = 999; summaries `data/exp_pro/paper0_oempty/{bench_O0,rates_O0_bench}.csv`, checks `bench_O0_check.txt`.
  `data/exp_pro/paper0_oempty/rates_O0_by_singular.csv` is a new summary of the fourth-pass raw chunks
  (`data/sims/paper0_oemptyRSN`, H0, n = 250 and 500).
