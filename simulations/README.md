# Simulations and data application of paper 0

Simulation evidence and the data application of *Residual-process goodness-of-fit tests for linear
mixed models with several levels of random effects* (paper 0, cite key `multilevelpaper`). The folder is
self-contained: the vendored test package, the pinned environment, the scripts that were run, the stored
summaries of the ancestor study that the displays use (with provenance), the summaries of the new runs,
the raw application data with their provenance, and the generators of every display (`scripts/paper0_displays.jl`
for the simulations, `scripts/paper0_app_displays.jl` for the application).

The application (Section 6 and S7.5 of the paper, since 17 Nov 2026) uses the lexical decision data `lexdec` of the R
package languageR 1.6 (Baayen 2008, Section 7.1): 21 subjects crossed with 79 words, n = 1659. It replaced the radon
application of the earlier passes; the radon scripts, results and displays are kept below but are input nowhere in the
manuscript. `APPLICATION.md` is the detailed record of the application (screening of candidate data sets, choice,
provenance and licence, models, checks, every display and number); the section "Application" below summarises it.

Reference in every display: the **simulated Gaussian construction** of the secondary processes defined in
the paper (`B = 999`), marks with `R = I − [X, Z][X, Z]⁺`, symmetric-root whitener of `F`. Since the third pass
(17 Nov 2026) the primary marks of every projected (O-type) process are **normalised**, `R y / σ̃` with
`σ̃ = ‖R y‖ / √r`, `r = rank R` (option `GOFLMM_OSCALE=norm`, below); the secondary processes and `F` are unchanged.
Exceptions, labelled in the displays: panel (b) of `tables/sim-limits.tex` also shows the exact rotation test of the
companion paper (`exactpaper`); `tables/sim-marks.tex` (R against P marks) keeps the old marks divided by `σ̂` in both
columns; the radon displays (not in the manuscript) are those of the second pass. The application displays
(`tables/app-lexdec*.tex`, `figures/app-lexdec-paths.pdf`) use the same reference with the normalised marks.

**Since the eighth pass (18 Nov 2026, TEST version) no display contains the whitened fixed-part process `F`:** the
paper has the projected processes only, and the fixed part is tested by `O_∅` (code label `O0`: the normalised projected
marks ordered by `Xβ̂`), a regular process of every display where its rates exist. The runs, summaries and stored
files that contain `F` are kept as they were (nothing was deleted); the generators no longer read `F` rows. What is said
about `F`, the whitener and `F_C` in the sections of the earlier passes below is the record of those passes. See
"Eighth pass" at the end.

## Contents

| path | content |
|---|---|
| `GOFLMM/`, `src/`, `Project.toml`, `Manifest.toml` | the package and the simulation project, exported by `git archive` from `simulations1` commit 7a1a405 (Julia 1.12.7, Manifest pinned). Changes made here: `src/scenarios.jl` adds the design `:crossfix` (seed id 9), `src/configs.jl` adds the configurations `paper0_repro`, `paper0_fixed`, `paper0_fixed_h0`, `paper0_fixed_reml`. Third pass (17 Nov 2026): `GOFLMM/src/oscale.jl` and two one-line hooks in `GOFLMM/src/pipeline.jl` (`GOFLMM/VENDORED.md`); `src/GOFLMMSimulations.jl` (`GOFLMM_OSCALE`, suffix `N`), `src/configs.jl` (field `oscale`), `src/runner.jl` (columns `d`, `r`, `p_sigma`, `c_sel_sigma`; field `fprocess`; `run_jobs`), `src/analysis.jl` (`collect_pvalues(…; designs)`). |
| `INVENTORY.md` | the stored results of the ancestor study, their references, marks, whiteners and dates, and what paper 0 uses |
| `stored/` | the stored summaries used (copied from `simulations1@7a1a405` at their original relative paths; `stored/SHA256SUMS`); the second pass added `paper_corrected/` (P marks) and `paperR/` (F_C) |
| `data/exp_raw/languageR/` | the application data: `languageR_1.6.tar.gz` (CRAN source, GPL ≥ 2) and the exported `lexdec.csv` and `beginningReaders.csv` (the runner-up data set); `SOURCE.txt` gives the URL, the download time (2026-11-17 08:22 UTC), the SHA-256 of the tarball and the CSVs, the MD5 (equal to CRAN's PACKAGES entry) and the export command (base R 4.5.1) |
| `data/exp_pro/paper0_app/` | application results: `app_{descriptives,fits,tests,df,lrt,boxcox,paths}.csv`, `app_vhat.csv`, `app_vhat_check.csv`, `app_check.txt`, `app_display_numbers.txt`; the screening of candidate data sets `screen_{br1..br5,lex1..lex3}_{fits,tests,df,lrt}.csv` and the R screening scripts with their output `screen_{candidates,diag_br,diag_het}.{R,txt}` (lme4 1.1.37) |
| `APPLICATION.md` | the detailed record of the application (screening, choice, provenance and licence, bibliography checks, models, rebuild, checks, displays, numbers) |
| `data/exp_raw/radon/srrs2.dat` | the EPA radon survey file used by the ancestor study and by the former radon application (SHA-256 in `SHA256`; source URL in `src/application.jl`) |
| `data/exp_raw/radon_cty/cty.dat` | county uranium (Uppm) by state and county FIPS, the companion file of `srrs2.dat` (Gelman and Hill 2007), fetched for the second evidence pass on 16 Nov 2026, 19:44 UTC, from `https://raw.githubusercontent.com/pymc-devs/pymc-examples/main/examples/data/cty.dat` (the location of `srrs2.dat`); SHA-256 `5aa648547b9b565d77b9f55defd2f292520441cc6df7a27206802006dade7b63` (`SHA256`, `SOURCE.txt`); data only |
| `data/exp_pro/paper0_reproRS/` | new: reproduction of stored H0 cells, sizes among singular / nonsingular fits |
| `data/exp_pro/paper0_fixedRS/`, `paper0_fixed_remlRS/` | new: crossed design with a fixed number (10) of items |
| `data/exp_pro/paper0_radon/` | former application (not in the manuscript since 17 Nov 2026): radon (ML and REML), with the check against the stored ancestor run; second pass (`radon_descriptives.csv`, `radon2_{fits,tests,process_df}.csv`, `radon_paths.csv`, `radon2_check.txt`): descriptives, radial factor, process dimensions, sensitivity without the point mass, corrected county key, county-level log uranium, paths for the process figure |
| `scripts/` | `run_simulations.jl` (runs a configuration), `paper0_summarise.jl` (raw chunks → CSV), `paper0_radon.jl` (application), `paper0_radon2.jl` (application, second pass), `paper0_displays.jl` (every table and figure), `application.jl` (ancestor's application script; its loader and models are used), `check_vendored.jl` (ancestor's regression check, not run here: its reference replicates are P-mark results); third pass: `paper0_norm_runs.jl` (the reruns, in phases of priority), `paper0_norm_check.jl` (checks of the option), `paper0_norm_timing.jl` (cost split F / O-type), `paper0_norm_gfail.jl` (constructed null cases, port of the ancestor's `gaussian_failure.jl`); application: `paper0_app_common.jl` (shared code: loader, exact projection from a thin SVD of `[X, Z]`, df = rank(R B), the p-value rules copied from `GOFLMM/src/gof.jl`, LRT mixtures, `test_fit`), `paper0_app_screen.jl` (screening of the candidate model sets), `paper0_app_main.jl` (fits, tests, LRTs, Box–Cox profile, paths), `paper0_app_vhat.jl` (the secondary variances v̂ of Algorithm 1), `paper0_app_displays.jl` (every `tables/app-*.tex` and `figures/app-lexdec-paths.pdf`) |
| `data/exp_pro/{paperRSN,remlRSN,paper0_fixedRSN,paper0_fixed_remlRSN}/` | third pass: the reruns with normalised projected marks (rates, rates of the old normalisation on the same replicates, paired differences, radial factor, checks against the stored runs; see below) |
| `data/exp_pro/paper0_repro_sigmaRS/`, `paper0_norm_check/`, `paper0_norm_gfail/` | third pass: the option off reproduces the stored cells; the checks of the option and the timing split; the constructed null cases of `sim-limits.tex` (b) |
| `logs/` | logs of the new runs |
| `results/display_numbers.txt` | summary numbers written by the generator |
| `RESULTS_FOR_TEXT.md` | what each display shows, captions, every number the text may quote, gaps |

Raw per-chunk results (`data/sims/`) are not kept (git-ignored), as in the ancestor study.

## Rebuild

```sh
cd paper0/simulations
julia +1.12 --project=. -e 'using Pkg; Pkg.instantiate()'
julia +1.12 --project=. scripts/paper0_displays.jl          # every tables/sim-*.tex and figures/sim-*.pdf, from the CSV files; ~1 min
julia +1.12 --project=. scripts/paper0_app_displays.jl      # every tables/app-*.tex and figures/app-lexdec-paths.pdf; 40 s
```

Both generators are run by `make figures` in `paper0/`. They read only the CSV files; no simulation or model fit
is run.

The new runs (all with `export GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric`; finished chunks are
skipped, so an interrupted run resumes):

```sh
julia +1.12 --project=. scripts/run_simulations.jl paper0_repro        # 8 workers x 1 thread, 0.07 h
julia +1.12 --project=. scripts/paper0_summarise.jl paper0_repro       # also writes repro_check.{csv,txt}
julia +1.12 --project=. scripts/run_simulations.jl paper0_fixed ns=250,1000,4000 workers=8 threads=1          # 0.15 h
julia +1.12 --project=. scripts/run_simulations.jl paper0_fixed ns=16000 reps=400 workers=8 threads=1          # 0.52 h
julia +1.12 --project=. scripts/run_simulations.jl paper0_fixed_h0 ns=8000,16000 reps=2000 workers=8 threads=1 # 0.70 h (H0 only, same folder)
julia +1.12 --project=. scripts/paper0_summarise.jl paper0_fixed
julia +1.12 --project=. scripts/run_simulations.jl paper0_fixed_reml ns=250,1000,4000 workers=8 threads=1     # 0.03 h
julia +1.12 --project=. scripts/run_simulations.jl paper0_fixed_reml ns=16000 reps=400 workers=8 threads=1     # 0.16 h
julia +1.12 --project=. scripts/paper0_summarise.jl paper0_fixed_reml
julia +1.12 -t 8 --project=. scripts/paper0_radon.jl                                                          # 1 min
julia +1.12 -t 8 --project=. scripts/paper0_radon2.jl                                                         # 2 min (second pass; reads data/exp_raw/radon_cty/cty.dat)
```

The grid of the crossed design with 10 items is therefore: H0 at n = 250, 1000, 4000, 8000, 16 000
with 2000 replicates; x₁², subject slope and item slope omitted at n = 250, 1000, 4000 (2000
replicates) and 16 000 (400 replicates); REML under H0 at n = 250, 1000, 4000 (1000) and 16 000 (400).
At n = 16 000 one replicate costs about 5 s (the symmetric root of the 10-item crossed covariance),
which is why the grid is reduced there.

Seeds: the seed of replicate `r` of design `d` at size `n` is `((base·100 + id(d))·10⁸ + n)·10⁶ + r`
(`src/runner.jl`); `paper0_repro` uses the ancestor's base seed 20260925 (so it redraws the stored
study's data sets), `paper0_fixed` and `paper0_fixed_reml` the new base seed 20261116 with design id 9.
The radon tests use `Random.seed!(1)` before each model's test (as in the ancestor's application); the
paths of the process figure are those of this test (B = 999, seed 1), the primary path and secondary paths 1–50.

## Which file builds which display

| display | built from |
|---|---|
| `tables/sim-size.tex`, `sim-size-full.tex`, `figures/sim-size.pdf` | O, O_l: `data/exp_pro/paperRSN/rejection_rates.csv` (normalised marks); O_∅: `data/exp_pro/paper0_oempty/rates_O0.csv`; the figure also `data/exp_pro/paper0_fixedRSN/rejection_rates.csv` |
| `tables/sim-size-reml.tex` | O, O_l: `data/exp_pro/{remlRSN,paper0_fixed_remlRSN}/rejection_rates.csv`; O_∅: `paper0_oempty/rates_O0.csv` (fit REML) |
| `tables/sim-fixed-levels.tex` | O, O_l: `data/exp_pro/{paperRSN,paper0_fixedRSN}/rejection_rates.csv`; O_∅: `paper0_oempty/rates_O0.csv` |
| `tables/sim-power.tex`, `sim-power-ks.tex`, `figures/sim-power.pdf` | O, O_l: `data/exp_pro/paperRSN/rejection_rates.csv`; O_∅ (alternatives that omit x₁²): `paper0_oempty/rates_O0.csv` |
| `tables/sim-power-reml.tex` | `data/exp_pro/remlRSN/rejection_rates.csv` (O, O_l; O_∅ was run under REML for H0 only) |
| `tables/sim-scales.tex` | O, O_l: `data/exp_pro/paperRSN/rejection_rates.csv` (including the `adaptive` rule of the 2023 paper); O_∅ (target process when x₁² is omitted): `paper0_oempty/rates_O0.csv` |
| `tables/sim-benchmark.tex`, `figures/sim-benchmark.pdf` | LRT, RESET: `stored/data/exp_pro/extraARS/lrt_rates.csv` (only these two columns); O, O_1, O_2: `data/exp_pro/paperRSN/bench_rates.csv` (replicates 1–2000 of the rerun = the benchmark's data sets; `bench_check.txt`); O_∅ on the same replicates: `data/exp_pro/paper0_oempty/bench_O0.csv` (`bench_O0_check.txt`) |
| `tables/sim-limits.tex` | (a) O: `data/exp_pro/paperRSN/rejection_rates_by_singular.csv`, O_∅: `data/exp_pro/paper0_oempty/rates_O0_by_singular.csv`; (b) `data/exp_pro/paper0_norm_gfail/rates.csv` (normalised G, old G = stored, E) |
| `tables/sim-marks.tex` | old marks (divided by σ̂) in both columns: `stored/data/exp_pro/paper_corrected/rejection_rates.csv` (P marks), `stored/.../paperRS/rejection_rates.csv` (R marks); O and the factor processes only |
| `tables/sim-size-maxdev.tex` | O, O_l: `data/exp_pro/{paperRSN,remlRSN,paper0_fixedRSN,paper0_fixed_remlRSN}/rejection_rates.csv`; O_∅: `paper0_oempty/rates_O0.csv` |
| `tables/sim-norm-compare.tex` (third pass) | `data/exp_pro/{paperRSN,remlRSN,paper0_fixedRSN,paper0_fixed_remlRSN}/paired_diff.csv` (O and the factor processes) |
| `tables/sim-norm-d.tex` (third pass) | `data/exp_pro/{paperRSN,paper0_fixedRSN}/d_summary.csv` |
| `tables/sim-oempty.tex` (fourth pass) | `data/exp_pro/paper0_oempty/{rates_O0,paired,rates_x1x2}.csv`; O, O_l as in the other displays |
| `tables/sim-nongauss.tex` (`scripts/paper0_nongauss_table.jl`) | `data/exp_pro/paper0_nongauss/rates.csv` (rows of O, O_1, O_2, O_∅); its numbers in `paper0_nongauss/table_numbers.txt` |
| `tables/app-lexdec.tex`, `app-lexdec-sensitivity.tex`, `app-lexdec-full.tex`, `app-lexdec-vhat.tex`, `app-lexdec-exact.tex`, `figures/app-lexdec-paths.pdf`, `figures/app-lexdec-path-O0.pdf` (all by `scripts/paper0_app_displays.jl`, which also writes `app_display_numbers.txt`) | `data/exp_pro/paper0_app/app_{tests,fits,df,lrt,descriptives,boxcox,paths,vhat,vhat_check}.csv` (rows of O, O_subj, O_word); O_∅: `data/exp_pro/paper0_oempty/lexdec_O0.csv`, `lexdec_vhat_O0{,_check}.csv`; joint and exact-draw p-values: `data/exp_pro/paper0_review/lexdec_joint_exact.csv`; the O_∅ path: `data/exp_pro/paper0_review/lexdec_paths_F_O0.csv` (rows of O_∅); `APPLICATION.md` §8 says what each display shows |
| `results/figure_values.csv` | the plotted values of `figures/sim-{size,power,benchmark}.pdf` (figure, panel, series, n, rate), written by `scripts/paper0_displays.jl` |

Not written any more (eighth pass): `tables/sim-whitener.tex`, `figures/app-lexdec-paths-F-O0.pdf`. Not in the manuscript since
17 Nov 2026 (former radon application; files of the second pass): `tables/sim-application-radon.tex`, `sim-radon-radial.tex`,
`sim-radon-sensitivity.tex`, `figures/sim-radon-paths*.pdf`, built from `data/exp_pro/paper0_radon/`.

## Application (17 Nov 2026; details in `APPLICATION.md`)

**Data.** `lexdec` of languageR 1.6 (CRAN source tarball and exported CSV in `data/exp_raw/languageR/`, provenance and
checksums in `SOURCE.txt`; GPL ≥ 2, so redistribution with the notice is allowed). Origin (package help page): data
collected with Jen Hay, University of Canterbury, Christchurch, 2004; mixed-model analysis in Baayen (2008), Section 7.1.

**Models.** Fixed part of the source, `1 + Correct + trial + PrevType * meanWeight + freq + NativeLanguage * len`
(covariates rescaled, factors effects-coded: a reparametrisation), with the random parts D1 `(1|Word) + (1|Subject)`,
D2 `(1|Word) + (1 + trial|Subject)`, D3 `(1|Word) + (1 + trial + len|Subject)`, D4 (sensitivity) adds a by-word slope
of native language; responses log RT (D1–D3) and −1000/RT (S1–S3). Processes F, O, O_subj, O_word.

**Reference.** Simulated Gaussian construction, B = 999, `Random.seed!(1)` before the test of every model, R marks
normalised by σ̃ = ‖Ry‖/√r (`GOFLMM_OSCALE=norm`, with r from a thin SVD passed as `GOFLMM.O_RANK`), symmetric
whitener of F; ML fits (MixedModels.jl 5.9), REML as a check.

**Rebuild** (Apple M2 Ultra, at most 4 threads; about 0.5 h of wall time for the whole task including development):

```sh
GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm VECLIB_MAXIMUM_THREADS=4 \
  julia +1.12 -t 4 --project=. scripts/paper0_app_main.jl            # 90 s; log logs/paper0_app_main.log
GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm VECLIB_MAXIMUM_THREADS=4 \
  julia +1.12 -t 4 --project=. scripts/paper0_app_vhat.jl            # 1 min, after main; log logs/paper0_app_vhat.log
julia +1.12 --project=. scripts/paper0_app_displays.jl               # 40 s
GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric VECLIB_MAXIMUM_THREADS=4 \
  julia +1.12 -t 4 --project=. scripts/paper0_app_screen.jl br1 br2 br3 br4 br5 lex1 lex2 lex3   # 2.4 min, screening
```

**Checks** (`data/exp_pro/paper0_app/app_check.txt`, `app_fits.csv`): every p-value recomputed from the package's
statistics with the copied rules agrees exactly; on D3 the old normalisation with the same seed gives identical F and
secondary O-type statistics and observed O-type statistics equal to old/d̂ (relative 1.1e−12); the package's projection
is exact for these data (largest relative leak 3.3e−13; package rank = exact r in 11 of 11 fits); d̂ lies in
0.9997–1.0014 and no p-value changes by more than 0.004 between the normalisations.

## Second evidence pass (16 Nov 2026)

New script `scripts/paper0_radon2.jl` (2 min with 8 threads; log `logs/paper0_radon2.log`) and new sections of
`scripts/paper0_displays.jl` (log `logs/paper0_displays.log`). No simulation was run; the R-against-P, whitener,
scale-rule and maximum-deviation displays are built from stored summaries. The diagnostic of degenerate
processes (`process_dims` in `paper0_radon2.jl`) computes `df = rank(R B)` with the exact `R` (thin SVD of the dense
`[X, Z]`) for the block indicators `B` of every O-type ordering; it found that in the radon models with a floor
slope the O-type processes vanish identically (see `RESULTS_FOR_TEXT.md`, "Second evidence pass"), and that the
package's projection (`LMM_P1`) does not annihilate `col(Z)` exactly when `Z` is column-rank deficient within a
factor (here 81 counties in which every house has the same floor), so that it returns nonzero paths there.
The package was not changed.

## Companion degeneracy check (16 Nov 2026, coordinator request)

`scripts/companion_df.jl` (7 min, 8 threads; log `logs/companion_df.log`; output
`data/exp_pro/companion_df/companion_df.csv`): for every model reported with O-type processes in papers 1–3
(kb07 and the few-profile factorial of paper 1; egsingle and mrk17 of paper 2; paper 3 has none) and the radon
models, the tie blocks of every O-type ordering and df = rank(R B), computed directly and by the block-centring
formula (they agree), and the exactness of the package's projection (`pkg_rel`). Read-only use of the companions'
formulas; nothing outside this folder was changed.

## Third pass (17 Nov 2026): normalised projected marks

**Option.** `GOFLMM_OSCALE=sigma` (default: the old test, every earlier result) or `norm`: the primary marks of every
O-type process are `R y / σ̃`, `σ̃ = ‖R y‖ / √r`, `r = rank R` (`GOFLMM/src/oscale.jl`, one-line hook in
`GOFLMM/src/pipeline.jl`; `GOFLMM/VENDORED.md`). Read by `src/GOFLMMSimulations.jl` like `GOFLMM_PROJECTION` (sets
`GOFLMM.O_SCALE`); result folders get the suffix `N` (`RSN`). In a script: `GOFLMM.O_SCALE[] = :norm` before `gof(…)`;
`GOFLMM.o_rank(lmm)` is r (pivoted-Cholesky ranks, relative tolerance 1e-10; `GOFLMM.O_RANK[] = r` overrides it),
`GOFLMM.o_radial_factor(g)` is `d = ‖R y‖/(σ̂ √r)` (observed O-type statistics = old/d). Every replicate of a run now
records `d`, `r`, and under `norm` the p-values of the old normalisation on the same statistics (`p_sigma`,
`c_sel_sigma`). A configuration field `fprocess = false` skips the statistics of F (`GOFLMM.SKIP_F`, second one-line
hook; O-only jobs, run with the Cholesky-type whitener since the projected processes do not depend on it).

**Rebuild** (all with `export GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric`):

```sh
julia +1.12 --project=. scripts/paper0_norm_check.jl                                  # checks of the option, 4 min
julia +1.12 -t 1 --project=. scripts/paper0_norm_timing.jl                            # cost split F / O-type, 10 min (1 thread)
julia +1.12 --project=. scripts/run_simulations.jl paper0_repro name=paper0_repro_sigma workers=8 threads=1   # option off, 0.08 h
julia +1.12 --project=. scripts/paper0_summarise.jl paper0_repro name=paper0_repro_sigma                      # 640/640 cells = stored
julia +1.12 --project=. scripts/paper0_norm_gfail.jl                                  # constructed null cases, 3 min
GOFLMM_OSCALE=norm julia +1.12 --project=. scripts/paper0_norm_runs.jl workers=12     # the reruns, phases 1-7 (stopped in phase 6)
for c in paper reml paper0_fixed paper0_fixed_reml; do GOFLMM_OSCALE=norm julia +1.12 --project=. scripts/paper0_summarise.jl $c; done   # 8 min
julia +1.12 --project=. scripts/paper0_displays.jl                                    # every display, 1 min
```

`paper0_norm_runs.jl` runs, in order of priority and in blocks of 1000 replicates: (1) H0 of the paper configuration,
every design and n, 5000 replicates; (2) the alternatives of `figures/sim-power.pdf` (n ≤ 4000: 5000; 8000, 16 000:
2000; 32 000: 500); (3) REML (1000); (4) the five-centre alternatives and the 10-item design (grid of the second pass);
(5) the other alternatives of the power tables (n = 1000, 4000: 5000; 16 000: 2000); (6) top-ups (reached: the
alternatives at n = 32 000 to 2000–3000); (7) cells shown in no display (not reached). Cheap cells (n ≤ 2000; REML and
10-item design n ≤ 1000) ran every process with the symmetric root; the others O-only, because the symmetric root
dominates at large n (one replicate at n = 32 000, one thread alone: three-level 91–103 s of which the root 85–92 s;
five centres 4.3 s, root 1.7–2.5 s; 10-item design at 16 000 5.8 s, root 4.4–5.0 s; one level, nested, crossed
1.8–2.4 s with F ≈ 25%; `data/exp_pro/paper0_norm_check/timing_split.csv`). The displays take F from the stored runs.

**Computing** (Apple M2 Ultra, shared with another worker): reruns 17 Nov 2026 09:41–18:06 with 12 single-thread
workers (9098 jobs, 99 worker-hours; with 12 workers a chunk took about 1.45 times its single-process time), plus
about 0.35 h of checks, timing, the option-off reproduction and the constructed cases, and 10 min of summaries and
displays. Raw chunks (12 GB, `data/sims/`, git-ignored) are not kept in the repository.

**Outputs** per rerun folder `data/exp_pro/<config>RSN/`: `rejection_rates.csv` (normalised marks; F only in the cheap
cells), `rejection_rates_sigma.csv` (old marks, same replicates), `paired_diff.csv`, `d_summary.csv`,
`rejection_rates_by_singular.csv`, `reference_check.{txt,csv}` (against the stored run), `timings.csv`,
`selected_scales.csv`, `failures.csv` (empty), `provenance.csv`; for `paperRSN` also `bench_rates{,_sigma}.csv` and
`bench_check.txt`.

## O_∅ pilot (17 Nov 2026, evening)

Option `GOFLMM.O_EMPTY` (off by default; runner config field `oempty`; column label `O0`): the normalised projected
marks of O ordered by `Xβ̂` (`GOFLMM/VENDORED.md`). `scripts/paper0_oempty_pilot.jl` (runs into
`data/sims/paper0_oempty_pilot{,_x1x2}RSN`, 12 workers, 0.35 h + 0.2 h for the extended null cells; analysis into
`data/exp_pro/paper0_oempty_pilot/`: `rejection_rates.csv`, `paired_diff.csv`, `regression_check.{txt,csv}`,
`summary.txt`) and `scripts/paper0_oempty_lexdec.jl` (1 min; `lexdec_O0.csv`, `lexdec_check.txt`), both with
`GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm`. Option-off check: `paper0_repro
name=paper0_repro_sigma2` (640/640 stored cells). Pilot only; nothing of it enters a display.

## Fourth pass (17 Nov 2026): O_∅ full run

Options: `GOFLMM.O_EMPTY` (adds O_∅, column `O0`) and `GOFLMM.ONLY_O0` (computes O_∅ alone); runner config fields
`oempty`, `o0only` (`GOFLMM/VENDORED.md`). Rebuild (with `GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm`):

```sh
julia +1.12 --project=. scripts/paper0_oempty_runs.jl workers=12        # 4862 jobs, 2.69 h with 12 workers (19:10-21:52)
julia +1.12 --project=. scripts/paper0_oempty_summarise.jl               # data/exp_pro/paper0_oempty/{rates_O0,paired,rates_x1x2}.csv, check.txt; 2 min
julia +1.12 -t 4 --project=. scripts/paper0_oempty_lexdec.jl             # data/exp_pro/paper0_oempty/lexdec_O0.csv, lexdec_check.txt; 1 min
julia +1.12 --project=. scripts/paper0_displays.jl                       # tables/sim-oempty.tex (new), figures/sim-power.pdf (O_∅ curve)
julia +1.12 --project=. scripts/paper0_app_displays.jl                   # O_∅ column in tables/app-lexdec{,-sensitivity,-full}.tex
```

Runs (`data/sims/`, git-ignored): `paper0_oemptyRSN` and `paper0_oempty_fixRSN` (ML; H0 5000 replicates at every n;
the x₁² and x₁²+slope-1 alternatives of the displays, 5000 at n ≤ 4000, 2000 at n ≥ 8000, 10 items 2000/400),
`paper0_oempty_remlRSN`, `paper0_oempty_fix_remlRSN` (REML H0, 1000/400), all O_∅ only with the seeds of the
third-pass reruns; `paper0_oempty_pilot_x1x2RSN` (x₁x₂, every process, 5000 at n = 1000 and 4000). The summaries pair
every O_∅ cell with O, O_l and F of the reruns' raw chunks on the same replicates. Only `sim-oempty.tex`,
`sim-power.pdf` and the three lexdec tables changed; every other display is byte-identical (figures: creation date only).

## Fifth pass (17 Nov 2026, late): review computations C1–C7

Scripts (all with `GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm`), outputs in `data/exp_pro/paper0_review/`
(`review_numbers.txt` collects the numbers; `RESULTS_FOR_TEXT.md`, "Fifth pass"):

```sh
julia +1.12 -t 1 --project=. scripts/paper0_review_lexdec_boot.jl part=k nparts=12 reps=500   # C1, k = 1..12 in parallel; 4 min -> boot/part_k.csv
julia +1.12 -t 1 --project=. scripts/paper0_review_lexdec_boot.jl part=k nparts=12 reps=500 schemes=4   # C1 scheme (d) decile_c -> boot/part_k_schemes4.csv
julia +1.12 -t 4 --project=. scripts/paper0_review_lexdec_joint.jl                            # C2, C3 on lexdec (4 threads as the application); 3 min
julia +1.12 -t 4 --project=. scripts/paper0_review_lexdec_paths.jl                            # M2(3): F and O_empty paths of D3 with bands (4 threads); 1 min
julia +1.12 -t 1 --project=. scripts/paper0_review_joint_null.jl part=k nparts=4              # C2 null size, replicates 1-1000; then from=1001 to=3000 with 12 parts
julia +1.12 -t 1 --project=. scripts/paper0_review_x1x2_reset.jl part=k nparts=7              # C4; 10 min
julia +1.12 --project=. scripts/paper0_review_lmm2023.jl workers=12                           # C5; 3 min (data/sims/paper0_lmm2023)
julia +1.12 --project=. scripts/paper0_review_lexdec_resid.jl                                 # residual SD/skewness by decile of X b
julia +1.12 --project=. scripts/paper0_review_summarise.jl                                    # boot_rates, joint_null_rates, x1x2_reset_rates, lmm2023_rates, review_numbers.txt
julia +1.12 --project=. scripts/paper0_displays.jl; julia +1.12 --project=. scripts/paper0_app_displays.jl
```

Helpers: `scripts/paper0_review_common.jl` (lexdec models, exact-draw statistics), `scripts/paper0_review_common_min.jl`
(`joint_minp`). Runner: config field `multiplier` (default `:gaussian`). Displays changed: `figures/sim-size.pdf`,
`sim-power.pdf` (footer removed), `tables/app-lexdec{,-sensitivity,-full,-vhat}.tex` and `figures/app-lexdec-paths.pdf`
(I1–I3; column/rows "Joint"), new `tables/app-lexdec-exact.tex`; all others byte-identical. Wall-clock about 25 min of
computing with at most 12 processes.

## Seventh pass (18 Nov 2026): null rates with non-Gaussian errors

Option `GOFLMM.ERROR_LAW` (default `:gauss`, the data as before; runner config field `errorlaw`; `GOFLMM/VENDORED.md`): the
law of the errors of the simulated data, `:t5` (Student t with 5 degrees of freedom divided by √(5/3)), `:chisq4`
((χ²₄ − 4)/√8), `:hetero` (Gaussian with standard deviation 0.75 + 0.25 (x₁ + x₂)); the random effects stay Gaussian.
Rebuild (with `GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm`):

```sh
VECLIB_MAXIMUM_THREADS=1 julia +1.12 -t 1 --project=. scripts/paper0_nongauss_runs.jl timing=5     # cost per replicate and estimated wall time; 1 min
julia +1.12 --project=. scripts/paper0_nongauss_runs.jl workers=12                                 # main grid, 720 jobs, 0.26 h with 12 workers
julia +1.12 --project=. scripts/paper0_nongauss_summarise.jl                                       # data/exp_pro/paper0_nongauss/; 45 s; names the extension cells
julia +1.12 --project=. scripts/paper0_nongauss_runs.jl workers=12 ext=single:hetero,finite:hetero # conditional extension n = 16 000, 40 jobs, 0.10 h
julia +1.12 --project=. scripts/paper0_nongauss_summarise.jl                                       # again, with the extension cells
julia +1.12 --project=. scripts/paper0_nongauss_table.jl                                           # tables/sim-nongauss.tex (not part of paper0_displays.jl)
VECLIB_MAXIMUM_THREADS=1 julia +1.12 -t 1 --project=. scripts/paper0_nongauss_mechanism.jl         # diagnostic, mechanism.csv; 6 min
```

Runs (`data/sims/paper0_nongauss_{gauss,t5,chisq4,hetero}RSN`, git-ignored, 1.3 GB): H0 of the one-level, crossed and
five-centre designs at n = 250, 1000, 4000, replicates 1–2000 of the seeds of the configuration `paper`, every process
(F with the symmetric root, O, O_l, O_∅), ML, B = 999; extension n = 16 000, replicates 1–1000, for the one-level and
five-centre designs with `:hetero`. Outputs in `data/exp_pro/paper0_nongauss/`: `rates.csv` (every weights row, KS and
CvM), `cells.csv`, `failures.csv` (empty), `control_check.{txt,csv}` (law `:gauss` through the new code path = the
stored p-values of `paperRSN` / `paper0_oemptyRSN` on the same replicates: 1 056 000 of 1 056 000 for O, O_l, O_∅;
192 000 of 192 000 for F where raw F is stored), `moments.csv`, `paired_hetero.csv`, `summary.txt`, `timing*.csv`,
`mechanism.csv`; logs `logs/paper0_nongauss_*.{log,out}`. Display: `tables/sim-nongauss.tex` (`tab:sim-nongauss`),
written by `scripts/paper0_nongauss_table.jl`; `RESULTS_FOR_TEXT.md`, "Seventh pass".

## Eighth pass (18 Nov 2026): displays without F (TEST version)

The whitened fixed-part process `F` is in no display any more; `O_∅` (label `O0`) is a regular process of every display
where its rates exist (`RESULTS_FOR_TEXT.md`, "Eighth pass"). Rebuild (with
`GOFLMM_PROJECTION=P1 GOFLMM_WHITENING=symmetric GOFLMM_OSCALE=norm` for the first two lines; the generators need no option):

```sh
julia +1.12 --project=. scripts/paper0_oempty_bench_runs.jl workers=12   # O_∅ under the two omitted slopes on the benchmark's data sets; 320 jobs, 0.14 h
julia +1.12 --project=. scripts/paper0_oempty_bench_summarise.jl         # bench_O0.csv, rates_O0_bench.csv, rates_O0_by_singular.csv, bench_O0_check.txt; 35 s
julia +1.12 --project=. scripts/paper0_displays.jl                       # every tables/sim-*.tex but sim-nongauss.tex, figures/sim-*.pdf, results/{display_numbers.txt,figure_values.csv}; 50 s
julia +1.12 --project=. scripts/paper0_nongauss_table.jl                 # tables/sim-nongauss.tex, data/exp_pro/paper0_nongauss/table_numbers.txt; 5 s
julia +1.12 --project=. scripts/paper0_app_displays.jl                   # tables/app-*.tex, figures/app-lexdec-paths.pdf, figures/app-lexdec-path-O0.pdf; 20 s
```

**New run** (`data/sims/paper0_oempty_benchRSN`, git-ignored, 129 MB; log `logs/paper0_oempty_bench_runs.log`): `O_∅` alone
(`fprocess = false`, `o0only = true`), ML, B = 999, seeds of the configuration `paper`, slope 1 and slope 2 omitted in the
nested and crossed designs at n = 250, 1000, 4000, 16 000, replicates 1–2000 (the data sets of the benchmark
`stored/data/exp_pro/extraARS/lrt_rates.csv`). Apple M2 Ultra, 12 workers × 1 thread, 18 Nov 2026 14:16–14:25.
**Summaries** (`data/exp_pro/paper0_oempty/`): `bench_O0.csv` (O_∅ on the benchmark's replicates 1–2000, CvM, indicator
weights and min-p; H0 and x₁² from the raw chunks of the fourth pass, the two slopes from the new run), `rates_O0_bench.csv`
(every cell of the new run), `rates_O0_by_singular.csv` (O_∅ under H0 at n = 250 and 500 among singular and nonsingular
fits, from the raw chunks of the fourth pass), `bench_O0_check.txt` (new run = pilot in 64 000 of 64 000 common p-values
and selected scales; singular flag and r equal to `paperRSN` in 32 000 of 32 000 replicates, d bit-identical in 31 913 and
within 2.2e−16 in the rest; singular shares equal to the stored benchmark in 32 of 32 cells).

**Generators.** `scripts/paper0_displays.jl`: the rate tables are the rows of O and the factor processes of the reruns
plus the `O0` rows of `paper0_oempty/rates_O0.csv` (`withO0`); process order O_∅, O, O_1, O_2, O_3; null cells are counted
for the projected processes with O_1 = O of the one-level design counted once; the block of `tables/sim-whitener.tex` is
removed; `results/display_numbers.txt` has the sections N1–N7 of the text numbers; `results/figure_values.csv` is new.
`scripts/paper0_nongauss_table.jl`: columns O, O_1, O_2, O_∅. `scripts/paper0_app_displays.jl`: columns O, O_subj, O_word,
O_∅, Joint; the supplementary figure is `figures/app-lexdec-path-O0.pdf` (O_∅ of D3 alone); option
`PAPER0_DISPLAYS_OUT=<dir>` (testing only) as in the other two. **Deleted displays:** `tables/sim-whitener.tex`,
`figures/app-lexdec-paths-F-O0.pdf`. **Checks:** every number that remains in a table is identical to the table before
(3706 of 3706 cells); the plotted values of O, O_l, O_∅, LRT and RESET in the three figures are identical (599 of 599
points); `figures/app-lexdec-paths.pdf` is pixel-identical; details in `RESULTS_FOR_TEXT.md`.

The omitted profile-curvature example in Supplement §S3 runs with `make profile-dependence` from the paper directory. The base-R script uses the exact Gaussian contrast and residual sum-of-squares laws for the crossed design and writes `results/profile_dependence.csv`.
