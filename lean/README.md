# Lean development of Paper 0

The [statement index](MANUSCRIPT_AUDIT.md) identifies the Lean sources for the ten numbered results in the main text and the 28 in the supplement. The [proof map](PROOF_MAP.md) explains how the hypotheses match the manuscript. The [full source and axiom check](validation/check-20261120-paper0.txt) records the build.

The paper-specific sources are in `Paper0/`. The bundle also includes the shared modules they import. It covers fixed-prediction paths, complete profiles, fresh draws, rotations, unit multipliers, corrected unit multipliers, the minimum-$p$ rule and consistency. The worked covariance example includes the limiting two-sided Gaussian rejection probability. The simulations are in the paper's separate `simulations/` directory.

Since 27 November 2026 the modules `Paper0/Assembled*.lean` state the printed statements as single theorems, under the printed hypotheses, from the theorems for the steps of their proofs; the [manuscript audit](MANUSCRIPT_AUDIT.md) says which statements this covers, and [validation/check-20261127.txt](validation/check-20261127.txt) is the latest check.

From the paper directory run `make lean`. To reproduce the full source check using a local copy of the pinned Lean and Mathlib environment:

```sh
python3 lean/check.py --built /path/to/built/Lean --full
```

The dated records below describe earlier versions of the manuscript.

## Note of 18 November 2026: the short version of the paper

Paper 0 was shortened for submission (the long version is commit 108db19 of the paper's
repository). The whitened fixed-part process `F` and the large-sample limit theory are no longer in
the paper; they are kept in this folder for a later paper. **Nothing in this folder was removed and
no Lean source changed**: the counts below (321 modules = 306 + 15, 75,024 lines, 6,023
declarations, 364 cited names, 46 labels) are still those of the folder, and the last check
(`validation/check-20261117b.txt`) still describes it. `check.py` was not rerun on 18 November; of
the manuscript it reads only the theorem-like labels, and the 16 labels of the short version are a
subset of the 46 labels checked on 17 November (verified by applying the label rule of `check.py`
to the new sources). The rest of this file describes the folder as of 17 November 2026, including
statements that the paper no longer has.

Labels that are still statements of the paper (16): `prop:finite-rank-main`, `lem:orth-main`,
`prop:gaussian-O-main`, `prop:mean-main`, `thm:consistency-main` (main text, numbered 1 to 5) and
`lem:orthogonality`, `lem:modulus`, `lem:residual-space`, `lem:projected-anticoncentration`,
`lem:radial-conditioning`, `prop:gaussian-O`, `prop:mean-function`, `thm:power`,
`lem:dyadic-modulus`, `lem:anchored-supremum`, `lem:implemented-indicator` (supplement, numbered S1
to S11).

Labels that are no longer statements of the paper (30; their rows stay in `PROOF_MAP.md`, their
Lean theorems stay in the folder): `prop:F-known-main`, `thm:F-obs-main`, `thm:oracle-main`,
`cor:groups-main`, `thm:estimated-main`, `thm:secondary-main`, `prop:pvalues-main`,
`prop:minp-main`, `prop:ml-F-main` (main text); `prop:O3-sufficient`, `thm:oracle`, `cor:FO`,
`thm:estimated`, `thm:secondary`, `prop:pvalues`, `lem:sampled-ks`, `prop:implemented-pvalues`,
`prop:minp-scales`, `prop:ml-F`, `lem:projected-noise`, `prop:F-known`, `lem:linear-orderings`,
`prop:F-perturbation`, `thm:F-obs`, `lem:covering`, `lem:finite-gaussian-limit`,
`lem:constructed-functional`, `lem:localized-geometries`, `lem:tight-finite-approximation`,
`lem:marked-supremum` (supplement).

Modules of `Paper0/` that the short version does not use: `FKnown.lean`, `FPerturbation.lean`
(the process `F`), `NormalisedSecondary.lean` (the fitted normalisation `N̂_n`, which matters only
for `F`), and the audit instances `AuditFixedPart.lean`, `AuditFPerturbation.lean`,
`AuditNormalised.lean`, `AuditEstimation.lean`. Used: `RMarks.lean`, `TildeCalibration.lean`,
`TildeRepresentation.lean`, `TildeBL.lean`, `AuditGaussianO.lean`, and `AuditModel.lean`,
`AuditLimits.lean`, `AuditStatistics.lean` (the last for the rank bounds, the mean functions and
consistency; it imports `AuditLimits.lean`, whose own instances belong to the limit theory). Of the
base library the short version cites the theorems in the rows of the 16 labels: 140 of the 364
names (114 of the base library, declared in 31 base modules, and 26 of `Paper0`; the rows also list
the `F` variants of some theorems). A static count of import lines (not a Lean run): these 31
modules and the four statement modules of `Paper0` listed as used import, directly or indirectly,
237 of the 306 base modules; with the four audit modules listed as used, 265. The remaining 41
base modules (the ML/REML, joint-scale, scale-convolution, ordering-replacement, grid-statistic
limit and smooth localized modules) are imported by nothing that the short version uses. Many
modules of the limit theory are inside these closures because cited modules import them; their
theorems are not cited for any statement of the short version.

Hypothesis audit restricted to these 140 names (from `audit/hypotheses_classified.tsv`, no rerun):
586 hypotheses, class (a) 0, (b) 331, (c) 7, (d) 248; base library 466 = 270 + 7 + 189, `Paper0`
120 = 61 + 0 + 59. The seven of class (c) are `hsup` (three times), `hid` (twice) and `hprim`
(twice) of the abstract consistency steps, discharged as recorded in the note column.

Changes of printed statements and two points of formal status recorded on 18 November 2026 (see
the note at the top of `PROOF_MAP.md`): `thm:power` is now printed for the projected processes
without (S1) and (P0) and is an instance of the formal theorems with no fixed-effect columns (a
written instantiation, not compiled); the last assertion of `prop:mean-function` (c) is formal for
indicator weights only.

## Layout

| Path | Content |
| --- | --- |
| `ResidualProcesses/` (306 modules, 71,392 lines) | Byte-identical copies of the modules of the base library `ResidualProcesses` that paper 0 needs: the modules declaring the theorems of `PROOF_MAP.md` and their transitive imports (the "pruned import closure"). Not edited. |
| `ResidualProcesses.lean` | Root file importing the 306 modules. |
| `Paper0/` (15 modules, namespace `P0`; line count in the latest validation file) | Additions for paper 0: `RMarks.lean` (the `R` marks as an instance of the general statements); since 17 November 2026 `TildeCalibration.lean`, `TildeRepresentation.lean` and `TildeBL.lean` (Proposition `prop:gaussian-O-main` with the marks `R y/σ̃`: parts (iii), (i) and the rate of (ii)), `FKnown.lean` (`prop:F-known`), `FPerturbation.lean` (`prop:F-perturbation`, fixed `B`), `NormalisedSecondary.lean` (the secondary and consistency theorems with the fitted normalisation `N̂_n`); and the satisfiability witnesses of the hypothesis audit `AuditModel.lean`, `AuditLimits.lean`, `AuditStatistics.lean`, `AuditEstimation.lean`, `AuditGaussianO.lean`, `AuditFixedPart.lean`, `AuditNormalised.lean`, `AuditFPerturbation.lean`. |
| `PROOF_MAP.md` | Statement → Lean map, keyed by LaTeX labels, with the differences between printed and formal statements. |
| `SCOPE_FOR_TEXT.md` | Plain-language status per label, hypotheses that are not printed conditions, numbers and commands; for the writer of the manuscript. |
| `STATEMENT_CHANGES.md` | Changes made inside this folder (none to a vendored module). |
| `check.py` | The check (below). |
| `validation/` | Outputs of the check: `check-20261116.txt` (default mode), `check-full-20261116.txt` (full recompilation), `check-20261117.txt` (default mode after the second pass of 17 November 2026), `check-20261117b.txt` (after the third pass). |
| `audit/hypotheses.tsv`, `audit/hypotheses_classified.tsv` | Inventory of the hypotheses of every theorem cited in `PROOF_MAP.md`, with the audit class and a note. |
| `tools/` | `collect_names.py` (label → theorem names from the companion proof maps), `closure.py` (import closure and vendoring; `extra_modules.txt`, `modules.txt`, `labels.txt`, `label_names.json`), `hashes.lean` (Lake source and `.olean` hashes), `Inventory.lean` + `inventory.py` (hypothesis inventory), `classify.py` (audit classes). |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | The pinned project: Lean `v4.35.0-rc2`, Mathlib `c7765f47afb820bd2999764f62969e3fb42d7214`. |

The vendored sources and pinned manifest are included in this repository.
The same base modules are used by the subsequent papers.

## Check

From the paper directory run `make lean`. For a populated build cache:

```sh
python3 lean/check.py --built /path/to/pinned/project
python3 lean/check.py --built /path/to/pinned/project --full
```

The default build directory is this paper's own Lean project. The checker
writes compiler output to a temporary directory. It

1. checks that `ResidualProcesses/` holds exactly the modules of `ResidualProcesses.lean` and that
   their imports stay inside the bundle;
2. checks that every vendored module is byte-identical to the module of the same name in the built
   project;
3. rejects `sorry`, `admit` and `axiom` declarations in all sources (318 since 17 November 2026);
4. confirms that the built `.olean` files belong to these sources (the source hash Lake recorded in
   each `.trace` equals the hash of the source, computed with Lake's own function in
   `tools/hashes.lean`, and each `.olean` matches its recorded hash); with `--full` the 306 base
   modules are instead recompiled from source against the pinned Mathlib;
5. compiles the `Paper0` modules (twelve since 17 November 2026);
6. runs an environment audit: every declaration of the modules depends only on `propext`,
   `Classical.choice` and `Quot.sound`; every Lean name in `PROOF_MAP.md` exists; every label of
   `tools/labels.txt` occurs in `PROOF_MAP.md`.

Result on 16 November 2026 (`validation/check-20261116.txt`): all checks passed; 306 base modules
and 5 extension modules, 72,067 lines; 5,911 declarations (4,381 named, of which 3,696 theorems),
all using only the three standard axioms; 279 Lean names cited in `PROOF_MAP.md`; 39 labels (28 supplement and main-text statements of the sources plus 11 main-text restatements of the manuscript draft).
The full recompilation (`validation/check-full-20261116.txt`) gives the same result.

Result on 17 November 2026 (`validation/check-20261117.txt`, default mode, after the additions of
that day): all checks passed; 306 base modules and 12 extension modules, 73,876 lines (71,392 +
2,484); 5,983 declarations (4,443 named, of which 3,749 theorems), all using only the three standard
axioms; 338 Lean names cited in `PROOF_MAP.md`; 46 labels (the 39 of 16 November, `lem:residual-space`,
and the six labels of 17 November). The base modules are unchanged since the full recompilation of
16 November, so `--full` was not rerun.

Result after the third pass of 17 November 2026 (`validation/check-20261117b.txt`): all checks
passed; 306 base modules and 15 extension modules, 75,024 lines (71,392 + 3,632); 6,023
declarations (4,468 named, of which 3,774 theorems), all using only the three standard axioms; 364
Lean names cited in `PROOF_MAP.md`; 46 labels.

To build with Lake instead (needs the Mathlib cache): `lake exe cache get && lake build`.

## What is and is not covered

Formal (see `PROOF_MAP.md` for the exact theorems and the differences of form): the exact Gaussian
algebra (`lem:orthogonality`, `lem:modulus`), the oracle, primary and secondary process limits
(`thm:oracle`, `cor:FO`, `thm:estimated`, `thm:secondary`), the statistics and `p`-values
(`prop:pvalues`, `lem:implemented-indicator`, `lem:sampled-ks`, `prop:implemented-pvalues`), the
minimum-`p` rule (`prop:finite-rank-main`, and `prop:minp-scales` with its joint process limits
as hypotheses at the statistic level), the ML/REML verification for the fixed-part process
(`prop:ml-F`, with the root-`n` rates as hypotheses, as printed), the sufficient conditions
`prop:O3-sufficient`, the Gaussian construction as an approximation of the exact test (S1), the
auxiliary lemmas (S4), consistency (`thm:power`) and the mean functions (`prop:mean-function`).
The `R`-mark processes of paper 0 are an instance of the general formal statements; this instance
is formal since 16 November 2026 (`P0.RMarks.rInstance`).

Added on 17 November 2026 (author's decisions of that day; `PROOF_MAP.md` has the exact
statements and differences):

* `prop:gaussian-O-main` / `prop:gaussian-O` with the marks `R y/σ̃`, `σ̃ = ‖Ry‖/√r`: part (i), the
  exact representation given `𝓗`, is formal (`P0.TildeRepresentation.representation`); part (iii),
  the size statements under `r → ∞` and (PN), is formal (`P0.TildeCalibration.gaussian_O_size`),
  derived from `DimensionRadialCalibration.general_scale_calibration_dim` with the scale `σ̃²`,
  whose noise condition `σ̃² → σ²` is proved (`tilde_noise_converges`, Chebyshev). The fixed number
  `p` of fixed-effect columns of the base theorem is no restriction: the whole design `[X, Z]` is
  passed as the random-effect design with `p = 0`, and the coefficients `(β, b)` may have any law.
  Part (ii), the bound `(24J/r)^{1/2}`, is written.
* `prop:F-known` (= `prop:F-known-main`) is formal (`P0.FKnown.F_known`).
* The normalisation `N_n` of (E1), (E2), (S1), (P0): the base theorems have the root-`n` form; a
  design-measurable `N_n` in (E1), (E2) is an instance after reparametrising the design columns
  (written argument); the fitted `N̂_n` in (S1), (S3), (S4), (P0) is covered by
  `P0.NormalisedSecondary` (all eight secondary and consistency theorems with an arbitrary random
  invertible normalising matrix).
* `lem:residual-space` is formal in part ((ii), (iii), and (i) for the functions used);
  `lem:radial-conditioning` (a) and (c) are formal, (b) is written.
* Third pass (17 November 2026): `prop:F-perturbation` is formal for fixed `B`
  (`P0.FPerturbation.F_perturbation`); `prop:gaussian-O` (ii) is formal up to the Gaussian
  supremum constant (`P0.TildeBL.bl_rate_two`: distance at most `(2/r)^{1/2}·E‖L(√r U)‖`), with
  `E Z⁴ = 3` and `Var(Z²) = 2` (`P0.TildeBL.normalSquareVariance_eq_two`); the implemented-statistic
  consistency and the joint statement over scale columns are covered in the `N̂_n` form.
* Written only: `lem:linear-orderings`; the derivation of `Δ_0, Δ_1 → 0` in `thm:F-obs`
  (`thm:F-obs-main`); the `B_n → ∞` sentence of `prop:F-perturbation`; the Gaussian supremum bound
  `E‖L(√r U)‖ ≤ 2(3J)^{1/2}` of Lemma S19 (b) (Doob's L² maximal inequality is not in Mathlib, which
  has the weak form `MeasureTheory.maximal_ineq`).

Not formal: the constant `2(3J)^{1/2}` in Proposition 3 (ii) and Lemma S19 (b); `lem:linear-orderings`;
`thm:F-obs` up to its last step; the `B_n → ∞` part of `prop:F-perturbation`; the ML/REML rates themselves (cited), the general sub-Gaussian form of
`lem:anchored-supremum` as one theorem (both ingredients are formal), the passage through the CvM
and grid functionals in step (a) of `prop:minp-scales`, the numerical example after
`prop:finite-rank-main` and the constant `15λ/8` in the remark on (P1-G) (both formal in the
companion's `paper1/lean/exactpower`, not included here), the consistency of the minimum-`p` rule
in the paragraph after the proof of `thm:power`, the general spectral functions of
`lem:residual-space` (i), remarks citing Tsirelson's theorem and
the Karhunen–Loève expansion, the worked examples of the technical report. The formalisation
concerns the mathematics; it certifies neither the Julia implementation nor floating-point
arithmetic nor the assumptions made for a data set.

## Audit of assumed hypotheses (16 November 2026)

**Why.** The automatic check sees that proofs compile with the standard axioms; it cannot see
whether the hypotheses of a theorem can hold together. On 15 November 2026 a cited hypothesis of
another bundle of the project turned out to be unsatisfiable. The base library had not been
audited this way before (the audit of the non-Gaussian companion only noted that the base library
states no cited theorem as a hypothesis).

**Inventory** (`tools/inventory.py`, `tools/classify.py`, `audit/hypotheses_classified.tsv`). Lean
lists every hypothesis (every binder of proposition type, before or after the colon, including
instance arguments) of the 270 base-library names and the 94 `P0` names cited in `PROOF_MAP.md`
(rerun after the third pass of 17 November 2026; on 16 November: 256 and 23). For the base-library
theorems: 2,031 hypotheses (2,000 on 16 November; the additional ones belong to base theorems newly
cited for `lem:residual-space`, `prop:F-known`, `prop:gaussian-O` and `prop:F-perturbation`),
classified as

| Class | Meaning | Count |
| --- | --- | --- |
| (a) | cited classical theorem stated as a hypothesis | 0 |
| (b) | printed condition of the statement (or of the lemma itself) | 908 |
| (c) | step proved in writing or taken from another statement | 84: 82 discharged by cited formal theorems, 2 (the 1-Lipschitz property `hΦ` of the statistics in `prop:minp-scales`) immediate |
| (d) | definitional or regularity input (instances, measurability, parameter ranges) | 1,039 |

For the `P0` declarations: 332 hypotheses, (a) 0, (b) 144, (c) 9, (d) 179. The class-(c) ones are the
tightness of the (E2) process limit in the four `N`-form secondary theorems (discharged as for the
base theorems) and the inputs of the abstract steps `P0.FPerturbation.oracle_perturbation`
(conditional i.i.d. rows, anti-concentration, atomlessness) and `P0.FPerturbation.perturbation_agree`
(row errors, pairwise anti-concentration), all discharged inside `P0.FPerturbation.F_perturbation`.

The class (a) is empty: no hypothesis type is a proposition that restates a cited result. The
Prop-valued definitions of the bundle (`StochasticBounds.Small`, `StochasticBounds.Bounded`,
`SampledKolmogorovSmirnov.Covers`, `LikelihoodPrediction.Converges`, `ProjectedStatisticKernel.Nondegenerate`,
the rank-validity predicates, ...) are conditions, not cited theorems. Consequently there is no
faithfulness question of the kind of the audit brief: nothing is taken from van der Vaart and
Wellner, Tsirelson, Pólya or Dvoretzky–Kiefer–Wolfowitz as a hypothesis; where the written proofs
cite them, the Lean proofs either prove what is needed (for example the bounded-Lipschitz
portmanteau step, Theorem 1.3.4 of van der Vaart and Wellner, and the construction of tight limits
in `lem:constructed-functional`) or do not use them.

The 84 hypotheses of class (c) are of the following kinds (counts from the note column of
`audit/hypotheses_classified.tsv`, corrected on 16 November 2026 after the audit of the manuscript):
the tightness of the process component of the limit in (E2) and (S3) (23; from `thm:oracle`,
identified by `LimitIdentification.joint_version_regular`); the uniform continuity of the limit
paths (8; conclusion of the oracle theorem under (O3)); the hypotheses of the abstract transfer step
`SecondaryTransfer.conditional_secondary_limit` (12; derived by `SecondaryIndicator.*` and
`SecondarySmooth.*`); the process limits taken as hypotheses by the scalar theorems for statistics
and `p`-values (24; conclusions of `thm:estimated` and `thm:secondary`, through
`PValues.ks_primary_law`, `PValues.ks_conditional` and the CvM limit theorems); the `p`-value
expansion (3; `PValues.pvalue_expansion_in_probability`); the joint process and statistic limits
over the scale columns in `prop:minp-scales` (5; `JointScalePrimary.estimated_joint_of_oracle_limits`,
`JointScaleCorollary.secondary_joint_deterministic`); ingredients of the consistency proofs (7:
conditional supremum tails `AnchoredSupremum.leading_*_sup_tail`, the exact secondary identity
`SecondaryProcesses.marks_identity`, the divergence of the primary statistic
`Consistency.primary_statistic_diverges`, `FittedGridConsistency.primary_grid_statistic_diverges`);
and the 1-Lipschitz property `hΦ` of the statistics in `prop:minp-scales` (2), which is immediate
(proof of the proposition) and is not discharged by a cited theorem. The note column of
`audit/hypotheses_classified.tsv` names the discharging theorem for each.

Hypotheses that are not printed conditions of the manuscript but are not steps either (class (d)):
measurability of the design, of the fitted quantities and of coordinate paths (the measurability
conventions of the setting), instance arguments (probability measures, Borel structures on
`ℓ∞(I)`), and parameter ranges (`0 < α < 1`, `σ ≠ 0`, `0 < λ`).

**Satisfiability of the main theorems.** For each main formal theorem a Lean proof applies the
theorem to a concrete instance and discharges every hypothesis (modules `Paper0/Audit*.lean`;
theorems with statement `∃ p : Prop, p` record that the conclusion was obtained, the content being
the proof term that Lean checks).

| Statement | Audited theorem | Evidence |
| --- | --- | --- |
| model hypothesis (M1)–(M2) | `hmodel` of the limit theorems | `P0.Audit.model_hypothesis`: one standard normal observation, `σ = 1`, any design, zero variance components. Growing-`n` instance: `PairedGeneralForm.paired_hmodel` (random intercepts, `m → ∞` pairs). |
| `thm:oracle` | `LMMGlobalOracle.original_global_indicator_limit` | `P0.Audit.oracle_instance` (one observation, ordering below the threshold, so that the path is the normal mark). Growing-`n` instance of `hmodel`, (O2), (O3): `PairedGeneralForm.paired_hmodel`, `paired_O2`, `paired_O3`. |
| `thm:estimated` | `EstimatedProcesses.estimated_projected_indicator` | `P0.Audit.estimated_instance` (one observation, one random-effect column, no fixed effects, estimates equal to the truth; the projection annihilates the marks). |
| `thm:secondary` | `SecondaryIndicator.secondary_projected_indicator` | `P0.Audit.secondary_instance` (same instance, secondary quantities at the true parameters). |
| `prop:pvalues` | `PValues.pvalue_uniform`, `MonteCarlo.mc_rejection_limit` | `P0.Audit.pvalue_instance`, `P0.Audit.mc_instance` (standard normal statistic, exact `p`-value, standard normal secondary statistics). |
| `prop:finite-rank-main` | `WeakRankCalibration.minp_exchangeable`, `DataDrivenRanks.exchangeable_rank_bounds` | `P0.Audit.minp_instance`, `P0.Audit.rank_instance` (point mass at the zero array). The no-ties premise of the lower bound is an implication inside the conclusion; it holds for iid continuous rows (formal in the companion audit, `EP.Audit.no_ties_gaussian`). |
| `thm:power` | `Consistency.consistency_projected_indicator` | `P0.Audit.power_instance` (deterministic path `√n` at one threshold, `n = m + 1 → ∞`, mean function 1, `c = 1/2`). |
| `prop:mean-function` | `MeanFunction.mean_function_indicator` | `P0.Audit.mean_function_instance` (`Ω = 0`); `fixed_effect_mean_function` has no hypotheses. |
| `prop:ml-F`, finite `λ` | `MLREMLGeneralProposition.ml_reml_a_whitened_smooth` | `P0.Audit.ml_F_smooth_instance` (`n = m → ∞` independent standard normal errors on one product space, design without levels, no fixed effects, true parameters as estimates). |
| `cor:FO` | `CorollaryFO.corollary_FO` | No hypotheses. |

Written arguments for the remaining main theorems (each hypothesis is a printed condition; the
instance is named so that it can be checked by hand):

* `prop:ml-F`, `λ = ∞` (`ml_reml_a_whitened_indicator`): the instance of `ml_F_smooth_instance`
  with one covariate `x_{n,i} = i/n` and `β = 1` satisfies (D_{1/2}): an interval of length
  `2c/√n` contains at most `2c√n + 1 ≤ (2c + 1)√n` of the points `i/n`. All other hypotheses are
  those of the smooth case.
* `prop:implemented-pvalues` (`SampledKolmogorovSmirnov.sampled_pvalue_uniform`,
  `ImplementedCvM.gridRSS_pvalue_uniform`): one target point, grid equal to it (coverage with
  `δ = 0`, trivial moduli), primary and secondary paths equal to a standard normal value at every
  `n`, limit `Y` with the same law; then the limits hold with equality of laws, and the limiting
  statistic `|Z|` has a continuous cdf. For the CvM route take a continuous `ρ`, fitted values at
  the quantiles `i/N` of `ρ` (raw-cdf error at most `1/N`) and constant paths `Z`.
* `prop:minp-scales` (`JointScaleCorollary.minp_fixed_of_joint_limits`, `minp_growing_of_joint_limits`):
  `J` columns with one threshold each, primary and secondary vectors equal in law to the limit
  `(Z_1, …, Z_J)` of independent standard normals at every `n`, no fixed effects (`A_0 = 0`),
  statistics `|·|` (1-Lipschitz), each `Φ_j` the continuous cdf of `|Z_j|`.
* `prop:gaussian-O` (`DimensionRadialCalibration.contained_O_calibration_consistent`): no fixed
  and no random-effect columns (`R = I`, `r = n → ∞`), standard normal errors, the fit returning
  the true variance (a constant, hence a measurable function of the summary; `σ̂² → σ²`), all
  weights equal to one (in `[0, 1]`, ordered), so that `v̂ = 1` and (PN) holds with `a = 1`.
* The whitened (`F`), localized ((O3-L)) and smooth versions of `thm:oracle`, `thm:estimated` and
  `thm:secondary`: the instances above, with `I = Unit` the canonical semimetric vanishes, so (O3)
  holds with `ζ = 0` for any weight; (O3) implies (O3-L)
  (`OrderingSubMeasurability.global_implies_localized_sub`); the `F` process has the same model
  hypothesis.

**Additions of 17 November 2026.** Satisfiability witnesses in Lean:

| Statement | Audited theorem | Evidence |
| --- | --- | --- |
| `prop:gaussian-O` (iii) | `P0.TildeCalibration.gaussian_O_size` | `P0.Audit.gaussian_O_size_instance`: `n + 1` observations, no columns (`R = I`, `r = n + 1 → ∞`), `σ = 1`, standard normal errors on one product space, one column with all weights one, KS statistic; (PN) holds with `a = 1` (`P0.Audit.pn_instance`: `v̂ = 1ᵀR1/n = 1`). |
| `prop:gaussian-O` (i) | `P0.TildeRepresentation.representation` | `P0.Audit.representation_instance` (one observation, `W = 0`, `σ = 1`, `B = 2`). |
| `prop:F-known` | `P0.FKnown.F_known` | `P0.Audit.F_known_instance` (one observation, no fixed effects, `V = I`, `σ = 1`, constant statistic, `B = 2`). |
| `prop:F-perturbation` | `P0.FPerturbation.F_perturbation` | `P0.Audit.F_perturbation_instance`: `n + 1` observations, no fixed effects, `V = I`, `σ = 1`, one column with all weights one, KS statistic, fitted statistics equal to the oracle ones (`Δ_0 = Δ_1 = 0`); (PN) with `δ = 1`. |
| `prop:gaussian-O` (ii), rate | `P0.TildeBL.bl_rate_two` | `P0.Audit.bl_rate_instance` (one observation, `W = 0`, `L = 0`, `h = 0`). |
| `thm:secondary`, `thm:power` with `N̂_n` | `P0.NormalisedSecondary.secondary_projected_indicator_N`, `P0.NormalisedSecondary.consistency_projected_indicator_N` | `P0.Audit.secondary_N_instance`, `P0.Audit.power_N_instance`: the instances of `secondary_instance` and `power_instance` with `M_n = I`. |

Written arguments: the other six theorems of `P0.NormalisedSecondary` reduce to the base theorems
for `M_n = I` (then `S#' = S#` and `Â' = Â`), whose hypotheses are satisfiable by the arguments
above for the whitened and smooth versions. The hypotheses of the new theorems are printed
conditions (class (b)) or definitional inputs (d): the invertibility `Mi * Mn = 1` of the
normalisation and the whitener identity `Wh * Vr = 1` are classified (d) by `tools/classify.py`;
no new hypothesis restates a cited theorem; the only class-(c) hypothesis is the tightness of the
(E2) process limit in the `N`-form secondary theorems, as in the base theorems.

**Findings.** No hypothesis is vacuous or unsatisfiable; no cited theorem is stated as a
hypothesis; nothing had to be repaired. Points of form recorded in `PROOF_MAP.md` and
`SCOPE_FOR_TEXT.md`: (1) the parts of `prop:O3-sufficient` are now (a) dominated limit,
(b) continuous random limit, (c) finite `λ`, whereas the older proof maps called them (a), (c),
(d); (2) the best formal counterpart of `prop:finite-rank-main` is
`WeakRankCalibration.minp_exchangeable`, which states the proposition itself (the older maps cited
only its ingredients in `DataDrivenRanks`); (3) `lem:anchored-supremum` is formal for Gaussian
linear processes, its general sub-Gaussian form is a one-line composition of two formal results;
(4) the identification of the `R` processes with the general statements, previously written, is
now formal (`P0.RMarks`). The degenerate witnesses show that the hypothesis bundles are consistent;
that they also hold in growing designs is shown formally for the model and the oracle conditions
by the paired example and argued in writing elsewhere (the technical report's nested and crossed
examples).
