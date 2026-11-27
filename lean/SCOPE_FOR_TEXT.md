# Scope of the Paper 0 formalisation

The [statement index](MANUSCRIPT_AUDIT.md) follows the current main text and supplement. The [proof map](PROOF_MAP.md) gives the declarations and mathematical hypotheses, and the [source check](validation/check-20261120-paper0.txt) records the build and axiom audit.

The fixed-prediction result uses independent observation errors and their fourth moments. The theorem for oracle, primary and secondary processes given the fitting summaries uses Gaussian observation errors and allows a random limiting covariance in its continuous version. The corrected unit results give separate arguments at deterministic weights and at weights determined by the Gaussian fitting summaries. The entries on fitted grids cover the KS and root CvM statistics, and the entries on ranks use the same draws across columns. The stated convergence rates of fitted parameters and the continuity conditions on the marginal statistic laws remain hypotheses wherever the paper assumes them.

The historical records below use the terminology and numbering of the versions they describe.

## Note of 18 November 2026: the short version of the paper

The paper was shortened for submission (long version: commit 108db19 of the paper's repository).
The process `F` and the limit theory are no longer in the paper; the folder is unchanged and keeps
them for a later paper. Everything below this note describes the folder and the long version: its
statement numbers ("Proposition 4", "Theorem 5", "Lemma S16", "Lemma S19", "S5.3") are the old
ones, and its rows on `F`, on the limit theorems and on the `p`-value limits no longer correspond
to statements of the paper. Section S6 of the supplement (`sections/si-lean.tex`) was rewritten
from this note.

* **Statements of the paper now (16 labels).** Main text 1 to 5: `prop:finite-rank-main`,
  `lem:orth-main` (orthogonality only), `prop:gaussian-O-main`, `prop:mean-main` (projected
  processes only), `thm:consistency-main` (projected processes; hypotheses: a fit that exists with
  probability tending to one, (P1)–(P3)). Supplement S1 to S11: `lem:orthogonality` (S1),
  `lem:modulus` (S2), `lem:residual-space` (S3), `lem:projected-anticoncentration` (S4),
  `lem:radial-conditioning` (S5), `prop:gaussian-O` (S6), `prop:mean-function` (S7), `thm:power`
  (S8), `lem:dyadic-modulus` (S9), `lem:anchored-supremum` (S10), `lem:implemented-indicator`
  (S11).
* **No longer statements of the paper (30 labels; kept in the library for a later paper).**
  `prop:F-known-main`, `thm:F-obs-main`, `thm:oracle-main`, `cor:groups-main`,
  `thm:estimated-main`, `thm:secondary-main`, `prop:pvalues-main`, `prop:minp-main`,
  `prop:ml-F-main`; `prop:O3-sufficient`, `thm:oracle`, `cor:FO`, `thm:estimated`, `thm:secondary`,
  `prop:pvalues`, `lem:sampled-ks`, `prop:implemented-pvalues`, `prop:minp-scales`, `prop:ml-F`,
  `lem:projected-noise`, `prop:F-known`, `lem:linear-orderings`, `prop:F-perturbation`,
  `thm:F-obs`, `lem:covering`, `lem:finite-gaussian-limit`, `lem:constructed-functional`,
  `lem:localized-geometries`, `lem:tight-finite-approximation`, `lem:marked-supremum`.
* **Numbers for the text.** Folder: 321 modules (306 + 15), 75,024 lines, 6,023 declarations, 364
  cited names, 46 labels, as before. Of the 15 project modules seven state results and eight are
  audit instances; `FKnown`, `FPerturbation`, `NormalisedSecondary` and the audit modules
  `AuditFixedPart`, `AuditFPerturbation`, `AuditNormalised`, `AuditEstimation` are not used by the
  short version. The rows of the 16 labels cite 140 names (114 base, 26 project) with 586
  hypotheses: (a) 0, (b) 331, (c) 7, (d) 248.
* **Formal status of the 16, in plain words.** `prop:finite-rank-main`: formal. `lem:orthogonality`,
  `lem:modulus`: formal. `lem:residual-space`: (i) formal for the functions used, (ii), (iii)
  formal. `lem:projected-anticoncentration`: formal, no rate. `lem:radial-conditioning`: (a) formal
  for the marks, (b) formal for `σ̃` up to the mean-supremum bound, (c) formal. `prop:gaussian-O`:
  (i) formal, (ii) formal up to the constant (the bound `2(3J)^{1/2}` on the mean supremum norm is
  written), (iii) formal. `prop:mean-function`: formal for a fixed design; the last assertion of
  (c) is formal for indicator weights only, and the equivalence "`w = 0` iff `μ ∈ col[X, Z]`" in
  (a) is written. `thm:power`: formal as an instance of the consistency theorems with no
  fixed-effect columns (the instantiation is written; the tail bound of the secondary process,
  with the constants `96k + 160` and `60·2^{-k}`, is formal for every ordering and every feasible
  fitted covariance). `lem:dyadic-modulus`, `lem:implemented-indicator`: formal.
  `lem:anchored-supremum`: formal for Gaussian linear processes.
* **Written only, in the short version.** The mean-supremum bound and hence the constants
  `(24J/r)^{1/2}`, `C_J`; the general scale in `lem:radial-conditioning` (b); the general spectral
  functions of `lem:residual-space` (i); the composition that makes the exact test exact (formal
  part (i) of `prop:gaussian-O` with the formal rank bounds); the instantiation for `thm:power`;
  the paragraphs after the proof of `thm:power` (exact draw and second bound, minimum-`p` rule,
  root CvM); the remarks on (P2), (P3), (P1-G) with the constant `15λ/8`; the numerical example
  after `prop:finite-rank-main`; the matrix form of degeneracy (`R L_a = 0`) in Section S1.3; the
  interpretation of the mean function; the simulations and the application.

## Numbers and how they were produced

* Command: `python3 lean/check.py` (from the paper folder; about 3 minutes);
  `python3 lean/check.py --full` recompiles everything from source (about 13 minutes).
  Output: `lean/validation/check-20261117b.txt` (current); earlier `check-20261117.txt`,
  `check-20261116.txt` and `check-full-20261116.txt` (the base modules have not changed since).
* Toolchain: Lean 4 (version 4.35.0-rc2) with Mathlib (revision `c7765f47afb8`).
* Size: 321 Lean modules (306 from the shared base library `ResidualProcesses`, byte-identical to
  the built library, plus 15 written for paper 0), 75,024 lines; 6,023 declarations, of which
  4,468 are named and 3,774 are theorems.
* Every declaration depends only on the three standard axioms (propositional extensionality,
  classical choice, quotient soundness); no proof placeholder occurs.
* `PROOF_MAP.md` maps all 46 labelled statements of the manuscript to 364 Lean names, each checked
  to exist. Of the 46 labels, 45 have a formal counterpart in full or in part; written only:
  `lem:linear-orderings`. Formal only in part: `thm:F-obs` and `thm:F-obs-main` (the last step),
  `prop:F-perturbation` (fixed `B`), Proposition 3 (ii) with Lemma S19 (b) (up to the Gaussian
  supremum constant), Lemma S16 (i) (the functions used).
* Audit of assumed hypotheses: 2,031 hypotheses of the cited base-library theorems and 332 of the
  cited theorems written for paper 0, inventoried by Lean and classified
  (`lean/audit/hypotheses_classified.tsv`); none is a cited theorem stated as a hypothesis, none is
  vacuous; for most main theorems (the model condition, `thm:oracle`, `thm:estimated`,
  `thm:secondary`, `prop:pvalues` with the Monte Carlo limit, the rank bounds, `prop:mean-function`,
  `thm:power`, `prop:ml-F` at finite `λ`, and since 17 November 2026 Proposition 3 (i), (ii) in
  its rate form and (iii), Proposition 4, `prop:F-perturbation`, and the secondary and consistency
  theorems with the fitted normalisation) Lean
  proves that all hypotheses hold at once in a concrete instance; for `prop:implemented-pvalues`,
  `prop:minp-scales`, `prop:ml-F` with indicator weights and the whitened, localised and smooth
  versions of the limit theorems the instances are written out in `README.md` only.

## Suggested summary sentences

The Lean development covers the exact Gaussian algebra, the limits of the oracle, primary and
secondary processes, the validity of the `p`-values for the ideal and the implemented statistics,
the joint calibration over scales and the rank bounds of the minimum-`p` rule, the verification of
the estimation conditions for ML and REML, the exact representation of the projected marks and the
size of the projected tests as the residual dimension grows (Proposition 3 (i) and (iii)), the
rate `r^{-1/2}` of Proposition 3 (ii) with its constant expressed through a mean supremum norm,
the exactness of the fixed-part test with known covariance (Proposition 4), the transfer of its
calibration to any test whose statistics are close to the oracle ones (`prop:F-perturbation`, for a
fixed number of draws), the consistency of the tests and the mean functions under
alternatives. Not formalised are the numerical constant of Proposition 3 (ii) and the
derivation, in designs with orthogonal block structure, that the fitted fixed-part test is close to
the oracle one (Theorem 5 up to its last step). A formal statement holds under its explicit hypotheses; that it is the
printed statement is a mathematical judgement, recorded statement by statement in `PROOF_MAP.md`.
The rates of the ML and REML estimates are hypotheses, as in the text. The formalisation concerns
the mathematics; it does not certify the Julia implementation, floating-point arithmetic or the
assumptions made for a data set.

## Main-text labels

The main-text statements restate supplement statements; their formal status is that of the
supplement statement: `lem:orth-main` = `lem:orthogonality` + `lem:modulus`; `thm:oracle-main` =
`thm:oracle`; `cor:groups-main` = `cor:FO`; `thm:estimated-main` = `thm:estimated` (its sentence
that the correction vanishes for a projected process is formal too); `thm:secondary-main` =
`thm:secondary`; `prop:pvalues-main` = `prop:pvalues` + `lem:implemented-indicator` +
`lem:sampled-ks` + `prop:implemented-pvalues`; `prop:minp-main` = `prop:minp-scales`;
`prop:ml-F-main` = `prop:ml-F`; `prop:finite-rank-main` (main text only); `prop:mean-main` =
`prop:mean-function`; `thm:consistency-main` = `thm:power`; `prop:gaussian-O-main` =
`prop:gaussian-O` (with `lem:radial-conditioning` and `lem:residual-space`; `lem:projected-noise` is
no longer used); `prop:F-known-main` = `prop:F-known`; `thm:F-obs-main` = `thm:F-obs` +
`prop:F-perturbation`.

## Proposition 3 (`prop:gaussian-O-main`, marks `R y/σ̃`) and Proposition 4 in short

* (i) **Formal.** Given the summaries, the primary marks are `√r U_0`, the Gaussian secondary marks
  `d_b^# √r U_b`, with `U_0, …, U_B` uniform on the unit sphere of `ran R`, `(d_b^#)² ~ χ²_r/r`, and
  `U_0, U_1, d_1^#, …, U_B, d_B^#` independent and independent of the summaries; Lean states this as
  a product law on the space of the data and the `B` draws, for random effects of any law and any
  numbers of fixed and random-effect columns.
* (ii) **Formal up to the Gaussian supremum constant.** Lean proves, at every `n`, that the
  bounded-Lipschitz distance between the conditional laws of the primary and a secondary process
  vector is at most `(2/r)^{1/2}` times the conditional mean supremum norm of the primary process
  vector (for any orderings and scales fixed by the summaries, any number of columns); it also
  proves `Var(Z²) = 2` for a standard normal `Z` (from `E Z⁴ = 3`). That this mean supremum norm is
  at most `2(3J)^{1/2}`, which gives the printed `(24J/r)^{1/2}`, is written (it uses Doob's L²
  maximal inequality, which Mathlib has only in its weak form).
* (iii) **Formal**, from the base library's calibration theorem applied with the scale `σ̃²`; its
  noise condition `σ̃² → σ²` is proved in Lean (Chebyshev, `σ̃²/σ² ~ χ²_r/r`). Hypotheses: `r ≥ 1`,
  `r → ∞`, (PN), summary-measurable orderings and scales with weights in `[0, 1]` ordered in the
  threshold. No fixed `p` (the whole design `[X, Z]` plays the role of the base library's
  random-effect design), no consistency of `σ̂`, no rank condition on `Z`.
* Proposition 4 (`prop:F-known-main`) is **formal**: the oracle `F` marks are `(I − H)e`,
  independent of `H V^{-1/2} y` (equivalently of `β̂(V)`), the `B + 1` mark vectors are i.i.d.
  `N(0, I − H)` given it, the rows of statistics are exchangeable, and the single-column and
  minimum-`p` bounds hold at every `n`, for every design and every `B`.
* `prop:F-perturbation` is **formal for fixed `B`**: if the fitted primary and secondary statistics
  are within `o_p(1)` of the oracle ones and the oracle processes are nondegenerate, the fitted and
  the oracle `p`-values agree with probability tending to one, and the fitted test has the
  fixed-`B` bounds of Proposition 1 up to `o(1)`. The sentence on `B_n → ∞` is written.
* Theorem 5 (`thm:F-obs-main` = `thm:F-obs`) is **written** except its last step, which is the
  formal `prop:F-perturbation`; the derivation of `Δ_0, Δ_1 → 0` in designs with orthogonal block
  structure and `lem:linear-orderings` are written.
* The normalisation `N_n` of (E1), (E2), (S1), (P0): the base library has the root-`n` form built
  in. A design-measurable `N_n` in (E1), (E2) (the default GLS information at the true parameter) is
  an instance after reparametrising the design columns (a written one-line argument); the fitted
  `N̂_n` in (S1), (S3), (S4), (P0) is covered by new formal versions of the secondary and
  consistency theorems (any random invertible normalising matrix), including the
  implemented-statistic consistency (`K_n`); the joint statement over scale columns in
  `prop:minp-scales` is covered because the joint theorem takes these quantities as free inputs.

## Per label

Main-text statements first (as planned by the writer's brief), then the supplement.

| Label | Formal status in plain words | Hypotheses of the formal theorem that are not printed conditions |
| --- | --- | --- |
| `thm:oracle` | Formal for both kinds of process, indicator and smooth weights, under (O3) and (O3-L): a tight measurable Gaussian-mixture limit exists and the oracle process converges to it. | Measurability of the design and of the model maps. |
| `cor:FO` | Formal: the kernel of `F` for indicator weights, the common projection `R` for every `O`-type process, and the moduli; none of the oracle theorems has a hypothesis on the number of groups. | None. |
| `thm:estimated` | Formal: the expansion of the primary process and its limit, in the root-`n` normalisation; the printed `N_n` (design-measurable, the default) by reparametrising the design columns (written one-line argument). | Tightness of the process part of the (E2) limit (the text takes it from Theorem `thm:oracle`; Lean identifies the two). Measurability. |
| `thm:secondary` | Formal with the printed hypotheses (M1)–(M2), (O2), (O3), the joint limit of (E2), (S0), (S1), (S3), (S4), including the fitted normalisation `N̂_n` (new versions of 17 November 2026; the base theorems are the root-`n` case). | As for `thm:estimated`. Conditioning on `𝒰` is represented by a Markov kernel. |
| `prop:pvalues` | Formal: KS and CvM limits, conditional limits, `p_n = 1 − Φ(T) + o_p(1)`, asymptotic uniformity, and the fixed-`B` Monte Carlo limit; probabilities are outer probabilities. | The process limits and the `p`-value expansion are hypotheses of the scalar theorems, discharged by the formal process theorems. |
| `prop:implemented-pvalues` | Formal: grid KS and stored root-sum-of-squares CvM, both routes, and the Monte Carlo limit. | The process limits (discharged as above). |
| `lem:implemented-indicator` | Formal: exact finite identities with ties. | None. |
| `lem:sampled-ks` | Formal. | None. |
| `prop:minp-scales` | Formal at the level of the statistics, with the joint limits over the scale columns as hypotheses; these joint limits are themselves derived formally from the per-column conditions. The scale-replacement identity, its constant `C = (6/5)⁴` and the relative scales are formal. | The joint process limits over the columns and the 1-Lipschitz property of the statistics (both shown elsewhere in the bundle or immediate); the passage through the CvM and grid functionals in step (a) of the proof is written. |
| `prop:finite-rank-main` | Formal: the upper bound for exchangeable rows and the lower bound without within-scale ties, for the minimum-`p` value itself. | None. (The numerical example `B = 999`, five scales, `[0.046, 0.050]` is written here; it is formal in the companion paper's extension.) |
| `prop:ml-F` | Formal for finite `λ` and, under (D_{1/2}), for indicator weights, for a deterministic design and any linear parametrisation of the covariance blocks. | The root-`n` rates are hypotheses, as printed. |
| `thm:power` | Formal, including the fitted normalisation `N̂_n` in (P0), (S1) (new versions of 17 November 2026), and the implemented statistic `K_n` under (P1-G) for finite `λ` (root-`n` form only). | None beyond the printed (S0), (S1), (P0)–(P3), (P1-G). (The constant `15λ/8` in the remark on (P1-G) is written here.) |
| `prop:mean-function` | Formal for a fixed design (the conditional statement holds design value by design value). | None. |
| `prop:gaussian-O` | (i) Formal: the representation given `𝓗` (product law of the summary, the uniform directions and the radial factors). (ii) Formal up to the constant: distance at most `(2/r)^{1/2}` times the conditional mean supremum norm of the primary process vector, at every `n`; the bound of that mean by `2(3J)^{1/2}` is written. (iii) Formal: fixed `B` single-column level and minimum-`p` bounds, uniformity for `B_n → ∞`, given `𝓗` in probability and unconditionally. | (iii): (PN) in the form "for each column and `γ > 0` some `a > 0` with `P(v̂_j < a) < γ` eventually"; weights with values in `[0, 1]` ordered in the threshold (indicator and quintic). Full column rank of `X` is not needed. |
| `lem:projected-noise` | Formal for ML and REML, including fits within `o_p(n)` of the infimum (no longer used by Proposition 3; it concerns `σ̂`). | None. |
| `lem:projected-anticoncentration` | Formal (by a direct quantitative bound instead of the written compactness argument). | None. |
| `lem:residual-space` | Formal in part: (i) for `C`, `C⁻¹` and `V^{1/2}` (`t = 1`), the cases used (general spectral functions written); (ii) formal (GLS coefficient, ML and REML objectives, fitted orderings depend on `y` only through the summaries); (iii) formal (direction of `Ry` uniform and independent of the summaries). | None. |
| `lem:radial-conditioning` | (a) Formal at the level of the marks, for the projection `R` of the paper; (b) formal for `s_n = σ̃_n` up to the Gaussian supremum constant (`E|d^# − 1| ≤ (2/r)^{1/2}` formal), general `s_n` and the constant `C_J = 2(6J)^{1/2}` written; (c) formal. | (c): `d_n → 1` in probability, as printed. |
| `lem:orthogonality` | Formal. | None. |
| `lem:modulus` | Formal. | None. |
| `prop:O3-sufficient` | Formal, parts (a)–(c) and the remark that (O3) implies (O3-L). | The σ-algebra of the setting is an explicit sub-σ-algebra in Lean. |
| `lem:covering`, `lem:dyadic-modulus`, `lem:finite-gaussian-limit`, `lem:constructed-functional`, `lem:localized-geometries`, `lem:tight-finite-approximation`, `lem:marked-supremum` | Formal. Where the written proofs cite van der Vaart and Wellner (Theorem 1.3.4; the existence of tight limits), Lean proves the needed facts. | None. |
| `prop:F-known` | Formal: oracle marks `(I − H)e` independent of `H V^{-1/2} y` (the information of `β̂(V)`), `N(0, I − H)`; conditional i.i.d. mark vectors; exchangeable rows; single-column and minimum-`p` bounds at every `n`, design and `B`. | Any whitener with `Wh · Vr = I`; the statistics are any measurable function of `(H V^{-1/2} y, marks)`. The remark on normalising by `‖(I − H)V^{-1/2}y‖/√(n − p)` is written. |
| `lem:linear-orderings` | Written (needs a VC covering bound for half-spaces and Dudley's bound). | – |
| `prop:F-perturbation` | Formal for fixed `B` (agreement of the fitted and oracle `p`-values with probability tending to one; the fixed-`B` bounds up to `o(1)`); the `B_n → ∞` sentence is written. | `Δ_1 → 0` for one draw, as printed; the fitted statistics are arbitrary functions of the data and the draws. |
| `thm:F-obs` | Written, except the final step (= `prop:F-perturbation`, formal); the worked examples of S5.3 are written. | – |
| `lem:anchored-supremum` | Formal for Gaussian linear processes, the case used in the paper; for general sub-Gaussian increments it is the composition of two formal results, not stated as one theorem. | None. |

## Conventions the text may mention once

* The `O`-type processes with marks `R = I − [X, Z][X, Z]⁺` are an instance of general formal
  statements about a random-effect design `G` with marks `I − G G⁺`: take `G = [Z, X]` with zero
  variance for the fixed-effect columns. Lean proves that this instance has the marks `R` and the
  covariance and predictors of the model with design `Z`.
* Processes are indexed by a copy of the real line carrying the semimetric of (O3); weak
  convergence is in the Hoffmann-Jørgensen sense (outer expectations), as in van der Vaart and
  Wellner.
* The model condition is the conditional law of `y − Xβ` given the design; Lean derives it from
  independent Gaussian random effects and errors.
* For Proposition 3 the design `[X, Z]` is one matrix with coefficients `(β, b)` of arbitrary law;
  `𝓗` is generated by `(Πy, ‖Ry‖²)`, the same σ-field as `(Πy, ‖Ry‖)`.

## Not formal

The ML/REML rates (cited); in Proposition 3 (ii) and Lemma S19 (b) the bound of the mean supremum
norm by `2(3J)^{1/2}` (hence the explicit `C_J`) and the case of a general scale; the general
spectral-function part of Lemma S16 (i); Theorem 5 up to its last step, `lem:linear-orderings`,
the `B_n → ∞` sentence of `prop:F-perturbation` and the worked examples of S5.3; the reparametrisation argument
for a design-measurable `N_n` in (E1), (E2); the remarks citing Tsirelson's theorem and the Karhunen–Loève
expansion; the numerical example after `prop:finite-rank-main` and the constant `15λ/8` (formal in
the companion paper's extension, not included here); the consistency of the minimum-`p` rule in the paragraph after the proof of `thm:power` (stated after
`thm:consistency-main`); the worked nested and crossed examples and the simulations.
