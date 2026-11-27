# Statement changes in the Lean development of paper 0

## 16 November 2026: assembly and audit

* No vendored module of `ResidualProcesses/` was changed: all 306 are byte-identical to the built
  base library (`check.py`, step 2). No formal statement of the base library was restated, weakened
  or strengthened.
* The hypothesis audit found no vacuous or unsatisfiable hypothesis and no cited theorem stated as
  a hypothesis, so nothing was repaired.
* New module `Paper0/RMarks.lean`: the identification of the `R`-mark processes of paper 0 with the
  general formal statements (design `[Z, X]` with zero variance for the fixed-effect columns,
  columns reindexed by `Fin J`), previously a written block computation, is formal
  (`P0.RMarks.rInstance`). This adds a formal result; it changes no statement.
* New modules `Paper0/AuditModel.lean`, `Paper0/AuditLimits.lean`, `Paper0/AuditStatistics.lean`,
  `Paper0/AuditEstimation.lean`: satisfiability witnesses of the audit.
* Mapping corrections relative to the proof maps of the companion papers (no formal change):
  `prop:O3-sufficient` has parts (a), (b), (c) in the current text, mapped to the formal parts
  called (a), (c), (d) in the older maps; `prop:finite-rank-main` is mapped to
  `WeakRankCalibration.minp_exchangeable`, which states the proposition itself, in addition to its
  ingredients in `DataDrivenRanks`; the relative-scale modules `ScaleConvolutionLemma`,
  `ScaleConvolutionModel`, `ScaleConvolutionRelative`, `ScaleConvolutionSecondary`,
  `ScaleConvolutionSecondaryF` are included for `prop:minp-scales` (relative scales).

## 17 November 2026: the new Proposition 3, Proposition 4, the normalisation `N_n`

* No vendored module was changed; all 306 remain byte-identical to the built base library. No
  statement of the base library was restated, weakened or strengthened.
* New module `Paper0/TildeCalibration.lean`: Proposition `prop:gaussian-O-main` (iii) for the marks
  `R y/σ̃` (`gaussian_O_size`), derived from `DimensionRadialCalibration.general_scale_calibration_dim`
  with `A = D = R` and the summary-measurable scale `σ̃²` (`tildeVar`). The base theorem's noise
  hypothesis is discharged (`tilde_noise_converges`). The base theorem's fixed `p` is not a
  restriction: it is applied with `p = 0` and the whole design `W = [X, Z]` as its random-effect
  design (`combined_design`, `combined_noiseProjection`).
* New module `Paper0/TildeRepresentation.lean`: part (i) of the proposition (`representation` and
  its ingredients), Lemma `lem:radial-conditioning` (a) in mark form, Lemma `lem:residual-space`
  (iii).
* New module `Paper0/FKnown.lean`: Proposition `prop:F-known` (`F_known`), conditioning on
  `H V^{-1/2} y` (the information of `β̂(V)` under full column rank).
* New module `Paper0/NormalisedSecondary.lean`: the eight secondary and consistency theorems of the
  base library restated with (S1), (S3), (S4), (P0) for `M_n S#` and the reparametrised coefficient
  function, `M_n` any random invertible matrix (the paper's `N̂_n` normalisation); proofs are the
  base proofs with the identity `Ŵ# = W# − Âᵀ S#` rewritten by `correction_reparam`. This adds
  formal results; the base theorems are the case `M_n = I`.
* New audit modules `Paper0/AuditGaussianO.lean`, `Paper0/AuditFixedPart.lean`,
  `Paper0/AuditNormalised.lean` (satisfiability witnesses); `tools/classify.py` extended (class (d)
  for the invertibility of `M_n` and the whitener identity; class (c) for the tightness hypothesis of
  the `N`-form secondary theorems, as for the base ones).
* Mapping changes: `prop:gaussian-O-main` no longer lists `lem:projected-noise`; `lem:residual-space`
  is mapped (formal in part); the six labels of 17 November 2026 (`prop:F-known-main`,
  `thm:F-obs-main`, `prop:F-known`, `lem:linear-orderings`, `prop:F-perturbation`, `thm:F-obs`) are
  in `PROOF_MAP.md`; the rows of `thm:estimated`, `thm:secondary`, `thm:power`, `prop:minp-scales`
  state the normalisation scope (convention 9) instead of "as printed".

## 17 November 2026, third pass: `prop:F-perturbation`, the rate of Proposition 3 (ii), `N̂_n` forms

* No vendored module was changed. New modules `Paper0/FPerturbation.lean` (`prop:F-perturbation`
  for fixed `B`: `F_perturbation`, from the abstract `perturbation_agree` and `oracle_perturbation`;
  the oracle structure is `FKnown.F_known`, the oracle anti-concentration and atomlessness are
  `GaussianContractionContinuity.random_secondary_continuity` under (PN)), `Paper0/TildeBL.lean`
  (`bl_rate_two`: the rate of Proposition 3 (ii) up to the Gaussian supremum constant;
  `fourth_moment`, `normalSquareVariance_eq_two`, `tilde_noise_tail_two`) and
  `Paper0/AuditFPerturbation.lean`; `Paper0/AuditGaussianO.lean` gains `bl_rate_instance`;
  `Paper0/NormalisedSecondary.lean` gains `grid_consistency_projected_smooth_N`,
  `grid_consistency_whitened_smooth_N` and `path_identity_N`.
* `tools/classify.py`: class (c) for the hypotheses of `oracle_perturbation` and
  `perturbation_agree` that `F_perturbation` discharges; class (d) for the whitener identity of
  `F_perturbation` and for the bounded-Lipschitz test-function conditions of `TildeBL`.
* Mapping changes: `prop:F-perturbation` from written to formal (fixed `B`); `thm:F-obs`,
  `thm:F-obs-main` formal in their last step; `prop:gaussian-O` (ii) and `lem:radial-conditioning`
  (b) formal up to the Gaussian supremum constant; `prop:minp-scales` and `thm:power` cover the
  `N̂_n` form (joint statement through the abstract joint theorem, implemented statistic).

## 18 November 2026: numbering of the main text only

* Section 3 of the paper now gives the comparison with an exact test first. No statement and no
  Lean declaration changed; the labels are unchanged. Main-text numbers before -> after:
  `prop:gaussian-O-main` 10 -> 3, `prop:F-known-main` 11 -> 4, `thm:F-obs-main` 12 -> 5,
  `thm:oracle-main` 3 -> 6, `cor:groups-main` 4 -> 7, `thm:estimated-main` 5 -> 8,
  `thm:secondary-main` 6 -> 9, `prop:pvalues-main` 7 -> 10, `prop:minp-main` 8 -> 11,
  `prop:ml-F-main` 9 -> 12. The numbers in this file, `README.md` and `SCOPE_FOR_TEXT.md` were
  updated; the supplement's numbering is unchanged.

## 18 November 2026, later: the short version of the paper (no change in this folder's Lean sources)

* The paper was shortened for submission; the long version is commit 108db19 of the paper's
  repository. No vendored module and no `Paper0` module was changed, added or removed; `check.py`
  was not rerun (its inputs from this folder are unchanged; the 16 theorem-like labels of the short
  manuscript are all in `PROOF_MAP.md`, verified with the label rule of `check.py`).
* Statements removed from the paper, kept in the library and in `PROOF_MAP.md` for a later paper
  (30 labels): `prop:F-known-main`, `thm:F-obs-main`, `thm:oracle-main`, `cor:groups-main`,
  `thm:estimated-main`, `thm:secondary-main`, `prop:pvalues-main`, `prop:minp-main`,
  `prop:ml-F-main`, `prop:O3-sufficient`, `thm:oracle`, `cor:FO`, `thm:estimated`, `thm:secondary`,
  `prop:pvalues`, `lem:sampled-ks`, `prop:implemented-pvalues`, `prop:minp-scales`, `prop:ml-F`,
  `lem:projected-noise`, `prop:F-known`, `lem:linear-orderings`, `prop:F-perturbation`,
  `thm:F-obs`, `lem:covering`, `lem:finite-gaussian-limit`, `lem:constructed-functional`,
  `lem:localized-geometries`, `lem:tight-finite-approximation`, `lem:marked-supremum`.
* Printed statements restated (formal counterparts unchanged; details in the note at the top of
  `PROOF_MAP.md`): `lem:orth-main` (orthogonality only), `lem:orthogonality` (no sentence on `F`),
  `lem:modulus` (projected processes; any ordering vector and projection),
  `lem:implemented-indicator` (last sentence dropped), `prop:mean-function` and `prop:mean-main`
  (projected processes; part (a) is the case `S = ∅`), `thm:power` and `thm:consistency-main`
  (projected processes; hypotheses a fit that exists with probability tending to one and
  (P1)–(P3); (S1), (P0) dropped; conditional tightness as a tail bound for every data set).
* Two points of formal status recorded for the first time: (1) the printed `thm:power` is an
  instance of the formal consistency theorems with the design `[Z, X]` as the design of the marks
  and no fixed-effect columns, a written instantiation; (2) the last assertion of
  `prop:mean-function` (c) is formal for indicator weights only
  (`MeanFunction.homogeneous_covariance_mean_zero`), written for finite scales. The paragraph on
  root CvM consistency after `thm:power` was and is written (the section of the long version did
  not list it among the written steps).
* Numbering. Main text: `prop:finite-rank-main` 1, `lem:orth-main` 2, `prop:gaussian-O-main` 3,
  `prop:mean-main` 13 -> 4, `thm:consistency-main` 14 -> 5. Supplement: `lem:orthogonality` S1,
  `lem:modulus` S2, `lem:residual-space` S16 -> S3, `lem:projected-anticoncentration` S18 -> S4,
  `lem:radial-conditioning` S19 -> S5, `prop:gaussian-O` S20 -> S6, `prop:mean-function`
  S15 -> S7, `thm:power` S14 -> S8, `lem:dyadic-modulus` S26 -> S9, `lem:anchored-supremum`
  S31 -> S10, `lem:implemented-indicator` S9 -> S11. Sections of the supplement: S1 setting, S2
  proofs for Sections 2 and 3, S3 alternatives, S4 auxiliary lemmas, S5 simulations and
  application, S6 formal verification (formerly S1 to S8 with the limit theory in S2 and `F` in
  S5).

## 19 November 2026 — within-profile covariance

Theorem 4 adds calibration from independent profile errors with arbitrary within-profile covariance. The current proof map distinguishes its fitted-design steps, finite-grid limits and the rank test from the earlier continuous-path statements. Additional byte-identical base modules supply the non-Gaussian multiplier CLT, bounded-Lipschitz bounds and finite-grid rank calibration.

## 23 November 2026 — order of the supplement

The sections of the supplement were reordered; no statement, proof or label changed. Sections, old → new: setting S2 → S1, proofs for Sections 2 and 5 S3 → S2, fixed-prediction limits and unit multipliers S1 → S3, Gaussian approximation conditions S8 → S4, oracle, primary and secondary limits S9 → S5, alternatives S4 → S6, auxiliary lemmas S5 → S7, simulations and application S6 → S8, formal verification S7 → S9. Numbered statements: S1 to S7 keep their numbers; `prop:O3-sufficient` to `prop:ml-F` S19–S28 → S8–S17; `prop:mean-function` S8 → S18, `thm:power` S9 → S19; `lem:dyadic-modulus` to `lem:marked-supremum` S10–S18 → S20–S28. The statement index of `MANUSCRIPT_AUDIT.md` and the numbers in the current-manuscript part of `PROOF_MAP.md` follow the new order; the historical records keep their old numbers.

## 27 November 2026 — assembled statements

No vendored module and no existing `Paper0` module was changed, and no manuscript statement was changed. New modules `Paper0/Assembled*.lean` state and prove the combinations of earlier theorems that the written proofs performed, so that for every numbered statement of the main text, and for the supplement statements listed in the table "Statements assembled in Lean (27 November 2026)" of `PROOF_MAP.md`, a Lean theorem (or one per part) has the printed hypotheses and the printed conclusion. Points of form of the new theorems:

* `thm:fixed-path`: the Gram limit and the diffuseness condition are pointwise in the threshold and the lower bound on the oracle range is eventual, all weaker than printed; the percentile rules are indexed by a positive sample size.
* `prop:unit`: the number of units at stage `n` is `n`; `K` positive semidefinite.
* `thm:whole-profile`: the fit is a GLS fit at any working covariance `v I + Z D Zᵀ` (`IsGLS`), the relative scales use type 7 percentiles, and the statistics are continuous and positively homogeneous functions of the grid vector (proved for the KS and root CvM columns). The KS statistic is the maximum over the grid points of a profile.
* `thm:gauss-path`, `prop:gaussian-O` (ii), `prop:gauss-unit`, the rotation test: the conditional law given the summaries is identified through the product law of the summaries and the direction (`primary_direction_law`, `ensemble`), as elsewhere in the library; no disintegration kernel into the path space is constructed.
* `thm:consistency-main`: the weights are antitone in the fitted position; for root CvM the mean path is square integrable for the threshold measure; the grid statistic with indicator weights is stated for one column.
* `lem:residual-space` (ii): "the fit is a function of the summaries" is the statement that the sets of minimisers of the ML and REML criteria are.
* `lem:radial-conditioning` (c): the path space carries its Borel σ-field; the conditional law is given fibrewise.
* Measurability inputs of the combined theorems are kept as hypotheses.

