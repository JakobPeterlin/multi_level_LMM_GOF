# Paper 0 manuscript and Lean audit

The index follows the numbering of the compiled main text and supplement. Each link opens a declaration at its source. Several results use more than one declaration. The [proof map](PROOF_MAP.md) records the intermediate theorems, the representation of the model and the assumptions connecting them.

Theorem 2 allows independent observation errors with different distributions. Its main statement treats smooth scales. The supplementary indicator argument uses the logarithmic band condition and a sub-Gaussian bound. Theorem 4 works with independent profiles and a general covariance within each profile. Theorem 6 concerns Gaussian errors and allows the limiting covariance and fitted-grid measure to be random. Its rank calculation integrates over the fitting summaries. Proposition 8 treats corrected unit multipliers, including singular blocks. The finite-grid result allows a changing fitted covariance, the path extension concerns smooth columns, and the exact sign result assumes block diagonality. Theorem 10 and Proposition S27 use the actual shared draws across statistic columns.

The [full source and axiom audit](validation/check-20261120-paper0.txt) includes the shared library and the Paper 0 modules. Its label count includes superseded statements. The index lists the 38 current numbered results. The convergence rates assumed for a fit and the nondegeneracy assumptions on statistic laws are inputs to the stated results. The decimal in the crossed covariance example, the simulations and the application are numerical calculations.

## Assembled statements (27 November 2026)

For every numbered statement of the main text and of the supplement, with the three differences named below, a Lean theorem (or one theorem for each part) states the printed conclusion under the printed hypotheses. Where the index below lists the theorems for the steps of a proof, the theorem that combines them is in a module `Paper0/Assembled*.lean`; the table "Statements assembled in Lean (27 November 2026)" of the [proof map](PROOF_MAP.md) names it and says what it combines. The check of 27 November 2026 is recorded in [validation/check-20261127.txt](validation/check-20261127.txt).

<!-- EXCEPTIONS -->
Three differences remain between a printed statement and its Lean theorem. S11 `thm:estimated`: Lean takes the limit in (E2) as a tight measurable version on one probability space; the written proof constructs it from the finite-dimensional limit and the tightness of the components. S13 `prop:pvalues`: derived from the conditions of S11 and S12 for the projected processes with indicator weights, and from the limits of the processes for the other processes and weights. S16 `prop:minp-scales`: one theorem for fixed scales and a fixed number of draws; for relative scales, a growing number of draws and the implemented grid statistics every step is a Lean theorem and the written proof combines the steps.

## Statement index

| Number | Subject | LaTeX label | Principal Lean declarations |
| --- | --- | --- | --- |
| 1 | Exchangeable rows and the minimum-$p$ rule | `prop:finite-rank-main` | [minp_exchangeable](ResidualProcesses/WeakRankCalibration.lean#L171), [five_scales](Paper0/RankExample.lean#L9) |
| 2 | Fixed-prediction paths and fresh draws | `thm:fixed-path` | [fixed_prediction_limit](Paper0/FixedPathLimit.lean#L135), [actual_shift](Paper0/SlopeArguments.lean#L18), [FixedMixedOracle.common](Paper0/FixedMixedOracle.lean#L95), [FittedIndicatorBand.primary](Paper0/FittedIndicatorBand.lean#L65), [FittedMixedPaths.secondary](Paper0/FittedMixedPaths.lean#L98) |
| 3 | Criterion for unit multipliers | `prop:unit` | [multiplier_conditionalBL](Paper0/ProfileMultiplier.lean#L269), [fourth_sum](Paper0/GroupedProfiles.lean#L42) |
| 4 | Profile multipliers under within-profile dependence | `thm:whole-profile` | [projected_ranks](Paper0/ProfileRanks.lean#L116), [transfer](Paper0/ProfileFittedRanks.lean#L33) |
| 5 | Exact orthogonality | `lem:orth-main` | [residual_ordering_independent](ResidualProcesses/LMMOracle.lean#L90), [oracle_joint_law](ResidualProcesses/LMMConditionalLaw.lean#L64) |
| 6 | Oracle, primary and secondary paths | `thm:gauss-path` | [common](Paper0/RandomOrderingTheorem.lean#L50), [calibration](Paper0/PathGridRanks.lean#L25) |
| 7 | Gaussian draws and rotations | `prop:gaussian-O-main` | [rank_bounds](Paper0/ExactRotationRanks.lean#L46), [printed_bound](Paper0/OrderedGaussianBound.lean#L212), [gaussian_O_size](Paper0/TildeCalibration.lean#L171) |
| 8 | Corrected unit multipliers under Gaussian errors | `prop:gauss-unit` | [converges](Paper0/CorrectedFiniteLimit.lean#L51), [converges](Paper0/CorrectedSmoothLimit.lean#L59), [exact](Paper0/BlockSignLaw.lean#L94) |
| 9 | Mean function | `prop:mean-main` | [mean_function_quintic](ResidualProcesses/MeanFunction.lean#L521), [quintic](Paper0/HomogeneousOrdering.lean#L12), [FixedPredictionMean.mean](Paper0/FixedPredictionMean.lean#L13), [FixedPredictionMean.kernel](Paper0/FixedPredictionMean.lean#L31) |
| 10 | Consistency | `thm:consistency-main` | [ks](Paper0/OrderedPower.lean#L12), [units](Paper0/IntegratedDraws.lean#L49), [power](Paper0/MinimumRankConsistency.lean#L62) |
| S1 | Joint ranks of statistic columns | `prop:joint-statistic-ranks` | [joint_tendsto](ResidualProcesses/WeakRankJoint.lean#L351), [minp_fixed](ResidualProcesses/WeakRankCalibration.lean#L97), [minp_growing](ResidualProcesses/WeakRankCalibration.lean#L257) |
| S2 | Orthogonality and Gaussian laws | `lem:orthogonality` | [oracle_joint_law](ResidualProcesses/LMMConditionalLaw.lean#L64), [original_sample_conditional_kernel](ResidualProcesses/LMMOriginalSpace.lean#L19) |
| S3 | Increment bounds | `lem:modulus` | [canonical_metric_domination](ResidualProcesses/LMMIndicatorOracle.lean#L40), [universal_indicator_modulus](ResidualProcesses/Algebra.lean#L75) |
| S4 | Action on the residual space and fitting summaries | `lem:residual-space` | [feasible](Paper0/SpectralAction.lean#L47), [actual_fitted_ordering_summary](ResidualProcesses/LikelihoodSummaries.lean#L187), [primary_direction_law](Paper0/TildeRepresentation.lean#L123) |
| S5 | Anti-concentration | `lem:projected-anticoncentration` | [uniform_projected_cvm](ResidualProcesses/GaussianProjectedAntiConcentration.lean#L17), [uniform_ks_anticoncentration](ResidualProcesses/GaussianUniformKS.lean#L98) |
| S6 | Radial conditioning | `lem:radial-conditioning` | [general_scale](Paper0/OrderedGaussianBound.lean#L166), [radial_conditioning_bl](ResidualProcesses/RadialGeneralConditioning.lean#L827) |
| S7 | Gaussian draws for projected processes | `prop:gaussian-O` | [printed_bound](Paper0/OrderedGaussianBound.lean#L212), [gaussian_O_size](Paper0/TildeCalibration.lean#L171) |
| S8 | Sufficient ordering conditions | `prop:O3-sufficient` | [dominated_random_limit_sub](ResidualProcesses/OrderingSubMeasurability.lean#L55), [smooth_dominated_random_limit_projected](ResidualProcesses/SmoothInstances.lean#L115) |
| S9 | Oracle process on the whole line | `thm:oracle` | [original_global_indicator_limit](ResidualProcesses/LMMGlobalOracle.lean#L44), [original_global_whitened_indicator_limit](ResidualProcesses/LMMGlobalWhitened.lean#L18) |
| S10 | Projected and whitened covariance kernels | `cor:FO` | [corollary_FO](ResidualProcesses/CorollaryFO.lean#L45) |
| S11 | Estimated primary processes | `thm:estimated` | [estimated_projected_indicator](ResidualProcesses/EstimatedProcesses.lean#L138), [estimated_whitened_indicator](ResidualProcesses/EstimatedProcesses.lean#L240) |
| S12 | Secondary processes | `thm:secondary` | [secondary_projected_indicator_N](Paper0/NormalisedSecondary.lean#L59), [secondary_whitened_smooth_N](Paper0/NormalisedSecondary.lean#L459) |
| S13 | Ideal statistics and $p$-values | `prop:pvalues` | [ks_primary_law](ResidualProcesses/PValues.lean#L65), [pvalue_expansion_in_probability](ResidualProcesses/PValues.lean#L352), [mc_rejection_limit](ResidualProcesses/MonteCarlo.lean#L490) |
| S14 | Sampled KS | `lem:sampled-ks` | [grid_statistic_approximation](ResidualProcesses/SampledKolmogorovSmirnov.lean#L98), [grid_statistic_conditional_approximation](ResidualProcesses/SampledKolmogorovSmirnov.lean#L235) |
| S15 | Implemented statistics and $p$-values | `prop:implemented-pvalues` | [sampled_pvalue_uniform](ResidualProcesses/SampledKolmogorovSmirnov.lean#L370), [gridSquare_primary_from_raw_cdf](ResidualProcesses/ImplementedCvM.lean#L296) |
| S16 | Minimum-$p$ rule across scales | `prop:minp-scales` | [roots](Paper0/JointGridRanks.lean#L18), [minp_fixed_implemented](ResidualProcesses/JointScaleStatistics.lean#L433), [minp_growing_implemented](ResidualProcesses/JointScaleStatistics.lean#L512) |
| S17 | Sufficient conditions for ML and REML fits | `prop:ml-F` | [ml_reml_a_whitened_V123](ResidualProcesses/MLREMLGeneralProposition.lean#L97), [ml_reml_a_whitened_smooth](ResidualProcesses/MLREMLGeneralProposition.lean#L231), [ml_reml_a_whitened_indicator](ResidualProcesses/MLREMLGeneralProposition.lean#L266) |
| S18 | Mean function and projected bias | `prop:mean-function` | [mean_function_indicator](ResidualProcesses/MeanFunction.lean#L452), [mean_independence_cond_iff](Paper0/MeanIndependence.lean#L131) |
| S19 | Power and the fitted grid | `thm:power` | [ks](Paper0/OrderedPower.lean#L12), [p1g_of_quintic](Paper0/QuinticVisibility.lean#L117), [power](Paper0/MinimumRankConsistency.lean#L62) |
| S20 | Dyadic modulus | `lem:dyadic-modulus` | [finite_gaussian_modulus](ResidualProcesses/GaussianChaining.lean#L469), [finite_pattern_gaussian_modulus](ResidualProcesses/GaussianChaining.lean#L581) |
| S21 | Anchored supremum | `lem:anchored-supremum` | [tail](Paper0/AnchoredIncrements.lean#L11) |
| S22 | Indicator statistics, including ties | `lem:implemented-indicator` | [ks_eq_sorted_prefix_max](ResidualProcesses/TiedIndicatorStatistics.lean#L235), [factor](Paper0/CellOrderings.lean#L24) |
| S23 | Quantile coverings | `lem:covering` | [quantile_covering_bound](ResidualProcesses/CDFGeometry.lean#L56) |
| S24 | Finite-dimensional Gaussian limits | `lem:finite-gaussian-limit` | [distribution_limit_of_factor_laws](ResidualProcesses/MixedGaussianLimits.lean#L125), [exists_countable_mixed_gaussian](ResidualProcesses/MixedGaussianConstruction.lean#L58) |
| S25 | Construction of the functional limit | `lem:constructed-functional` | [exists_precompact_functional_limit](ResidualProcesses/PrecompactFunctionalLimits.lean#L57) |
| S26 | Localised geometries | `lem:localized-geometries` | [exists_localized_functional_limit](ResidualProcesses/LocalizedGeometry.lean#L50) |
| S27 | Tight finite approximations | `lem:tight-finite-approximation` | [tight_finite_approximation](ResidualProcesses/CompactPathApproximation.lean#L78), [bounded_continuous_limit_of_lipschitz](ResidualProcesses/OuterWeakConvergence.lean#L280) |
| S28 | Marked supremum | `lem:marked-supremum` | [marked_cdf_sup_tail](ResidualProcesses/GaussianSupremum.lean#L104) |
