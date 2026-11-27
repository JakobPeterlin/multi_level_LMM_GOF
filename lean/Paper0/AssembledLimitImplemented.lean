import Paper0.AssembledLimitPValues
import ResidualProcesses.SampledKolmogorovSmirnov
import ResidualProcesses.TiedIndicatorStatistics
import ResidualProcesses.JointScalePrimary

/-! **Supplementary Proposition `prop:implemented-pvalues`** (sections/si-shared-limits.tex):
calibration of the implemented statistics `K_n(w) = max_i |w(u_i)|` and
`C_n(w) = n⁻¹ Σ_i w(u_i)²` on the fitted-value grid, composed.

The printed proposition assumes the primary and conditional secondary process limits (with the
same deterministic limit law), so these are hypotheses here; every further step is a library
theorem:

* `sampled_ks_limits`, `sampled_ks_pvalues` (grid KS, coverage route of `lem:sampled-ks`):
  the process limits on the whole index set are restricted to the target set `𝒯` (continuous
  mapping), then `SampledKolmogorovSmirnov.sampled_primary_limit`,
  `SampledKolmogorovSmirnov.sampled_conditional_limit`, and the p-value chain
  `P0.AssembledLimitPValues.pvalues_of_statistic_limits` (`pvalue_expansion_in_probability`,
  `pvalue_uniform`, `MonteCarlo.mc_rejection_limit`): the fixed-`B` limit `⌊α(B+1)⌋/(B+1)`;
* `cvm_raw_cdf_mc_limit` (CvM, raw-cdf route): `ImplementedCvM.gridRoot_pvalue_expansion`,
  `ImplementedCvM.gridSquare_primary_from_raw_cdf`, `MonteCarlo.mc_rejection_limit` and the
  exact count identities `ImplementedCvM.gridRSS_mc_count_eq`, `gridRoot_mc_count_eq`: the
  fixed-`B` limit for the stored root sum of squares and for the root mean square;
  `cvm_euclidean_mc_limit`: the same under the empirical-integration premise;
* `implemented_ks_projected_indicator`, `implemented_pvalues_ks_projected_indicator` (the
  indicator-weight sentence): for indicator weights the implemented statistic, the maximum over
  complete tie blocks, equals the whole-line supremum exactly
  (`TiedIndicatorStatistics.ks_eq_path_norm`, of which `ks_eq_projected_path_norm` is the case
  of projected marks), so the conclusions of `prop:pvalues`(i), (iii) hold for it under the
  hypotheses of that proposition, with no grid-coverage assumption. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal NNReal MatrixOrder Real Matrix.Norms.L2Operator

namespace P0.AssembledLimitImplemented

open ResidualProcesses BoundedProcesses PrimaryCorrection LMMGlobalOracle LMMIndicatorOracle
  LMMOracle GeneralProjection LMMWhitening LMMWhitenedIndicators SecondaryProcesses LMMFiniteLaws
  LMMFiniteIndicators MixedGaussianConstruction RandomLMMOracle RandomLMMWhitening
  GaussianMatrixTransforms StochasticBounds ProjectionMeasurability GaussianLinear RandomLMMKernels
  OuterExpectation OuterWeakConvergence PValues MonteCarlo Consistency SampledKolmogorovSmirnov
  TiedIndicatorStatistics

/-! ### The grid KS statistic: coverage route -/

section Sampled

variable {Ω Ω' S T : Type*} {I Ξ : ℕ → Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [∀ n, MeasurableSpace (Ξ n)]
  [MeasurableSpace (BoundedPath T)] [BorelSpace (BoundedPath T)]
  [MeasurableSpace (BoundedPath S)] [BorelSpace (BoundedPath S)]

omit [MeasurableSpace (BoundedPath T)] [BorelSpace (BoundedPath T)]
  [MeasurableSpace (BoundedPath S)] [BorelSpace (BoundedPath S)] in
theorem precompose_lipschitz (b : S → T) : LipschitzWith 1 (precompose b) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    have h : precompose b x-precompose b y = precompose b (x-y) :=
      ((precomposeCLM b).map_sub x y).symm
    rw [h]
    exact precompose_norm_le b (x-y)

omit [MeasurableSpace (BoundedPath T)] [BorelSpace (BoundedPath T)]
  [MeasurableSpace (BoundedPath S)] [BorelSpace (BoundedPath S)] in
theorem precompose_continuous (b : S → T) : Continuous (precompose b) :=
  (precompose_lipschitz b).continuous

/-- **Proposition `prop:implemented-pvalues`, grid KS, statistic limits.**  From the primary
and conditional secondary process limits on the whole index set `T` (the same limit `Y`), the
coverage hypothesis of `lem:sampled-ks` (`hcover`: every grid point within `δ` of `𝒯 = range b`
and conversely, with probability tending to one) and the asymptotic `d`-equicontinuity of the
primary (`hmod`) and, conditionally, of the secondary process (`hmodsec`): the grid statistic
`K_n` converges to `sup_{t∈𝒯} |Y(t)|`, and its conditional law converges to the law of the same
variable.  Restriction to `𝒯` by continuous mapping, then
`SampledKolmogorovSmirnov.sampled_primary_limit` and `sampled_conditional_limit`. -/
theorem sampled_ks_limits
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (X : ℕ → Ω → BoundedPath T)
    (W : (n : ℕ) → Ω → Ξ n → BoundedPath T) (hW : ∀ n ω, Measurable (W n ω))
    (Y : Ω' → BoundedPath T) (hY : Measurable Y)
    (a : (n : ℕ) → Ω → I n → T) (b : S → T) (d : T → T → ℝ)
    (hcover : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P
      {ω | ¬(Covers d (a n ω) b δ ∧ Covers d b (a n ω) δ)}) atTop (𝓝 0))
    (hmod : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, P {ω | ∃ s t, d s t ≤ δ ∧ ε < |X n ω s-X n ω t|} <
        ENNReal.ofReal η)
    (hmodsec : ∀ ε η γ : ℝ, 0 < ε → 0 < η → 0 < γ → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, P {ω | η < (ν n).real
        {ξ | ∃ s t, d s t ≤ δ ∧ ε < |W n ω ξ s-W n ω ξ t|}} < ENNReal.ofReal γ)
    (hprimary : ∀ f : BoundedContinuousFunction (BoundedPath T) ℝ,
      Tendsto (fun n ↦ boundedUpperMean P (X n) f) atTop (𝓝 (∫ ω, f (Y ω) ∂Q)))
    (hsecondary : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ h : BoundedContinuousFunction (BoundedPath T) ℝ,
        LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (W n ω ξ) ∂ν n)-(∫ x, h (Y x) ∂Q)|}) atTop (𝓝 0)) :
    (∀ h : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n ↦ boundedUpperMean P (fun ω ↦ gridStatistic (a n ω) (X n ω)) h) atTop
        (𝓝 (∫ x, h x ∂(Q.map (fun x ↦ ‖precompose b (Y x)‖))))) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (gridStatistic (a n ω) (W n ω ξ)) ∂ν n)-
          (∫ x, h x ∂(Q.map (fun x ↦ ‖precompose b (Y x)‖)))|}) atTop (𝓝 0) := by
  have hYS : Measurable (fun x ↦ precompose b (Y x)) :=
    (precompose_continuous b).measurable.comp hY
  have hint (h : BoundedContinuousFunction ℝ ℝ) :
      ∫ x, h x ∂(Q.map (fun x ↦ ‖precompose b (Y x)‖)) = ∫ x, h ‖precompose b (Y x)‖ ∂Q :=
    integral_map hYS.norm.aemeasurable h.continuous.measurable.aestronglyMeasurable
  -- restriction of the process limits to the target set
  have hprimS : ∀ f : BoundedContinuousFunction (BoundedPath S) ℝ,
      Tendsto (fun n ↦ boundedUpperMean P (fun ω ↦ precompose b (X n ω)) f) atTop
        (𝓝 (∫ ω, f (precompose b (Y ω)) ∂Q)) := by
    intro f
    simp_rw [JointScalePrimary.boundedUpperMean_comp P _ (precompose b) (precompose_continuous b)]
    exact hprimary _
  have hsecS : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ h : BoundedContinuousFunction (BoundedPath S) ℝ,
        LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (precompose b (W n ω ξ)) ∂ν n)-(∫ x, h (precompose b (Y x)) ∂Q)|})
        atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hsecondary ε hε)
      (fun _ ↦ bot_le) (fun n ↦ measure_mono ?_)
    rintro ω ⟨h, hl, hb, hgap⟩
    refine ⟨h.compContinuous ⟨precompose b, precompose_continuous b⟩,
      by simpa using hl.comp (precompose_lipschitz b), fun y ↦ hb _, ?_⟩
    simpa using hgap
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [hint]
    exact sampled_primary_limit P Q X (fun x ↦ precompose b (Y x)) hYS a b d hcover hmod hprimS h
  · simp only [hint]
    exact sampled_conditional_limit P ν W hW (fun _ ↦ Q) (fun _ x ↦ precompose b (Y x)) a b d
      hcover hmodsec hsecS

/-- **Proposition `prop:implemented-pvalues`, grid KS, p-values.**  Under the hypotheses of
`sampled_ks_limits` and continuity of the distribution function of `sup_{t∈𝒯} |Y(t)|`, the
conditional p-value of the grid statistic satisfies `p_n = 1 − Φ(K_n) + o_p(1)`, it is
asymptotically uniform, and for every fixed `B` the Monte Carlo rejection probability with `B`
conditionally independent secondary draws tends to `⌊α(B+1)⌋/(B+1)`.
Combines `sampled_ks_limits` with `P0.AssembledLimitPValues.pvalues_of_statistic_limits`. -/
theorem sampled_ks_pvalues
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (X : ℕ → Ω → BoundedPath T)
    (W : (n : ℕ) → Ω → Ξ n → BoundedPath T) (hW : ∀ n ω, Measurable (W n ω))
    (Y : Ω' → BoundedPath T) (hY : Measurable Y)
    (a : (n : ℕ) → Ω → I n → T) (b : S → T) (d : T → T → ℝ)
    (hcover : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P
      {ω | ¬(Covers d (a n ω) b δ ∧ Covers d b (a n ω) δ)}) atTop (𝓝 0))
    (hmod : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, P {ω | ∃ s t, d s t ≤ δ ∧ ε < |X n ω s-X n ω t|} <
        ENNReal.ofReal η)
    (hmodsec : ∀ ε η γ : ℝ, 0 < ε → 0 < η → 0 < γ → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, P {ω | η < (ν n).real
        {ξ | ∃ s t, d s t ≤ δ ∧ ε < |W n ω ξ s-W n ω ξ t|}} < ENNReal.ofReal γ)
    (hprimary : ∀ f : BoundedContinuousFunction (BoundedPath T) ℝ,
      Tendsto (fun n ↦ boundedUpperMean P (X n) f) atTop (𝓝 (∫ ω, f (Y ω) ∂Q)))
    (hsecondary : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ h : BoundedContinuousFunction (BoundedPath T) ℝ,
        LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (W n ω ξ) ∂ν n)-(∫ x, h (Y x) ∂Q)|}) atTop (𝓝 0))
    (hc : Continuous (cdfReal (Q.map (fun x ↦ ‖precompose b (Y x)‖)))) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ε < |(ν n).real {ξ | gridStatistic (a n ω) (X n ω) ≤ gridStatistic (a n ω) (W n ω ξ)}-
        (1-cdfReal (Q.map (fun x ↦ ‖precompose b (Y x)‖)) (gridStatistic (a n ω) (X n ω)))|})
      atTop (𝓝 0)) ∧
    (∀ α ∈ Set.Ioo (0:ℝ) 1,
      Tendsto (fun n ↦ upperMean P (Set.indicator {ω | (ν n).real
        {ξ | gridStatistic (a n ω) (X n ω) ≤ gridStatistic (a n ω) (W n ω ξ)} ≤ α}
        (fun _ ↦ (1:ℝ)))) atTop (𝓝 α) ∧
      Tendsto (fun n ↦ upperMean P (Set.indicator {ω | α < (ν n).real
        {ξ | gridStatistic (a n ω) (X n ω) ≤ gridStatistic (a n ω) (W n ω ξ)}}
        (fun _ ↦ (1:ℝ)))) atTop (𝓝 (1-α))) ∧
    ∀ α ∈ Set.Ioo (0:ℝ) 1, ∀ B : ℕ,
      Tendsto (fun n ↦ upperMean P (fun ω ↦ (Measure.pi (fun _ : Fin B ↦ ν n)).real
        {ξs | mcPValue B (gridStatistic (a n ω) (X n ω))
          (fun ξ ↦ gridStatistic (a n ω) (W n ω ξ)) ξs ≤ α}))
        atTop (𝓝 ((Nat.floor (α*((B:ℝ)+1)) : ℝ)/((B:ℝ)+1))) := by
  obtain ⟨hT, hS⟩ := sampled_ks_limits P Q ν X W hW Y hY a b d hcover hmod hmodsec hprimary
    hsecondary
  have hSm : ∀ n ω, Measurable (fun ξ ↦ gridStatistic (a n ω) (W n ω ξ)) := fun n ω ↦
    ((precomposeCLM (a n ω)).continuous.norm.measurable).comp (hW n ω)
  exact AssembledLimitPValues.pvalues_of_statistic_limits P ν
    (fun n ω ξ ↦ gridStatistic (a n ω) (W n ω ξ)) hSm (fun n ω ↦ gridStatistic (a n ω) (X n ω))
    _ hc hT hS

end Sampled

/-! ### The implemented CvM statistic: fixed-`B` Monte Carlo limits -/

section CvM

open CDFCvMLimits CramerVonMises ImplementedCvM

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {Ξ : ℕ → Type*}
  [∀ n, MeasurableSpace (Ξ n)]

/-- The Monte Carlo p-value of the stored root sum of squares is that of the squared empirical
statistic (`ImplementedCvM.gridRSS_mc_count_eq`). -/
theorem mcPValue_gridRSS {n B : ℕ} {Ξ' : Type*} (u : Fin n → ℝ) (hn : 1 ≤ n) (f : ℝ → ℝ)
    (g : Ξ' → ℝ → ℝ) (ξs : Fin B → Ξ') :
    mcPValue B (gridRSS u f) (fun ξ ↦ gridRSS u (g ξ)) ξs =
      mcPValue B (gridSquare u f) (fun ξ ↦ gridSquare u (g ξ)) ξs := by
  classical
  have h := gridRSS_mc_count_eq u hn f (fun b ↦ g (ξs b))
  unfold mcPValue
  convert congrArg (fun k : ℕ ↦ (1+(k:ℝ))/((B:ℝ)+1)) h using 4

/-- The Monte Carlo p-value of the root mean square is that of the squared statistic
(`ImplementedCvM.gridRoot_mc_count_eq`). -/
theorem mcPValue_gridRoot {n B : ℕ} {Ξ' : Type*} (u : Fin n → ℝ) (f : ℝ → ℝ)
    (g : Ξ' → ℝ → ℝ) (ξs : Fin B → Ξ') :
    mcPValue B (gridRoot u f) (fun ξ ↦ gridRoot u (g ξ)) ξs =
      mcPValue B (gridSquare u f) (fun ξ ↦ gridSquare u (g ξ)) ξs := by
  classical
  have h := gridRoot_mc_count_eq u f (fun b ↦ g (ξs b))
  unfold mcPValue
  convert congrArg (fun k : ℕ ↦ (1+(k:ℝ))/((B:ℝ)+1)) h using 4

/-- **Proposition `prop:implemented-pvalues`, CvM, raw-cdf route, fixed `B`.**  Under the
primary and conditional secondary process limits (the same limit `Y` with almost surely
uniformly continuous paths in `d_Q(s,t) = |Q(s) − Q(t)|^{1/2}`, `Index F`), uniform convergence
in probability of the raw fitted-value cdf `Q_n` to the continuous cdf `F`, and continuity of
the distribution function of the limiting statistic `∫ Y² dF`, the Monte Carlo rejection
probability with `B` secondary draws of the stored root sum of squares `C_RSS = (Σ w(u_i)²)^{1/2}`,
and of the root mean square `C_n^{1/2}`, tends to `⌊α(B+1)⌋/(B+1)`.
Combines `ImplementedCvM.gridRoot_pvalue_expansion`, `ImplementedCvM.gridSquare_primary_from_raw_cdf`,
`MonteCarlo.mc_rejection_limit` and the count identities `gridRSS_mc_count_eq`,
`gridRoot_mc_count_eq`. -/
theorem cvm_raw_cdf_mc_limit (F : ProbabilityMeasure ℝ)
    (hc : Continuous (cdfReal (F : Measure ℝ)))
    [MeasurableSpace (BoundedPath (Index F))] [BorelSpace (BoundedPath (Index F))]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (N : ℕ → ℕ) (hN : ∀ n, 1 ≤ N n) (u : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (W : ℕ → Ω → BoundedPath (Index F)) (V : (n : ℕ) → Ω → Ξ n → BoundedPath (Index F))
    (Y : Ω' → BoundedPath (Index F))
    (hV : ∀ n ω, Measurable (V n ω))
    (hVpath : ∀ n ω ξ, Measurable (fun s : Index F ↦ V n ω ξ s))
    (hY : Measurable Y) (htY : IsTightMeasureSet {Q.map Y})
    (hYU : ∀ᵐ x ∂Q, UniformContinuous (fun s ↦ Y x s))
    (hWpath : ∀ n ω, Measurable (fun s : Index F ↦ W n ω s))
    (hconv : ∀ f : BoundedContinuousFunction (BoundedPath (Index F)) ℝ,
      Tendsto (fun n ↦ boundedUpperMean P (W n) f) atTop (𝓝 (∫ x, f (Y x) ∂Q)))
    (hcond : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ f : BoundedContinuousFunction (BoundedPath (Index F)) ℝ,
        LipschitzWith 1 f ∧ (∀ y, |f y| ≤ 1) ∧
        ε < |(∫ ξ, f (V n ω ξ) ∂ν n)-(∫ x, f (Y x) ∂Q)|}) atTop (𝓝 0))
    (hF : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P {ω | ∃ x,
      η < |((Finset.univ.filter (fun i ↦ u n ω i ≤ x)).card : ℝ)/N n-
        cdfReal (F : Measure ℝ) x|}) atTop (𝓝 0))
    (hcT : Continuous (cdfReal (limitLaw F Q Y))) (α : ℝ) (hα : α ∈ Set.Ioo (0:ℝ) 1)
    (B : ℕ) :
    Tendsto (fun n ↦ upperMean P (fun ω ↦ (Measure.pi (fun _ : Fin B ↦ ν n)).real
        {ξs | mcPValue B (gridRSS (u n ω) (fun t ↦ W n ω t))
          (fun ξ ↦ gridRSS (u n ω) (fun t ↦ V n ω ξ t)) ξs ≤ α}))
      atTop (𝓝 ((Nat.floor (α*((B:ℝ)+1)) : ℝ)/((B:ℝ)+1))) ∧
    Tendsto (fun n ↦ upperMean P (fun ω ↦ (Measure.pi (fun _ : Fin B ↦ ν n)).real
        {ξs | mcPValue B (gridRoot (u n ω) (fun t ↦ W n ω t))
          (fun ξ ↦ gridRoot (u n ω) (fun t ↦ V n ω ξ t)) ξs ≤ α}))
      atTop (𝓝 ((Nat.floor (α*((B:ℝ)+1)) : ℝ)/((B:ℝ)+1))) := by
  let := limitLaw_probability F Q Y
  have hS : ∀ n ω, Measurable (fun ξ ↦ gridSquare (u n ω) (fun t ↦ V n ω ξ t)) := by
    intro n ω
    unfold gridSquare
    exact Measurable.div_const (Finset.measurable_sum _ (fun i _ ↦
      (SecondaryTransfer.eval_measurable (V n ω) (hV n ω) (u n ω i : Index F)).pow_const 2)) _
  have hE := gridRoot_pvalue_expansion F hc P Q ν N hN u W V Y hV hVpath hY htY hYU hcond hF hcT
  simp_rw [gridRoot_tail_eq] at hE
  have hT : ∀ h : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n ↦ boundedUpperMean P (fun ω ↦ gridSquare (u n ω) (fun t ↦ W n ω t)) h)
        atTop (𝓝 (∫ x, h x ∂limitLaw F Q Y)) := by
    intro h
    rw [integral_limitLaw F hc Q Y hY hYU h]
    exact gridSquare_primary_from_raw_cdf F hc P Q N hN u W Y hY htY hYU hWpath hconv hF h
  have hmc := mc_rejection_limit P ν (fun n ω ξ ↦ gridSquare (u n ω) (fun t ↦ V n ω ξ t)) hS
    (fun n ω ↦ gridSquare (u n ω) (fun t ↦ W n ω t)) (limitLaw F Q Y) hcT hT hE hα B
  constructor
  · simp only [mcPValue_gridRSS _ (hN _)]
    exact hmc
  · simp only [mcPValue_gridRoot]
    exact hmc

/-- **Proposition `prop:implemented-pvalues`, CvM, empirical-integration route, fixed `B`.**
As `cvm_raw_cdf_mc_limit` with an arbitrary deterministic probability measure `μ` (atoms
allowed), ordinary threshold distance, almost surely uniformly continuous limit paths and the
empirical-integration premise `(H)` (`ImplementedCvM.EuclideanIntegration`).
Combines `ImplementedCvM.gridSquare_primary_euclidean`,
`ImplementedCvM.gridSquare_conditional_euclidean`, `PValues.pvalue_expansion_in_probability`,
`MonteCarlo.mc_rejection_limit` and `gridRSS_mc_count_eq`. -/
theorem cvm_euclidean_mc_limit [MeasurableSpace (BoundedPath ℝ)] [BorelSpace (BoundedPath ℝ)]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (N : ℕ → ℕ) (hN : ∀ n, 1 ≤ N n) (u : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (W : ℕ → Ω → BoundedPath ℝ) (V : (n : ℕ) → Ω → Ξ n → BoundedPath ℝ) (Y : Ω' → BoundedPath ℝ)
    (hV : ∀ n ω, Measurable (V n ω))
    (hY : Measurable Y) (htY : IsTightMeasureSet {Q.map Y})
    (hYU : ∀ᵐ x ∂Q, UniformContinuous (fun s ↦ Y x s))
    (hconv : ∀ f : BoundedContinuousFunction (BoundedPath ℝ) ℝ,
      Tendsto (fun n ↦ boundedUpperMean P (W n) f) atTop (𝓝 (∫ x, f (Y x) ∂Q)))
    (hcond : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ f : BoundedContinuousFunction (BoundedPath ℝ) ℝ,
        LipschitzWith 1 f ∧ (∀ y, |f y| ≤ 1) ∧
        ε < |(∫ ξ, f (V n ω ξ) ∂ν n)-(∫ x, f (Y x) ∂Q)|}) atTop (𝓝 0))
    (hH : EuclideanIntegration P μ N u)
    (hcT : Continuous (cdfReal (euclideanLimitLaw Q μ Y))) (α : ℝ) (hα : α ∈ Set.Ioo (0:ℝ) 1)
    (B : ℕ) :
    Tendsto (fun n ↦ upperMean P (fun ω ↦ (Measure.pi (fun _ : Fin B ↦ ν n)).real
        {ξs | mcPValue B (gridRSS (u n ω) (W n ω)) (fun ξ ↦ gridRSS (u n ω) (V n ω ξ)) ξs ≤ α}))
      atTop (𝓝 ((Nat.floor (α*((B:ℝ)+1)) : ℝ)/((B:ℝ)+1))) := by
  let : IsProbabilityMeasure (euclideanLimitLaw Q μ Y) := by
    unfold euclideanLimitLaw
    infer_instance
  have hS : ∀ n ω, Measurable (fun ξ ↦ gridSquare (u n ω) (V n ω ξ)) := by
    intro n ω
    unfold gridSquare
    exact Measurable.div_const (Finset.measurable_sum _ (fun i _ ↦
      (SecondaryTransfer.eval_measurable (V n ω) (hV n ω) (u n ω i)).pow_const 2)) _
  have hC := gridSquare_conditional_euclidean P Q μ ν N u V Y hV hY htY hYU hcond hH
  have hC' : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (gridSquare (u n ω) (V n ω ξ)) ∂ν n)-
          (∫ x, h x ∂euclideanLimitLaw Q μ Y)|}) atTop (𝓝 0) := by
    simpa only [integral_euclideanLimitLaw Q μ Y hY hYU] using hC
  have hE := pvalue_expansion_in_probability P ν
    (fun n ω ξ ↦ gridSquare (u n ω) (V n ω ξ)) hS
    (fun n ω ↦ gridSquare (u n ω) (W n ω)) (euclideanLimitLaw Q μ Y) hcT hC'
  have hT : ∀ h : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n ↦ boundedUpperMean P (fun ω ↦ gridSquare (u n ω) (W n ω)) h)
        atTop (𝓝 (∫ x, h x ∂euclideanLimitLaw Q μ Y)) := by
    intro h
    rw [integral_euclideanLimitLaw Q μ Y hY hYU h]
    exact gridSquare_primary_euclidean P Q μ N u W Y hY htY hYU hconv hH h
  have hmc := mc_rejection_limit P ν (fun n ω ξ ↦ gridSquare (u n ω) (V n ω ξ)) hS
    (fun n ω ↦ gridSquare (u n ω) (W n ω)) (euclideanLimitLaw Q μ Y) hcT hT hE hα B
  simp only [mcPValue_gridRSS _ (hN _)]
  exact hmc

end CvM

/-! ### Indicator weights: the implemented statistic is the whole-line supremum -/

/-- For a surjective threshold map (the printed `t = id` on the real line), the supremum norm of
the indicator path equals the implemented statistic, the maximum over complete tie blocks
(`TiedIndicatorStatistics.ks_eq_path_norm`). -/
theorem oraclePath_norm_eq_grouped {I : Type*} {n : ℕ} (t : I → ℝ) (ht : Function.Surjective t)
    (u z : Fin n → ℝ) :
    ‖oraclePath t u z‖ =
      ⨆ i : Option (Fin n), |groupedValue (Real.sqrt n)⁻¹ u z i| := by
  rw [ks_eq_path_norm, lp.norm_eq_ciSup, lp.norm_eq_ciSup]
  have h : ∀ i : I, ‖oraclePath t u z i‖ = ‖weightedIndicatorPath (Real.sqrt n)⁻¹ u z (t i)‖ := by
    intro i
    rw [oracle_path_apply]
    rfl
  simp only [h]
  exact ht.iSup_comp (fun x ↦ ‖weightedIndicatorPath (Real.sqrt n)⁻¹ u z x‖)

/-- **Proposition `prop:implemented-pvalues`, indicator-weight sentence, with
`prop:pvalues`(i).**  Under the hypotheses of `P0.AssembledLimitPValues.ks_projected_indicator`
(the printed hypotheses of `prop:pvalues`, `O_S` indicator processes) and a surjective threshold
map (the printed index is the real line, `t = id`), the implemented KS statistics, maxima over
complete tie blocks of the fitted ordering, of the primary and of the secondary process converge
to the law of the whole-line supremum `‖𝔾 − A₀ᵀ T‖`, the latter conditionally; no grid coverage is
assumed.  Combines `ks_projected_indicator` with `TiedIndicatorStatistics.ks_eq_path_norm`. -/
theorem implemented_ks_projected_indicator
    {Ω I Ω' q : Type*} {E : ℕ → Type*} [MeasurableSpace Ω] [∀ m, MeasurableSpace (E m)]
    [MeasurableSpace Ω'] [PseudoMetricSpace I] [Nonempty I] [DecidableEq I]
    [Fintype q] [DecidableEq q]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    [MeasurableSpace (q → BoundedPath I)] [BorelSpace (q → BoundedPath I)]
    (htot : TotallyBounded (Set.univ : Set I)) (t : I → ℝ) (ht : Function.Surjective t)
    (N J : ℕ → ℕ) (hN : ∀ m, 0 < N m)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (R : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (hmD : ∀ m, Measurable (D m)) (hmR : ∀ m, Measurable (R m))
    (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Λ ΛS : (m : ℕ) → E m → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σ : (m : ℕ) → E m → ℝ) (μ : (m : ℕ) → E m → Fin (N m) → ℝ)
    (hG : ∀ m, Measurable (G m)) (hΛ : ∀ m, Measurable (Λ m))
    (hΛS : ∀ m, Measurable (ΛS m)) (hσ : ∀ m, Measurable (σ m))
    (hμ : ∀ m, Measurable (μ m)) (hσne : ∀ m e, σ m e ≠ 0)
    (hmodel : ∀ m, ∀ᵐ e ∂P.map (D m), (Λ m e).PosSemidef ∧
      (ΛS m e).transpose = ΛS m e ∧ σ m e ≠ 0 ∧
      HasGaussianLaw id (condDistrib (R m) (D m) P e) ∧
      (∀ i, (∫ r : Fin (N m) → ℝ, r i ∂condDistrib (R m) (D m) P e) = 0) ∧
      covarianceMatrix id (condDistrib (R m) (D m) P e) =
        (σ m e)^2 • relativeCovariance (G m e) (Λ m e))
    (K : Ω → I → I → ℝ) (hK : ∀ s v, Measurable (fun ω ↦ K ω s v))
    (hposK : ∀ S : Finset I, ∀ᵐ ω ∂P, (finiteCovariance (K ω) S).PosSemidef)
    (ζ : ℕ → Ω → ℝ)
    (X : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ) (hX : ∀ m, Measurable (X m))
    (Nn : (m : ℕ) → E m → Matrix q q ℝ) (hNn : ∀ m, Measurable (Nn m))
    (hNpd : ∀ m e, (Nn m e).PosDef)
    (δ : (m : ℕ) → Ω → q → ℝ) (shat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (T : ℕ → Ω → q → ℝ) (hTm : ∀ m, Measurable (T m)) (A0 : q → BoundedPath I)
    (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (Gl : Ω' → BoundedPath I) (Tlim : Ω' → q → ℝ)
    (hGl : Measurable Gl) (hTlim : Measurable Tlim) (htGl : IsTightMeasureSet {Q'.map Gl})
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σhat : ℕ → Ω → ℝ)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (hTsharp : ∀ m ω, Measurable (Tsharp m ω)) (ζhat : ℕ → Ω → ℝ)
    (Mn Mi : (m : ℕ) → Ω → Matrix q q ℝ) (hMi : ∀ m ω, Mi m ω*Mn m ω = 1) :
    let U := fun m ω ↦ μ m (D m ω)+predictor (G m (D m ω)) (Λ m (D m ω))
      (ΛS m (D m ω)) *ᵥ R m ω
    let Z := fun m ω ↦ ((σ m (D m ω))⁻¹ • residualMatrix (G m (D m ω))) *ᵥ R m ω
    let W := fun m ω ↦ oraclePath t (U m ω) (Z m ω)
    let Bm := fun m ω ↦ residualMatrix (G m (D m ω))
    let rhat := fun m ω ↦ R m ω-X m (D m ω) *ᵥ δ m ω
    let ebar := fun m ω ↦ (σ m (D m ω))⁻¹ • (Bm m ω *ᵥ rhat m ω)
    let An := fun m ω j ↦ oraclePath t (U m ω)
      (fun i ↦ ((Nn m (D m ω))⁻¹ * (X m (D m ω))ᵀ * (Bm m ω)ᵀ) j i)
    let Rord := fun m ω ↦ oraclePath t (uhat m ω) (ebar m ω)-oraclePath t (U m ω) (ebar m ω)
    let Rcov := fun m ω ↦ oraclePath t (uhat m ω)
      (((shat m ω)⁻¹ • Bm m ω-(σ m (D m ω))⁻¹ • Bm m ω) *ᵥ rhat m ω)
    let Dn := fun m ω ↦ (σ m (D m ω))⁻¹ • (Nn m (D m ω) *ᵥ δ m ω)
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wlead := fun m ω ξ ↦ oraclePath t (uhat m ω) (leadingMarks (Bm m ω) (Vhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦
      Mn m ω *ᵥ rootScore (X m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ ∑ k, Mi m ω k j • oraclePath t (uhat m ω)
      (coefficientMarks (Bm m ω) (X m (D m ω)) (σhat m ω) k)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    let ρ := Q'.map (fun x ↦ ‖Gl x-correction A0 (Tlim x)‖)
    let Kprim := fun m ω ↦ ⨆ i : Option (Fin (N m)),
      |groupedValue (Real.sqrt (N m))⁻¹ (uhat m ω) ((shat m ω)⁻¹ • (Bm m ω *ᵥ rhat m ω)) i|
    let Ksec := fun m ω ξ ↦ ⨆ i : Option (Fin (N m)), |groupedValue (Real.sqrt (N m))⁻¹ (uhat m ω)
      (secondaryMarks (Bm m ω) (X m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ) i|
    -- (O2)
    (∀ S : Finset I, TendstoInMeasure P
      (fun m ω ↦ weightedCovariance (G m (D m ω)) (indicatorWeights (U m ω) (fun s : S ↦ t s.val)))
      atTop (fun ω ↦ finiteCovariance (K ω) S)) →
    -- (O3)
    (∀ m, ∀ᵐ ω ∂P, ∀ s v, (canonicalMetric (G m (D m ω)) (U m ω) (t s) (t v))^2 ≤
      (dist s v)^2+ζ m ω) →
    (∀ r : ℝ, 0 < r → Tendsto (fun m ↦ P {ω | r < ζ m ω}) atTop (𝓝 0)) →
    -- (E1)
    TendstoInDistribution T atTop Tlim (fun _ ↦ P) Q' →
    Small (fun _ ↦ P) (fun m ω ↦ Dn m ω-T m ω) →
    -- (E2), deterministic coefficient limit
    Small (fun _ ↦ P) (fun m ω ↦ An m ω-A0) →
    (∀ S : Finset I, TendstoInDistribution
      (fun m ω ↦ ((fun s : S ↦ W m ω s.val), T m ω, (fun (s : S) j ↦ An m ω j s.val))) atTop
      (fun ω ↦ ((fun s : S ↦ Gl ω s.val), Tlim ω, (fun (s : S) j ↦ A0 j s.val)))
      (fun _ ↦ P) Q') →
    -- (E3) and (E4)
    Small (fun _ ↦ P) Rord → Small (fun _ ↦ P) Rcov →
    -- (S0)
    Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0) →
    -- (S1)
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    (∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    -- (S3), limit law `Q'` of the (E2) limit
    (∀ (S : Finset I) (ε : ℝ), 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ f : BoundedContinuousFunction ((S → ℝ) × (q → ℝ)) ℝ,
        LipschitzWith 1 f ∧ (∀ z, |f z| ≤ 1) ∧
        ε < |(∫ ξ, f ((fun s : S ↦ Wlead m ω ξ s.val),Tsharp m ω ξ) ∂ν m)-
          (∫ x, f ((fun s : S ↦ Gl x s.val),Tlim x) ∂Q')|}) atTop (𝓝 0)) →
    -- (S4)
    Small (fun _ ↦ P) (fun m ω ↦ Ahat m ω-A0) →
    (∀ j, UniformContinuous (fun s ↦ A0 j s)) →
    (∀ m, ∀ᵐ ω ∂P, ∀ s v,
      secondarySemimetricSq (Bm m ω) (Vhat m ω) (uhat m ω) (t s) (t v) ≤ (dist s v)^2+ζhat m ω) →
    (∀ r : ℝ, 0 < r → Tendsto (fun m ↦ P {ω | r < ζhat m ω}) atTop (𝓝 0)) →
    (∀ h : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun m ↦ boundedUpperMean P (fun ω ↦ Kprim m ω) h) atTop (𝓝 (∫ x, h x ∂ρ))) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (Ksec m ω ξ) ∂ν m)-(∫ x, h x ∂ρ)|}) atTop (𝓝 0) := by
  intro U Z W Bm rhat ebar An Rord Rcov Dn Vhat Wlead Ssharp Ahat ν ρ Kprim Ksec hconv
    hcmp hζ hT hroot hAn hjoint hord hcov hfit hS1t hS1l hS3 hA hAc hdom hζhat
  obtain ⟨h1, h2⟩ := AssembledLimitPValues.ks_projected_indicator htot t N J hN P D R hmD hmR G Λ
    ΛS σ μ hG hΛ hΛS hσ hμ hσne hmodel K hK hposK ζ X hX Nn hNn hNpd δ shat uhat T hTm A0 Q' Gl
    Tlim hGl hTlim htGl βhat Λhat σhat Tsharp hTsharp ζhat Mn Mi hMi hconv hcmp hζ hT hroot hAn
    hjoint hord hcov hfit hS1t hS1l hS3 hA hAc hdom hζhat
  simp only [oraclePath_norm_eq_grouped t ht] at h1 h2
  exact ⟨h1, h2⟩

/-- **Proposition `prop:implemented-pvalues`, indicator-weight sentence, with
`prop:pvalues`(iii).**  Under the hypotheses of `implemented_ks_projected_indicator` and continuity
of the distribution function of `‖𝔾 − A₀ᵀ T‖`, the conditional p-value of the implemented KS
statistic is `1 − Φ(K_n) + o_p(1)`, asymptotically uniform, and the fixed-`B` Monte Carlo
rejection probability tends to `⌊α(B+1)⌋/(B+1)`.  Combines
`P0.AssembledLimitPValues.pvalues_ks_projected_indicator` with
`TiedIndicatorStatistics.ks_eq_path_norm`. -/
theorem implemented_pvalues_ks_projected_indicator
    {Ω I Ω' q : Type*} {E : ℕ → Type*} [MeasurableSpace Ω] [∀ m, MeasurableSpace (E m)]
    [MeasurableSpace Ω'] [PseudoMetricSpace I] [Nonempty I] [DecidableEq I]
    [Fintype q] [DecidableEq q]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    [MeasurableSpace (q → BoundedPath I)] [BorelSpace (q → BoundedPath I)]
    (htot : TotallyBounded (Set.univ : Set I)) (t : I → ℝ) (ht : Function.Surjective t)
    (N J : ℕ → ℕ) (hN : ∀ m, 0 < N m)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (R : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (hmD : ∀ m, Measurable (D m)) (hmR : ∀ m, Measurable (R m))
    (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Λ ΛS : (m : ℕ) → E m → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σ : (m : ℕ) → E m → ℝ) (μ : (m : ℕ) → E m → Fin (N m) → ℝ)
    (hG : ∀ m, Measurable (G m)) (hΛ : ∀ m, Measurable (Λ m))
    (hΛS : ∀ m, Measurable (ΛS m)) (hσ : ∀ m, Measurable (σ m))
    (hμ : ∀ m, Measurable (μ m)) (hσne : ∀ m e, σ m e ≠ 0)
    (hmodel : ∀ m, ∀ᵐ e ∂P.map (D m), (Λ m e).PosSemidef ∧
      (ΛS m e).transpose = ΛS m e ∧ σ m e ≠ 0 ∧
      HasGaussianLaw id (condDistrib (R m) (D m) P e) ∧
      (∀ i, (∫ r : Fin (N m) → ℝ, r i ∂condDistrib (R m) (D m) P e) = 0) ∧
      covarianceMatrix id (condDistrib (R m) (D m) P e) =
        (σ m e)^2 • relativeCovariance (G m e) (Λ m e))
    (K : Ω → I → I → ℝ) (hK : ∀ s v, Measurable (fun ω ↦ K ω s v))
    (hposK : ∀ S : Finset I, ∀ᵐ ω ∂P, (finiteCovariance (K ω) S).PosSemidef)
    (ζ : ℕ → Ω → ℝ)
    (X : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ) (hX : ∀ m, Measurable (X m))
    (Nn : (m : ℕ) → E m → Matrix q q ℝ) (hNn : ∀ m, Measurable (Nn m))
    (hNpd : ∀ m e, (Nn m e).PosDef)
    (δ : (m : ℕ) → Ω → q → ℝ) (shat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (T : ℕ → Ω → q → ℝ) (hTm : ∀ m, Measurable (T m)) (A0 : q → BoundedPath I)
    (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (Gl : Ω' → BoundedPath I) (Tlim : Ω' → q → ℝ)
    (hGl : Measurable Gl) (hTlim : Measurable Tlim) (htGl : IsTightMeasureSet {Q'.map Gl})
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σhat : ℕ → Ω → ℝ)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (hTsharp : ∀ m ω, Measurable (Tsharp m ω)) (ζhat : ℕ → Ω → ℝ)
    (Mn Mi : (m : ℕ) → Ω → Matrix q q ℝ) (hMi : ∀ m ω, Mi m ω*Mn m ω = 1)
    (hc : Continuous (cdfReal (Q'.map (fun x ↦ ‖Gl x-correction A0 (Tlim x)‖)))) :
    let U := fun m ω ↦ μ m (D m ω)+predictor (G m (D m ω)) (Λ m (D m ω))
      (ΛS m (D m ω)) *ᵥ R m ω
    let Z := fun m ω ↦ ((σ m (D m ω))⁻¹ • residualMatrix (G m (D m ω))) *ᵥ R m ω
    let W := fun m ω ↦ oraclePath t (U m ω) (Z m ω)
    let Bm := fun m ω ↦ residualMatrix (G m (D m ω))
    let rhat := fun m ω ↦ R m ω-X m (D m ω) *ᵥ δ m ω
    let ebar := fun m ω ↦ (σ m (D m ω))⁻¹ • (Bm m ω *ᵥ rhat m ω)
    let An := fun m ω j ↦ oraclePath t (U m ω)
      (fun i ↦ ((Nn m (D m ω))⁻¹ * (X m (D m ω))ᵀ * (Bm m ω)ᵀ) j i)
    let Rord := fun m ω ↦ oraclePath t (uhat m ω) (ebar m ω)-oraclePath t (U m ω) (ebar m ω)
    let Rcov := fun m ω ↦ oraclePath t (uhat m ω)
      (((shat m ω)⁻¹ • Bm m ω-(σ m (D m ω))⁻¹ • Bm m ω) *ᵥ rhat m ω)
    let Dn := fun m ω ↦ (σ m (D m ω))⁻¹ • (Nn m (D m ω) *ᵥ δ m ω)
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wlead := fun m ω ξ ↦ oraclePath t (uhat m ω) (leadingMarks (Bm m ω) (Vhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦
      Mn m ω *ᵥ rootScore (X m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ ∑ k, Mi m ω k j • oraclePath t (uhat m ω)
      (coefficientMarks (Bm m ω) (X m (D m ω)) (σhat m ω) k)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    let ρ := Q'.map (fun x ↦ ‖Gl x-correction A0 (Tlim x)‖)
    let Kprim := fun m ω ↦ ⨆ i : Option (Fin (N m)),
      |groupedValue (Real.sqrt (N m))⁻¹ (uhat m ω) ((shat m ω)⁻¹ • (Bm m ω *ᵥ rhat m ω)) i|
    let Ksec := fun m ω ξ ↦ ⨆ i : Option (Fin (N m)), |groupedValue (Real.sqrt (N m))⁻¹ (uhat m ω)
      (secondaryMarks (Bm m ω) (X m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ) i|
    let pval := fun m ω ↦ (ν m).real {ξ | Kprim m ω ≤ Ksec m ω ξ}
    -- (O2)
    (∀ S : Finset I, TendstoInMeasure P
      (fun m ω ↦ weightedCovariance (G m (D m ω)) (indicatorWeights (U m ω) (fun s : S ↦ t s.val)))
      atTop (fun ω ↦ finiteCovariance (K ω) S)) →
    -- (O3)
    (∀ m, ∀ᵐ ω ∂P, ∀ s v, (canonicalMetric (G m (D m ω)) (U m ω) (t s) (t v))^2 ≤
      (dist s v)^2+ζ m ω) →
    (∀ r : ℝ, 0 < r → Tendsto (fun m ↦ P {ω | r < ζ m ω}) atTop (𝓝 0)) →
    -- (E1)
    TendstoInDistribution T atTop Tlim (fun _ ↦ P) Q' →
    Small (fun _ ↦ P) (fun m ω ↦ Dn m ω-T m ω) →
    -- (E2), deterministic coefficient limit
    Small (fun _ ↦ P) (fun m ω ↦ An m ω-A0) →
    (∀ S : Finset I, TendstoInDistribution
      (fun m ω ↦ ((fun s : S ↦ W m ω s.val), T m ω, (fun (s : S) j ↦ An m ω j s.val))) atTop
      (fun ω ↦ ((fun s : S ↦ Gl ω s.val), Tlim ω, (fun (s : S) j ↦ A0 j s.val)))
      (fun _ ↦ P) Q') →
    -- (E3) and (E4)
    Small (fun _ ↦ P) Rord → Small (fun _ ↦ P) Rcov →
    -- (S0)
    Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0) →
    -- (S1)
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    (∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    -- (S3), limit law `Q'` of the (E2) limit
    (∀ (S : Finset I) (ε : ℝ), 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ f : BoundedContinuousFunction ((S → ℝ) × (q → ℝ)) ℝ,
        LipschitzWith 1 f ∧ (∀ z, |f z| ≤ 1) ∧
        ε < |(∫ ξ, f ((fun s : S ↦ Wlead m ω ξ s.val),Tsharp m ω ξ) ∂ν m)-
          (∫ x, f ((fun s : S ↦ Gl x s.val),Tlim x) ∂Q')|}) atTop (𝓝 0)) →
    -- (S4)
    Small (fun _ ↦ P) (fun m ω ↦ Ahat m ω-A0) →
    (∀ j, UniformContinuous (fun s ↦ A0 j s)) →
    (∀ m, ∀ᵐ ω ∂P, ∀ s v,
      secondarySemimetricSq (Bm m ω) (Vhat m ω) (uhat m ω) (t s) (t v) ≤ (dist s v)^2+ζhat m ω) →
    (∀ r : ℝ, 0 < r → Tendsto (fun m ↦ P {ω | r < ζhat m ω}) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |pval m ω-(1-cdfReal ρ (Kprim m ω))|}) atTop (𝓝 0)) ∧
    (∀ α ∈ Set.Ioo (0:ℝ) 1,
      Tendsto (fun m ↦ upperMean P (Set.indicator {ω | pval m ω ≤ α} (fun _ ↦ (1:ℝ))))
        atTop (𝓝 α) ∧
      Tendsto (fun m ↦ upperMean P (Set.indicator {ω | α < pval m ω} (fun _ ↦ (1:ℝ))))
        atTop (𝓝 (1-α))) ∧
    ∀ α ∈ Set.Ioo (0:ℝ) 1, ∀ B : ℕ,
      Tendsto (fun m ↦ upperMean P (fun ω ↦ (Measure.pi (fun _ : Fin B ↦ ν m)).real
        {ξs | mcPValue B (Kprim m ω) (Ksec m ω) ξs ≤ α}))
        atTop (𝓝 ((Nat.floor (α*((B:ℝ)+1)) : ℝ)/((B:ℝ)+1))) := by
  intro U Z W Bm rhat ebar An Rord Rcov Dn Vhat Wlead Ssharp Ahat ν ρ Kprim Ksec pval
    hconv hcmp hζ hT hroot hAn hjoint hord hcov hfit hS1t hS1l hS3 hA hAc hdom hζhat
  obtain ⟨h1, h2, h3⟩ := AssembledLimitPValues.pvalues_ks_projected_indicator htot t N J hN P D R
    hmD hmR G Λ ΛS σ μ hG hΛ hΛS hσ hμ hσne hmodel K hK hposK ζ X hX Nn hNn hNpd δ shat uhat T
    hTm A0 Q' Gl Tlim hGl hTlim htGl βhat Λhat σhat Tsharp hTsharp ζhat Mn Mi hMi hc hconv hcmp
    hζ hT hroot hAn hjoint hord hcov hfit hS1t hS1l hS3 hA hAc hdom hζhat
  simp only [oraclePath_norm_eq_grouped t ht] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

end P0.AssembledLimitImplemented
