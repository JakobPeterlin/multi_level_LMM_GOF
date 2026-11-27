import Paper0.AssembledLimitEstimated
import Paper0.NormalisedSecondary
import ResidualProcesses.MonteCarlo
import ResidualProcesses.ImplementedCvM

/-! **Supplementary Proposition `prop:pvalues`** (sections/si-shared-limits.tex), composed.

The library proves the steps of the proposition separately, each taking the conclusion of the
previous one as a hypothesis: `PValues.ks_primary_law`, `PValues.ks_conditional` (part (i)),
`PValues.pvalue_expansion_in_probability`, `PValues.pvalue_uniform` and
`MonteCarlo.mc_rejection_limit` (part (iii)), and for the root CvM statistic of part (ii)
`CDFCvMLimits.primary_from_cdf`, `CDFCvMLimits.conditional_from_cdf` with
`ImplementedCvM.boundedUpperMean_sqrt`, `ImplementedCvM.conditional_sqrt`.

* `ks_of_process_limits`, `pvalues_of_statistic_limits`, `root_cvm_of_process_limits`: the
  chains, from the primary and conditional secondary process limits (with the same limit) to the
  conclusions of parts (i), (iii), (ii);
* `ks_projected_indicator` (part (i)) and `pvalues_ks_projected_indicator` (part (iii)): the
  full composition for the `O_S` indicator processes under the printed hypotheses of the
  proposition, i.e. the conditions of `thm:estimated` (in the `N_n` form,
  `P0.AssembledLimitEstimated.estimated_projected_indicator_N`) and of `thm:secondary` (in the
  `N̂_n` form, `P0.NormalisedSecondary.secondary_projected_indicator_N`) with (O3) and
  deterministic limits: the limiting kernel is arbitrary (it enters only through (O2)), the
  coefficient limit `A₀` is deterministic, and `𝒰` is trivial (`env` constant, the conditional
  law of the limit is its law `Q'`). The process limits are not assumed: they are the
  conclusions of the two theorems, and the secondary limit is identified with the primary
  one. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal NNReal MatrixOrder Real Matrix.Norms.L2Operator

namespace P0.AssembledLimitPValues

open ResidualProcesses BoundedProcesses PrimaryCorrection LMMGlobalOracle LMMIndicatorOracle
  LMMOracle GeneralProjection LMMWhitening LMMWhitenedIndicators SecondaryProcesses LMMFiniteLaws
  LMMFiniteIndicators MixedGaussianConstruction RandomLMMOracle RandomLMMWhitening
  GaussianMatrixTransforms StochasticBounds ProjectionMeasurability GaussianLinear RandomLMMKernels
  OuterExpectation OuterWeakConvergence PValues MonteCarlo Consistency

/-! ### The chains from the process limits -/

section Chains

variable {Ω Ω' I : Type*} {Ξ : ℕ → Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [∀ m, MeasurableSpace (Ξ m)]

/-- **Proposition `prop:pvalues`(i), chain.**  The primary process converges in the outer weak
sense to `Y` and the conditional law of the secondary process converges, in bounded-Lipschitz
distance and in outer probability, to the law of the same `Y`; then the KS statistic converges to
`‖Y‖` and its conditional law converges to the law of `‖Y‖`.
Combines `PValues.ks_primary_law` and `PValues.ks_conditional`. -/
theorem ks_of_process_limits [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : (m : ℕ) → Measure (Ξ m)) (Q' : Measure Ω')
    (What : ℕ → Ω → BoundedPath I) (Wsec : (m : ℕ) → Ω → Ξ m → BoundedPath I)
    (Y : Ω' → BoundedPath I) (hY : Measurable Y)
    (hprim : ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
      Tendsto (fun m ↦ boundedUpperMean P (What m) f) atTop (𝓝 (∫ x, f (Y x) ∂Q')))
    (hsec : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ h : BoundedContinuousFunction (BoundedPath I) ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (Wsec m ω ξ) ∂ν m)-(∫ x, h (Y x) ∂Q')|}) atTop (𝓝 0)) :
    (∀ h : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun m ↦ boundedUpperMean P (fun ω ↦ ‖What m ω‖) h) atTop
        (𝓝 (∫ x, h x ∂(Q'.map (fun x ↦ ‖Y x‖))))) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h ‖Wsec m ω ξ‖ ∂ν m)-(∫ x, h x ∂(Q'.map (fun x ↦ ‖Y x‖)))|}) atTop (𝓝 0) := by
  refine ⟨ks_primary_law P Q' What Y hY hprim, ?_⟩
  have hint (h : BoundedContinuousFunction ℝ ℝ) :
      ∫ x, h x ∂(Q'.map (fun x ↦ ‖Y x‖)) = ∫ x, h ‖Y x‖ ∂Q' :=
    integral_map hY.norm.aemeasurable h.continuous.measurable.aestronglyMeasurable
  simp only [hint]
  exact ks_conditional P ν Wsec (fun _ ↦ Q') (fun _ ↦ Y) hsec

/-- **Proposition `prop:pvalues`(iii), chain.**  If a statistic converges in the outer weak
sense to a law `ρ` with continuous distribution function `Φ`, and the conditional law of the
secondary statistic converges to `ρ` in bounded-Lipschitz distance in outer probability, then
the conditional p-value `p = ν{ξ | T ≤ S(ξ)}` satisfies `p = 1 − Φ(T) + o_p(1)`, its outer
rejection probabilities at every level `α ∈ (0,1)` converge to `α` (and `1 − α` for `{α < p}`),
and for every fixed `B` the outer expected conditional probability that the Monte Carlo
p-value with `B` draws is at most `α` converges to `⌊α(B+1)⌋/(B+1)`.
Combines `PValues.pvalue_expansion_in_probability`, `PValues.pvalue_uniform` and
`MonteCarlo.mc_rejection_limit`. -/
theorem pvalues_of_statistic_limits (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : (m : ℕ) → Measure (Ξ m)) [∀ m, IsProbabilityMeasure (ν m)]
    (Sm : (m : ℕ) → Ω → Ξ m → ℝ) (hSm : ∀ m ω, Measurable (Sm m ω)) (Tm : ℕ → Ω → ℝ)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hc : Continuous (cdfReal ρ))
    (hT : ∀ h : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun m ↦ boundedUpperMean P (Tm m) h) atTop (𝓝 (∫ x, h x ∂ρ)))
    (hS : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (Sm m ω ξ) ∂ν m)-(∫ x, h x ∂ρ)|}) atTop (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |(ν m).real {ξ | Tm m ω ≤ Sm m ω ξ}-(1-cdfReal ρ (Tm m ω))|}) atTop (𝓝 0)) ∧
    (∀ α ∈ Set.Ioo (0:ℝ) 1,
      Tendsto (fun m ↦ upperMean P (Set.indicator
        {ω | (ν m).real {ξ | Tm m ω ≤ Sm m ω ξ} ≤ α} (fun _ ↦ (1:ℝ)))) atTop (𝓝 α) ∧
      Tendsto (fun m ↦ upperMean P (Set.indicator
        {ω | α < (ν m).real {ξ | Tm m ω ≤ Sm m ω ξ}} (fun _ ↦ (1:ℝ)))) atTop (𝓝 (1-α))) ∧
    ∀ α ∈ Set.Ioo (0:ℝ) 1, ∀ B : ℕ,
      Tendsto (fun m ↦ upperMean P (fun ω ↦
        (Measure.pi (fun _ : Fin B ↦ ν m)).real {ξs | mcPValue B (Tm m ω) (Sm m ω) ξs ≤ α}))
        atTop (𝓝 ((Nat.floor (α*((B:ℝ)+1)) : ℝ)/((B:ℝ)+1))) := by
  have hE := pvalue_expansion_in_probability P ν Sm hSm Tm ρ hc hS
  refine ⟨hE, fun α hα ↦ ?_, fun α hα B ↦ ?_⟩
  · exact pvalue_uniform P Tm (fun m ω ↦ (ν m).real {ξ | Tm m ω ≤ Sm m ω ξ}) ρ hc hT hE hα
  · exact mc_rejection_limit P ν Sm hSm Tm ρ hc hT hE hα B

open CDFCvMLimits CramerVonMises MeasureCramerVonMises ImplementedCvM in
/-- **Proposition `prop:pvalues`(ii), chain, for the root CvM statistic with an arbitrary fitted
ordering distribution** (in particular the smoothed `F̂_{n,λ}`, see
`root_cvm_smooth_of_process_limits`).  Paths are indexed by the real line with the geometry
`ρ₀(s,t)² = |F(t) − F(s)|` of the continuous limiting ordering distribution `F` (`Index F`), as in
part (ii); `μn` is the fitted ordering distribution with `sup_t |F̂_n(t) − F(t)| → 0` in
probability ((S2)).  From the primary and conditional secondary process limits (the same limit
`Y`, whose paths are almost surely uniformly `ρ₀`-continuous) the root CvM statistic
`{∫ Ŵ² dF̂_n}^{1/2}` converges to `{∫ Y² dF}^{1/2}`, and so does its conditional law.
Combines `CDFCvMLimits.primary_from_cdf` with `ImplementedCvM.boundedUpperMean_sqrt`, and
`CDFCvMLimits.conditional_from_cdf` with `ImplementedCvM.conditional_sqrt`. -/
theorem root_cvm_of_process_limits (F : ProbabilityMeasure ℝ)
    (hc : Continuous (cdfReal (F : Measure ℝ)))
    [MeasurableSpace (BoundedPath (Index F))] [BorelSpace (BoundedPath (Index F))]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (ν : (m : ℕ) → Measure (Ξ m)) [∀ m, IsProbabilityMeasure (ν m)]
    (μn : ℕ → Ω → ProbabilityMeasure ℝ)
    (What : ℕ → Ω → BoundedPath (Index F)) (Wsec : (m : ℕ) → Ω → Ξ m → BoundedPath (Index F))
    (Y : Ω' → BoundedPath (Index F))
    (hWpath : ∀ m ω, Measurable (fun s : Index F ↦ What m ω s))
    (hWsec : ∀ m ω, Measurable (Wsec m ω))
    (hWsecpath : ∀ m ω ξ, Measurable (fun s : Index F ↦ Wsec m ω ξ s))
    (hY : Measurable Y) (htY : IsTightMeasureSet {Q'.map Y})
    (hYU : ∀ᵐ x ∂Q', UniformContinuous (fun s ↦ Y x s))
    (hprim : ∀ f : BoundedContinuousFunction (BoundedPath (Index F)) ℝ,
      Tendsto (fun m ↦ boundedUpperMean P (What m) f) atTop (𝓝 (∫ x, f (Y x) ∂Q')))
    (hsec : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ f : BoundedContinuousFunction (BoundedPath (Index F)) ℝ,
        LipschitzWith 1 f ∧ (∀ y, |f y| ≤ 1) ∧
        ε < |(∫ ξ, f (Wsec m ω ξ) ∂ν m)-(∫ x, f (Y x) ∂Q')|}) atTop (𝓝 0))
    (hF : ∀ η : ℝ, 0 < η → Tendsto (fun m ↦ P {ω | ∃ x,
      η < |(μn m ω : Measure ℝ).real (Set.Iic x)-cdfReal (F : Measure ℝ) x|}) atTop (𝓝 0)) :
    (∀ h : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun m ↦ boundedUpperMean P (fun ω ↦ Real.sqrt
        (∫ s : Index F, (What m ω s)^2 ∂(indexMeasure F (μn m ω) : Measure (Index F)))) h)
        atTop (𝓝 (∫ x, h (Real.sqrt (cvm (indexMeasure F F) (Y x))) ∂Q'))) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (Real.sqrt (∫ s : Index F, (Wsec m ω ξ s)^2
          ∂(indexMeasure F (μn m ω) : Measure (Index F)))) ∂ν m)-
          (∫ x, h (Real.sqrt (cvm (indexMeasure F F) (Y x))) ∂Q')|}) atTop (𝓝 0) := by
  let := index_opens_measurable (F : Measure ℝ) hc
  refine ⟨fun h ↦ ?_, ?_⟩
  · simp_rw [boundedUpperMean_sqrt]
    exact primary_from_cdf F hc P Q' μn What Y hY htY hYU hWpath hprim hF (sqrtTest h)
  · have hS : ∀ m ω, Measurable (fun ξ ↦ ∫ s : Index F, (Wsec m ω ξ s)^2
        ∂(indexMeasure F (μn m ω) : Measure (Index F))) := by
      intro m ω
      have heq : (fun ξ ↦ ∫ s : Index F, (Wsec m ω ξ s)^2
          ∂(indexMeasure F (μn m ω) : Measure (Index F))) =
          fun ξ ↦ measureCvm (indexMeasure F (μn m ω)) (Wsec m ω ξ) := by
        funext ξ
        exact (measureCvm_eq_integral _ _ (hWsecpath m ω ξ)).symm
      rw [heq]
      exact (measureCvm_continuous _).measurable.comp (hWsec m ω)
    have hZ : Measurable (fun x ↦ cvmU (indexMeasure F F : Measure (Index F)) (Y x)) :=
      (cvmU_measurable (I := Index F) (indexMeasure F F : Measure (Index F))).comp hY
    have hC := conditional_from_cdf F hc P Q' ν μn Wsec Y hWsec hWsecpath hY htY hYU hsec hF
    have hC' := conditional_sqrt P Q' ν
      (fun m ω ξ ↦ ∫ s : Index F, (Wsec m ω ξ s)^2
        ∂(indexMeasure F (μn m ω) : Measure (Index F)))
      (fun x ↦ cvmU (indexMeasure F F : Measure (Index F)) (Y x)) hS hZ
      (by simpa only [integral_cvmU_eq_cvm Q' (indexMeasure F F : Measure (Index F)) Y hYU]
        using hC)
    simpa only [integral_sqrt_cvmU_eq_cvm Q' (indexMeasure F F : Measure (Index F)) Y hYU]
      using hC'

open CDFCvMLimits CramerVonMises in
/-- **Proposition `prop:pvalues`(ii), chain, with the smoothed fitted ordering distribution**
`F̂_{n,λ}` (the Stieltjes measure of the smooth mean `SmoothWeights.mean w û`) of a smooth
weight `w`; (S2) is stated for that smooth mean.  The instance of
`root_cvm_of_process_limits` through `CDFCvMLimits.smooth_cdf_convergence`. -/
theorem root_cvm_smooth_of_process_limits (F : ProbabilityMeasure ℝ)
    (hc : Continuous (cdfReal (F : Measure ℝ)))
    [MeasurableSpace (BoundedPath (Index F))] [BorelSpace (BoundedPath (Index F))]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (ν : (m : ℕ) → Measure (Ξ m)) [∀ m, IsProbabilityMeasure (ν m)]
    (w : SmoothWeights.Weight) (N : ℕ → ℕ) (hN : ∀ m, N m ≠ 0)
    (u : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (What : ℕ → Ω → BoundedPath (Index F)) (Wsec : (m : ℕ) → Ω → Ξ m → BoundedPath (Index F))
    (Y : Ω' → BoundedPath (Index F))
    (hWpath : ∀ m ω, Measurable (fun s : Index F ↦ What m ω s))
    (hWsec : ∀ m ω, Measurable (Wsec m ω))
    (hWsecpath : ∀ m ω ξ, Measurable (fun s : Index F ↦ Wsec m ω ξ s))
    (hY : Measurable Y) (htY : IsTightMeasureSet {Q'.map Y})
    (hYU : ∀ᵐ x ∂Q', UniformContinuous (fun s ↦ Y x s))
    (hprim : ∀ f : BoundedContinuousFunction (BoundedPath (Index F)) ℝ,
      Tendsto (fun m ↦ boundedUpperMean P (What m) f) atTop (𝓝 (∫ x, f (Y x) ∂Q')))
    (hsec : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ f : BoundedContinuousFunction (BoundedPath (Index F)) ℝ,
        LipschitzWith 1 f ∧ (∀ y, |f y| ≤ 1) ∧
        ε < |(∫ ξ, f (Wsec m ω ξ) ∂ν m)-(∫ x, f (Y x) ∂Q')|}) atTop (𝓝 0))
    (hF : ∀ η : ℝ, 0 < η → Tendsto (fun m ↦ P {ω | ∃ x,
      η < |SmoothWeights.mean w (u m ω) x-cdfReal (F : Measure ℝ) x|}) atTop (𝓝 0)) :
    (∀ h : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun m ↦ boundedUpperMean P (fun ω ↦ Real.sqrt
        (∫ s : Index F, (What m ω s)^2
          ∂(indexMeasure F (smoothMeasure w (u m ω) (hN m)) : Measure (Index F)))) h)
        atTop (𝓝 (∫ x, h (Real.sqrt (cvm (indexMeasure F F) (Y x))) ∂Q'))) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (Real.sqrt (∫ s : Index F, (Wsec m ω ξ s)^2
          ∂(indexMeasure F (smoothMeasure w (u m ω) (hN m)) : Measure (Index F)))) ∂ν m)-
          (∫ x, h (Real.sqrt (cvm (indexMeasure F F) (Y x))) ∂Q')|}) atTop (𝓝 0) :=
  root_cvm_of_process_limits F hc P Q' ν (fun m ω ↦ smoothMeasure w (u m ω) (hN m)) What Wsec Y
    hWpath hWsec hWsecpath hY htY hYU hprim hsec
    (smooth_cdf_convergence P F w N hN u hF)

end Chains

/-! ### Deterministic limits: trivial `𝒰` -/

section Trivial

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

theorem tight_dirac' {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] [T1Space α] (x : α) :
    IsTightMeasureSet {Measure.dirac x} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  refine ⟨{x}, isCompact_singleton, fun μ hμ ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hμ, Measure.dirac_apply' _ isClosed_singleton.measurableSet.compl]
  simp

theorem tight_const' {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] [T1Space α] (P : Measure Ω) [IsProbabilityMeasure P] (x : α) :
    IsTightMeasureSet {P.map (fun _ ↦ x)} := by
  rw [Measure.map_const, measure_univ, one_smul]
  exact tight_dirac' x

theorem trivial_map_snd (P : Measure Ω) [IsProbabilityMeasure P]
    (Q' : Measure Ω') [IsProbabilityMeasure Q'] :
    ((P.map (fun _ : Ω ↦ ())) ⊗ₘ Kernel.const Unit Q').map Prod.snd = Q' := by
  rw [Measure.compProd_const, Measure.map_snd_prod, measure_univ, one_smul]

theorem trivial_map_comp_snd {E : Type*} [MeasurableSpace E] (P : Measure Ω)
    [IsProbabilityMeasure P] (Q' : Measure Ω') [IsProbabilityMeasure Q'] (f : Ω' → E)
    (hf : Measurable f) :
    ((P.map (fun _ : Ω ↦ ())) ⊗ₘ Kernel.const Unit Q').map (fun x ↦ f x.2) = Q'.map f := by
  calc ((P.map (fun _ : Ω ↦ ())) ⊗ₘ Kernel.const Unit Q').map (fun x ↦ f x.2)
      = (((P.map (fun _ : Ω ↦ ())) ⊗ₘ Kernel.const Unit Q').map Prod.snd).map f :=
        (Measure.map_map hf measurable_snd).symm
    _ = Q'.map f := by rw [trivial_map_snd]

theorem trivial_tendstoInDistribution {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (Q' : Measure Ω') [IsProbabilityMeasure Q'] (X : ℕ → Ω → E) (Z : Ω' → E) (hZ : Measurable Z)
    (h : TendstoInDistribution X atTop Z (fun _ ↦ P) Q') :
    TendstoInDistribution X atTop (fun x : Unit × Ω' ↦ Z x.2) (fun _ ↦ P)
      ((P.map (fun _ : Ω ↦ ())) ⊗ₘ Kernel.const Unit Q') where
  forall_aemeasurable := h.forall_aemeasurable
  aemeasurable_limit := (hZ.comp measurable_snd).aemeasurable
  tendsto := by
    have he : (⟨((P.map (fun _ : Ω ↦ ())) ⊗ₘ Kernel.const Unit Q').map (fun x ↦ Z x.2),
        inferInstance⟩ : ProbabilityMeasure E) = ⟨Q'.map Z, inferInstance⟩ :=
      Subtype.ext (trivial_map_comp_snd P Q' Z hZ)
    rw [he]
    exact h.tendsto

end Trivial

/-- Paths `g − Aᵀ c` are uniformly continuous when `g` and the coefficient paths are. -/
theorem uc_sub_correction {I q : Type*} [PseudoMetricSpace I] [Fintype q]
    (g : BoundedPath I) (A0 : q → BoundedPath I) (c : q → ℝ)
    (hg : UniformContinuous (fun s ↦ g s)) (hA : ∀ j, UniformContinuous (fun s ↦ A0 j s)) :
    UniformContinuous (fun s ↦ (g-correction A0 c) s) := by
  classical
  have key : ∀ S : Finset q, UniformContinuous (fun s ↦ ∑ j ∈ S, A0 j s*c j) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact uniformContinuous_const
    | @insert j S hj ih =>
      simp only [Finset.sum_insert hj]
      have h1 : UniformContinuous (fun s ↦ A0 j s*c j) := by
        have := (hA j).const_smul (c j)
        convert this using 1
        funext s
        simp [mul_comm]
      exact h1.add ih
  have hcorr : UniformContinuous (fun s ↦ correction A0 c s) := by
    simp only [correction_apply]
    exact key Finset.univ
  exact hg.sub hcorr

/-! ### Part (i) and part (iii) for the `O_S` indicator processes -/

/-- **Proposition `prop:pvalues`(i)** for the `O_S` indicator processes (KS statistic), under the
printed hypotheses: the conditions of `thm:estimated` ((M1)–(M2) with `σ ≠ 0`, (O2), (O3),
(E1)–(E4) in the `N_n` form) and of `thm:secondary` (the joint limit in (E2), (S0), (S1), (S3),
(S4) in the `N̂_n` form `S# = M_n √n(β̂# − β̂)`, `Â_j = Σ_k (M_n⁻¹)_{kj} Â_root,k`), with
deterministic coefficient limit `A₀` and trivial `𝒰` (the (S3) limit law is the law `Q'` of the
(E2) limit).  The limit law of both statistics is the law `ρ` of `‖𝔾 − A₀ᵀ T‖` under `Q'`.

Combines `P0.AssembledLimitEstimated.estimated_projected_indicator_N`,
`P0.NormalisedSecondary.secondary_projected_indicator_N` and `ks_of_process_limits`
(`PValues.ks_primary_law`, `PValues.ks_conditional`). -/
theorem ks_projected_indicator
    {Ω I Ω' q : Type*} {E : ℕ → Type*} [MeasurableSpace Ω] [∀ m, MeasurableSpace (E m)]
    [MeasurableSpace Ω'] [PseudoMetricSpace I] [Nonempty I] [DecidableEq I]
    [Fintype q] [DecidableEq q]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    [MeasurableSpace (q → BoundedPath I)] [BorelSpace (q → BoundedPath I)]
    (htot : TotallyBounded (Set.univ : Set I)) (t : I → ℝ) (N J : ℕ → ℕ) (hN : ∀ m, 0 < N m)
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
    let fitted := fun m ω ↦ oraclePath t (uhat m ω) ((shat m ω)⁻¹ • (Bm m ω *ᵥ rhat m ω))
    let An := fun m ω j ↦ oraclePath t (U m ω)
      (fun i ↦ ((Nn m (D m ω))⁻¹ * (X m (D m ω))ᵀ * (Bm m ω)ᵀ) j i)
    let Rord := fun m ω ↦ oraclePath t (uhat m ω) (ebar m ω)-oraclePath t (U m ω) (ebar m ω)
    let Rcov := fun m ω ↦ oraclePath t (uhat m ω)
      (((shat m ω)⁻¹ • Bm m ω-(σ m (D m ω))⁻¹ • Bm m ω) *ᵥ rhat m ω)
    let Dn := fun m ω ↦ (σ m (D m ω))⁻¹ • (Nn m (D m ω) *ᵥ δ m ω)
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wlead := fun m ω ξ ↦ oraclePath t (uhat m ω) (leadingMarks (Bm m ω) (Vhat m ω) ξ)
    let Wsec := fun m ω ξ ↦ oraclePath t (uhat m ω)
      (secondaryMarks (Bm m ω) (X m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦
      Mn m ω *ᵥ rootScore (X m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ ∑ k, Mi m ω k j • oraclePath t (uhat m ω)
      (coefficientMarks (Bm m ω) (X m (D m ω)) (σhat m ω) k)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    let ρ := Q'.map (fun x ↦ ‖Gl x-correction A0 (Tlim x)‖)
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
      Tendsto (fun m ↦ boundedUpperMean P (fun ω ↦ ‖fitted m ω‖) h) atTop
        (𝓝 (∫ x, h x ∂ρ))) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h ‖Wsec m ω ξ‖ ∂ν m)-(∫ x, h x ∂ρ)|}) atTop (𝓝 0) := by
  intro U Z W Bm rhat ebar fitted An Rord Rcov Dn Vhat Wlead Wsec Ssharp Ahat ν ρ hconv hcmp hζ
    hT hroot hAn hjoint hord hcov hfit hS1t hS1l hS3 hA hAc hdom hζhat
  -- the primary process limit (`thm:estimated`)
  obtain ⟨Y, hY, -, hYae, -, hprim⟩ := AssembledLimitEstimated.estimated_projected_indicator_N
    htot t N J hN P D R hmD hmR G Λ ΛS σ μ hG hΛ hΛS hσ hμ hσne hmodel K hK hposK ζ X hX Nn hNn
    hNpd δ shat uhat T hTm (fun _ ↦ A0) measurable_const (tight_const' P A0) Q' Gl
    (fun _ ↦ A0) Tlim hGl measurable_const hTlim htGl (tight_const' Q' A0)
    hconv hcmp hζ hT hroot hAn hjoint hord hcov
  -- the conditional secondary process limit (`thm:secondary`), trivial `𝒰`
  have htG' : IsTightMeasureSet
      {((P.map (fun _ : Ω ↦ ())) ⊗ₘ Kernel.const Unit Q').map (fun x ↦ Gl x.2)} := by
    rw [trivial_map_comp_snd P Q' Gl hGl]
    exact htGl
  have hfin' (S : Finset I) : TendstoInDistribution (fun m ω (s : S) ↦ W m ω s.val) atTop
      (fun x (s : S) ↦ Gl x.2 s.val) (fun _ ↦ P)
      ((P.map (fun _ : Ω ↦ ())) ⊗ₘ Kernel.const Unit Q') :=
    trivial_tendstoInDistribution P Q' _ (fun x (s : S) ↦ Gl x s.val)
      (SecondaryTransfer.restrict_measurable S Gl hGl)
      ((hjoint S).continuous_comp continuous_fst)
  have hsec := NormalisedSecondary.secondary_projected_indicator_N htot t N J P D R hmD hmR G Λ
    ΛS σ μ hG hΛ hΛS hσ hμ hmodel K hK hposK ζ X βhat Λhat σhat uhat (fun _ ↦ ())
    measurable_const (Kernel.const Unit Q') Gl Tlim (fun _ ↦ A0) hGl hTlim measurable_const
    Tsharp hTsharp ζhat Mn Mi hMi hconv hcmp hζ htG' hfin' hfit hS1t hS1l hS3 hA
    (Eventually.of_forall (fun _ j ↦ hAc j)) hdom hζhat
  -- the secondary limit is the primary limit `Y`
  have hint (h : BoundedContinuousFunction (BoundedPath I) ℝ) :
      ∫ x, h (Gl x-correction A0 (Tlim x)) ∂Q' = ∫ x, h (Y x) ∂Q' :=
    integral_congr_ae (hYae.mono (fun x hx ↦ (congrArg h hx).symm))
  have hsec' : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ h : BoundedContinuousFunction (BoundedPath I) ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (Wsec m ω ξ) ∂ν m)-(∫ x, h (Y x) ∂Q')|}) atTop (𝓝 0) := by
    simpa only [Kernel.const_apply, hint] using hsec
  have hρ : ρ = Q'.map (fun x ↦ ‖Y x‖) :=
    Measure.map_congr (hYae.mono (fun x hx ↦ by simp only [hx]))
  rw [hρ]
  exact ks_of_process_limits P ν Q' fitted Wsec Y hY hprim hsec'

/-- **Proposition `prop:pvalues`(iii)** for the `O_S` indicator processes (KS statistic), under
the hypotheses of `ks_projected_indicator` and continuity of the distribution function `Φ` of
the limiting statistic `‖𝔾 − A₀ᵀ T‖`: the conditional p-value `p_n = ν{ξ | T(Ŵ) ≤ T(Ŵ#(ξ))}`
satisfies `p_n = 1 − Φ(T(Ŵ)) + o_p(1)`, `Pr*(p_n ≤ α) → α` (and `Pr*(α < p_n) → 1 − α`), and
for every fixed `B` the rejection probability of the Monte Carlo p-value with `B` secondary
draws (outer expectation of its conditional probability) tends to `⌊α(B+1)⌋/(B+1)`.

Combines `ks_projected_indicator` with `pvalues_of_statistic_limits`
(`PValues.pvalue_expansion_in_probability`, `PValues.pvalue_uniform`,
`MonteCarlo.mc_rejection_limit`). -/
theorem pvalues_ks_projected_indicator
    {Ω I Ω' q : Type*} {E : ℕ → Type*} [MeasurableSpace Ω] [∀ m, MeasurableSpace (E m)]
    [MeasurableSpace Ω'] [PseudoMetricSpace I] [Nonempty I] [DecidableEq I]
    [Fintype q] [DecidableEq q]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    [MeasurableSpace (q → BoundedPath I)] [BorelSpace (q → BoundedPath I)]
    (htot : TotallyBounded (Set.univ : Set I)) (t : I → ℝ) (N J : ℕ → ℕ) (hN : ∀ m, 0 < N m)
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
    let fitted := fun m ω ↦ oraclePath t (uhat m ω) ((shat m ω)⁻¹ • (Bm m ω *ᵥ rhat m ω))
    let An := fun m ω j ↦ oraclePath t (U m ω)
      (fun i ↦ ((Nn m (D m ω))⁻¹ * (X m (D m ω))ᵀ * (Bm m ω)ᵀ) j i)
    let Rord := fun m ω ↦ oraclePath t (uhat m ω) (ebar m ω)-oraclePath t (U m ω) (ebar m ω)
    let Rcov := fun m ω ↦ oraclePath t (uhat m ω)
      (((shat m ω)⁻¹ • Bm m ω-(σ m (D m ω))⁻¹ • Bm m ω) *ᵥ rhat m ω)
    let Dn := fun m ω ↦ (σ m (D m ω))⁻¹ • (Nn m (D m ω) *ᵥ δ m ω)
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wlead := fun m ω ξ ↦ oraclePath t (uhat m ω) (leadingMarks (Bm m ω) (Vhat m ω) ξ)
    let Wsec := fun m ω ξ ↦ oraclePath t (uhat m ω)
      (secondaryMarks (Bm m ω) (X m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦
      Mn m ω *ᵥ rootScore (X m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ ∑ k, Mi m ω k j • oraclePath t (uhat m ω)
      (coefficientMarks (Bm m ω) (X m (D m ω)) (σhat m ω) k)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    let ρ := Q'.map (fun x ↦ ‖Gl x-correction A0 (Tlim x)‖)
    let pval := fun m ω ↦ (ν m).real {ξ | ‖fitted m ω‖ ≤ ‖Wsec m ω ξ‖}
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
      ε < |pval m ω-(1-cdfReal ρ ‖fitted m ω‖)|}) atTop (𝓝 0)) ∧
    (∀ α ∈ Set.Ioo (0:ℝ) 1,
      Tendsto (fun m ↦ upperMean P (Set.indicator {ω | pval m ω ≤ α} (fun _ ↦ (1:ℝ))))
        atTop (𝓝 α) ∧
      Tendsto (fun m ↦ upperMean P (Set.indicator {ω | α < pval m ω} (fun _ ↦ (1:ℝ))))
        atTop (𝓝 (1-α))) ∧
    ∀ α ∈ Set.Ioo (0:ℝ) 1, ∀ B : ℕ,
      Tendsto (fun m ↦ upperMean P (fun ω ↦ (Measure.pi (fun _ : Fin B ↦ ν m)).real
        {ξs | mcPValue B ‖fitted m ω‖ (fun ξ ↦ ‖Wsec m ω ξ‖) ξs ≤ α}))
        atTop (𝓝 ((Nat.floor (α*((B:ℝ)+1)) : ℝ)/((B:ℝ)+1))) := by
  intro U Z W Bm rhat ebar fitted An Rord Rcov Dn Vhat Wlead Wsec Ssharp Ahat ν ρ pval hconv hcmp
    hζ hT hroot hAn hjoint hord hcov hfit hS1t hS1l hS3 hA hAc hdom hζhat
  obtain ⟨hprim, hsec⟩ := ks_projected_indicator htot t N J hN P D R hmD hmR G Λ ΛS σ μ hG hΛ
    hΛS hσ hμ hσne hmodel K hK hposK ζ X hX Nn hNn hNpd δ shat uhat T hTm A0 Q' Gl Tlim hGl
    hTlim htGl βhat Λhat σhat Tsharp hTsharp ζhat Mn Mi hMi hconv hcmp hζ hT hroot hAn hjoint
    hord hcov hfit hS1t hS1l hS3 hA hAc hdom hζhat
  have : IsProbabilityMeasure ρ :=
    inferInstanceAs (IsProbabilityMeasure (Q'.map (fun x ↦ ‖Gl x-correction A0 (Tlim x)‖)))
  have hSm : ∀ m ω, Measurable (fun ξ ↦ ‖Wsec m ω ξ‖) := fun m ω ↦
    (continuous_norm.comp ((oracle_path_continuous t (uhat m ω)).comp
      (secondary_marks_continuous _ _ _ _ _))).measurable
  exact pvalues_of_statistic_limits P ν (fun m ω ξ ↦ ‖Wsec m ω ξ‖) hSm
    (fun m ω ↦ ‖fitted m ω‖) ρ hc hprim hsec

/-! ### Part (ii) and part (iii) for the root CvM statistic, `O_S` indicator processes -/

section CvM

open CDFCvMLimits CramerVonMises ImplementedCvM CDFEquicontinuous

local instance (F : ProbabilityMeasure ℝ) : Nonempty (Index F) := ⟨(0:ℝ)⟩

noncomputable local instance (F : ProbabilityMeasure ℝ) : DecidableEq (Index F) :=
  inferInstanceAs (DecidableEq ℝ)

/-- **Proposition `prop:pvalues`(ii)** for the `O_S` indicator processes (root CvM statistic),
under the printed hypotheses: those of part (i) (`ks_projected_indicator`), with the threshold
index the real line carrying the geometry `ρ₀(s,t)² = |F(t) − F(s)|` of a continuous
deterministic distribution function `F` (`Index F`, so that (O3) is stated with this `ρ₀`, as in
part (ii)), and (S2) for the fitted ordering distribution, which for indicator weights is the
empirical distribution of the fitted ordering `û`.  The statistic is
`T_cvm(w) = {∫ w² dF̂_n}^{1/2} = gridRoot û w`.  Conclusions: the limit paths are almost surely
uniformly `ρ₀`-continuous; the primary statistic converges to, and the conditional law of the
secondary statistic converges to, the law `ρc` of `{∫ (𝔾 − A₀ᵀ T)² dF}^{1/2}` (written with the
Borel version `cvmU`, equal to the integral on uniformly continuous paths).  (O1) is not needed.

Combines `P0.AssembledLimitEstimated.estimated_projected_indicator_N`,
`LMMGlobalOracle.original_global_indicator_limit` with
`LimitIdentification.joint_version_regular` (path regularity of the limit),
`P0.NormalisedSecondary.secondary_projected_indicator_N`,
`ImplementedCvM.gridRoot_primary_from_raw_cdf` and
`ImplementedCvM.gridRoot_conditional_from_raw_cdf`. -/
theorem root_cvm_projected_indicator
    {Ω Ω' q : Type*} {E : ℕ → Type*} [MeasurableSpace Ω] [∀ m, MeasurableSpace (E m)]
    [MeasurableSpace Ω']
    [Fintype q] [DecidableEq q]
    (F : ProbabilityMeasure ℝ) (hc : Continuous (cdfReal (F : Measure ℝ)))
    [MeasurableSpace (BoundedPath (Index F))] [BorelSpace (BoundedPath (Index F))]
    [MeasurableSpace (q → BoundedPath (Index F))] [BorelSpace (q → BoundedPath (Index F))]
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
    (K : Ω → Index F → Index F → ℝ) (hK : ∀ s v, Measurable (fun ω ↦ K ω s v))
    (hposK : ∀ S : Finset (Index F), ∀ᵐ ω ∂P, (finiteCovariance (K ω) S).PosSemidef)
    (ζ : ℕ → Ω → ℝ)
    (X : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ) (hX : ∀ m, Measurable (X m))
    (Nn : (m : ℕ) → E m → Matrix q q ℝ) (hNn : ∀ m, Measurable (Nn m))
    (hNpd : ∀ m e, (Nn m e).PosDef)
    (δ : (m : ℕ) → Ω → q → ℝ) (shat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (T : ℕ → Ω → q → ℝ) (hTm : ∀ m, Measurable (T m)) (A0 : q → BoundedPath (Index F))
    (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (Gl : Ω' → BoundedPath (Index F)) (Tlim : Ω' → q → ℝ)
    (hGl : Measurable Gl) (hTlim : Measurable Tlim) (htGl : IsTightMeasureSet {Q'.map Gl})
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σhat : ℕ → Ω → ℝ)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (hTsharp : ∀ m ω, Measurable (Tsharp m ω)) (ζhat : ℕ → Ω → ℝ)
    (Mn Mi : (m : ℕ) → Ω → Matrix q q ℝ) (hMi : ∀ m ω, Mi m ω*Mn m ω = 1) :
    let t := fun s : Index F ↦ (s : ℝ)
    let U := fun m ω ↦ μ m (D m ω)+predictor (G m (D m ω)) (Λ m (D m ω))
      (ΛS m (D m ω)) *ᵥ R m ω
    let Z := fun m ω ↦ ((σ m (D m ω))⁻¹ • residualMatrix (G m (D m ω))) *ᵥ R m ω
    let W := fun m ω ↦ oraclePath t (U m ω) (Z m ω)
    let Bm := fun m ω ↦ residualMatrix (G m (D m ω))
    let rhat := fun m ω ↦ R m ω-X m (D m ω) *ᵥ δ m ω
    let ebar := fun m ω ↦ (σ m (D m ω))⁻¹ • (Bm m ω *ᵥ rhat m ω)
    let fitted := fun m ω ↦ oraclePath t (uhat m ω) ((shat m ω)⁻¹ • (Bm m ω *ᵥ rhat m ω))
    let An := fun m ω j ↦ oraclePath t (U m ω)
      (fun i ↦ ((Nn m (D m ω))⁻¹ * (X m (D m ω))ᵀ * (Bm m ω)ᵀ) j i)
    let Rord := fun m ω ↦ oraclePath t (uhat m ω) (ebar m ω)-oraclePath t (U m ω) (ebar m ω)
    let Rcov := fun m ω ↦ oraclePath t (uhat m ω)
      (((shat m ω)⁻¹ • Bm m ω-(σ m (D m ω))⁻¹ • Bm m ω) *ᵥ rhat m ω)
    let Dn := fun m ω ↦ (σ m (D m ω))⁻¹ • (Nn m (D m ω) *ᵥ δ m ω)
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wlead := fun m ω ξ ↦ oraclePath t (uhat m ω) (leadingMarks (Bm m ω) (Vhat m ω) ξ)
    let Wsec := fun m ω ξ ↦ oraclePath t (uhat m ω)
      (secondaryMarks (Bm m ω) (X m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦
      Mn m ω *ᵥ rootScore (X m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ ∑ k, Mi m ω k j • oraclePath t (uhat m ω)
      (coefficientMarks (Bm m ω) (X m (D m ω)) (σhat m ω) k)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    let ρc := Q'.map (fun x ↦
      Real.sqrt (cvmU (indexMeasure F F : Measure (Index F)) (Gl x-correction A0 (Tlim x))))
    -- (O2)
    (∀ S : Finset (Index F), TendstoInMeasure P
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
    (∀ S : Finset (Index F), TendstoInDistribution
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
    (∀ (S : Finset (Index F)) (ε : ℝ), 0 < ε → Tendsto (fun m ↦ P {ω |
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
    -- (S2), the fitted ordering distribution (empirical, indicator weights)
    (∀ η : ℝ, 0 < η → Tendsto (fun m ↦ P {ω | ∃ x,
      η < |((Finset.univ.filter (fun i ↦ uhat m ω i ≤ x)).card : ℝ)/N m-
        cdfReal (F : Measure ℝ) x|}) atTop (𝓝 0)) →
    (∀ᵐ x ∂Q', UniformContinuous (fun s ↦ (Gl x-correction A0 (Tlim x)) s)) ∧
    (∀ h : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun m ↦ boundedUpperMean P
        (fun ω ↦ gridRoot (uhat m ω) (fun x ↦ fitted m ω x)) h) atTop (𝓝 (∫ x, h x ∂ρc))) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (gridRoot (uhat m ω) (fun x ↦ Wsec m ω ξ x)) ∂ν m)-(∫ x, h x ∂ρc)|})
      atTop (𝓝 0) := by
  intro t U Z W Bm rhat ebar fitted An Rord Rcov Dn Vhat Wlead Wsec Ssharp Ahat ν ρc hconv hcmp
    hζ hT hroot hAn hjoint hord hcov hfit hS1t hS1l hS3 hA hAc hdom hζhat hF
  let := index_opens_measurable (F : Measure ℝ) hc
  have htot : TotallyBounded (Set.univ : Set (Index F)) :=
    CDFGeometry.cdf_geometry_totally_bounded (fun x : Index F ↦ cdfReal (F : Measure ℝ) x)
      (fun x ↦ ⟨cdfReal_nonneg _ _, cdfReal_le_one _ _⟩) 1 1 one_pos one_pos one_le_two
  -- the primary process limit (`thm:estimated`)
  obtain ⟨Y, hY, htY, hYae, -, hprim⟩ := AssembledLimitEstimated.estimated_projected_indicator_N
    htot t N J hN P D R hmD hmR G Λ ΛS σ μ hG hΛ hΛS hσ hμ hσne hmodel K hK hposK ζ X hX Nn hNn
    hNpd δ shat uhat T hTm (fun _ ↦ A0) measurable_const (tight_const' P A0) Q' Gl
    (fun _ ↦ A0) Tlim hGl measurable_const hTlim htGl (tight_const' Q' A0)
    hconv hcmp hζ hT hroot hAn hjoint hord hcov
  -- uniform continuity of the limit paths: the oracle theorem and `joint_version_regular`
  obtain ⟨Q₀, Y₀, hQ₀, hY₀, htY₀, hYuc, -, hWY⟩ := original_global_indicator_limit htot t N J P D
    R hmD hmR G Λ ΛS σ μ hG hΛ hΛS hσ hμ hmodel K hK hposK ζ hconv hcmp hζ
  have hu (m : ℕ) : Measurable (U m) :=
    (ordering_measurable (G m) (Λ m) (ΛS m) (μ m) Prod.snd
      (hG m) (hΛ m) (hΛS m) (hμ m) measurable_snd).comp ((hmD m).prodMk (hmR m))
  have hz (m : ℕ) : Measurable (Z m) :=
    (marks_measurable (G m) (σ m) Prod.snd (hG m) (hσ m) measurable_snd).comp
      ((hmD m).prodMk (hmR m))
  have hWm (m : ℕ) (i : Index F) : Measurable (fun ω ↦ W m ω i) :=
    oracle_coordinate_measurable t _ _ (hu m) (hz m) i
  obtain ⟨-, -, hGuc⟩ := LimitIdentification.joint_version_regular P Q₀ Q' W hWm Y₀ hY₀ htY₀
    hYuc hWY Gl hGl htGl (fun S ↦ (hjoint S).continuous_comp continuous_fst)
  have hLuc : ∀ᵐ x ∂Q', UniformContinuous (fun s ↦ (Gl x-correction A0 (Tlim x)) s) :=
    hGuc.mono (fun x hx ↦ uc_sub_correction (Gl x) A0 (Tlim x) hx hAc)
  have hYU : ∀ᵐ x ∂Q', UniformContinuous (fun s ↦ Y x s) :=
    (hYae.and hLuc).mono (fun x hx ↦ by rw [hx.1]; exact hx.2)
  -- the conditional secondary process limit (`thm:secondary`), trivial `𝒰`
  have htG' : IsTightMeasureSet
      {((P.map (fun _ : Ω ↦ ())) ⊗ₘ Kernel.const Unit Q').map (fun x ↦ Gl x.2)} := by
    rw [trivial_map_comp_snd P Q' Gl hGl]
    exact htGl
  have hfin' (S : Finset (Index F)) : TendstoInDistribution (fun m ω (s : S) ↦ W m ω s.val)
      atTop (fun x (s : S) ↦ Gl x.2 s.val) (fun _ ↦ P)
      ((P.map (fun _ : Ω ↦ ())) ⊗ₘ Kernel.const Unit Q') :=
    trivial_tendstoInDistribution P Q' _ (fun x (s : S) ↦ Gl x s.val)
      (SecondaryTransfer.restrict_measurable S Gl hGl)
      ((hjoint S).continuous_comp continuous_fst)
  have hsec := NormalisedSecondary.secondary_projected_indicator_N htot t N J P D R hmD hmR G Λ
    ΛS σ μ hG hΛ hΛS hσ hμ hmodel K hK hposK ζ X βhat Λhat σhat uhat (fun _ ↦ ())
    measurable_const (Kernel.const Unit Q') Gl Tlim (fun _ ↦ A0) hGl hTlim measurable_const
    Tsharp hTsharp ζhat Mn Mi hMi hconv hcmp hζ htG' hfin' hfit hS1t hS1l hS3 hA
    (Eventually.of_forall (fun _ j ↦ hAc j)) hdom hζhat
  have hint (h : BoundedContinuousFunction (BoundedPath (Index F)) ℝ) :
      ∫ x, h (Gl x-correction A0 (Tlim x)) ∂Q' = ∫ x, h (Y x) ∂Q' :=
    integral_congr_ae (hYae.mono (fun x hx ↦ (congrArg h hx).symm))
  have hsec' : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ h : BoundedContinuousFunction (BoundedPath (Index F)) ℝ, LipschitzWith 1 h ∧
        (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (Wsec m ω ξ) ∂ν m)-(∫ x, h (Y x) ∂Q')|}) atTop (𝓝 0) := by
    simpa only [Kernel.const_apply, hint] using hsec
  -- the implemented root CvM statistic on the fitted grid (`ImplementedCvM`)
  have hN1 : ∀ m, 1 ≤ N m := fun m ↦ hN m
  have hWpath : ∀ m ω, Measurable (fun s : Index F ↦ fitted m ω s) := fun m ω ↦
    indicator_path_measurable (F : Measure ℝ) (uhat m ω) _
  have hV : ∀ m ω, Measurable (Wsec m ω) := fun m ω ↦
    ((oracle_path_continuous t (uhat m ω)).comp (secondary_marks_continuous _ _ _ _ _)).measurable
  have hVpath : ∀ m ω ξ, Measurable (fun s : Index F ↦ Wsec m ω ξ s) := fun m ω ξ ↦
    indicator_path_measurable (F : Measure ℝ) (uhat m ω) _
  have hP := gridRoot_primary_from_raw_cdf F hc P Q' N hN1 uhat fitted Y hY htY hYU hWpath hprim hF
  have hC := gridRoot_conditional_from_raw_cdf F hc P Q' ν N hN1 uhat Wsec Y hV hVpath hY htY
    hYU hsec' hF
  have hlaw (h : BoundedContinuousFunction ℝ ℝ) :
      ∫ x, h (Real.sqrt (cvm (indexMeasure F F) (Y x))) ∂Q' = ∫ x, h x ∂ρc := by
    have hm : Measurable (fun x ↦ Real.sqrt
        (cvmU (indexMeasure F F : Measure (Index F)) (Gl x-correction A0 (Tlim x)))) :=
      ((cvmU_measurable (I := Index F) (indexMeasure F F : Measure (Index F))).comp
        (SecondaryTransfer.corrected_measurable Gl Tlim A0 hGl hTlim)).sqrt
    rw [integral_map hm.aemeasurable h.continuous.measurable.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [hYae, hLuc] with x hx hxu
    rw [hx, cvmU_of_uniformContinuous _ hxu]
  refine ⟨hLuc, fun h ↦ ?_, ?_⟩
  · rw [← hlaw h]
    exact hP h
  · simpa only [hlaw] using hC

/-- **Proposition `prop:pvalues`(iii)** for the root CvM statistic of part (ii) (`O_S` indicator
processes): under the hypotheses of `root_cvm_projected_indicator` and continuity of the
distribution function of the limiting statistic `{∫ (𝔾 − A₀ᵀ T)² dF}^{1/2}`, the conditional
p-value satisfies `p_n = 1 − Φ(T_cvm(Ŵ)) + o_p(1)`, `Pr*(p_n ≤ α) → α`, and the fixed-`B` Monte
Carlo rejection probability tends to `⌊α(B+1)⌋/(B+1)`.
Combines `root_cvm_projected_indicator` with `pvalues_of_statistic_limits`. -/
theorem pvalues_root_cvm_projected_indicator
    {Ω Ω' q : Type*} {E : ℕ → Type*} [MeasurableSpace Ω] [∀ m, MeasurableSpace (E m)]
    [MeasurableSpace Ω']
    [Fintype q] [DecidableEq q]
    (F : ProbabilityMeasure ℝ) (hc : Continuous (cdfReal (F : Measure ℝ)))
    [MeasurableSpace (BoundedPath (Index F))] [BorelSpace (BoundedPath (Index F))]
    [MeasurableSpace (q → BoundedPath (Index F))] [BorelSpace (q → BoundedPath (Index F))]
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
    (K : Ω → Index F → Index F → ℝ) (hK : ∀ s v, Measurable (fun ω ↦ K ω s v))
    (hposK : ∀ S : Finset (Index F), ∀ᵐ ω ∂P, (finiteCovariance (K ω) S).PosSemidef)
    (ζ : ℕ → Ω → ℝ)
    (X : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ) (hX : ∀ m, Measurable (X m))
    (Nn : (m : ℕ) → E m → Matrix q q ℝ) (hNn : ∀ m, Measurable (Nn m))
    (hNpd : ∀ m e, (Nn m e).PosDef)
    (δ : (m : ℕ) → Ω → q → ℝ) (shat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (T : ℕ → Ω → q → ℝ) (hTm : ∀ m, Measurable (T m)) (A0 : q → BoundedPath (Index F))
    (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (Gl : Ω' → BoundedPath (Index F)) (Tlim : Ω' → q → ℝ)
    (hGl : Measurable Gl) (hTlim : Measurable Tlim) (htGl : IsTightMeasureSet {Q'.map Gl})
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σhat : ℕ → Ω → ℝ)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (hTsharp : ∀ m ω, Measurable (Tsharp m ω)) (ζhat : ℕ → Ω → ℝ)
    (Mn Mi : (m : ℕ) → Ω → Matrix q q ℝ) (hMi : ∀ m ω, Mi m ω*Mn m ω = 1)
    (hcc : Continuous (cdfReal (Q'.map (fun x ↦ Real.sqrt
      (cvmU (indexMeasure F F : Measure (Index F)) (Gl x-correction A0 (Tlim x))))))) :
    let t := fun s : Index F ↦ (s : ℝ)
    let U := fun m ω ↦ μ m (D m ω)+predictor (G m (D m ω)) (Λ m (D m ω))
      (ΛS m (D m ω)) *ᵥ R m ω
    let Z := fun m ω ↦ ((σ m (D m ω))⁻¹ • residualMatrix (G m (D m ω))) *ᵥ R m ω
    let W := fun m ω ↦ oraclePath t (U m ω) (Z m ω)
    let Bm := fun m ω ↦ residualMatrix (G m (D m ω))
    let rhat := fun m ω ↦ R m ω-X m (D m ω) *ᵥ δ m ω
    let ebar := fun m ω ↦ (σ m (D m ω))⁻¹ • (Bm m ω *ᵥ rhat m ω)
    let fitted := fun m ω ↦ oraclePath t (uhat m ω) ((shat m ω)⁻¹ • (Bm m ω *ᵥ rhat m ω))
    let An := fun m ω j ↦ oraclePath t (U m ω)
      (fun i ↦ ((Nn m (D m ω))⁻¹ * (X m (D m ω))ᵀ * (Bm m ω)ᵀ) j i)
    let Rord := fun m ω ↦ oraclePath t (uhat m ω) (ebar m ω)-oraclePath t (U m ω) (ebar m ω)
    let Rcov := fun m ω ↦ oraclePath t (uhat m ω)
      (((shat m ω)⁻¹ • Bm m ω-(σ m (D m ω))⁻¹ • Bm m ω) *ᵥ rhat m ω)
    let Dn := fun m ω ↦ (σ m (D m ω))⁻¹ • (Nn m (D m ω) *ᵥ δ m ω)
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wlead := fun m ω ξ ↦ oraclePath t (uhat m ω) (leadingMarks (Bm m ω) (Vhat m ω) ξ)
    let Wsec := fun m ω ξ ↦ oraclePath t (uhat m ω)
      (secondaryMarks (Bm m ω) (X m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦
      Mn m ω *ᵥ rootScore (X m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ ∑ k, Mi m ω k j • oraclePath t (uhat m ω)
      (coefficientMarks (Bm m ω) (X m (D m ω)) (σhat m ω) k)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    let ρc := Q'.map (fun x ↦
      Real.sqrt (cvmU (indexMeasure F F : Measure (Index F)) (Gl x-correction A0 (Tlim x))))
    let pval := fun m ω ↦ (ν m).real {ξ | gridRoot (uhat m ω) (fun x ↦ fitted m ω x) ≤
      gridRoot (uhat m ω) (fun x ↦ Wsec m ω ξ x)}
    -- (O2)
    (∀ S : Finset (Index F), TendstoInMeasure P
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
    (∀ S : Finset (Index F), TendstoInDistribution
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
    (∀ (S : Finset (Index F)) (ε : ℝ), 0 < ε → Tendsto (fun m ↦ P {ω |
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
    -- (S2), the fitted ordering distribution (empirical, indicator weights)
    (∀ η : ℝ, 0 < η → Tendsto (fun m ↦ P {ω | ∃ x,
      η < |((Finset.univ.filter (fun i ↦ uhat m ω i ≤ x)).card : ℝ)/N m-
        cdfReal (F : Measure ℝ) x|}) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |pval m ω-(1-cdfReal ρc (gridRoot (uhat m ω) (fun x ↦ fitted m ω x)))|})
      atTop (𝓝 0)) ∧
    (∀ α ∈ Set.Ioo (0:ℝ) 1,
      Tendsto (fun m ↦ upperMean P (Set.indicator {ω | pval m ω ≤ α} (fun _ ↦ (1:ℝ))))
        atTop (𝓝 α) ∧
      Tendsto (fun m ↦ upperMean P (Set.indicator {ω | α < pval m ω} (fun _ ↦ (1:ℝ))))
        atTop (𝓝 (1-α))) ∧
    ∀ α ∈ Set.Ioo (0:ℝ) 1, ∀ B : ℕ,
      Tendsto (fun m ↦ upperMean P (fun ω ↦ (Measure.pi (fun _ : Fin B ↦ ν m)).real
        {ξs | mcPValue B (gridRoot (uhat m ω) (fun x ↦ fitted m ω x))
          (fun ξ ↦ gridRoot (uhat m ω) (fun x ↦ Wsec m ω ξ x)) ξs ≤ α}))
        atTop (𝓝 ((Nat.floor (α*((B:ℝ)+1)) : ℝ)/((B:ℝ)+1))) := by
  intro t U Z W Bm rhat ebar fitted An Rord Rcov Dn Vhat Wlead Wsec Ssharp Ahat ν ρc pval hconv
    hcmp hζ hT hroot hAn hjoint hord hcov hfit hS1t hS1l hS3 hA hAc hdom hζhat hF
  obtain ⟨-, hprim, hsec⟩ := root_cvm_projected_indicator F hc N J hN P D R hmD hmR G Λ ΛS σ μ hG
    hΛ hΛS hσ hμ hσne hmodel K hK hposK ζ X hX Nn hNn hNpd δ shat uhat T hTm A0 Q' Gl Tlim hGl
    hTlim htGl βhat Λhat σhat Tsharp hTsharp ζhat Mn Mi hMi hconv hcmp hζ hT hroot hAn hjoint
    hord hcov hfit hS1t hS1l hS3 hA hAc hdom hζhat hF
  have : IsProbabilityMeasure ρc := inferInstanceAs (IsProbabilityMeasure (Q'.map (fun x ↦
    Real.sqrt (cvmU (indexMeasure F F : Measure (Index F)) (Gl x-correction A0 (Tlim x))))))
  have hSm : ∀ m ω, Measurable (fun ξ ↦ gridRoot (uhat m ω) (fun x ↦ Wsec m ω ξ x)) := by
    intro m ω
    have hV : Measurable (Wsec m ω) :=
      ((oracle_path_continuous t (uhat m ω)).comp (secondary_marks_continuous _ _ _ _ _)).measurable
    unfold gridRoot gridSquare
    exact (Measurable.div_const (Finset.measurable_sum _ (fun i _ ↦
      (SecondaryTransfer.eval_measurable (Wsec m ω) hV (uhat m ω i : Index F)).pow_const 2))
      _).sqrt
  exact pvalues_of_statistic_limits P ν (fun m ω ξ ↦ gridRoot (uhat m ω) (fun x ↦ Wsec m ω ξ x))
    hSm (fun m ω ↦ gridRoot (uhat m ω) (fun x ↦ fitted m ω x)) ρc hcc hprim hsec

end CvM

end P0.AssembledLimitPValues
