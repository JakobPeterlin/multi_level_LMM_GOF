import ResidualProcesses.ExampleLimits
import ResidualProcesses.MarkedEquicontinuity

/-! Measurability and probability limits for the fitted ML/REML threshold
maps. These results convert the already proved almost-sure estimator
limits into the outer-probability input for Gaussian marked replacement. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal BigOperators

namespace ResidualProcesses
namespace FittedThresholds

theorem sample_mean_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable (Probability.sampleMean X n) :=
  (Finset.measurable_sum _ (fun i _ ↦ hX i)).div_const n

theorem ml_variance_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable (Probability.mlVariance X n) :=
  ((Finset.measurable_sum _ (fun i _ ↦ (hX i).pow_const 2)).div_const n).sub
    ((sample_mean_measurable X hX n).pow_const 2)

theorem reml_variance_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (n : ℕ) :
    Measurable (Probability.remlVariance X n) :=
  (ml_variance_measurable X hX n).const_mul _

theorem constrain_measurable : Measurable (fun p : ℝ × ℝ ↦ Probability.constrain p.1 p.2) := by
  apply Measurable.ite (measurableSet_le measurable_snd measurable_fst)
  · exact measurable_id
  · exact ((measurable_fst.add measurable_snd).div_const 2).prodMk
      ((measurable_fst.add measurable_snd).div_const 2)

theorem fitted_variances_measurable {Ω : Type*} [MeasurableSpace Ω]
    (M D : ℕ → Ω → ℝ) (hM : ∀ i, Measurable (M i)) (hD : ∀ i, Measurable (D i))
    (useREML : Bool) (n : ℕ) :
    Measurable (ExampleLimits.fittedVariances useREML M D n) := by
  cases useREML with
  | false =>
    exact constrain_measurable.comp
      ((ml_variance_measurable M hM n).prodMk (ml_variance_measurable D hD n))
  | true =>
    exact constrain_measurable.comp
      ((reml_variance_measurable M hM n).prodMk (reml_variance_measurable D hD n))

theorem fitted_inverse_measurable {Ω : Type*} [MeasurableSpace Ω]
    (M D : ℕ → Ω → ℝ) (hM : ∀ i, Measurable (M i)) (hD : ∀ i, Measurable (D i))
    (useREML : Bool) (n : ℕ) (r t : ℝ) :
    Measurable (fun ω ↦ ExampleLimits.fittedInverse useREML M D n ω r t) := by
  have ha := sample_mean_measurable M hM n
  have hb := sample_mean_measurable D hD n
  have hv := fitted_variances_measurable M D hM hD useREML n
  exact ha.add (((measurable_const.sub ha).sub (hb.const_mul r)).div
    (measurable_const.sub (hv.snd.div hv.fst)))

theorem inverse_ordering_continuous (a β κ r : ℝ) :
    Continuous (ExampleLimits.inverseOrdering a β κ r) := by
  unfold ExampleLimits.inverseOrdering
  fun_prop

/-- For continuous threshold-indexed paths, the supremum event has a
countable rational witness even when the fitted affine slope is negative
or zero in a small sample. No eventual regularity is used for measurability. -/
theorem continuous_index_event_measurable
    {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℝ → ℝ)
    (hf : ∀ t, Measurable (fun ω ↦ f ω t)) (hc : ∀ ω, Continuous (f ω)) (δ : ℝ) :
    MeasurableSet {ω | ∃ t, δ < f ω t} := by
  have heq : {ω | ∃ t, δ < f ω t} = {ω | ∃ q : ℚ, δ < f ω q} := by
    ext ω
    constructor
    · rintro ⟨t,ht⟩
      exact Rat.denseRange_cast.exists_mem_open
        (isOpen_lt continuous_const (hc ω)) ⟨t,ht⟩
    · rintro ⟨q,hq⟩
      exact ⟨q,hq⟩
  rw [heq]
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion (fun q ↦ measurableSet_lt measurable_const (hf q))

theorem fitted_threshold_error_measurable
    {Ω : Type*} [MeasurableSpace Ω] (M D : ℕ → Ω → ℝ)
    (hM : ∀ i, Measurable (M i)) (hD : ∀ i, Measurable (D i))
    (G : ℝ → ℝ) (hG : Continuous G) (a β κ r δ : ℝ) (useREML : Bool) (n : ℕ) :
    MeasurableSet {ω | ∃ t,
      δ < |G (ExampleLimits.fittedInverse useREML M D n ω r t)-
        G (ExampleLimits.inverseOrdering a β κ r t)|} := by
  apply continuous_index_event_measurable
  · intro t
    exact continuous_abs.measurable.comp
      ((hG.measurable.comp (fitted_inverse_measurable M D hM hD useREML n r t)).sub_const _)
  · intro ω
    exact ((hG.comp (inverse_ordering_continuous _ _ _ r)).sub
      (hG.comp (inverse_ordering_continuous a β κ r))).abs

/-- The uniform probability bound needed by marked replacement is
derived for either of the actual constrained likelihood estimators. -/
theorem fitted_threshold_distance_in_probability
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M D : ℕ → Ω → ℝ) (hmM : ∀ i, Measurable (M i)) (hmD : ∀ i, Measurable (D i))
    (hM : HasGaussianLaw (M 0) P) (hD : HasGaussianLaw (D 0) P)
    (hiM : Pairwise (fun i j ↦ IndepFun (M i) (M j) P))
    (hiD : Pairwise (fun i j ↦ IndepFun (D i) (D j) P))
    (hdM : ∀ i, IdentDistrib (M i) (M 0) P P)
    (hdD : ∀ i, IdentDistrib (D i) (D 0) P P)
    (a : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (hLaw : HasLaw (M 0) (gaussianReal a v) P)
    (hpos : 0 < Var[D 0; P]) (hgap : Var[D 0; P] < Var[M 0; P])
    (useREML : Bool) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ P {ω | ∃ t,
      δ < |cdf (gaussianReal a v) (ExampleLimits.fittedInverse useREML M D n ω r t)-
        cdf (gaussianReal a v) (ExampleLimits.inverseOrdering a (∫ x, D 0 x ∂P)
          (1-Var[D 0; P]/Var[M 0; P]) r t)|}) atTop (𝓝 0) := by
  apply CDFProbability.measure_events_tendsto_zero P _
    (fun n ↦ fitted_threshold_error_measurable M D hmM hmD _
      (GaussianCDF.continuous_gaussian_cdf a v hv) _ _ _ _ _ useREML n)
  have hae : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ t,
      |cdf (gaussianReal a v) (ExampleLimits.fittedInverse useREML M D n ω r t)-
        cdf (gaussianReal a v) (ExampleLimits.inverseOrdering a (∫ x, D 0 x ∂P)
          (1-Var[D 0; P]/Var[M 0; P]) r t)| < δ := by
    cases useREML with
    | false => exact (ExampleLimits.paired_ml_threshold_distance M D hM hD hiM hiD hdM hdD
        a v hv hLaw hpos hgap r).mono (fun ω hω ↦ hω δ hδ)
    | true => exact (ExampleLimits.paired_reml_threshold_distance M D hM hD hiM hiD hdM hdD
        a v hv hLaw hpos hgap r).mono (fun ω hω ↦ hω δ hδ)
  filter_upwards [hae] with ω hω
  filter_upwards [hω] with n hn
  exact fun ⟨t,ht⟩ ↦ (not_lt_of_ge (hn t).le) ht

end FittedThresholds
end ResidualProcesses
