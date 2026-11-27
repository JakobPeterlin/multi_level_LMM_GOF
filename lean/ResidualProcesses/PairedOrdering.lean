import ResidualProcesses.PairedReplacement

/-! Ordering replacement for the actual two-indicator statistic. This
includes sample centering and the exceptional finite-sample branches of
the constrained ML/REML covariance fit. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace PairedOrdering

noncomputable def affineCenteredPair {E Ω : Type*} (M : ℕ → E → ℝ) (η : ℕ → Ω → ℝ)
    (a β κ : ℝ) (n : ℕ) (p : E × Ω) (t : ℝ) : ℝ :=
  (√n)⁻¹/2*∑ j ∈ range n, (η j p.2-Probability.sampleMean η n p.2)*
    Paired.h β t (a+κ*(M j p.1-a))

noncomputable def shrinkage {E Ω : Type*} (useREML : Bool)
    (M : ℕ → E → ℝ) (D : ℕ → Ω → ℝ) (n : ℕ) (p : E × Ω) : ℝ :=
  1-(ExampleLimits.fittedVariances useREML (fun i p ↦ M i p.1)
    (fun i p ↦ D i p.2) n p).2 /
    (ExampleLimits.fittedVariances useREML (fun i p ↦ M i p.1)
      (fun i p ↦ D i p.2) n p).1

noncomputable def fittedPair {E Ω : Type*} (useREML : Bool)
    (M : ℕ → E → ℝ) (D η : ℕ → Ω → ℝ) (n : ℕ) (p : E × Ω) (t : ℝ) : ℝ :=
  affineCenteredPair M η (Probability.sampleMean M n p.1) (Probability.sampleMean D n p.2)
    (shrinkage useREML M D n p) n p t

noncomputable def inversePair {E Ω : Type*} (useREML : Bool)
    (M : ℕ → E → ℝ) (D η : ℕ → Ω → ℝ) (n : ℕ) (p : E × Ω) (t : ℝ) : ℝ :=
  (CenteredReplacement.centeredCDF M η n p (PairedReplacement.fittedInverse useREML M D n p 1 t)-
    CenteredReplacement.centeredCDF M η n p (PairedReplacement.fittedInverse useREML M D n p (-1) t))/2

/-- The two affine indicators are exactly thresholds in the common
pair-average coordinate whenever shrinkage is positive. -/
theorem affine_pair_inverse_identity {E Ω : Type*}
    (M : ℕ → E → ℝ) (η : ℕ → Ω → ℝ) (a β κ : ℝ) (hκ : 0 < κ)
    (n : ℕ) (p : E × Ω) (t : ℝ) :
    affineCenteredPair M η a β κ n p t =
      (CenteredReplacement.centeredCDF M η n p (ExampleLimits.inverseOrdering a β κ 1 t)-
        CenteredReplacement.centeredCDF M η n p (ExampleLimits.inverseOrdering a β κ (-1) t))/2 := by
  have hh (c : ℝ) : Paired.h β t (a+κ*(c-a)) =
      threshold c (ExampleLimits.inverseOrdering a β κ 1 t)-
        threshold c (ExampleLimits.inverseOrdering a β κ (-1) t) := by
    have hp := Paired.affine_ordering_threshold a β κ 1 c t hκ
    have hm := Paired.affine_ordering_threshold a β κ (-1) c t hκ
    simpa only [Paired.h,ExampleLimits.inverseOrdering,one_mul,neg_one_mul,sub_eq_add_neg]
      using congrArg₂ (fun x y : ℝ ↦ x-y) hp hm
  dsimp [affineCenteredPair,CenteredReplacement.centeredCDF]
  have halg (x y z w : ℝ) : (x-y)*(z-w) = z*(x-y)-w*(x-y) := by ring
  simp_rw [hh,halg]
  simp only [sum_sub_distrib]
  ring

theorem fitted_pair_inverse_identity {E Ω : Type*} (useREML : Bool)
    (M : ℕ → E → ℝ) (D η : ℕ → Ω → ℝ) (n : ℕ) (p : E × Ω)
    (hκ : 0 < shrinkage useREML M D n p) (t : ℝ) :
    fittedPair useREML M D η n p t = inversePair useREML M D η n p t := by
  exact affine_pair_inverse_identity M η _ _ _ hκ n p t

theorem shrinkage_measurable {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (useREML : Bool) (M : ℕ → E → ℝ) (D : ℕ → Ω → ℝ)
    (hM : ∀ i, Measurable (M i)) (hD : ∀ i, Measurable (D i)) (n : ℕ) :
    Measurable (shrinkage useREML M D n) := by
  have hV := FittedThresholds.fitted_variances_measurable
    (fun i (p : E × Ω) ↦ M i p.1) (fun i p ↦ D i p.2)
    (fun i ↦ (hM i).comp measurable_fst) (fun i ↦ (hD i).comp measurable_snd) useREML n
  exact measurable_const.sub (hV.snd.div hV.fst)

/-- The inverse representation fails only on a measurable event with
vanishing probability, derived from the constrained likelihood fit. -/
theorem normal_sample_bad_shrinkage_vanishes
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) (P : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (M : ℕ → E → ℝ) (η : ℕ → Ω → ℝ)
    (hmM : ∀ i, Measurable (M i)) (hmη : ∀ i, Measurable (η i))
    (hiM : Pairwise (fun i j ↦ IndepFun (M i) (M j) ν))
    (hdM : ∀ i, IdentDistrib (M i) (M 0) ν ν)
    (hiη : iIndepFun η P) (hηLaw : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    (a β τ : ℝ) (v : ℝ≥0) (hτ : 0 < τ) (hgap : τ^2 < (v:ℝ))
    (hMLaw : HasLaw (M 0) (gaussianReal a v) ν) (useREML : Bool) :
    Tendsto (fun n ↦ ν.prod P {ω | shrinkage useREML M (fun i x ↦ β+τ*η i x) n ω ≤ 0})
      atTop (𝓝 0) := by
  apply CDFProbability.measure_events_tendsto_zero (ν.prod P) _
    (fun n ↦ measurableSet_le (shrinkage_measurable useREML M _ hmM
      (fun i ↦ measurable_const.add ((hmη i).const_mul τ)) n) measurable_const)
  filter_upwards [PairedReplacement.normal_sample_likelihood_covariance_consistency
    ν P M η hmM hmη hiM hdM hiη hηLaw a β τ v hτ hgap hMLaw useREML] with ω hω
  have he := Probability.eventually_interior _ _ (v:ℝ) (τ^2)
    hω.fst_nhds hω.snd_nhds (sq_pos_of_pos hτ) hgap
  filter_upwards [he] with n hn
  exact not_le.mpr (Paired.shrinkage_bounds _ _ hn.1 hn.2).1

/-- Both inverse thresholds can be replaced jointly, including the
sample centering of the Gaussian marks. -/
theorem normal_sample_inverse_pair_replacement
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) (P : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (M : ℕ → E → ℝ) (η : ℕ → Ω → ℝ)
    (hmM : ∀ i, Measurable (M i)) (hmη : ∀ i, Measurable (η i))
    (hiM : Pairwise (fun i j ↦ IndepFun (M i) (M j) ν))
    (hdM : ∀ i, IdentDistrib (M i) (M 0) ν ν)
    (hiη : iIndepFun η P) (hηLaw : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    (a β τ : ℝ) (v : ℝ≥0) (hτ : 0 < τ) (hgap : τ^2 < (v:ℝ))
    (hMLaw : HasLaw (M 0) (gaussianReal a v) ν) (useREML : Bool)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ν.prod P {ω | ∃ t, ε <
      |inversePair useREML M (fun i x ↦ β+τ*η i x) η n ω t-
        affineCenteredPair M η a β (1-τ^2/(v:ℝ)) n ω t|}) atTop (𝓝 0) := by
  have hκ := (Paired.shrinkage_bounds (v:ℝ) (τ^2) (sq_pos_of_pos hτ) hgap).1
  have hrem (r : ℝ) := fun δ hδ ↦ PairedReplacement.normal_sample_centered_threshold_replacement
    ν P M η hmM hmη hiM hdM hiη hηLaw a β τ v hτ hgap hMLaw useREML r (ε := δ) hδ
  have ht := CenteredReplacement.uniform_sub_vanish (fun _ ↦ ν.prod P) _ _ (hrem 1) (hrem (-1)) hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  rintro ω ⟨t,ht⟩
  refine ⟨t,?_⟩
  rw [affine_pair_inverse_identity M η a β _ hκ] at ht
  dsimp [inversePair] at ht
  have halg (a b c d : ℝ) : (a-b)/2-(c-d)/2 = ((a-c)-(b-d))/2 := by ring
  rw [halg,abs_div] at ht
  norm_num at ht
  linarith

/-- Ordering replacement for the actual fitted two-indicator statistic
with sample-centered marks, under ordinary constrained ML or REML. -/
theorem normal_sample_fitted_pair_replacement
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) (P : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (M : ℕ → E → ℝ) (η : ℕ → Ω → ℝ)
    (hmM : ∀ i, Measurable (M i)) (hmη : ∀ i, Measurable (η i))
    (hiM : Pairwise (fun i j ↦ IndepFun (M i) (M j) ν))
    (hdM : ∀ i, IdentDistrib (M i) (M 0) ν ν)
    (hiη : iIndepFun η P) (hηLaw : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    (a β τ : ℝ) (v : ℝ≥0) (hτ : 0 < τ) (hgap : τ^2 < (v:ℝ))
    (hMLaw : HasLaw (M 0) (gaussianReal a v) ν) (useREML : Bool)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ν.prod P {ω | ∃ t, ε <
      |fittedPair useREML M (fun i x ↦ β+τ*η i x) η n ω t-
        affineCenteredPair M η a β (1-τ^2/(v:ℝ)) n ω t|}) atTop (𝓝 0) := by
  have hbad := normal_sample_bad_shrinkage_vanishes ν P M η hmM hmη hiM hdM hiη hηLaw
    a β τ v hτ hgap hMLaw useREML
  have hgood := normal_sample_inverse_pair_replacement ν P M η hmM hmη hiM hdM hiη hηLaw
    a β τ v hτ hgap hMLaw useREML hε
  have ht := hbad.add hgood
  rw [add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le)
  intro n
  apply (measure_mono ?_).trans (measure_union_le _ _)
  rintro ω ⟨t,ht⟩
  by_cases hκ : 0 < shrinkage useREML M (fun i x ↦ β+τ*η i x) n ω
  · exact Or.inr ⟨t,by rwa [fitted_pair_inverse_identity _ _ _ _ _ _ hκ] at ht⟩
  · exact Or.inl (le_of_not_gt hκ)

end PairedOrdering
end ResidualProcesses
