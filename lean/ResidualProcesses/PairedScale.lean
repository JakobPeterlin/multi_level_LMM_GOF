import ResidualProcesses.PairedOrdering
import ResidualProcesses.GaussianSupremum

/-! Supremum stochastic bounds and scale replacement for the fitted
paired indicator statistic. The bounds come from Gaussian chaining and
the scale consistency comes from the actual constrained ML/REML fit. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace PairedScale

theorem marked_cdf_sup_bounded
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) (P : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (M : ℕ → E → ℝ) (η : ℕ → Ω → ℝ)
    (hmM : ∀ i, Measurable (M i)) (hmη : ∀ i, Measurable (η i))
    (hiη : iIndepFun η P) (hηLaw : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ B : ℝ, 0 < B ∧ ∀ n, ν.prod P {ω | ∃ t,
      B < |MarkedEquicontinuity.markedCDF M η n ω t|} < ENNReal.ofReal γ := by
  obtain ⟨K,_,hp⟩ := GaussianChaining.exists_modulus_scale (by norm_num : (0:ℝ) < 1) hγ
  rw [GaussianChaining.modulus_failure_eq] at hp
  refine ⟨96*(K:ℝ)+160,by positivity,?_⟩
  intro n
  exact (GaussianSupremum.marked_cdf_sup_tail ν P M η hmM hmη hiη hηLaw n K).trans_lt hp

theorem centered_cdf_abs_bound {E Ω : Type*}
    (M : ℕ → E → ℝ) (η : ℕ → Ω → ℝ) (n : ℕ) (ω : E × Ω) (t : ℝ) :
    |CenteredReplacement.centeredCDF M η n ω t| ≤
      |MarkedEquicontinuity.markedCDF M η n ω t|+|EmpiricalCentering.rootMean η n ω.2| := by
  rw [CenteredReplacement.centered_cdf_decomposition]
  calc
    _ ≤ |MarkedEquicontinuity.markedCDF M η n ω t|+
        |EmpiricalCentering.rootMean η n ω.2*EmpiricalCDF.ecdf M n ω.1 t| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul,abs_of_nonneg (EmpiricalCDF.ecdf_nonneg M n ω.1 t)]
      exact add_le_add le_rfl (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (EmpiricalCDF.ecdf_le_one M n ω.1 t) (abs_nonneg (EmpiricalCentering.rootMean η n ω.2)))

/-- Stochastic boundedness of the centered empirical cdf on the entire
real line, derived without a functional-convergence premise. -/
theorem centered_cdf_sup_bounded
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) (P : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (M : ℕ → E → ℝ) (η : ℕ → Ω → ℝ)
    (hmM : ∀ i, Measurable (M i)) (hmη : ∀ i, Measurable (η i))
    (hiη : iIndepFun η P) (hηLaw : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ν.prod P {ω | ∃ t,
      B < |CenteredReplacement.centeredCDF M η n ω t|} < ENNReal.ofReal γ := by
  obtain ⟨B,hB,hb⟩ := marked_cdf_sup_bounded ν P M η hmM hmη hiη hηLaw
    (show 0 < γ/2 by positivity)
  obtain ⟨R,hR,hr⟩ := CenteredReplacement.product_root_mean_tight ν P η hmη hiη hηLaw
    (γ/2) (by positivity)
  refine ⟨B+R,by positivity,?_⟩
  filter_upwards [hr] with n hn
  have hsub : {ω | ∃ t, B+R < |CenteredReplacement.centeredCDF M η n ω t|} ⊆
      {ω | ∃ t, B < |MarkedEquicontinuity.markedCDF M η n ω t|} ∪
      {ω | R ≤ |EmpiricalCentering.rootMean η n ω.2|} := by
    rintro ω ⟨t,ht⟩
    by_cases hb : B < |MarkedEquicontinuity.markedCDF M η n ω t|
    · exact Or.inl ⟨t,hb⟩
    by_cases hr : R ≤ |EmpiricalCentering.rootMean η n ω.2|
    · exact Or.inr hr
    have h1 := le_of_not_gt hb
    have h2 := le_of_not_ge hr
    have h3 := centered_cdf_abs_bound M η n ω t
    linarith
  calc
    _ ≤ ν.prod P ({ω | ∃ t, B < |MarkedEquicontinuity.markedCDF M η n ω t|} ∪
        {ω | R ≤ |EmpiricalCentering.rootMean η n ω.2|}) := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ < ENNReal.ofReal (γ/2)+ENNReal.ofReal (γ/2) := ENNReal.add_lt_add (hb n) hn
    _ = ENNReal.ofReal γ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- A positive-shrinkage paired path is bounded by the supremum of the
centered marked empirical cdf, even when its parameters depend on data. -/
theorem fitted_pair_sup_event_inclusion {E Ω : Type*} (useREML : Bool)
    (M : ℕ → E → ℝ) (D η : ℕ → Ω → ℝ) (n : ℕ) (B : ℝ) :
    {ω | ∃ t, B < |PairedOrdering.fittedPair useREML M D η n ω t|} ⊆
      {ω | PairedOrdering.shrinkage useREML M D n ω ≤ 0} ∪
      {ω | ∃ t, B < |CenteredReplacement.centeredCDF M η n ω t|} := by
  rintro ω ⟨t,ht⟩
  by_cases hκ : 0 < PairedOrdering.shrinkage useREML M D n ω
  · apply Or.inr
    by_contra hb
    change ¬∃ t, B < |CenteredReplacement.centeredCDF M η n ω t| at hb
    push Not at hb
    rw [PairedOrdering.fitted_pair_inverse_identity _ _ _ _ _ _ hκ] at ht
    dsimp [PairedOrdering.inversePair] at ht
    have hp := hb (PairedReplacement.fittedInverse useREML M D n ω 1 t)
    have hm := hb (PairedReplacement.fittedInverse useREML M D n ω (-1) t)
    have hsub := abs_sub
      (CenteredReplacement.centeredCDF M η n ω (PairedReplacement.fittedInverse useREML M D n ω 1 t))
      (CenteredReplacement.centeredCDF M η n ω (PairedReplacement.fittedInverse useREML M D n ω (-1) t))
    rw [abs_div] at ht
    norm_num at ht
    linarith
  · exact Or.inl (le_of_not_gt hκ)

noncomputable def scaleRatio {E Ω : Type*} (useREML : Bool)
    (M : ℕ → E → ℝ) (D : ℕ → Ω → ℝ) (τ : ℝ) (n : ℕ) (p : E × Ω) : ℝ :=
  τ / √(ExampleLimits.fittedVariances useREML (fun i p ↦ M i p.1)
    (fun i p ↦ D i p.2) n p).2

theorem scale_ratio_measurable {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (useREML : Bool) (M : ℕ → E → ℝ) (D : ℕ → Ω → ℝ)
    (hM : ∀ i, Measurable (M i)) (hD : ∀ i, Measurable (D i)) (τ : ℝ) (n : ℕ) :
    Measurable (scaleRatio useREML M D τ n) := by
  have hV := FittedThresholds.fitted_variances_measurable
    (fun i (p : E × Ω) ↦ M i p.1) (fun i p ↦ D i p.2)
    (fun i ↦ (hM i).comp measurable_fst) (fun i ↦ (hD i).comp measurable_snd) useREML n
  exact measurable_const.div (Real.continuous_sqrt.measurable.comp hV.snd)

/-- The scale ratio converges to one because the fitted variance is the
actual constrained ML or REML estimator. -/
theorem normal_sample_scale_consistency
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) (P : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (M : ℕ → E → ℝ) (η : ℕ → Ω → ℝ)
    (hmM : ∀ i, Measurable (M i)) (hmη : ∀ i, Measurable (η i))
    (hiM : Pairwise (fun i j ↦ IndepFun (M i) (M j) ν))
    (hdM : ∀ i, IdentDistrib (M i) (M 0) ν ν)
    (hiη : iIndepFun η P) (hηLaw : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    (a β τ : ℝ) (v : ℝ≥0) (hτ : 0 < τ) (hgap : τ^2 < (v:ℝ))
    (hMLaw : HasLaw (M 0) (gaussianReal a v) ν) (useREML : Bool) :
    ∀ᵐ ω ∂ν.prod P, Tendsto (fun n ↦ scaleRatio useREML M (fun i x ↦ β+τ*η i x) τ n ω)
      atTop (𝓝 1) := by
  filter_upwards [PairedReplacement.normal_sample_likelihood_covariance_consistency
    ν P M η hmM hmη hiM hdM hiη hηLaw a β τ v hτ hgap hMLaw useREML] with ω hω
  have ht := (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ τ) atTop (𝓝 τ)).div hω.snd_nhds.sqrt
    (by rw [Real.sqrt_sq hτ.le]; exact hτ.ne')
  change Tendsto (fun n ↦ scaleRatio useREML M (fun i x ↦ β+τ*η i x) τ n ω)
    atTop (𝓝 (τ/√(τ^2))) at ht
  simpa only [Real.sqrt_sq hτ.le,div_self hτ.ne'] using ht

theorem normal_sample_scale_in_probability
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) (P : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (M : ℕ → E → ℝ) (η : ℕ → Ω → ℝ)
    (hmM : ∀ i, Measurable (M i)) (hmη : ∀ i, Measurable (η i))
    (hiM : Pairwise (fun i j ↦ IndepFun (M i) (M j) ν))
    (hdM : ∀ i, IdentDistrib (M i) (M 0) ν ν)
    (hiη : iIndepFun η P) (hηLaw : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    (a β τ : ℝ) (v : ℝ≥0) (hτ : 0 < τ) (hgap : τ^2 < (v:ℝ))
    (hMLaw : HasLaw (M 0) (gaussianReal a v) ν) (useREML : Bool)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ ν.prod P {ω | δ <
      |scaleRatio useREML M (fun i x ↦ β+τ*η i x) τ n ω-1|}) atTop (𝓝 0) := by
  apply CDFProbability.measure_events_tendsto_zero (ν.prod P) _
    (fun n ↦ measurableSet_lt measurable_const (continuous_abs.measurable.comp
      ((scale_ratio_measurable useREML M _ hmM
        (fun i ↦ measurable_const.add ((hmη i).const_mul τ)) τ n).sub_const 1)))
  filter_upwards [normal_sample_scale_consistency ν P M η hmM hmη hiM hdM hiη hηLaw
    a β τ v hτ hgap hMLaw useREML] with ω hω
  have ht : Tendsto (fun n ↦ |scaleRatio useREML M (fun i x ↦ β+τ*η i x) τ n ω-1|)
      atTop (𝓝 0) := by simpa using (hω.sub_const 1).abs
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn
  exact not_lt_of_ge hn.le

/-- The fitted centered indicator process is stochastically bounded in
supremum norm, with its exceptional fitted branch explicitly accounted for. -/
theorem normal_sample_fitted_pair_bounded
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) (P : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (M : ℕ → E → ℝ) (η : ℕ → Ω → ℝ)
    (hmM : ∀ i, Measurable (M i)) (hmη : ∀ i, Measurable (η i))
    (hiM : Pairwise (fun i j ↦ IndepFun (M i) (M j) ν))
    (hdM : ∀ i, IdentDistrib (M i) (M 0) ν ν)
    (hiη : iIndepFun η P) (hηLaw : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    (a β τ : ℝ) (v : ℝ≥0) (hτ : 0 < τ) (hgap : τ^2 < (v:ℝ))
    (hMLaw : HasLaw (M 0) (gaussianReal a v) ν) (useREML : Bool)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, ν.prod P {ω | ∃ t,
      B < |PairedOrdering.fittedPair useREML M (fun i x ↦ β+τ*η i x) η n ω t|} <
        ENNReal.ofReal γ := by
  have hhalf : 0 < γ/2 := by positivity
  obtain ⟨B,hB,hb⟩ := centered_cdf_sup_bounded ν P M η hmM hmη hiη hηLaw hhalf
  have he := (PairedOrdering.normal_sample_bad_shrinkage_vanishes ν P M η hmM hmη hiM hdM
    hiη hηLaw a β τ v hτ hgap hMLaw useREML).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hhalf))
  refine ⟨B,hB,?_⟩
  filter_upwards [hb,he] with n hn hne
  calc
    _ ≤ ν.prod P ({ω | PairedOrdering.shrinkage useREML M (fun i x ↦ β+τ*η i x) n ω ≤ 0} ∪
        {ω | ∃ t, B < |CenteredReplacement.centeredCDF M η n ω t|}) :=
      measure_mono (fitted_pair_sup_event_inclusion _ _ _ _ _ _)
    _ ≤ _ := measure_union_le _ _
    _ < ENNReal.ofReal (γ/2)+ENNReal.ofReal (γ/2) := ENNReal.add_lt_add hne hn
    _ = ENNReal.ofReal γ := by rw [← ENNReal.ofReal_add hhalf.le hhalf.le]; congr 1; ring

/-- A scalar error tending to zero times a stochastically bounded path
vanishes uniformly in outer probability, with arbitrary dependence. -/
theorem vanishing_scalar_times_bounded_path
    {Ω T : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω)
    (A : ℕ → Ω → ℝ) (U : ℕ → Ω → T → ℝ)
    (hA : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P n {ω | δ < |A n ω|}) atTop (𝓝 0))
    (hU : ∀ γ : ℝ, 0 < γ → ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop,
      P n {ω | ∃ t, B < |U n ω t|} < ENNReal.ofReal γ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P n {ω | ∃ t, ε < |A n ω*U n ω t|}) atTop (𝓝 0) := by
  have hsmall (γ : ℝ) (hγ : 0 < γ) : ∀ᶠ n in atTop,
      P n {ω | ∃ t, ε < |A n ω*U n ω t|} < ENNReal.ofReal γ := by
    have hhalf : 0 < γ/2 := by positivity
    obtain ⟨B,hB,hb⟩ := hU (γ/2) hhalf
    have ha := (hA (ε/B) (div_pos hε hB)).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hhalf))
    filter_upwards [hb,ha] with n hn hna
    have hsub : {ω | ∃ t, ε < |A n ω*U n ω t|} ⊆
        {ω | ε/B < |A n ω|} ∪ {ω | ∃ t, B < |U n ω t|} := by
      rintro ω ⟨t,ht⟩
      by_cases ha : ε/B < |A n ω|
      · exact Or.inl ha
      by_cases hu : B < |U n ω t|
      · exact Or.inr ⟨t,hu⟩
      have hb : |A n ω*U n ω t| ≤ ε := by
        rw [abs_mul]
        calc
          _ ≤ (ε/B)*B := mul_le_mul (le_of_not_gt ha) (le_of_not_gt hu)
            (abs_nonneg _) (by positivity)
          _ = ε := div_mul_cancel₀ ε hB.ne'
      exact (not_lt_of_ge hb ht).elim
    calc
      _ ≤ P n ({ω | ε/B < |A n ω|} ∪ {ω | ∃ t, B < |U n ω t|}) := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ < ENNReal.ofReal (γ/2)+ENNReal.ofReal (γ/2) := ENNReal.add_lt_add hna hn
      _ = ENNReal.ofReal γ := by rw [← ENNReal.ofReal_add hhalf.le hhalf.le]; congr 1; ring
  apply ENNReal.tendsto_nhds_zero.mpr
  intro γ hγ
  by_cases ht : γ = ∞
  · simp [ht]
  · have hr := ENNReal.toReal_pos hγ.ne' ht
    filter_upwards [hsmall γ.toReal hr] with n hn
    simpa only [ENNReal.ofReal_toReal ht] using hn.le

noncomputable def feasiblePair {E Ω : Type*} (useREML : Bool)
    (M : ℕ → E → ℝ) (D η : ℕ → Ω → ℝ) (τ : ℝ) (n : ℕ) (p : E × Ω) (t : ℝ) : ℝ :=
  scaleRatio useREML M D τ n p*PairedOrdering.fittedPair useREML M D η n p t

/-- The feasible paired statistic, including fitted ordering, fixed-effect
centering and scale, is uniformly asymptotically equivalent to the
true-ordering sample-centered process. Only sampling parameters and
ordinary constrained ML/REML enter the assumptions. -/
theorem normal_sample_feasible_replacement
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
      |feasiblePair useREML M (fun i x ↦ β+τ*η i x) η τ n ω t-
        PairedOrdering.affineCenteredPair M η a β (1-τ^2/(v:ℝ)) n ω t|}) atTop (𝓝 0) := by
  let D (i : ℕ) (x : Ω) := β+τ*η i x
  have hscale := fun δ hδ ↦ vanishing_scalar_times_bounded_path (fun _ ↦ ν.prod P)
    (fun n ω ↦ scaleRatio useREML M D τ n ω-1) (PairedOrdering.fittedPair useREML M D η)
    (fun _ hd ↦ normal_sample_scale_in_probability ν P M η hmM hmη hiM hdM hiη hηLaw
      a β τ v hτ hgap hMLaw useREML hd)
    (fun _ hg ↦ normal_sample_fitted_pair_bounded ν P M η hmM hmη hiM hdM hiη hηLaw
      a β τ v hτ hgap hMLaw useREML hg) (ε := δ) hδ
  have hord := fun δ hδ ↦ PairedOrdering.normal_sample_fitted_pair_replacement
    ν P M η hmM hmη hiM hdM hiη hηLaw a β τ v hτ hgap hMLaw useREML (ε := δ) hδ
  have ht := CenteredReplacement.uniform_add_vanish (fun _ ↦ ν.prod P) _ _ hscale hord hε
  have heq (n : ℕ) (ω : E × Ω) (t : ℝ) :
      feasiblePair useREML M D η τ n ω t-
        PairedOrdering.affineCenteredPair M η a β (1-τ^2/(v:ℝ)) n ω t =
      (scaleRatio useREML M D τ n ω-1)*PairedOrdering.fittedPair useREML M D η n ω t+
        (PairedOrdering.fittedPair useREML M D η n ω t-
          PairedOrdering.affineCenteredPair M η a β (1-τ^2/(v:ℝ)) n ω t) := by
    unfold feasiblePair
    ring
  dsimp only [D] at heq ht
  simpa only [heq] using ht

/-- The feasible statistic expressed solely through the observed pair
averages and differences and their constrained likelihood fit. -/
noncomputable def observationPair {E Ω : Type*} (useREML : Bool)
    (M : ℕ → E → ℝ) (D : ℕ → Ω → ℝ) (n : ℕ) (p : E × Ω) (t : ℝ) : ℝ :=
  scaleRatio useREML M D 1 n p*PairedOrdering.fittedPair useREML M D D n p t

theorem sample_mean_affine {Ω : Type*} (η : ℕ → Ω → ℝ) (β τ : ℝ)
    (n : ℕ) (hn : n ≠ 0) (ω : Ω) :
    Probability.sampleMean (fun i x ↦ β+τ*η i x) n ω =
      β+τ*Probability.sampleMean η n ω := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [Probability.sampleMean,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    ← mul_sum,add_div,mul_div_assoc]
  field_simp

theorem affine_pair_mark_scaling {E Ω : Type*}
    (M : ℕ → E → ℝ) (η : ℕ → Ω → ℝ) (β₀ τ a β κ : ℝ)
    (n : ℕ) (hn : n ≠ 0) (ω : E × Ω) (t : ℝ) :
    PairedOrdering.affineCenteredPair M (fun i x ↦ β₀+τ*η i x) a β κ n ω t =
      τ*PairedOrdering.affineCenteredPair M η a β κ n ω t := by
  unfold PairedOrdering.affineCenteredPair
  rw [sample_mean_affine η β₀ τ n hn]
  have h (x y : ℝ) : β₀+τ*x-(β₀+τ*y) = τ*(x-y) := by ring
  simp_rw [h,mul_assoc]
  rw [← mul_sum]
  ring

/-- The normalized Gaussian-mark formula is exactly the observable
likelihood statistic, not an approximation to its residuals. -/
theorem feasible_eq_observation {E Ω : Type*} (useREML : Bool)
    (M : ℕ → E → ℝ) (η : ℕ → Ω → ℝ) (β τ : ℝ)
    (n : ℕ) (hn : n ≠ 0) (ω : E × Ω) (t : ℝ) :
    feasiblePair useREML M (fun i x ↦ β+τ*η i x) η τ n ω t =
      observationPair useREML M (fun i x ↦ β+τ*η i x) n ω t := by
  unfold feasiblePair observationPair PairedOrdering.fittedPair
  rw [affine_pair_mark_scaling M η β τ _ _ _ n hn]
  unfold scaleRatio
  ring

/-- Ordering, centering and scale replacement for the statistic computed
from the observations themselves. This replacement theorem has no
functional-convergence premise; PairedFeasibleLimit supplies that conclusion. -/
theorem normal_sample_observation_replacement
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
      |observationPair useREML M (fun i x ↦ β+τ*η i x) n ω t-
        PairedOrdering.affineCenteredPair M η a β (1-τ^2/(v:ℝ)) n ω t|}) atTop (𝓝 0) := by
  have ht := normal_sample_feasible_replacement ν P M η hmM hmη hiM hdM hiη hηLaw
    a β τ v hτ hgap hMLaw useREML hε
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [feasible_eq_observation useREML M η β τ n (by omega)]

end PairedScale
end ResidualProcesses
