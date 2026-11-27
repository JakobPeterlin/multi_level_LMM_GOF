import ResidualProcesses.FittedThresholds
import ResidualProcesses.ProductSampling
import ResidualProcesses.CenteredReplacement

/-! Actual ML/REML fitted ordering replacement in the Gaussian paired
sampling regime. Dependence of the estimates on the marks is allowed;
all estimator convergence used here has already been derived from the
likelihood formulas and the iid sampling assumptions. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal BigOperators

namespace ResidualProcesses
namespace PairedReplacement

noncomputable def fittedInverse {E Ω : Type*} (useREML : Bool)
    (M : ℕ → E → ℝ) (D : ℕ → Ω → ℝ) (n : ℕ) (p : E × Ω) (r t : ℝ) : ℝ :=
  ExampleLimits.fittedInverse useREML (fun i p ↦ M i p.1) (fun i p ↦ D i p.2) n p r t

/-- Uniform cdf-distance convergence for the fitted thresholds on the
independent product sampling space. -/
theorem likelihood_threshold_distance_in_probability
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) (P : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (M : ℕ → E → ℝ) (D : ℕ → Ω → ℝ)
    (hmM : ∀ i, Measurable (M i)) (hmD : ∀ i, Measurable (D i))
    (hiM : Pairwise (fun i j ↦ IndepFun (M i) (M j) ν))
    (hiD : Pairwise (fun i j ↦ IndepFun (D i) (D j) P))
    (hdM : ∀ i, IdentDistrib (M i) (M 0) ν ν)
    (hdD : ∀ i, IdentDistrib (D i) (D 0) P P)
    (a : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (hMLaw : HasLaw (M 0) (gaussianReal a v) ν)
    (hD : HasGaussianLaw (D 0) P)
    (hpos : 0 < Var[D 0; P]) (hgap : Var[D 0; P] < Var[M 0; ν])
    (useREML : Bool) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ ν.prod P {ω | ∃ t, δ <
      |cdf (gaussianReal a v) (fittedInverse useREML M D n ω r t)-
        cdf (gaussianReal a v) (ExampleLimits.inverseOrdering a (∫ x, D 0 x ∂P)
          (1-Var[D 0; P]/Var[M 0; ν]) r t)|}) atTop (𝓝 0) := by
  have hf : HasLaw (Prod.fst : E × Ω → E) ν (ν.prod P) := measurePreserving_fst.hasLaw
  have hs : HasLaw (Prod.snd : E × Ω → Ω) P (ν.prod P) := measurePreserving_snd.hasLaw
  have hMi (i : ℕ) := ProductSampling.pullback_identDistrib Prod.fst hf (M i) (hmM i)
  have hDi (i : ℕ) := ProductSampling.pullback_identDistrib Prod.snd hs (D i) (hmD i)
  have hiM' : Pairwise (fun i j ↦ IndepFun (fun p : E × Ω ↦ M i p.1)
      (fun p ↦ M j p.1) (ν.prod P)) := fun i j hij ↦
    ProductSampling.pullback_independence Prod.fst hf (M i) (M j) (hmM i) (hmM j) (hiM hij)
  have hiD' : Pairwise (fun i j ↦ IndepFun (fun p : E × Ω ↦ D i p.2)
      (fun p ↦ D j p.2) (ν.prod P)) := fun i j hij ↦
    ProductSampling.pullback_independence Prod.snd hs (D i) (D j) (hmD i) (hmD j) (hiD hij)
  have hdM' (i : ℕ) := (hMi i).trans ((hdM i).trans (hMi 0).symm)
  have hdD' (i : ℕ) := (hDi i).trans ((hdD i).trans (hDi 0).symm)
  have hVD : Var[fun p : E × Ω ↦ D 0 p.2; ν.prod P] = Var[D 0; P] := (hDi 0).variance_eq
  have hVM : Var[fun p : E × Ω ↦ M 0 p.1; ν.prod P] = Var[M 0; ν] := (hMi 0).variance_eq
  have hED : (∫ p : E × Ω, D 0 p.2 ∂ν.prod P) = ∫ x, D 0 x ∂P := (hDi 0).integral_eq
  have ht := FittedThresholds.fitted_threshold_distance_in_probability
    (fun i (p : E × Ω) ↦ M i p.1) (fun i (p : E × Ω) ↦ D i p.2)
    (fun i ↦ (hmM i).comp measurable_fst) (fun i ↦ (hmD i).comp measurable_snd)
    (hMLaw.comp hf).hasGaussianLaw (ProductSampling.pullback_gaussian Prod.snd hs (D 0) hD)
    hiM' hiD' hdM' hdD' a v hv (hMLaw.comp hf)
    (by simpa only [hVD] using hpos)
    (by simpa only [hVD,hVM] using hgap)
    useREML r hδ
  simpa only [hED,hVD,hVM,fittedInverse] using ht

/-- A fitted threshold can depend on both Gaussian samples. Its marked
replacement error still vanishes uniformly, with ML or REML as the only
estimation rule. There is no assumed estimator rate or process remainder. -/
theorem likelihood_marked_threshold_replacement
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) (P : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (M : ℕ → E → ℝ) (D η : ℕ → Ω → ℝ)
    (hmM : ∀ i, Measurable (M i)) (hmD : ∀ i, Measurable (D i))
    (hmη : ∀ i, Measurable (η i))
    (hiM : Pairwise (fun i j ↦ IndepFun (M i) (M j) ν))
    (hiD : Pairwise (fun i j ↦ IndepFun (D i) (D j) P))
    (hdM : ∀ i, IdentDistrib (M i) (M 0) ν ν)
    (hdD : ∀ i, IdentDistrib (D i) (D 0) P P)
    (hiη : iIndepFun η P) (hηLaw : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    (a : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (hMLaw : HasLaw (M 0) (gaussianReal a v) ν)
    (hD : HasGaussianLaw (D 0) P)
    (hpos : 0 < Var[D 0; P]) (hgap : Var[D 0; P] < Var[M 0; ν])
    (useREML : Bool) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ν.prod P {ω | ∃ t, ε <
      |MarkedEquicontinuity.markedCDF M η n ω (fittedInverse useREML M D n ω r t)-
        MarkedEquicontinuity.markedCDF M η n ω
          (ExampleLimits.inverseOrdering a (∫ x, D 0 x ∂P)
            (1-Var[D 0; P]/Var[M 0; ν]) r t)|}) atTop (𝓝 0) := by
  apply MarkedEquicontinuity.gaussian_marked_random_index_replacement ν P M η
    hmM hmη hiM hdM hiη hηLaw a v hv hMLaw
    (fun n ω t ↦ fittedInverse useREML M D n ω r t)
    (fun _ _ t ↦ ExampleLimits.inverseOrdering a (∫ x, D 0 x ∂P)
      (1-Var[D 0; P]/Var[M 0; ν]) r t) ?_ hε
  intro δ hδ
  exact likelihood_threshold_distance_in_probability ν P M D hmM hmD hiM hiD hdM hdD
    a v hv hMLaw hD hpos hgap useREML r hδ

/-- Specialization to the actual pair-difference observations
`D_j = β + τ η_j`. The variance and mean restrictions here are sampling
parameters, not additional properties required of the likelihood fit. -/
theorem normal_sample_marked_threshold_replacement
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) (P : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (M : ℕ → E → ℝ) (η : ℕ → Ω → ℝ)
    (hmM : ∀ i, Measurable (M i)) (hmη : ∀ i, Measurable (η i))
    (hiM : Pairwise (fun i j ↦ IndepFun (M i) (M j) ν))
    (hdM : ∀ i, IdentDistrib (M i) (M 0) ν ν)
    (hiη : iIndepFun η P) (hηLaw : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    (a β τ : ℝ) (v : ℝ≥0) (hτ : 0 < τ) (hgap : τ^2 < (v:ℝ))
    (hMLaw : HasLaw (M 0) (gaussianReal a v) ν)
    (useREML : Bool) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ν.prod P {ω | ∃ t, ε <
      |MarkedEquicontinuity.markedCDF M η n ω
          (fittedInverse useREML M (fun i x ↦ β+τ*η i x) n ω r t)-
        MarkedEquicontinuity.markedCDF M η n ω
          (ExampleLimits.inverseOrdering a β (1-τ^2/(v:ℝ)) r t)|}) atTop (𝓝 0) := by
  let D (i : ℕ) (x : Ω) := β+τ*η i x
  have hmD (i : ℕ) : Measurable (D i) := measurable_const.add ((hmη i).const_mul τ)
  have hDLaw (i : ℕ) : HasLaw (D i) (gaussianReal β (NNReal.mk (τ^2) (sq_nonneg τ))) P := by
    simpa only [mul_zero,zero_add,mul_one] using
      gaussianReal_const_add (gaussianReal_const_mul (hηLaw i) τ) β
  have hVD : Var[D 0; P] = τ^2 := by rw [(hDLaw 0).variance_eq]; simp
  have hVM : Var[M 0; ν] = (v:ℝ) := by rw [hMLaw.variance_eq]; simp
  have hED : (∫ x, D 0 x ∂P) = β := by rw [(hDLaw 0).integral_eq]; simp
  have hv : v ≠ 0 := by
    intro hz
    rw [hz,NNReal.coe_zero] at hgap
    linarith [sq_nonneg τ]
  have hiD : Pairwise (fun i j ↦ IndepFun (D i) (D j) P) :=
    fun i j hij ↦ (hiη.indepFun hij).comp
      (measurable_const.add (measurable_id.const_mul τ))
      (measurable_const.add (measurable_id.const_mul τ))
  have ht := likelihood_marked_threshold_replacement ν P M D η hmM hmD hmη
    hiM hiD hdM (fun i ↦ (hDLaw i).identDistrib (hDLaw 0)) hiη hηLaw
    a v hv hMLaw (hDLaw 0).hasGaussianLaw
    (by rw [hVD]; exact sq_pos_of_pos hτ) (by rwa [hVD,hVM]) useREML r hε
  simpa only [hED,hVD,hVM] using ht

/-- The same likelihood replacement with the actual sample mean of the
Gaussian marks subtracted. -/
theorem likelihood_centered_threshold_replacement
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) (P : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (M : ℕ → E → ℝ) (D η : ℕ → Ω → ℝ)
    (hmM : ∀ i, Measurable (M i)) (hmD : ∀ i, Measurable (D i))
    (hmη : ∀ i, Measurable (η i))
    (hiM : Pairwise (fun i j ↦ IndepFun (M i) (M j) ν))
    (hiD : Pairwise (fun i j ↦ IndepFun (D i) (D j) P))
    (hdM : ∀ i, IdentDistrib (M i) (M 0) ν ν)
    (hdD : ∀ i, IdentDistrib (D i) (D 0) P P)
    (hiη : iIndepFun η P) (hηLaw : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    (a : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (hMLaw : HasLaw (M 0) (gaussianReal a v) ν)
    (hD : HasGaussianLaw (D 0) P)
    (hpos : 0 < Var[D 0; P]) (hgap : Var[D 0; P] < Var[M 0; ν])
    (useREML : Bool) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ν.prod P {ω | ∃ t, ε <
      |CenteredReplacement.centeredCDF M η n ω (fittedInverse useREML M D n ω r t)-
        CenteredReplacement.centeredCDF M η n ω
          (ExampleLimits.inverseOrdering a (∫ x, D 0 x ∂P)
            (1-Var[D 0; P]/Var[M 0; ν]) r t)|}) atTop (𝓝 0) := by
  apply CenteredReplacement.centered_random_index_replacement ν P M η
    hmM hmη hiM hdM hiη hηLaw a v hv hMLaw
    (fun n ω t ↦ fittedInverse useREML M D n ω r t)
    (fun _ _ t ↦ ExampleLimits.inverseOrdering a (∫ x, D 0 x ∂P)
      (1-Var[D 0; P]/Var[M 0; ν]) r t) ?_ hε
  intro δ hδ
  exact likelihood_threshold_distance_in_probability ν P M D hmM hmD hiM hiD hdM hdD
    a v hv hMLaw hD hpos hgap useREML r hδ

/-- Centered replacement for `D_j = β + τ η_j`, with the fitted
thresholds and marks computed from the same data. -/
theorem normal_sample_centered_threshold_replacement
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) (P : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (M : ℕ → E → ℝ) (η : ℕ → Ω → ℝ)
    (hmM : ∀ i, Measurable (M i)) (hmη : ∀ i, Measurable (η i))
    (hiM : Pairwise (fun i j ↦ IndepFun (M i) (M j) ν))
    (hdM : ∀ i, IdentDistrib (M i) (M 0) ν ν)
    (hiη : iIndepFun η P) (hηLaw : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    (a β τ : ℝ) (v : ℝ≥0) (hτ : 0 < τ) (hgap : τ^2 < (v:ℝ))
    (hMLaw : HasLaw (M 0) (gaussianReal a v) ν)
    (useREML : Bool) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ν.prod P {ω | ∃ t, ε <
      |CenteredReplacement.centeredCDF M η n ω
          (fittedInverse useREML M (fun i x ↦ β+τ*η i x) n ω r t)-
        CenteredReplacement.centeredCDF M η n ω
          (ExampleLimits.inverseOrdering a β (1-τ^2/(v:ℝ)) r t)|}) atTop (𝓝 0) := by
  let D (i : ℕ) (x : Ω) := β+τ*η i x
  have hmD (i : ℕ) : Measurable (D i) := measurable_const.add ((hmη i).const_mul τ)
  have hDLaw (i : ℕ) : HasLaw (D i) (gaussianReal β (NNReal.mk (τ^2) (sq_nonneg τ))) P := by
    simpa only [mul_zero,zero_add,mul_one] using
      gaussianReal_const_add (gaussianReal_const_mul (hηLaw i) τ) β
  have hVD : Var[D 0; P] = τ^2 := by rw [(hDLaw 0).variance_eq]; simp
  have hVM : Var[M 0; ν] = (v:ℝ) := by rw [hMLaw.variance_eq]; simp
  have hED : (∫ x, D 0 x ∂P) = β := by rw [(hDLaw 0).integral_eq]; simp
  have hv : v ≠ 0 := by
    intro hz
    rw [hz,NNReal.coe_zero] at hgap
    linarith [sq_nonneg τ]
  have hiD : Pairwise (fun i j ↦ IndepFun (D i) (D j) P) :=
    fun i j hij ↦ (hiη.indepFun hij).comp
      (measurable_const.add (measurable_id.const_mul τ))
      (measurable_const.add (measurable_id.const_mul τ))
  have ht := likelihood_centered_threshold_replacement ν P M D η hmM hmD hmη
    hiM hiD hdM (fun i ↦ (hDLaw i).identDistrib (hDLaw 0)) hiη hηLaw
    a v hv hMLaw (hDLaw 0).hasGaussianLaw
    (by rw [hVD]; exact sq_pos_of_pos hτ) (by rwa [hVD,hVM]) useREML r hε
  simpa only [hED,hVD,hVM] using ht

/-- Consistency of the actual constrained covariance fit on the paired
product sampling space. This also supplies the later scale replacement. -/
theorem normal_sample_likelihood_covariance_consistency
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) (P : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (M : ℕ → E → ℝ) (η : ℕ → Ω → ℝ)
    (hmM : ∀ i, Measurable (M i)) (hmη : ∀ i, Measurable (η i))
    (hiM : Pairwise (fun i j ↦ IndepFun (M i) (M j) ν))
    (hdM : ∀ i, IdentDistrib (M i) (M 0) ν ν)
    (hiη : iIndepFun η P) (hηLaw : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    (a β τ : ℝ) (v : ℝ≥0) (hτ : 0 < τ) (hgap : τ^2 < (v:ℝ))
    (hMLaw : HasLaw (M 0) (gaussianReal a v) ν) (useREML : Bool) :
    ∀ᵐ ω ∂ν.prod P, Tendsto (fun n ↦ ExampleLimits.fittedVariances useREML
      (fun i (p : E × Ω) ↦ M i p.1) (fun i p ↦ β+τ*η i p.2) n ω)
      atTop (𝓝 ((v:ℝ),τ^2)) := by
  have hf : HasLaw (Prod.fst : E × Ω → E) ν (ν.prod P) := measurePreserving_fst.hasLaw
  have hs : HasLaw (Prod.snd : E × Ω → Ω) P (ν.prod P) := measurePreserving_snd.hasLaw
  let X (i : ℕ) (p : E × Ω) := M i p.1
  let D (i : ℕ) (p : E × Ω) := β+τ*η i p.2
  have hX (i : ℕ) := ProductSampling.pullback_identDistrib Prod.fst hf (M i) (hmM i)
  have hD (i : ℕ) : HasLaw (D i) (gaussianReal β (NNReal.mk (τ^2) (sq_nonneg τ)))
      (ν.prod P) := by
    simpa only [mul_zero,zero_add,mul_one,D,Function.comp_apply] using
      gaussianReal_const_add (gaussianReal_const_mul ((hηLaw i).comp hs) τ) β
  have hiX : Pairwise (fun i j ↦ IndepFun (X i) (X j) (ν.prod P)) :=
    fun i j hij ↦ ProductSampling.pullback_independence Prod.fst hf
      (M i) (M j) (hmM i) (hmM j) (hiM hij)
  have hiD : Pairwise (fun i j ↦ IndepFun (D i) (D j) (ν.prod P)) := by
    intro i j hij
    exact (ProductSampling.pullback_independence Prod.snd hs (η i) (η j)
      (hmη i) (hmη j) (hiη.indepFun hij)).comp
      (measurable_const.add (measurable_id.const_mul τ))
      (measurable_const.add (measurable_id.const_mul τ))
  have hVD : Var[D 0; ν.prod P] = τ^2 := by rw [(hD 0).variance_eq]; simp
  have hXLaw : HasLaw (X 0) (gaussianReal a v) (ν.prod P) := hMLaw.comp hf
  have hVX : Var[X 0; ν.prod P] = (v:ℝ) := by rw [hXLaw.variance_eq]; simp
  have ht := ExampleLimits.fittedVariances_consistency X D
    (hMLaw.comp hf).hasGaussianLaw (hD 0).hasGaussianLaw hiX hiD
    (fun i ↦ (hX i).trans ((hdM i).trans (hX 0).symm))
    (fun i ↦ (hD i).identDistrib (hD 0))
    (by rw [hVD]; exact sq_pos_of_pos hτ) (by rwa [hVD,hVX]) useREML
  simpa only [hVD,hVX] using ht

end PairedReplacement
end ResidualProcesses
