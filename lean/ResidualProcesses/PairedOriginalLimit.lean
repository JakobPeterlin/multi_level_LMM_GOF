import ResidualProcesses.PairedFeasibleLimit
import ResidualProcesses.PairedSampling
import ResidualProcesses.SamplingTransport

/-! Transport the paired functional theorem back to the original
random-intercept observations on an arbitrary sampling space. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace PairedOriginalLimit

open BoundedProcesses PairedFiniteLimits PairedFeasibleLimit

/-- The statistic depends only on the realized observation sequences,
not on the choice of their sampling space. -/
theorem observation_path_sample_congr {E Ω E' Ω' : Type*}
    (useREML : Bool) (M : ℕ → E → ℝ) (D : ℕ → Ω → ℝ)
    (M' : ℕ → E' → ℝ) (D' : ℕ → Ω' → ℝ) (p : E × Ω) (q : E' × Ω')
    (hM : ∀ i, M i p.1 = M' i q.1) (hD : ∀ i, D i p.2 = D' i q.2) (n : ℕ) :
    observationPath useREML M D n p = observationPath useREML M' D' n q := by
  ext t
  simp only [observation_path_apply,PairedScale.observationPair,PairedScale.scaleRatio,
    PairedOrdering.fittedPair,PairedOrdering.affineCenteredPair,PairedOrdering.shrinkage,
    ExampleLimits.fittedVariances,Probability.mlVariance,Probability.remlVariance,
    Probability.sampleMean,hM,hD]

/-- Standardization of the actual pair differences has the standard
normal law and exactly reconstructs the observed differences. -/
theorem standardized_normal_law
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (D : Ω → ℝ) (β : ℝ) (w : ℝ≥0) (hw : 0 < w)
    (hD : HasLaw D (gaussianReal β w) P) :
    HasLaw (fun ω ↦ (D ω-β)/√(w:ℝ)) (gaussianReal 0 1) P := by
  have hwR : 0 < (w:ℝ) := hw
  have hs : √(w:ℝ) ≠ 0 := (Real.sqrt_pos.mpr hwR).ne'
  have h := gaussianReal_const_mul (gaussianReal_sub_const hD β) (√(w:ℝ))⁻¹
  convert h using 1
  · funext ω; ring
  · congr 1
    · simp
    · apply NNReal.coe_injective
      simp only [NNReal.coe_one,NNReal.coe_mul,NNReal.coe_mk,inv_pow,
        Real.sq_sqrt w.coe_nonneg]
      field_simp

noncomputable def dataPath {Ω : Type*} (useREML : Bool)
    (M D : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : BoundedPath ℝ :=
  observationPath useREML M D n (ω,ω)

/-- The primary functional limit on any sampling space carrying two
independent Gaussian samples. The product-space representation is
constructed from their laws, not imposed as an additional assumption. -/
theorem independent_samples_functional_limit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace (BoundedPath ℝ)] [BorelSpace (BoundedPath ℝ)]
    (M D : ℕ → Ω → ℝ) (hM : ∀ i, Measurable (M i)) (hD : ∀ i, Measurable (D i))
    (hiM : iIndepFun M P) (hiD : iIndepFun D P)
    (hMD : IndepFun (fun ω i ↦ M i ω) (fun ω i ↦ D i ω) P)
    (a β : ℝ) (v w : ℝ≥0) (hβ : 0 ≤ β) (hw : 0 < w) (hgap : w < v)
    (hMLaw : ∀ i, HasLaw (M i) (gaussianReal a v) P)
    (hDLaw : ∀ i, HasLaw (D i) (gaussianReal β w) P) (useREML : Bool) :
    let vC : ℝ≥0 := NNReal.mk ((1-(w:ℝ)/(v:ℝ))^2) (sq_nonneg _)*v
    ∃ (P' : Measure (ℕ → ℝ)) (Z : (ℕ → ℝ) → BoundedPath ℝ),
      ∃ hP' : IsProbabilityMeasure P', letI := hP'
      Measurable Z ∧ IsTightMeasureSet {P'.map Z} ∧
      (∀ t, (∫ ω, Z ω t ∂P') = 0) ∧
      (∀ s t, cov[fun ω ↦ Z ω s,fun ω ↦ Z ω t; P'] =
        Paired.oracleKernel (cdf (gaussianReal a vC)) β s t-
          indicatorMean a vC β s*indicatorMean a vC β t/4) ∧
      (∀ (d : ℕ) (t : Fin d → ℝ) (c : Fin d → ℝ),
        HasGaussianLaw (fun ω ↦ ∑ i, c i*Z ω (t i)) P') ∧
      (∀ f : BoundedContinuousFunction (BoundedPath ℝ) ℝ,
        Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean P (dataPath useREML M D n) f)
          atTop (𝓝 (∫ ω, f (Z ω) ∂P'))) := by
  let σ := √(w:ℝ)
  have hσ : 0 < σ := Real.sqrt_pos.mpr hw
  have hσsq : σ^2 = (w:ℝ) := Real.sq_sqrt w.coe_nonneg
  let η : ℕ → Ω → ℝ := fun i ω ↦ (D i ω-β)/σ
  have hmη (i : ℕ) : Measurable (η i) := ((hD i).sub_const β).div_const σ
  have hηLaw (i : ℕ) : HasLaw (η i) (gaussianReal 0 1) P :=
    standardized_normal_law (D i) β w hw (hDLaw i)
  have hiη : iIndepFun η P := hiD.comp (fun _ x ↦ (x-β)/σ) (fun _ ↦ by fun_prop)
  have hMη : IndepFun (fun ω i ↦ M i ω) (fun ω i ↦ η i ω) P :=
    hMD.comp measurable_id
      (show Measurable (fun x : ℕ → ℝ ↦ fun i ↦ (x i-β)/σ) by fun_prop)
  let ν : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal a v)
  let ρ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  let eval : ℕ → (ℕ → ℝ) → ℝ := fun i x ↦ x i
  have hν (i : ℕ) : HasLaw (eval i) (gaussianReal a v) ν :=
    ⟨(measurable_pi_apply i).aemeasurable,Measure.infinitePi_map_eval _ i⟩
  have hρ (i : ℕ) : HasLaw (eval i) (gaussianReal 0 1) ρ :=
    ⟨(measurable_pi_apply i).aemeasurable,Measure.infinitePi_map_eval _ i⟩
  have hiν : iIndepFun eval ν := iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hiρ : iIndepFun eval ρ := iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  let φ : Ω → (ℕ → ℝ) × (ℕ → ℝ) := fun ω ↦ (fun i ↦ M i ω,fun i ↦ η i ω)
  have hmφ : Measurable φ := (Measurable.of_eval hM).prodMk (Measurable.of_eval hmη)
  have hφ : HasLaw φ (ν.prod ρ) P := hMη.hasLaw_prod
    (hiM.hasLaw_infinitePi hMLaw (Measurable.of_eval hM).aemeasurable)
    (hiη.hasLaw_infinitePi hηLaw (Measurable.of_eval hmη).aemeasurable)
  obtain ⟨P',Z,hP',hmZ,htight,hmean,hcov,hgauss,hlimit⟩ :=
    exists_observation_functional_limit ν ρ eval eval (fun i ↦ measurable_pi_apply i)
      (fun i ↦ measurable_pi_apply i) hiν (fun i ↦ (hν i).identDistrib (hν 0)) hiρ hρ
      a β σ v hβ hσ (by rw [hσsq]; exact hgap) (hν 0) useREML
  let := hP'
  simp only [hσsq] at hcov
  refine ⟨P',Z,hP',hmZ,htight,hmean,hcov,hgauss,?_⟩
  intro f
  have ht := SamplingTransport.outer_weak_limit_pullback (fun _ ↦ P) (fun _ ↦ ν.prod ρ) P'
    (fun _ ↦ φ) (fun _ ↦ hmφ) (fun _ ↦ hφ)
    (observationPath useREML eval (fun i x ↦ β+σ*eval i x)) Z
    (fun g hg ↦ hg.measurable.comp hmZ) hlimit f
  have heq (n : ℕ) (ω : Ω) :
      observationPath useREML eval (fun i x ↦ β+σ*eval i x) n (φ ω) = dataPath useREML M D n ω := by
    apply observation_path_sample_congr
    · intro i; rfl
    · intro i
      change β+σ*((D i ω-β)/σ) = D i ω
      field_simp
      ring
  simpa only [heq] using ht

/-- Primary functional convergence from the original independent
random intercepts and errors. The scalar statistic uses the observations'
pair averages and differences, related by observation_transformation. -/
theorem original_array_functional_limit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace (BoundedPath ℝ)] [BorelSpace (BoundedPath ℝ)]
    (X : ℕ × Fin 3 → Ω → ℝ) (hX : ∀ p, Measurable (X p)) (hi : iIndepFun X P)
    (b e : ℝ≥0) (hb : 0 < b) (he : 0 < e)
    (hB : ∀ j, HasLaw (X (j,0)) (gaussianReal 0 b) P)
    (hplus : ∀ j, HasLaw (X (j,1)) (gaussianReal 0 e) P)
    (hminus : ∀ j, HasLaw (X (j,2)) (gaussianReal 0 e) P)
    (a β : ℝ) (hβ : 0 ≤ β) (useREML : Bool) :
    let v : ℝ≥0 := b+e/2
    let w : ℝ≥0 := e/2
    let vC : ℝ≥0 := NNReal.mk ((1-(w:ℝ)/(v:ℝ))^2) (sq_nonneg _)*v
    let M := fun j ω ↦ PairedSampling.pairMean a (fun i ↦ X (j,i) ω)
    let D := fun j ω ↦ PairedSampling.pairDifference β (fun i ↦ X (j,i) ω)
    ∃ (P' : Measure (ℕ → ℝ)) (Z : (ℕ → ℝ) → BoundedPath ℝ),
      ∃ hP' : IsProbabilityMeasure P', letI := hP'
      Measurable Z ∧ IsTightMeasureSet {P'.map Z} ∧
      (∀ t, (∫ ω, Z ω t ∂P') = 0) ∧
      (∀ s t, cov[fun ω ↦ Z ω s,fun ω ↦ Z ω t; P'] =
        Paired.oracleKernel (cdf (gaussianReal a vC)) β s t-
          indicatorMean a vC β s*indicatorMean a vC β t/4) ∧
      (∀ (d : ℕ) (t : Fin d → ℝ) (c : Fin d → ℝ),
        HasGaussianLaw (fun ω ↦ ∑ i, c i*Z ω (t i)) P') ∧
      (∀ f : BoundedContinuousFunction (BoundedPath ℝ) ℝ,
        Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean P (dataPath useREML M D n) f)
          atTop (𝓝 (∫ ω, f (Z ω) ∂P'))) := by
  obtain ⟨hML,hDL,hiM,hiD,hMD⟩ :=
    PairedSampling.original_array_sampling_laws X hX hi b e hB hplus hminus a β
  have hm (j : ℕ) : Measurable (fun ω ↦ PairedSampling.pairMean a (fun i ↦ X (j,i) ω)) := by
    unfold PairedSampling.pairMean
    fun_prop
  have hd (j : ℕ) : Measurable (fun ω ↦ PairedSampling.pairDifference β (fun i ↦ X (j,i) ω)) := by
    unfold PairedSampling.pairDifference
    fun_prop
  exact independent_samples_functional_limit _ _ hm hd hiM hiD hMD a β (b+e/2) (e/2)
    hβ (by positivity) (lt_add_of_pos_left _ hb) hML hDL useREML

end PairedOriginalLimit
end ResidualProcesses
