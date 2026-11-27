import ResidualProcesses.PairedJointMoments
import ResidualProcesses.PairedOriginalLimit

/-! The joint finite-dimensional oracle / fitted-mean limit for the
paired Gaussian model. Its Gaussian candidate is constructed explicitly;
no asymptotic linearity or joint convergence premise is supplied. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace PairedJointLimit

open BrownianProperties BrownianJoint PairedJointMoments PairedFiniteLimits

theorem joint_candidate_covariance
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (M : Ω → ℝ) (a κ β σ : ℝ) (v : ℝ≥0) (t : ι → ℝ) (hβ : 0 ≤ β)
    (hM : HasLaw M (gaussianReal a v) P)
    (Y : Ω' → Time → ℝ) (hB : HasBrownianLaws Y P') (T : Ω' → ℝ)
    (hT : HasLaw T (gaussianReal 0 (2*v)) P') (hi : IndepFun T Y P')
    (i j : Option (Option ι)) :
    let vC : ℝ≥0 := NNReal.mk (κ^2) (sq_nonneg κ)*v
    cov[fun ω ↦ jointCandidate σ (fun i ↦ normalTime a vC (t i-β))
        (fun i ↦ normalTime a vC (t i+β)) (Y ω) (T ω) i,
      fun ω ↦ jointCandidate σ (fun i ↦ normalTime a vC (t i-β))
        (fun i ↦ normalTime a vC (t i+β)) (Y ω) (T ω) j;P'] =
      JointVectorCLT.featureCov P M (meanScore a) (weight a κ β σ t) i j := by
  intro vC
  let l : ι → Time := fun i ↦ normalTime a vC (t i-β)
  let r : ι → Time := fun i ↦ normalTime a vC (t i+β)
  have hcross (i : Option ι) : cov[T,fun ω ↦ markedCandidate σ l r (Y ω) i;P'] = 0 :=
    (hi.comp measurable_id (marked_candidate_measurable σ l r i)).covariance_eq_zero
      hT.hasGaussianLaw.memLp_two (marked_memLp hB l r σ i)
  cases i with
  | none =>
    cases j with
    | none =>
      change cov[T,T;P'] = Var[fun ω ↦ meanScore a (M ω);P]
      rw [covariance_self hT.aemeasurable,hT.variance_eq,
        (mean_score_law M a v hM).variance_eq]
    | some j => exact hcross j
  | some i =>
    cases j with
    | none => rw [covariance_comm]; exact hcross i
    | some j =>
      exact (candidate_covariance Y hB a vC β σ t hβ i j).trans
        (weight_cross_moment M a κ β σ v t hβ hM i j).symm

/-- A single Brownian/normal candidate works for every finite family
of oracle indicators and the two sample-mean scores. -/
theorem exists_joint_score_limit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M η : ℕ → Ω → ℝ) (a κ β σ : ℝ) (v : ℝ≥0) (hβ : 0 ≤ β)
    (hM : ∀ n, Measurable (M n)) (hη : ∀ n, Measurable (η n))
    (hi : iIndepFun (fun n ω ↦ (M n ω,η n ω)) P)
    (hd : ∀ n, IdentDistrib (fun ω ↦ (M n ω,η n ω)) (fun ω ↦ (M 0 ω,η 0 ω)) P P)
    (hMη : IndepFun (M 0) (η 0) P)
    (hMLaw : HasLaw (M 0) (gaussianReal a v) P)
    (hηLaw : HasLaw (η 0) (gaussianReal 0 1) P) :
    let vC : ℝ≥0 := NNReal.mk (κ^2) (sq_nonneg κ)*v
    ∃ (P' : Measure ((ℕ → ℝ) × ℝ)) (Y : ((ℕ → ℝ) × ℝ) → C(Time,ℝ))
      (T : ((ℕ → ℝ) × ℝ) → ℝ), ∃ hP' : IsProbabilityMeasure P', letI := hP'
      Measurable Y ∧ Measurable T ∧ HasBrownianLaws (fun ω t ↦ Y ω t) P' ∧
      HasLaw T (gaussianReal 0 (2*v)) P' ∧ IndepFun T (fun ω t ↦ Y ω t) P' ∧
      ∀ (d : ℕ) (t : Fin d → ℝ), TendstoInDistribution
        (fun (n : ℕ) ω i ↦ (√n)⁻¹*∑ j ∈ range n,
          JointVectorCLT.feature (meanScore a) (weight a κ β σ t) (M j ω) (η j ω) i)
        atTop (fun ω ↦ jointCandidate σ (fun i ↦ normalTime a vC (t i-β))
          (fun i ↦ normalTime a vC (t i+β)) (fun u ↦ Y ω u) (T ω)) (fun _ ↦ P) P' := by
  intro vC
  obtain ⟨P',Y,T,hP',hY,hT,hB,hTLaw,hiT⟩ := exists_brownian_independent_normal (2*v)
  let := hP'
  refine ⟨P',Y,T,hP',hY,hT,hB,hTLaw,hiT,?_⟩
  intro d t
  let l : Fin d → Time := fun i ↦ normalTime a vC (t i-β)
  let r : Fin d → Time := fun i ↦ normalTime a vC (t i+β)
  have hYeval : Measurable (fun ω u ↦ Y ω u) :=
    Measurable.of_eval (fun u ↦ (continuous_eval_const u).measurable.comp hY)
  have hq := mean_score_law (M 0) a v hMLaw
  apply JointVectorCLT.marked_score_clt M η (meanScore a) (weight a κ β σ t)
    (fun _ ↦ max |σ| 1) hM hη (by unfold meanScore; fun_prop)
    (weight_measurable a κ β σ t) (weight_bound a κ β σ t)
    hq.hasGaussianLaw.memLp_two (by rw [hq.integral_eq]; simp) hi hd hMη hηLaw
  · intro i
    cases i with
    | none => exact hT
    | some i => exact (marked_candidate_measurable σ l r i).comp hYeval
  · exact joint_projection_gaussian hB T hTLaw.hasGaussianLaw hiT d l r σ
  · intro i
    cases i with
    | none => change (∫ ω, T ω ∂P') = 0; rw [hTLaw.integral_eq]; simp
    | some i => exact marked_mean hB l r σ i
  · exact joint_candidate_covariance (M 0) a κ β σ v t hβ hMLaw _ hB T hTLaw hiT

/-- Coordinates are the actual root-(2n) mean errors, followed by the
oracle indicator process at the selected thresholds. -/
noncomputable def sampleVector {Ω ι : Type*} (M D : ℕ → Ω → ℝ)
    (a β κ : ℝ) (w : ℝ≥0) (t : ι → ℝ) (n : ℕ) (ω : Ω) : Option (Option ι) → ℝ
  | none => √(2*n:ℝ)*(Probability.sampleMean M n ω-a)
  | some none => √(2*n:ℝ)*(Probability.sampleMean D n ω-β)
  | some (some i) => (√n)⁻¹*∑ j ∈ range n,
      ((D j ω-β)/√(w:ℝ))*(Paired.h β (t i) (a+κ*(M j ω-a))/2)

theorem root_mean_normalization {Ω : Type*} (X : ℕ → Ω → ℝ)
    (a : ℝ) (n : ℕ) (ω : Ω) :
    (√n)⁻¹*∑ j ∈ range n, √2*(X j ω-a) =
      √(2*n:ℝ)*(Probability.sampleMean X n ω-a) := by
  by_cases hn : n = 0
  · simp [hn,Probability.sampleMean]
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hs : √(n:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity : (0:ℝ) < n)).ne'
  simp only [← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    Probability.sampleMean,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]

theorem sample_vector_eq_features {Ω ι : Type*} (M D : ℕ → Ω → ℝ)
    (a β κ : ℝ) (w : ℝ≥0) (hw : 0 < w) (t : ι → ℝ) (n : ℕ) (ω : Ω) :
    sampleVector M D a β κ w t n ω =
      fun i ↦ (√n)⁻¹*∑ j ∈ range n,
        JointVectorCLT.feature (meanScore a) (weight a κ β (√2*√(w:ℝ)) t)
          (M j ω) ((D j ω-β)/√(w:ℝ)) i := by
  have hs : √(w:ℝ) ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  funext i
  cases i with
  | none => exact (root_mean_normalization M a n ω).symm
  | some i =>
    cases i with
    | none =>
      change √(2*n:ℝ)*(Probability.sampleMean D n ω-β) =
        (√n)⁻¹*∑ j ∈ range n, ((D j ω-β)/√(w:ℝ))*(√2*√(w:ℝ))
      rw [← root_mean_normalization D β n ω]
      congr 1
      apply sum_congr rfl
      intro j hj
      field_simp
    | some i => rfl

/-- Joint convergence directly from the primitive random-intercept
and observation-error array, with the actual fitted-mean coordinates.
The two likelihood methods have these same fixed-effect estimates. -/
theorem original_array_joint_limit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ × Fin 3 → Ω → ℝ) (hX : ∀ p, Measurable (X p)) (hi : iIndepFun X P)
    (b e : ℝ≥0) (he : 0 < e)
    (hB : ∀ j, HasLaw (X (j,0)) (gaussianReal 0 b) P)
    (hplus : ∀ j, HasLaw (X (j,1)) (gaussianReal 0 e) P)
    (hminus : ∀ j, HasLaw (X (j,2)) (gaussianReal 0 e) P)
    (a β : ℝ) (hβ : 0 ≤ β) :
    let v : ℝ≥0 := b+e/2
    let w : ℝ≥0 := e/2
    let κ : ℝ := 1-(w:ℝ)/(v:ℝ)
    let vC : ℝ≥0 := NNReal.mk (κ^2) (sq_nonneg κ)*v
    let M := fun j ω ↦ PairedSampling.pairMean a (fun i ↦ X (j,i) ω)
    let D := fun j ω ↦ PairedSampling.pairDifference β (fun i ↦ X (j,i) ω)
    ∃ (P' : Measure ((ℕ → ℝ) × ℝ)) (Y : ((ℕ → ℝ) × ℝ) → C(Time,ℝ))
      (T : ((ℕ → ℝ) × ℝ) → ℝ), ∃ hP' : IsProbabilityMeasure P', letI := hP'
      Measurable Y ∧ Measurable T ∧ HasBrownianLaws (fun ω t ↦ Y ω t) P' ∧
      HasLaw T (gaussianReal 0 (2*v)) P' ∧ IndepFun T (fun ω t ↦ Y ω t) P' ∧
      ∀ (d : ℕ) (t : Fin d → ℝ), TendstoInDistribution
        (fun n ω ↦ sampleVector M D a β κ w t n ω)
        atTop (fun ω ↦ jointCandidate (√2*√(w:ℝ)) (fun i ↦ normalTime a vC (t i-β))
          (fun i ↦ normalTime a vC (t i+β)) (fun u ↦ Y ω u) (T ω)) (fun _ ↦ P) P' := by
  intro v w κ vC M D
  have hw : 0 < w := by dsimp [w]; positivity
  let η : ℕ → Ω → ℝ := fun j ω ↦ (D j ω-β)/√(w:ℝ)
  obtain ⟨hML,hDL,_,_,hMD⟩ :=
    PairedSampling.original_array_sampling_laws X hX hi b e hB hplus hminus a β
  have hm (j : ℕ) : Measurable (M j) := by dsimp [M,PairedSampling.pairMean]; fun_prop
  have hd (j : ℕ) : Measurable (D j) := by dsimp [D,PairedSampling.pairDifference]; fun_prop
  have hη (j : ℕ) : Measurable (η j) := ((hd j).sub_const β).div_const _
  have hηL (j : ℕ) : HasLaw (η j) (gaussianReal 0 1) P :=
    PairedOriginalLimit.standardized_normal_law (D j) β w hw (hDL j)
  have hMη (j : ℕ) : IndepFun (M j) (η j) P := hMD.comp (measurable_pi_apply j)
    (show Measurable (fun d : ℕ → ℝ ↦ (d j-β)/√(w:ℝ)) by fun_prop)
  have hip : iIndepFun (fun j ω ↦ (M j ω,η j ω)) P :=
    (ProductSampling.independent_rows X hX hi).comp
      (fun _ x ↦ (PairedSampling.pairMean a x,(PairedSampling.pairDifference β x-β)/√(w:ℝ)))
      (fun _ ↦ by unfold PairedSampling.pairMean PairedSampling.pairDifference; fun_prop)
  have hid (j : ℕ) : IdentDistrib (fun ω ↦ (M j ω,η j ω)) (fun ω ↦ (M 0 ω,η 0 ω)) P P :=
    ((hMη j).hasLaw_prod (hML j) (hηL j)).identDistrib
      ((hMη 0).hasLaw_prod (hML 0) (hηL 0))
  obtain ⟨P',Y,T,hP',hY,hT,hBrown,hTL,hInd,hlimit⟩ :=
    exists_joint_score_limit M η a κ β (√2*√(w:ℝ)) v hβ hm hη hip hid (hMη 0) (hML 0) (hηL 0)
  let := hP'
  refine ⟨P',Y,T,hP',hY,hT,hBrown,hTL,hInd,?_⟩
  intro d t
  simpa only [sample_vector_eq_features M D a β κ w hw t] using hlimit d t

end PairedJointLimit
end ResidualProcesses
