import ResidualProcesses.PairedJointLimit

/-! Uniform coefficient consistency and the complete finite-dimensional
joint limit in condition (E2) for the paired example. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace PairedJointCoefficient

open BrownianProperties BrownianJoint PairedFiniteLimits PairedJointLimit

noncomputable def coefficient {Ω : Type*} (C : ℕ → Ω → ℝ) (β σ : ℝ)
    (n : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
  ((∑ j ∈ range n, Paired.h β t (C j ω))/n)/(2*σ)

noncomputable def coefficientVector {Ω ι : Type*} (C : ℕ → Ω → ℝ) (β σ : ℝ)
    (t : ι → ℝ) (n : ℕ) (ω : Ω) (i : ι) : Fin 2 → ℝ :=
  ![0,coefficient C β σ n ω (t i)]

noncomputable def limitCoefficient {ι : Type*} (a : ℝ) (v : ℝ≥0) (β σ : ℝ)
    (t : ι → ℝ) (i : ι) : Fin 2 → ℝ := ![0,indicatorMean a v β (t i)/(2*σ)]

theorem coefficient_measurable {Ω : Type*} [MeasurableSpace Ω]
    (C : ℕ → Ω → ℝ) (hC : ∀ j, Measurable (C j)) (β σ : ℝ) (n : ℕ) (t : ℝ) :
    Measurable (fun ω ↦ coefficient C β σ n ω t) :=
  ((Finset.measurable_sum _ (fun j _ ↦ (MarkedCLT.measurable_indicator_weight β t).comp
    (hC j))).div_const _).div_const _

theorem coefficient_vector_measurable {Ω ι : Type*} [MeasurableSpace Ω]
    (C : ℕ → Ω → ℝ) (hC : ∀ j, Measurable (C j)) (β σ : ℝ) (n : ℕ) (t : ι → ℝ) :
    Measurable (coefficientVector C β σ t n) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro k
  fin_cases k
  · exact measurable_const
  · exact coefficient_measurable C hC β σ n (t i)

theorem gaussian_uniform_coefficient
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (C : ℕ → Ω → ℝ) (a : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (β σ : ℝ) (hσ : 0 < σ)
    (hi : iIndepFun C P) (hd : ∀ j, IdentDistrib (C j) (C 0) P P)
    (hLaw : HasLaw (C 0) (gaussianReal a v) P) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ℝ,
      |coefficient C β σ n ω t-indicatorMean a v β t/(2*σ)| < ε := by
  filter_upwards [GaussianCDF.gaussian_uniform_empirical_cdf C (fun _ _ hij ↦ hi.indepFun hij)
    hd a v hv hLaw]
    with ω hω
  intro ε hε
  filter_upwards [hω (ε*σ) (mul_pos hε hσ)] with n hn
  intro t
  dsimp [coefficient,indicatorMean]
  rw [EmpiricalCentering.empirical_indicator_mean,← sub_div,abs_div,
    abs_of_pos (mul_pos (by norm_num) hσ)]
  apply (div_lt_iff₀ (mul_pos (by norm_num) hσ)).2
  have hbound := abs_sub
    (EmpiricalCDF.ecdf C n ω (t-β)-cdf (gaussianReal a v) (t-β))
    (EmpiricalCDF.ecdf C n ω (t+β)-cdf (gaussianReal a v) (t+β))
  have heq : EmpiricalCDF.ecdf C n ω (t-β)-EmpiricalCDF.ecdf C n ω (t+β)-
      (cdf (gaussianReal a v) (t-β)-cdf (gaussianReal a v) (t+β)) =
      (EmpiricalCDF.ecdf C n ω (t-β)-cdf (gaussianReal a v) (t-β))-
      (EmpiricalCDF.ecdf C n ω (t+β)-cdf (gaussianReal a v) (t+β)) := by ring
  rw [heq]
  linarith [hn (t-β),hn (t+β)]

theorem coefficient_vector_in_measure
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (C : ℕ → Ω → ℝ) (hC : ∀ j, Measurable (C j))
    (a : ℝ) (v : ℝ≥0) (β σ : ℝ) (t : ι → ℝ)
    (hlim : ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ℝ,
      |coefficient C β σ n ω t-indicatorMean a v β t/(2*σ)| < ε) :
    TendstoInMeasure P (coefficientVector C β σ t) atTop
      (fun _ ↦ limitCoefficient a v β σ t) := by
  apply tendstoInMeasure_of_tendsto_ae (fun n ↦
    (coefficient_vector_measurable C hC β σ n t).aestronglyMeasurable)
  filter_upwards [hlim] with ω hω
  apply tendsto_pi_nhds.2
  intro i
  apply tendsto_pi_nhds.2
  intro k
  fin_cases k
  · exact tendsto_const_nhds
  · apply Metric.tendsto_atTop.2
    intro ε hε
    exact eventually_atTop.1 ((hω ε hε).mono
      (fun n hn ↦ by simpa [Real.dist_eq,coefficientVector,limitCoefficient] using hn (t i)))

theorem joint_limit_with_coefficients
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (M D : ℕ → Ω → ℝ) (hM : ∀ j, Measurable (M j))
    (a β κ : ℝ) (v w : ℝ≥0) (hκ : κ ≠ 0) (hv : v ≠ 0) (hw : 0 < w)
    (hi : iIndepFun M P) (hd : ∀ j, IdentDistrib (M j) (M 0) P P)
    (hLaw : HasLaw (M 0) (gaussianReal a v) P)
    (Y : Ω' → C(Time,ℝ)) (T : Ω' → ℝ)
    (hlimit : ∀ (d : ℕ) (t : Fin d → ℝ), TendstoInDistribution
      (fun n ω ↦ sampleVector M D a β κ w t n ω) atTop
      (fun ω ↦ jointCandidate (√2*√(w:ℝ))
        (fun i ↦ normalTime a (NNReal.mk (κ^2) (sq_nonneg κ)*v) (t i-β))
        (fun i ↦ normalTime a (NNReal.mk (κ^2) (sq_nonneg κ)*v) (t i+β))
        (fun u ↦ Y ω u) (T ω)) (fun _ ↦ P) P') :
    let C := fun j ω ↦ a+κ*(M j ω-a)
    let vC : ℝ≥0 := NNReal.mk (κ^2) (sq_nonneg κ)*v
    let σ := √2*√(w:ℝ)
    (∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ℝ,
      |coefficient C β σ n ω t-indicatorMean a vC β t/(2*σ)| < ε) ∧
    ∀ (d : ℕ) (t : Fin d → ℝ), TendstoInDistribution
      (fun n ω ↦ (sampleVector M D a β κ w t n ω,coefficientVector C β σ t n ω)) atTop
      (fun ω ↦ (jointCandidate σ (fun i ↦ normalTime a vC (t i-β))
        (fun i ↦ normalTime a vC (t i+β)) (fun u ↦ Y ω u) (T ω),
        limitCoefficient a vC β σ t)) (fun _ ↦ P) P' := by
  intro C vC σ
  have hC (j : ℕ) : Measurable (C j) := by dsimp [C]; fun_prop
  have hkpos : (0:ℝ≥0) < NNReal.mk (κ^2) (sq_nonneg κ) := sq_pos_of_ne_zero hκ
  have hvC : vC ≠ 0 := mul_ne_zero hkpos.ne' hv
  have hσ : 0 < σ := mul_pos (by positivity) (Real.sqrt_pos.mpr hw)
  have hCL := GaussianCDF.blup_center_law hLaw κ
  have hiC : iIndepFun C P := hi.comp (fun _ x ↦ a+κ*(x-a)) (fun _ ↦ by fun_prop)
  have hdC (j : ℕ) : IdentDistrib (C j) (C 0) P P :=
    (hd j).comp (show Measurable (fun x : ℝ ↦ a+κ*(x-a)) by fun_prop)
  have hcoef := gaussian_uniform_coefficient C a vC hvC β σ hσ hiC hdC hCL
  refine ⟨hcoef,?_⟩
  intro d t
  exact (hlimit d t).prodMk_of_tendstoInMeasure_const _ _ _
    (coefficient_vector_in_measure C hC a vC β σ t hcoef)
    (fun n ↦ (coefficient_vector_measurable C hC β σ n t).aemeasurable)

/-- Condition (E2), including uniform coefficient convergence, is a
consequence of the primitive sampling assumptions of the paired example. -/
theorem original_array_joint_limit_with_coefficients
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ × Fin 3 → Ω → ℝ) (hX : ∀ p, Measurable (X p)) (hi : iIndepFun X P)
    (b e : ℝ≥0) (hb : 0 < b) (he : 0 < e)
    (hB : ∀ j, HasLaw (X (j,0)) (gaussianReal 0 b) P)
    (hplus : ∀ j, HasLaw (X (j,1)) (gaussianReal 0 e) P)
    (hminus : ∀ j, HasLaw (X (j,2)) (gaussianReal 0 e) P)
    (a β : ℝ) (hβ : 0 ≤ β) :
    let v : ℝ≥0 := b+e/2
    let w : ℝ≥0 := e/2
    let κ : ℝ := 1-(w:ℝ)/(v:ℝ)
    let vC : ℝ≥0 := NNReal.mk (κ^2) (sq_nonneg κ)*v
    let σ := √2*√(w:ℝ)
    let M := fun j ω ↦ PairedSampling.pairMean a (fun i ↦ X (j,i) ω)
    let D := fun j ω ↦ PairedSampling.pairDifference β (fun i ↦ X (j,i) ω)
    let C := fun j ω ↦ a+κ*(M j ω-a)
    ∃ (P' : Measure ((ℕ → ℝ) × ℝ)) (Y : ((ℕ → ℝ) × ℝ) → C(Time,ℝ))
      (T : ((ℕ → ℝ) × ℝ) → ℝ), ∃ hP' : IsProbabilityMeasure P', letI := hP'
      Measurable Y ∧ Measurable T ∧ HasBrownianLaws (fun ω t ↦ Y ω t) P' ∧
      HasLaw T (gaussianReal 0 (2*v)) P' ∧ IndepFun T (fun ω t ↦ Y ω t) P' ∧
      (∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ℝ,
        |coefficient C β σ n ω t-indicatorMean a vC β t/(2*σ)| < ε) ∧
      ∀ (d : ℕ) (t : Fin d → ℝ), TendstoInDistribution
        (fun n ω ↦ (sampleVector M D a β κ w t n ω,coefficientVector C β σ t n ω)) atTop
        (fun ω ↦ (jointCandidate σ (fun i ↦ normalTime a vC (t i-β))
          (fun i ↦ normalTime a vC (t i+β)) (fun u ↦ Y ω u) (T ω),
          limitCoefficient a vC β σ t)) (fun _ ↦ P) P' := by
  intro v w κ vC σ M D C
  obtain ⟨P',Y,T,hP',hY,hT,hBrown,hTL,hInd,hlimit⟩ :=
    PairedJointLimit.original_array_joint_limit X hX hi b e he hB hplus hminus a β hβ
  let := hP'
  have hw : 0 < w := by dsimp [w]; positivity
  have hgap : w < v := lt_add_of_pos_left _ hb
  have hκ : κ ≠ 0 := (Paired.shrinkage_bounds (v:ℝ) (w:ℝ) hw hgap).1.ne'
  obtain ⟨hML,_,hiM,_,_⟩ :=
    PairedSampling.original_array_sampling_laws X hX hi b e hB hplus hminus a β
  have hm (j : ℕ) : Measurable (M j) := by dsimp [M,PairedSampling.pairMean]; fun_prop
  have hcoeff := joint_limit_with_coefficients M D hm a β κ v w hκ (lt_trans hw hgap).ne' hw
    hiM (fun j ↦ (hML j).identDistrib (hML 0)) (hML 0) Y T hlimit
  exact ⟨P',Y,T,hP',hY,hT,hBrown,hTL,hInd,hcoeff⟩

end PairedJointCoefficient
end ResidualProcesses
