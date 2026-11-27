import ResidualProcesses.PairedCovarianceLimits
import ResidualProcesses.UniformCDFError

/-! Measurable covariance errors and the coefficient/covariance modulus
for (S2) and (S4) of the paired indicator example. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace PairedSecondaryRegularity

open PairedMatrices PairedCovarianceMatrices PairedFittedCovariance PairedCovarianceLimits
open PairedFiniteLimits

noncomputable def limitCoefficient (a : ℝ) (vC : ℝ≥0) (β σ : ℝ) (t : ℝ) : Fin 2 → ℝ :=
  ![0,indicatorMean a vC β t/(2*σ)]

/-- The deterministic coefficient is exactly the one in the checked
primary joint limit; the two square-root normalizations agree. -/
theorem limit_coefficient_matches_primary (a : ℝ) (vC : ℝ≥0) (β w : ℝ) :
    limitCoefficient a vC β (√(2*w)) =
      PairedJointCoefficient.limitCoefficient a vC β (√2*√w) (fun t : ℝ ↦ t) := by
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  rfl

noncomputable def covarianceError {E : Type*} (useREML : Bool) (M D : ℕ → E → ℝ)
    (F : ℝ → ℝ) (n : ℕ) (e : E) : ℝ := 2*UniformCDFError.error (fittedCDF useREML M D n e) F

theorem ordering_cdf_bounds (G : ℝ → ℝ) (hG : ∀ t, 0 ≤ G t ∧ G t ≤ 1) (β t : ℝ) :
    0 ≤ Paired.orderingCDF G β t ∧ Paired.orderingCDF G β t ≤ 1 := by
  dsimp [Paired.orderingCDF]
  constructor <;> linarith [(hG (t-β)).1,(hG (t-β)).2,(hG (t+β)).1,(hG (t+β)).2]

theorem covariance_error_measurable {E : Type*} [MeasurableSpace E]
    (useREML : Bool) (M D : ℕ → E → ℝ)
    (hmM : ∀ j, Measurable (M j)) (hmD : ∀ j, Measurable (D j))
    (F : ℝ → ℝ) (hcF : Continuous F) (hbF : ∀ t, 0 ≤ F t ∧ F t ≤ 1) (n : ℕ) :
    Measurable (covarianceError useREML M D F n) :=
  (UniformCDFError.error_measurable (fittedCDF useREML M D n) F
    (fun _ ↦ empirical_ordering_monotone n _) (fitted_cdf_measurable useREML M D hmM hmD n)
    hcF (fun _ ↦ empirical_ordering_bounds n _) hbF).const_mul 2

theorem fitted_covariance_modulus {E : Type*} (useREML : Bool) (M D : ℕ → E → ℝ)
    (F : ℝ → ℝ) (hbF : ∀ t, 0 ≤ F t ∧ F t ≤ 1) (n : ℕ) (e : E) :
    0 ≤ covarianceError useREML M D F n e ∧ ∀ s t,
      fittedKernel useREML M D n e s s+fittedKernel useREML M D n e t t-
        2*fittedKernel useREML M D n e s t ≤ |F s-F t|+covarianceError useREML M D F n e := by
  have he := UniformCDFError.error_bounds (fittedCDF useREML M D n e) F
    (empirical_ordering_bounds n _) hbF
  have hmono (s t : ℝ) (hst : s ≤ t) :
      fittedKernel useREML M D n e s s+fittedKernel useREML M D n e t t-
        2*fittedKernel useREML M D n e s t ≤ F t-F s+covarianceError useREML M D F n e := by
    exact (leading_kernel_modulus n _ _ _ s t hst).trans
      (cdf_increment_error (fittedCDF useREML M D n e) F _ he.2 s t)
  refine ⟨mul_nonneg (by norm_num) he.1,?_⟩
  intro s t
  rcases le_total s t with hst | hts
  · exact (hmono s t hst).trans (by linarith [neg_le_abs (F s-F t)])
  · have hsym : fittedKernel useREML M D n e t s = fittedKernel useREML M D n e s t := by
      simp only [fittedKernel,leading_kernel_pair_formula,mul_comm]
    have hh := hmono t s hts
    rw [hsym] at hh
    linarith [le_abs_self (F s-F t)]

theorem fitted_indicator_measurable {E : Type*} [MeasurableSpace E]
    (useREML : Bool) (M D : ℕ → E → ℝ)
    (hmM : ∀ j, Measurable (M j)) (hmD : ∀ j, Measurable (D j)) (n : ℕ) (t : ℝ) :
    Measurable (fun e ↦ fun i ↦ threshold (fittedOrdering useREML M D n e i) t) := by
  apply Measurable.of_eval
  intro i
  exact Measurable.ite (measurableSet_le
    ((measurable_pi_apply i).comp (fitted_ordering_measurable useREML M D hmM hmD n))
    measurable_const) measurable_const measurable_const

theorem fitted_kernel_measurable {E : Type*} [MeasurableSpace E]
    (useREML : Bool) (M D : ℕ → E → ℝ)
    (hmM : ∀ j, Measurable (M j)) (hmD : ∀ j, Measurable (D j)) (n : ℕ) (s t : ℝ) :
    Measurable (fun e ↦ fittedKernel useREML M D n e s t) := by
  simp only [fittedKernel,leading_kernel_pair_formula]
  apply Measurable.div_const
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro j hj
  have hm (r : ℝ) (i : Fin 2) := (measurable_pi_apply (i,j)).comp
    (fitted_indicator_measurable useREML M D hmM hmD n r)
  exact ((hm s 0).sub (hm s 1)).mul ((hm t 0).sub (hm t 1))

theorem fitted_coefficient_formula {E : Type*} (useREML : Bool) (M D : ℕ → E → ℝ)
    (n : ℕ) (e : E) (t : ℝ) :
    fittedCoefficient useREML M D n e t = fun k ↦
      (((design n).transpose*(projection n).transpose) *ᵥ
        (fun i ↦ threshold (fittedOrdering useREML M D n e i) t)) k/
          (2*n*√(2*(ExampleLimits.fittedVariances useREML M D n e).2)) := rfl

theorem fitted_coefficient_measurable {E : Type*} [MeasurableSpace E]
    (useREML : Bool) (M D : ℕ → E → ℝ)
    (hmM : ∀ j, Measurable (M j)) (hmD : ∀ j, Measurable (D j)) (n : ℕ) (t : ℝ) :
    Measurable (fun e ↦ fittedCoefficient useREML M D n e t) := by
  simp only [fitted_coefficient_formula]
  have hi := MatrixMeasurability.measurable_mulVec
    (fun _ : E ↦ (design n).transpose*(projection n).transpose) _ measurable_const
    (fitted_indicator_measurable useREML M D hmM hmD n t)
  have hf := FittedThresholds.fitted_variances_measurable M D hmM hmD useREML n
  apply Measurable.of_eval
  intro k
  exact ((measurable_pi_apply k).comp hi).div
    ((Real.continuous_sqrt.measurable.comp (hf.snd.const_mul 2)).const_mul _)

theorem fitted_coefficient_right_limit {E : Type*} (useREML : Bool) (M D : ℕ → E → ℝ)
    (n : ℕ) (e : E) (t : ℝ) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 t)) (hrt : ∀ k, t ≤ r k) :
    Tendsto (fun k ↦ fittedCoefficient useREML M D n e (r k)) atTop
      (𝓝 (fittedCoefficient useREML M D n e t)) := by
  have hi : Tendsto (fun k i ↦ threshold (fittedOrdering useREML M D n e i) (r k)) atTop
      (𝓝 (fun i ↦ threshold (fittedOrdering useREML M D n e i) t)) :=
    tendsto_pi_nhds.2 (fun i ↦ UniformCDFError.threshold_right_limit _ t r hr hrt)
  simp only [fitted_coefficient_formula]
  have hc : Continuous (fun z : Row n → ℝ ↦ fun k ↦
      (((design n).transpose*(projection n).transpose) *ᵥ z) k/
        (2*n*√(2*(ExampleLimits.fittedVariances useREML M D n e).2))) := by fun_prop
  exact (hc.tendsto _).comp hi

theorem coefficient_error_measurable {E : Type*} [MeasurableSpace E]
    (useREML : Bool) (M D : ℕ → E → ℝ)
    (hmM : ∀ j, Measurable (M j)) (hmD : ∀ j, Measurable (D j))
    (A : ℝ → Fin 2 → ℝ) (hA : Continuous A) (n : ℕ) (ε : ℝ) :
    MeasurableSet {e | ∃ t, ε < ‖fittedCoefficient useREML M D n e t-A t‖} := by
  apply UniformCDFError.right_limit_event_measurable
  · intro t
    exact ((fitted_coefficient_measurable useREML M D hmM hmD n t).sub measurable_const).norm
  · intro e t r hr hrt
    exact ((fitted_coefficient_right_limit useREML M D n e t r hr hrt).sub
      ((hA.tendsto t).comp hr)).norm

/-- The coefficient has a deterministic quadratic modulus in the
ordering-cdf semimetric, not just Euclidean continuity in t. -/
theorem limit_coefficient_modulus (a : ℝ) (vC : ℝ≥0) (β σ : ℝ) (hσ : 0 < σ) (s t : ℝ) :
    ‖limitCoefficient a vC β σ s-limitCoefficient a vC β σ t‖ ≤
      |Paired.orderingCDF (cdf (gaussianReal a vC)) β s-
        Paired.orderingCDF (cdf (gaussianReal a vC)) β t|/σ := by
  let G := cdf (gaussianReal a vC)
  have hh : |indicatorMean a vC β s-indicatorMean a vC β t| ≤
      2*|Paired.orderingCDF G β s-Paired.orderingCDF G β t| := by
    rcases le_total s t with hst | hts
    · have hb := Paired.coefficient_modulus G (monotone_cdf _) β s t hst
      rw [abs_sub_comm] at hb
      dsimp [indicatorMean,Paired.orderingCDF,G] at *
      linarith [neg_le_abs ((G (s-β)+G (s+β))/2-(G (t-β)+G (t+β))/2)]
    · have hb := Paired.coefficient_modulus G (monotone_cdf _) β t s hts
      dsimp [indicatorMean,Paired.orderingCDF,G] at *
      linarith [le_abs_self ((G (s-β)+G (s+β))/2-(G (t-β)+G (t+β))/2)]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro k
  fin_cases k
  · simp [limitCoefficient]; positivity
  · change |indicatorMean a vC β s/(2*σ)-indicatorMean a vC β t/(2*σ)| ≤ _
    rw [← sub_div,abs_div,abs_of_pos (mul_pos (by norm_num) hσ)]
    apply (div_le_iff₀ (mul_pos (by norm_num) hσ)).2
    calc
      _ ≤ 2*|Paired.orderingCDF G β s-Paired.orderingCDF G β t| := hh
      _ = _ := by field_simp; ring

theorem limit_coefficient_uniform_continuity (a : ℝ) (vC : ℝ≥0) (β σ : ℝ) (hσ : 0 < σ) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t,
      √|Paired.orderingCDF (cdf (gaussianReal a vC)) β s-
        Paired.orderingCDF (cdf (gaussianReal a vC)) β t| < δ →
      ‖limitCoefficient a vC β σ s-limitCoefficient a vC β σ t‖ < ε := by
  intro ε hε
  refine ⟨√(ε*σ),Real.sqrt_pos.2 (mul_pos hε hσ),?_⟩
  intro s t hst
  apply (limit_coefficient_modulus a vC β σ hσ s t).trans_lt
  apply (div_lt_iff₀ hσ).2
  exact (Real.sqrt_lt_sqrt_iff (by positivity)).1 hst

end PairedSecondaryRegularity
end ResidualProcesses
