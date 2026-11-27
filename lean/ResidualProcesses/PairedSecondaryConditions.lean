import ResidualProcesses.PairedSecondaryRegularity

/-! (S2) and (S4) for the original paired matrices. The final theorem
starts only from independent Gaussian random effects/errors and ordinary
constrained ML or REML. No consistency, modulus or kernel limit is assumed. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace PairedSecondaryConditions

open PairedFittedCovariance PairedCovarianceMatrices PairedCovarianceLimits PairedSecondaryRegularity

/-- The probability and measurability assertions in (S2) and (S4), with
the deterministic cdf semimetric sqrt(|F(s)-F(t)|). -/
structure Conditions {E : Type*} [MeasurableSpace E] (P : Measure E)
    (useREML : Bool) (M D : ℕ → E → ℝ) (K : ℝ → ℝ → ℝ) (F : ℝ → ℝ)
    (A : ℝ → Fin 2 → ℝ) : Prop where
  cdf_continuous : Continuous F
  cdf_limit : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {e | ∃ t,
    ε < |fittedCDF useREML M D n e t-F t|}) atTop (𝓝 0)
  kernel_limit : ∀ s t ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {e |
    ε < |fittedKernel useREML M D n e s t-K s t|}) atTop (𝓝 0)
  coefficient_limit : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {e | ∃ t,
    ε < ‖fittedCoefficient useREML M D n e t-A t‖}) atTop (𝓝 0)
  limit_coefficient_measurable : Measurable (fun _ : E ↦ A)
  coefficient_uniform_continuity : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t,
    √|F s-F t| < δ → ‖A s-A t‖ < ε
  modulus : ∃ ζ : ℕ → E → ℝ,
    (∀ n, Measurable (ζ n)) ∧ (∀ n e, 0 ≤ ζ n e) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {e | ε < ζ n e}) atTop (𝓝 0)) ∧
    ∀ n e s t, fittedKernel useREML M D n e s s+fittedKernel useREML M D n e t t-
      2*fittedKernel useREML M D n e s t ≤ |F s-F t|+ζ n e

/-- All secondary covariance and coefficient regularity is derived from
the two Gaussian coordinate samples and their actual likelihood fits. -/
theorem conditions_of_normal_coordinates
    {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
    (M D : ℕ → E → ℝ) (hmM : ∀ j, Measurable (M j)) (hmD : ∀ j, Measurable (D j))
    (a β : ℝ) (v w : ℝ≥0) (hw : 0 < w) (hgap : w < v) (hβ : 0 < β)
    (hiM : iIndepFun M P) (hiD : iIndepFun D P)
    (hML : ∀ j, HasLaw (M j) (gaussianReal a v) P)
    (hDL : ∀ j, HasLaw (D j) (gaussianReal β w) P) (useREML : Bool) :
    let vC : ℝ≥0 := NNReal.mk ((1-(w:ℝ)/(v:ℝ))^2) (sq_nonneg _)*v
    let G := cdf (gaussianReal a vC)
    Conditions P useREML M D (Paired.oracleKernel G β) (Paired.orderingCDF G β)
      (limitCoefficient a vC β (√(2*(w:ℝ)))) := by
  intro vC G
  let F := Paired.orderingCDF G β
  let A := limitCoefficient a vC β (√(2*(w:ℝ)))
  have hκ := (Paired.shrinkage_bounds (v:ℝ) (w:ℝ) hw hgap).1
  have hvC : vC ≠ 0 := by
    have hv : 0 < v := hw.trans hgap
    have hk : 0 < (⟨(1-(w:ℝ)/(v:ℝ))^2,sq_nonneg _⟩ : ℝ≥0) := sq_pos_of_pos hκ
    exact (mul_pos hk hv).ne'
  have hG : Continuous G := GaussianCDF.continuous_gaussian_cdf a vC hvC
  have hF : Continuous F := by
    change Continuous (fun t ↦ (G (t-β)+G (t+β))/2)
    fun_prop
  have hbF : ∀ t, 0 ≤ F t ∧ F t ≤ 1 := ordering_cdf_bounds G
    (fun t ↦ ⟨cdf_nonneg _ _,cdf_le_one _ _⟩) β
  have hA : Continuous A := by
    apply continuous_pi
    intro k
    fin_cases k
    · exact continuous_const
    · change Continuous (fun t ↦ (G (t-β)-G (t+β))/(2*√(2*(w:ℝ))))
      fun_prop
  have hlim := fitted_matrix_cdf_kernel_limits M D a β v w hw hgap hβ hiM hiD hML hDL useREML
  have hcoef := fitted_matrix_coefficient_limit M D a β v w hw hgap hβ hiM hiD hML hDL useREML
  let ζ := covarianceError useREML M D F
  have hmζ : ∀ n, Measurable (ζ n) := covariance_error_measurable useREML M D hmM hmD F hF hbF
  have hζ : ∀ᵐ e ∂P, Tendsto (fun n ↦ ζ n e) atTop (𝓝 0) := by
    filter_upwards [hlim] with e he
    have hh := UniformCDFError.error_tendsto (fun n ↦ fittedCDF useREML M D n e) F
      (fun n ↦ empirical_ordering_bounds n _) hbF
      (fun ε hε ↦ (he ε hε).mono (fun _ h ↦ h.1))
    simpa only [ζ,covarianceError,mul_zero] using hh.const_mul 2
  refine ⟨hF,?_,?_,?_,measurable_const,?_,ζ,hmζ,?_,?_,?_⟩
  · intro ε hε
    apply CDFProbability.measure_events_tendsto_zero P _ ?_ ?_
    · intro n
      change MeasurableSet {e | ∃ t, ε < |fittedCDF useREML M D n e t-F t|}
      have heq (e : E) : (∃ t : ℝ, ε < |fittedCDF useREML M D n e t-F t|) ↔
          ∃ q : ℚ, ε < |fittedCDF useREML M D n e q-F q| :=
        CDFProbability.exists_error_iff_rational _ F (empirical_ordering_monotone n _) hF ε
      simp_rw [heq]
      simp only [Set.ofPred_exists]
      exact MeasurableSet.iUnion (fun q ↦ measurableSet_lt measurable_const
        (continuous_abs.measurable.comp
          ((fitted_cdf_measurable useREML M D hmM hmD n q).sub_const (F q))))
    · filter_upwards [hlim] with e he
      filter_upwards [he ε hε] with n hn
      exact fun ⟨t,ht⟩ ↦ (hn.1 t).not_gt ht
  · intro s t ε hε
    apply CDFProbability.measure_events_tendsto_zero P _ ?_ ?_
    · intro n
      exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
        ((fitted_kernel_measurable useREML M D hmM hmD n s t).sub_const _))
    · filter_upwards [hlim] with e he
      filter_upwards [he ε hε] with n hn
      exact fun ht ↦ (hn.2 s t).not_gt ht
  · intro ε hε
    apply CDFProbability.measure_events_tendsto_zero P _
      (fun n ↦ coefficient_error_measurable useREML M D hmM hmD A hA n ε) ?_
    filter_upwards [hcoef] with e he
    filter_upwards [he ε hε] with n hn
    exact fun ⟨t,ht⟩ ↦ (hn t).not_gt ht
  · exact limit_coefficient_uniform_continuity a vC β _ (by positivity)
  · intro n e
    exact (fitted_covariance_modulus useREML M D F hbF n e).1
  · intro ε hε
    apply CDFProbability.measure_events_tendsto_zero P _
      (fun n ↦ measurableSet_lt measurable_const (hmζ n)) ?_
    filter_upwards [hζ] with e he
    filter_upwards [(tendsto_order.1 he).2 ε hε] with n hn
    exact not_lt_of_ge hn.le
  · intro n e
    exact (fitted_covariance_modulus useREML M D F hbF n e).2

/-- (S2) and (S4) hold for the original independent random-intercept and
observation-error array. ML/REML is the only estimation requirement. -/
theorem original_array_secondary_conditions
    {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
    (X : ℕ × Fin 3 → E → ℝ) (hX : ∀ p, Measurable (X p)) (hi : iIndepFun X P)
    (b e : ℝ≥0) (hb : 0 < b) (he : 0 < e)
    (hB : ∀ j, HasLaw (X (j,0)) (gaussianReal 0 b) P)
    (hplus : ∀ j, HasLaw (X (j,1)) (gaussianReal 0 e) P)
    (hminus : ∀ j, HasLaw (X (j,2)) (gaussianReal 0 e) P)
    (a β : ℝ) (hβ : 0 < β) (useREML : Bool) :
    let v : ℝ≥0 := b+e/2
    let w : ℝ≥0 := e/2
    let vC : ℝ≥0 := NNReal.mk ((1-(w:ℝ)/(v:ℝ))^2) (sq_nonneg _)*v
    let G := cdf (gaussianReal a vC)
    let M := fun j ω ↦ PairedSampling.pairMean a (fun i ↦ X (j,i) ω)
    let D := fun j ω ↦ PairedSampling.pairDifference β (fun i ↦ X (j,i) ω)
    Conditions P useREML M D (Paired.oracleKernel G β) (Paired.orderingCDF G β)
      (limitCoefficient a vC β (√(2*(w:ℝ)))) := by
  intro v w vC G M D
  obtain ⟨hML,hDL,hiM,hiD,_⟩ :=
    PairedSampling.original_array_sampling_laws X hX hi b e hB hplus hminus a β
  have hmM (j : ℕ) : Measurable (M j) := by
    dsimp [M,PairedSampling.pairMean]
    fun_prop
  have hmD (j : ℕ) : Measurable (D j) := by
    dsimp [D,PairedSampling.pairDifference]
    fun_prop
  have hw : 0 < w := by dsimp [w]; positivity
  have hgap : w < v := by dsimp [w,v]; exact lt_add_of_pos_left _ hb
  exact conditions_of_normal_coordinates M D hmM hmD a β v w hw hgap hβ hiM hiD hML hDL useREML

end PairedSecondaryConditions
end ResidualProcesses
