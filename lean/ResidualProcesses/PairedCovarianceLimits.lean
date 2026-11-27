import ResidualProcesses.PairedFittedCovariance

/-! Uniform covariance and coefficient limits for the original fitted
paired matrices, derived from the actual constrained ML/REML estimates. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace PairedCovarianceLimits

open PairedFittedCovariance PairedFiniteLimits

theorem fitted_regular_event
    {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
    (M D : ℕ → E → ℝ) (a β : ℝ) (v w : ℝ≥0) (hw : 0 < w) (hgap : w < v)
    (hβ : 0 < β) (hiM : iIndepFun M P) (hiD : iIndepFun D P)
    (hML : ∀ j, HasLaw (M j) (gaussianReal a v) P)
    (hDL : ∀ j, HasLaw (D j) (gaussianReal β w) P) (useREML : Bool) :
    ∀ᵐ e ∂P, ∀ᶠ n in atTop,
      n ≠ 0 ∧ 0 < (ExampleLimits.fittedVariances useREML M D n e).1 ∧
      0 < (ExampleLimits.fittedVariances useREML M D n e).2 ∧
      0 < 1-(ExampleLimits.fittedVariances useREML M D n e).2 /
        (ExampleLimits.fittedVariances useREML M D n e).1 ∧
      0 < Probability.sampleMean D n e := by
  have hVM : Var[M 0;P] = (v:ℝ) := by rw [(hML 0).variance_eq]; simp
  have hVD : Var[D 0;P] = (w:ℝ) := by rw [(hDL 0).variance_eq]; simp
  have hm : (∫ e, D 0 e ∂P) = β := by rw [(hDL 0).integral_eq]; simp
  have hfit := ExampleLimits.fittedVariances_consistency M D
    (hML 0).hasGaussianLaw (hDL 0).hasGaussianLaw
    (fun _ _ hij ↦ hiM.indepFun hij) (fun _ _ hij ↦ hiD.indepFun hij)
    (fun j ↦ (hML j).identDistrib (hML 0)) (fun j ↦ (hDL j).identDistrib (hDL 0))
    (by rw [hVD]; exact hw) (by rw [hVM,hVD]; exact hgap) useREML
  have hreg := ExampleLimits.fitted_ordering_eventually_regular M D
    (hML 0).hasGaussianLaw (hDL 0).hasGaussianLaw
    (fun _ _ hij ↦ hiM.indepFun hij) (fun _ _ hij ↦ hiD.indepFun hij)
    (fun j ↦ (hML j).identDistrib (hML 0)) (fun j ↦ (hDL j).identDistrib (hDL 0))
    (by rw [hVD]; exact hw) (by rw [hVM,hVD]; exact hgap) (by rw [hm]; exact hβ) useREML
  simp only [hVM,hVD] at hfit
  filter_upwards [hfit,hreg] with e hf hr
  filter_upwards [hr,(tendsto_order.1 hf.fst_nhds).1 0 (hw.trans hgap),
    (tendsto_order.1 hf.snd_nhds).1 0 hw,eventually_ge_atTop 1] with n hn hvn hwn hsize
  exact ⟨by omega,hvn,hwn,hn⟩

theorem fitted_scalar_limits
    {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
    (M D : ℕ → E → ℝ) (a β : ℝ) (v w : ℝ≥0) (hw : 0 < w) (hgap : w < v)
    (hiM : iIndepFun M P) (hiD : iIndepFun D P)
    (hML : ∀ j, HasLaw (M j) (gaussianReal a v) P)
    (hDL : ∀ j, HasLaw (D j) (gaussianReal β w) P) (useREML : Bool) :
    let vC : ℝ≥0 := NNReal.mk ((1-(w:ℝ)/(v:ℝ))^2) (sq_nonneg _)*v
    let G := cdf (gaussianReal a vC)
    ∀ᵐ e ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∀ t, |Paired.thresholdMean (EmpiricalCDF.ecdf M n e)
        (ExampleLimits.fittedInverse useREML M D n e 1)
        (ExampleLimits.fittedInverse useREML M D n e (-1)) t-indicatorMean a vC β t| < ε) ∧
      (∀ s t, |Paired.thresholdKernel (EmpiricalCDF.ecdf M n e)
        (ExampleLimits.fittedInverse useREML M D n e 1)
        (ExampleLimits.fittedInverse useREML M D n e (-1)) s t-Paired.oracleKernel G β s t| < ε) ∧
      (∀ t, |Paired.thresholdOrderingCDF (EmpiricalCDF.ecdf M n e)
        (ExampleLimits.fittedInverse useREML M D n e 1)
        (ExampleLimits.fittedInverse useREML M D n e (-1)) t-Paired.orderingCDF G β t| < ε) := by
  intro vC G
  have hVM : Var[M 0;P] = (v:ℝ) := by rw [(hML 0).variance_eq]; simp
  have hVD : Var[D 0;P] = (w:ℝ) := by rw [(hDL 0).variance_eq]; simp
  have hm : (∫ e, D 0 e ∂P) = β := by rw [(hDL 0).integral_eq]; simp
  have hκ := (Paired.shrinkage_bounds (v:ℝ) (w:ℝ) hw hgap).1
  have hh := ExampleLimits.paired_fitted_mean_kernel_limits M D
    (hML 0).hasGaussianLaw (hDL 0).hasGaussianLaw
    (fun _ _ hij ↦ hiM.indepFun hij) (fun _ _ hij ↦ hiD.indepFun hij)
    (fun j ↦ (hML j).identDistrib (hML 0)) (fun j ↦ (hDL j).identDistrib (hDL 0))
    a v (hw.trans hgap).ne' (hML 0)
    (by rw [hVD]; exact hw) (by rw [hVM,hVD]; exact hgap) useREML
  simp only [hm,hVM,hVD] at hh
  simpa only [Paired.thresholdMean,Paired.thresholdKernel,Paired.thresholdOrderingCDF,
    PairedBootstrap.inverse_normal_cdf a β _ _ _ v hκ,one_mul,neg_one_mul,sub_neg_eq_add,
    Paired.oracleKernel,Paired.intervalMass,Paired.orderingCDF,indicatorMean,
    min_add_add_right,max_sub_sub_right,vC,G] using hh

/-- (S2): the original matrix leading kernel and ordering cdf converge
uniformly almost surely. The fitted covariance and inverse thresholds are
the ordinary constrained ML/REML ones, with no assumed limit. -/
theorem fitted_matrix_cdf_kernel_limits
    {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
    (M D : ℕ → E → ℝ) (a β : ℝ) (v w : ℝ≥0) (hw : 0 < w) (hgap : w < v)
    (hβ : 0 < β) (hiM : iIndepFun M P) (hiD : iIndepFun D P)
    (hML : ∀ j, HasLaw (M j) (gaussianReal a v) P)
    (hDL : ∀ j, HasLaw (D j) (gaussianReal β w) P) (useREML : Bool) :
    let vC : ℝ≥0 := NNReal.mk ((1-(w:ℝ)/(v:ℝ))^2) (sq_nonneg _)*v
    let G := cdf (gaussianReal a vC)
    ∀ᵐ e ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∀ t, |fittedCDF useREML M D n e t-Paired.orderingCDF G β t| < ε) ∧
      (∀ s t, |fittedKernel useREML M D n e s t-Paired.oracleKernel G β s t| < ε) := by
  intro vC G
  filter_upwards [fitted_scalar_limits M D a β v w hw hgap hiM hiD hML hDL useREML,
    fitted_regular_event M D a β v w hw hgap hβ hiM hiD hML hDL useREML] with e hl hr
  intro ε hε
  filter_upwards [hl ε hε,hr] with n hn hreg
  have heq := fitted_matrix_identities useREML M D n hreg.1 e
    hreg.2.1.ne' hreg.2.2.1.ne' hreg.2.2.2.1 hreg.2.2.2.2.le
  exact ⟨fun t ↦ by rw [heq.1]; exact hn.2.2 t,
    fun s t ↦ by rw [heq.2.1]; exact hn.2.1 s t⟩

/-- Multiplication by a consistently estimated scalar preserves uniform
convergence when the finite-sample functions are bounded by one. -/
theorem uniform_scaled_limit {T : Type*} (Hn : ℕ → T → ℝ) (H : T → ℝ)
    (cn : ℕ → ℝ) (c : ℝ) (hc : Tendsto cn atTop (𝓝 c))
    (hb : ∀ n t, |Hn n t| ≤ 1)
    (hH : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t, |Hn n t-H t| < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t, |cn n*Hn n t-c*H t| < ε := by
  intro ε hε
  have hden : 0 < 2*(|c|+1) := by positivity
  filter_upwards [Metric.tendsto_atTop.1 hc (ε/2) (by positivity) |> eventually_atTop.2,
    hH (ε/(2*(|c|+1))) (div_pos hε hden)] with n hn hHn
  intro t
  have heq : cn n*Hn n t-c*H t = (cn n-c)*Hn n t+c*(Hn n t-H t) := by ring
  rw [heq]
  have hs := abs_add_le ((cn n-c)*Hn n t) (c*(Hn n t-H t))
  simp only [abs_mul] at hs
  have hb1 := mul_le_mul_of_nonneg_left (hb n t) (abs_nonneg (cn n-c))
  have hb2 := mul_le_mul_of_nonneg_left (hHn t).le (abs_nonneg c)
  have hsmall : |c| * (ε/(2*(|c|+1))) < ε/2 := by
    apply (lt_div_iff₀ (by norm_num : (0:ℝ) < 2)).2
    have hd := (div_mul_cancel₀ ε hden.ne')
    have hp : 0 < ε/(2*(|c|+1)) := div_pos hε hden
    nlinarith
  simp only [Real.dist_eq] at hn
  linarith

/-- (S4)'s uniform coefficient convergence, in the norm on the actual
two-dimensional matrix coefficient, including its estimated scale. -/
theorem fitted_matrix_coefficient_limit
    {E : Type*} [MeasurableSpace E] {P : Measure E} [IsProbabilityMeasure P]
    (M D : ℕ → E → ℝ) (a β : ℝ) (v w : ℝ≥0) (hw : 0 < w) (hgap : w < v)
    (hβ : 0 < β) (hiM : iIndepFun M P) (hiD : iIndepFun D P)
    (hML : ∀ j, HasLaw (M j) (gaussianReal a v) P)
    (hDL : ∀ j, HasLaw (D j) (gaussianReal β w) P) (useREML : Bool) :
    let vC : ℝ≥0 := NNReal.mk ((1-(w:ℝ)/(v:ℝ))^2) (sq_nonneg _)*v
    ∀ᵐ e ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t,
      ‖fittedCoefficient useREML M D n e t-
        ![0,indicatorMean a vC β t/(2*√(2*(w:ℝ))) ]‖ < ε := by
  intro vC
  have hVM : Var[M 0;P] = (v:ℝ) := by rw [(hML 0).variance_eq]; simp
  have hVD : Var[D 0;P] = (w:ℝ) := by rw [(hDL 0).variance_eq]; simp
  have hc := ExampleLimits.fittedVariances_consistency M D
    (hML 0).hasGaussianLaw (hDL 0).hasGaussianLaw
    (fun _ _ hij ↦ hiM.indepFun hij) (fun _ _ hij ↦ hiD.indepFun hij)
    (fun j ↦ (hML j).identDistrib (hML 0)) (fun j ↦ (hDL j).identDistrib (hDL 0))
    (by rw [hVD]; exact hw) (by rw [hVM,hVD]; exact hgap) useREML
  simp only [hVM,hVD] at hc
  filter_upwards [hc,fitted_scalar_limits M D a β v w hw hgap hiM hiD hML hDL useREML,
    fitted_regular_event M D a β v w hw hgap hβ hiM hiD hML hDL useREML] with e hfit hl hr
  let Hn := fun n ↦ Paired.thresholdMean (EmpiricalCDF.ecdf M n e)
    (ExampleLimits.fittedInverse useREML M D n e 1)
    (ExampleLimits.fittedInverse useREML M D n e (-1))
  have hcn : Tendsto (fun n ↦ (2*√(2*(ExampleLimits.fittedVariances useREML M D n e).2))⁻¹)
      atTop (𝓝 ((2*√(2*(w:ℝ)))⁻¹)) :=
    ((Real.continuous_sqrt.tendsto _).comp (hfit.snd_nhds.const_mul 2) |>.const_mul 2).inv₀
      (by positivity)
  have hbound (n : ℕ) (t : ℝ) : |Hn n t| ≤ 1 := by
    apply abs_le.2
    constructor <;> dsimp [Hn,Paired.thresholdMean] <;>
      linarith [EmpiricalCDF.ecdf_nonneg M n e (ExampleLimits.fittedInverse useREML M D n e 1 t),
        EmpiricalCDF.ecdf_le_one M n e (ExampleLimits.fittedInverse useREML M D n e 1 t),
        EmpiricalCDF.ecdf_nonneg M n e (ExampleLimits.fittedInverse useREML M D n e (-1) t),
        EmpiricalCDF.ecdf_le_one M n e (ExampleLimits.fittedInverse useREML M D n e (-1) t)]
  have hs := uniform_scaled_limit Hn (indicatorMean a vC β) _ _ hcn hbound
    (fun ε hε ↦ (hl ε hε).mono (fun _ h ↦ h.1))
  intro ε hε
  filter_upwards [hs ε hε,hr] with n hn hreg
  intro t
  rw [(fitted_matrix_identities useREML M D n hreg.1 e
    hreg.2.1.ne' hreg.2.2.1.ne' hreg.2.2.2.1 hreg.2.2.2.2.le).2.2]
  apply (pi_norm_lt_iff hε).2
  intro k
  fin_cases k
  · simpa using hε
  · change |Hn n t/(2*√(2*(ExampleLimits.fittedVariances useREML M D n e).2))-
      indicatorMean a vC β t/(2*√(2*(w:ℝ)))| < ε
    simpa only [div_eq_mul_inv,mul_comm] using hn t

end PairedCovarianceLimits
end ResidualProcesses
