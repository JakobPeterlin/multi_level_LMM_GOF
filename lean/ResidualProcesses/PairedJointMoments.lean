import ResidualProcesses.BrownianJoint
import ResidualProcesses.PairedFiniteLimits
import ResidualProcesses.GaussianCDF
import ResidualProcesses.JointVectorCLT

/-! Moment identification for the joint oracle / fixed-effect CLT.
All sample moments are derived from the Gaussian pair law. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace PairedJointMoments

open BrownianProperties BrownianJoint PairedFiniteLimits

noncomputable def meanScore (a x : ℝ) : ℝ := √2*(x-a)

noncomputable def weight {ι : Type*} (a κ β σ : ℝ) (t : ι → ℝ) : Option ι → ℝ → ℝ
  | none, _ => σ
  | some i, x => Paired.h β (t i) (a+κ*(x-a))/2

noncomputable def weightCov {ι : Type*} (a : ℝ) (v : ℝ≥0) (β σ : ℝ) (t : ι → ℝ) :
    Option ι → Option ι → ℝ
  | none, none => σ^2
  | none, some i => σ*indicatorMean a v β (t i)/2
  | some i, none => σ*indicatorMean a v β (t i)/2
  | some i, some j => Paired.oracleKernel (cdf (gaussianReal a v)) β (t i) (t j)

theorem mean_score_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (M : Ω → ℝ) (a : ℝ) (v : ℝ≥0) (hM : HasLaw M (gaussianReal a v) P) :
    HasLaw (fun ω ↦ meanScore a (M ω)) (gaussianReal 0 (2*v)) P := by
  have hh := gaussianReal_const_mul (gaussianReal_sub_const hM a) √2
  have hv : NNReal.mk ((√2)^2) (sq_nonneg _) * v = 2*v := by
    congr 1
    apply NNReal.coe_injective
    simp
  simpa only [meanScore,sub_self,mul_zero,hv] using hh

theorem weight_measurable {ι : Type*} (a κ β σ : ℝ) (t : ι → ℝ) (i : Option ι) :
    Measurable (weight a κ β σ t i) := by
  cases i with
  | none => exact measurable_const
  | some i => exact ((MarkedCLT.measurable_indicator_weight β (t i)).comp
      (show Measurable (fun x : ℝ ↦ a+κ*(x-a)) by fun_prop)).div_const 2

theorem weight_bound {ι : Type*} (a κ β σ : ℝ) (t : ι → ℝ) (i : Option ι) (x : ℝ) :
    |weight a κ β σ t i x| ≤ max |σ| 1 := by
  cases i with
  | none => exact le_max_left _ _
  | some i =>
    have hh := MarkedCLT.abs_indicator_weight_le_one β (t i) (a+κ*(x-a))
    change |Paired.h β (t i) (a+κ*(x-a))/2| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 2)).trans
      (by have := le_max_right |σ| (1:ℝ); linarith)

theorem weight_cross_moment
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : Ω → ℝ) (a κ β σ : ℝ) (v : ℝ≥0) (t : ι → ℝ) (hβ : 0 ≤ β)
    (hM : HasLaw M (gaussianReal a v) P) (i j : Option ι) :
    (∫ ω, weight a κ β σ t i (M ω)*weight a κ β σ t j (M ω) ∂P) =
      weightCov a (NNReal.mk (κ^2) (sq_nonneg κ)*v) β σ t i j := by
  have hC := GaussianCDF.blup_center_law hM κ
  cases i with
  | none =>
    cases j with
    | none => simp [weight,weightCov,pow_two]
    | some j =>
      simp only [weight,weightCov,mul_div_assoc,integral_div,integral_const_mul]
      rw [MarkedCLT.indicator_first_moment _ _ _ _ _ hβ hC]
      rfl
  | some i =>
    cases j with
    | none =>
      simp only [weight,weightCov,div_mul_eq_mul_div,integral_div,integral_mul_const]
      rw [MarkedCLT.indicator_first_moment _ _ _ _ _ hβ hC]
      dsimp [indicatorMean]
      ring
    | some j =>
      simp only [weight,weightCov,div_mul_div_comm,integral_div]
      rw [MarkedCLT.indicator_cross_moment _ _ _ _ _ _ hβ hC]
      norm_num [Paired.oracleKernel]

theorem candidate_covariance
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : Ω → BrownianProperties.Time → ℝ) (hY : HasBrownianLaws Y P)
    (a : ℝ) (v : ℝ≥0) (β σ : ℝ) (t : ι → ℝ) (hβ : 0 ≤ β) (i j : Option ι) :
    cov[fun ω ↦ markedCandidate σ (fun i ↦ normalTime a v (t i-β))
        (fun i ↦ normalTime a v (t i+β)) (Y ω) i,
      fun ω ↦ markedCandidate σ (fun i ↦ normalTime a v (t i-β))
        (fun i ↦ normalTime a v (t i+β)) (Y ω) j;P] = weightCov a v β σ t i j := by
  cases i with
  | none =>
    cases j with
    | none =>
      simp only [markedCandidate,weightCov,covariance_const_mul_left,covariance_const_mul_right,
        eval_covariance hY,endpoint,min_self,mul_one,pow_two]
    | some j => exact endpoint_increment_covariance hY _ _ σ
  | some i =>
    cases j with
    | none => rw [covariance_comm]; exact endpoint_increment_covariance hY _ _ σ
    | some j =>
      exact cdf_increment_covariance hY (normalTime a v) (normal_time_monotone a v)
        β hβ (t i) (t j)

end PairedJointMoments
end ResidualProcesses
