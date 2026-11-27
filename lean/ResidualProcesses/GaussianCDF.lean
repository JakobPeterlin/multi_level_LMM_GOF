import ResidualProcesses.EmpiricalCDF
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace ResidualProcesses
namespace GaussianCDF

/-- A nondegenerate Gaussian cdf is continuous, proved from its atomless measure. -/
theorem continuous_gaussian_cdf (a : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    Continuous (cdf (gaussianReal a v)) := by
  let : NullSingletonClass (gaussianReal a v) := nullSingletonClass_gaussianReal hv
  have heq : (fun t ↦ ∫ _x in Iic t, (1 : ℝ) ∂gaussianReal a v) =
      cdf (gaussianReal a v) := by
    ext t
    simp [cdf_eq_real]
  rw [← heq]
  apply continuous_iff_continuousAt.2
  intro t
  have hc := ((integrable_const (1 : ℝ) (μ := gaussianReal a v)).integrableOn
    (s := Iic (t+1))).continuousOn_Iic_primitive_Iic
  exact hc.continuousAt (Iic_mem_nhds (by linarith))

/-- Strict increase is derived from the everywhere-positive Gaussian density. -/
theorem strictMono_gaussian_cdf (a : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    StrictMono (cdf (gaussianReal a v)) := by
  intro s t hst
  have hp : 0 < gaussianReal a v (Ioc s t) := by
    apply pos_iff_ne_zero.2
    intro hzero
    have hz := gaussianReal_absolutelyContinuous' a hv hzero
    rw [Real.volume_Ioc] at hz
    have hpos : 0 < ENNReal.ofReal (t-s) := ENNReal.ofReal_pos.2 (sub_pos.mpr hst)
    exact (ne_of_gt hpos) hz
  have heq := (cdf (gaussianReal a v)).measure_Ioc s t
  rw [measure_cdf] at heq
  rw [heq] at hp
  exact sub_pos.mp (ENNReal.ofReal_pos.mp hp)

/-- Both Gaussian tails have positive probability at every finite threshold. -/
theorem gaussian_cdf_between (a : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (t : ℝ) :
    0 < cdf (gaussianReal a v) t ∧ cdf (gaussianReal a v) t < 1 := by
  have hs := strictMono_gaussian_cdf a v hv
  constructor
  · have := hs (show t-1 < t by linarith)
    linarith [cdf_nonneg (gaussianReal a v) (t-1)]
  · have := hs (show t < t+1 by linarith)
    linarith [cdf_le_one (gaussianReal a v) (t+1)]

/-- The normal-law assumption identifies the population indicator expectation. -/
theorem threshold_expectation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {a : ℝ} {v : ℝ≥0} (hLaw : HasLaw X (gaussianReal a v) μ) (t : ℝ) :
    (∫ ω, threshold (X ω) t ∂μ) = cdf (gaussianReal a v) t := by
  have ht : Measurable (fun x : ℝ ↦ threshold x t) := by
    unfold threshold
    exact measurable_const.ite measurableSet_Iic measurable_const
  have hi : (∫ ω, threshold (X ω) t ∂μ) =
      ∫ x, threshold x t ∂gaussianReal a v := hLaw.integral_comp ht.aestronglyMeasurable
  rw [hi, cdf_eq_real]
  have heq : (fun x : ℝ ↦ threshold x t) = (Iic t).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    rfl
  rw [heq, integral_indicator_const _ measurableSet_Iic]
  simp

/-- Uniform empirical-cdf convergence under the actual iid Gaussian data model.
All cdf regularity assumptions of the intermediate theorem are discharged here. -/
theorem gaussian_uniform_empirical_cdf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hi : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (a : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (hLaw : HasLaw (X 0) (gaussianReal a v) μ) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ t : ℝ,
        |EmpiricalCDF.ecdf X n ω t - cdf (gaussianReal a v) t| < ε := by
  exact EmpiricalCDF.uniform_empirical_cdf X hi hd (cdf (gaussianReal a v))
    (continuous_gaussian_cdf a v hv) (strictMono_gaussian_cdf a v hv)
    (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) (cdf_nonneg _)
    (fun t ↦ (gaussian_cdf_between a v hv t).2) (threshold_expectation hLaw)

/-- The BLUP center has the normal law used by the example. -/
theorem blup_center_law {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : Ω → ℝ} {a : ℝ} {v : ℝ≥0} (hLaw : HasLaw M (gaussianReal a v) μ) (κ : ℝ) :
    HasLaw (fun ω ↦ a + κ * (M ω - a))
      (gaussianReal a (NNReal.mk (κ^2) (sq_nonneg κ) * v)) μ := by
  simpa only [sub_self, mul_zero, zero_add] using
    gaussianReal_const_add (gaussianReal_const_mul (gaussianReal_sub_const hLaw a) κ) a

end GaussianCDF
end ResidualProcesses
