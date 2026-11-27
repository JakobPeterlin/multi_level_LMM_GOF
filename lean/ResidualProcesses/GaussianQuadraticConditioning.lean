import ResidualProcesses.GaussianSquareIntervals

/-! Conditional integration of the scalar Gaussian quadratic bound. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ResidualProcesses
namespace GaussianQuadraticConditioning

open GaussianMaxSections GaussianSquareIntervals

/-- Fubini integrates the scalar bound against an arbitrary independent
residual law. The quadratic's linear/constant coefficients may be random. -/
theorem product_quadratic_interval {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (B C : E → ℝ)
    (hB : Measurable B) (hC : Measurable C)
    (μ q q₀ x h : ℝ) (hq₀ : 0 < q₀) (hq : q₀ ≤ q) (hh : 0 ≤ h) :
    ((gaussianReal μ 1).prod ν).real
      {z | x ≤ q*z.1^2+B z.2*z.1+C z.2 ∧ q*z.1^2+B z.2*z.1+C z.2 ≤ x+h} ≤
      2*Real.sqrt (h/q₀)*upperDensity := by
  let S : Set (ℝ × E) :=
    {z | x ≤ q*z.1^2+B z.2*z.1+C z.2 ∧ q*z.1^2+B z.2*z.1+C z.2 ≤ x+h}
  have hS : MeasurableSet S := by dsimp [S]; measurability
  let f := S.indicator (fun _ ↦ (1 : ℝ))
  have hf : Integrable f ((gaussianReal μ 1).prod ν) := (integrable_const 1).indicator hS
  have hi y : (∫ z, f (z,y) ∂gaussianReal μ 1) ≤ 2*Real.sqrt (h/q₀)*upperDensity := by
    have he : (∫ z, f (z,y) ∂gaussianReal μ 1)=
        (gaussianReal μ 1).real {z | x ≤ q*z^2+B y*z+C y ∧ q*z^2+B y*z+C y ≤ x+h} := by
      change (∫ z, ({z : ℝ | x ≤ q*z^2+B y*z+C y ∧ q*z^2+B y*z+C y ≤ x+h}).indicator 1 z
        ∂gaussianReal μ 1)=_
      exact integral_indicator_one (by measurability)
    rw [he]
    exact quadratic_lower_bound μ q (B y) (C y) x h q₀ hq₀ hq hh
  change ((gaussianReal μ 1).prod ν).real S ≤ _
  rw [← integral_indicator_one hS]
  change (∫ z, f z ∂(gaussianReal μ 1).prod ν) ≤ _
  rw [integral_prod_symm f hf]
  have hb := integral_mono hf.integral_prod_right (integrable_const (2*Real.sqrt (h/q₀)*upperDensity)) hi
  simpa only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using hb

end GaussianQuadraticConditioning
end ResidualProcesses
