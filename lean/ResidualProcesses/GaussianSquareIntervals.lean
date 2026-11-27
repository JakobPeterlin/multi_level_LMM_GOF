import ResidualProcesses.GaussianMaxSections

/-! Dimension-free scalar quadratic interval bounds used to condition a
Gaussian root-CvM norm on one nondegenerate coefficient direction. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ResidualProcesses
namespace GaussianSquareIntervals

open GaussianMaxSections

/-- The same density bound holds on every translated interval. -/
theorem normal_interval (μ l u : ℝ) (hlu : l ≤ u) :
    (gaussianReal μ 1).real (Set.Icc l u) ≤ (u-l)*upperDensity := by
  rw [Measure.real,gaussianReal_apply_eq_integral μ (by norm_num : (1 : ℝ≥0) ≠ 0)]
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun x ↦ gaussianPDFReal_nonneg μ 1 x))]
  have h := setIntegral_mono_on (integrable_gaussianPDFReal μ 1).integrableOn
    (show IntegrableOn (fun _ : ℝ ↦ upperDensity) (Set.Icc l u) from
      integrableOn_const (by simp [Real.volume_Icc])) measurableSet_Icc
    (fun t _ ↦ density_upper μ t)
  simpa only [setIntegral_const,Real.volume_real_Icc_of_le hlu,smul_eq_mul] using h

/-- Squaring cannot put excessive mass into a short interval, uniformly
in the Gaussian mean and the interval's location. -/
theorem squared_interval (μ a h : ℝ) (hh : 0 ≤ h) :
    (gaussianReal μ 1).real {x | a ≤ x^2 ∧ x^2 ≤ a+h} ≤ 2*Real.sqrt h*upperDensity := by
  have hroot : 0 ≤ Real.sqrt h := Real.sqrt_nonneg h
  have hsquare := Real.sq_sqrt hh
  by_cases ha : a ≤ 0
  · have hsub : {x : ℝ | a ≤ x^2 ∧ x^2 ≤ a+h} ⊆ Set.Icc (-Real.sqrt h) (Real.sqrt h) := by
      intro x hx
      change -Real.sqrt h ≤ x ∧ x ≤ Real.sqrt h
      change a ≤ x^2 ∧ x^2 ≤ a+h at hx
      constructor <;> nlinarith [hx.2]
    have hb := (measureReal_mono (μ := gaussianReal μ 1) hsub (measure_ne_top _ _)).trans (normal_interval μ (-Real.sqrt h) (Real.sqrt h) (by linarith))
    convert hb using 1 <;> ring
  · have ha0 : 0 ≤ a := (lt_of_not_ge ha).le
    have hau : 0 ≤ a+h := add_nonneg ha0 hh
    let L := Real.sqrt a
    let U := Real.sqrt (a+h)
    have hL : 0 ≤ L := Real.sqrt_nonneg _
    have hU : 0 ≤ U := Real.sqrt_nonneg _
    have hLU : L ≤ U := Real.sqrt_le_sqrt (by linarith)
    have hL2 : L^2=a := Real.sq_sqrt ha0
    have hU2 : U^2=a+h := Real.sq_sqrt hau
    have hwidth : U-L ≤ Real.sqrt h := by
      have hprod := mul_nonneg hL hroot
      nlinarith
    have hsub : {x : ℝ | a ≤ x^2 ∧ x^2 ≤ a+h} ⊆
        Set.Icc L U ∪ Set.Icc (-U) (-L) := by
      intro x hx
      change a ≤ x^2 ∧ x^2 ≤ a+h at hx
      by_cases hx0 : 0 ≤ x
      · apply Or.inl
        constructor <;> nlinarith [hx.1,hx.2]
      · apply Or.inr
        constructor <;> nlinarith [hx.1,hx.2]
    have hb := (measureReal_mono (μ := gaussianReal μ 1) hsub (measure_ne_top _ _)).trans (measureReal_union_le (μ := gaussianReal μ 1) _ _)
    have hp := normal_interval μ L U hLU
    have hn := normal_interval μ (-U) (-L) (by linarith)
    have hscale := mul_le_mul_of_nonneg_right hwidth upper_density_pos.le
    linarith

/-- A positive scalar quadratic has a uniform Gaussian interval bound,
including arbitrary linear and constant terms. -/
theorem quadratic_interval (μ q b c x h : ℝ) (hq : 0 < q) (hh : 0 ≤ h) :
    (gaussianReal μ 1).real {z | x ≤ q*z^2+b*z+c ∧ q*z^2+b*z+c ≤ x+h} ≤
      2*Real.sqrt (h/q)*upperDensity := by
  let β := b/(2*q)
  let d := c-b^2/(4*q)
  let A := (x-d)/q
  have he z : q*(z+β)^2+d=q*z^2+b*z+c := by
    dsimp [β,d]
    field_simp [hq.ne']
    ring
  have hA : q*A=x-d := by dsimp [A]; field_simp [hq.ne']
  have hH : q*(h/q)=h := by field_simp [hq.ne']
  have hsub : {z : ℝ | x ≤ q*z^2+b*z+c ∧ q*z^2+b*z+c ≤ x+h} ⊆
      {z | A ≤ (z+β)^2 ∧ (z+β)^2 ≤ A+h/q} := by
    intro z hz
    change x ≤ q*z^2+b*z+c ∧ q*z^2+b*z+c ≤ x+h at hz
    change A ≤ (z+β)^2 ∧ (z+β)^2 ≤ A+h/q
    constructor <;> nlinarith [he z]
  have hLaw : HasLaw (fun z : ℝ ↦ z+β) (gaussianReal (μ+β) 1) (gaussianReal μ 1) :=
    gaussianReal_add_const HasLaw.id β
  have hm : MeasurableSet {z : ℝ | A ≤ z^2 ∧ z^2 ≤ A+h/q} := by measurability
  have hp := hLaw.measureReal_eq hm
  exact (measureReal_mono (μ := gaussianReal μ 1) hsub (measure_ne_top _ _)).trans (hp.trans_le (squared_interval (μ+β) A (h/q) (div_nonneg hh hq.le)))

/-- The bound may use any positive lower bound on the quadratic coefficient. -/
theorem quadratic_lower_bound (μ q b c x h q₀ : ℝ) (hq₀ : 0 < q₀) (hq : q₀ ≤ q)
    (hh : 0 ≤ h) :
    (gaussianReal μ 1).real {z | x ≤ q*z^2+b*z+c ∧ q*z^2+b*z+c ≤ x+h} ≤
      2*Real.sqrt (h/q₀)*upperDensity := by
  apply (quadratic_interval μ q b c x h (hq₀.trans_le hq) hh).trans
  apply mul_le_mul_of_nonneg_right _ upper_density_pos.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hh hq₀ hq)

end GaussianSquareIntervals
end ResidualProcesses
