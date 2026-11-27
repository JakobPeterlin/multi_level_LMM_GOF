import ResidualProcesses.PValues
import ResidualProcesses.StatisticReplacement

/-! Uniform cdf comparison controls rejection with any independent random
cutoff. In particular the bound has no bootstrap-size factor. -/

open MeasureTheory ProbabilityTheory

namespace ResidualProcesses
namespace ThresholdIntegration

/-- Disintegration of a strict cutoff event into the upper tail of the
primary law. Reference ties are retained by using the closed primary cdf. -/
theorem threshold_probability {E : Type*} [MeasurableSpace E]
    (ρ : Measure ℝ) (ν : Measure E) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (T : E → ℝ) (hT : Measurable T) :
    (ρ.prod ν).real {z | T z.2 < z.1}=
      ∫ e, (1-ρ.real {x | x ≤ T e}) ∂ν := by
  let S := {z : ℝ × E | T z.2 < z.1}
  have hS : MeasurableSet S := measurableSet_lt (hT.comp measurable_snd) measurable_fst
  let f := S.indicator (fun _ ↦ (1 : ℝ))
  have hf : Integrable f (ρ.prod ν) := (integrable_const 1).indicator hS
  change (ρ.prod ν).real S=_
  rw [← integral_indicator_one hS]
  change (∫ z, f z ∂ρ.prod ν)=_
  rw [integral_prod_symm f hf]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro e
  have he : (∫ x, f (x,e) ∂ρ)=ρ.real {x | T e < x} :=
    by
      change (∫ x, ({x | T e < x}).indicator 1 x ∂ρ)=_
      exact integral_indicator_one (measurableSet_lt measurable_const measurable_id)
  change (∫ x, f (x,e) ∂ρ)=1-ρ.real {x | x ≤ T e}
  rw [he]
  have hc : {x | T e < x}={x | x ≤ T e}ᶜ := by ext x; simp
  rw [hc]
  simpa using (measureReal_compl (μ := ρ) (s := {x | x ≤ T e}) (by measurability))

/-- Difference of rejection probabilities for arbitrary independent cutoffs
is bounded by the uniform cdf discrepancy, irrespective of the cutoff law. -/
theorem threshold_replacement_bound {E : Type*} [MeasurableSpace E]
    (μ ρ : Measure ℝ) (ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (T : E → ℝ) (hT : Measurable T) (d : ℝ)
    (hbound : ∀ x, |μ.real {y | y ≤ x}-ρ.real {y | y ≤ x}| ≤ d) :
    |(μ.prod ν).real {z | T z.2 < z.1}-(ρ.prod ν).real {z | T z.2 < z.1}| ≤ d := by
  have hint (Q : Measure ℝ) [IsProbabilityMeasure Q] :
      Integrable (fun e ↦ 1-Q.real {x | x ≤ T e}) ν := by
    have hm : Measurable (fun e ↦ Q.real {x | x ≤ T e}) := (PValues.cdfReal_mono Q).measurable.comp hT
    apply (integrable_const (1 : ℝ)).mono' (measurable_const.sub hm).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro e
    have h0 : 0 ≤ Q.real {x | x ≤ T e} := measureReal_nonneg
    have h1 : Q.real {x | x ≤ T e} ≤ 1 := measureReal_le_one
    change ‖1-Q.real {x | x ≤ T e}‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    linarith
  rw [threshold_probability μ ν T hT,threshold_probability ρ ν T hT,
    ← integral_sub (hint μ) (hint ρ)]
  calc
    _ ≤ ∫ e, |(1-μ.real {x | x ≤ T e})-(1-ρ.real {x | x ≤ T e})| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ _ : E, d ∂ν := by
      apply integral_mono ((hint μ).sub (hint ρ)).abs (integrable_const d)
      intro e
      have he : (1-μ.real {x | x ≤ T e})-(1-ρ.real {x | x ≤ T e})=
          -(μ.real {x | x ≤ T e}-ρ.real {x | x ≤ T e}) := by ring
      change |(1-μ.real {x | x ≤ T e})-(1-ρ.real {x | x ≤ T e})| ≤ d
      rw [he,abs_neg]
      exact hbound (T e)
    _ = d := by simp

end ThresholdIntegration
end ResidualProcesses
