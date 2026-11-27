import ResidualProcesses.BoundedConditionalProbability

/-! Bounded conditional calibration intervals pass to unconditional
probabilities even when ties prevent an exact fixed-B target. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace ConditionalIntervalIntegration

/-- Explicit integration of a conditional probability interval. -/
theorem mean_interval_bound {E : Type*} [MeasurableSpace E]
    (P : Measure E) [IsProbabilityMeasure P] (f : E → ℝ) (hf : Measurable f)
    (hf01 : ∀ e, 0 ≤ f e ∧ f e ≤ 1) (l u r : ℝ) (hl : l ≤ 1) (hu : 0 ≤ u) (hr : 0 ≤ r) :
    l-r-P.real {e | f e < l-r ∨ u+r < f e} ≤ ∫ e, f e ∂P ∧
    (∫ e, f e ∂P) ≤ u+r+P.real {e | f e < l-r ∨ u+r < f e} := by
  let S := {e | f e < l-r ∨ u+r < f e}
  have hS : MeasurableSet S := by dsimp [S]; measurability
  have hfi := BoundedConditionalProbability.probability_integrable P f hf hf01
  have hii : Integrable (S.indicator (fun _ ↦ (1 : ℝ))) P := (integrable_const 1).indicator hS
  have hie : (∫ e, S.indicator (fun _ ↦ (1 : ℝ)) e ∂P)=P.real S := integral_indicator_one hS
  have hlo : ∀ e, l-r-S.indicator (fun _ ↦ (1 : ℝ)) e ≤ f e := by
    intro e
    by_cases he : e ∈ S
    · rw [Set.indicator_of_mem he]
      linarith [(hf01 e).1]
    · rw [Set.indicator_of_notMem he,sub_zero]
      exact le_of_not_gt (fun h ↦ he (Or.inl h))
  have hhi : ∀ e, f e ≤ u+r+S.indicator (fun _ ↦ (1 : ℝ)) e := by
    intro e
    by_cases he : e ∈ S
    · rw [Set.indicator_of_mem he]
      linarith [(hf01 e).2]
    · rw [Set.indicator_of_notMem he,add_zero]
      exact le_of_not_gt (fun h ↦ he (Or.inr h))
  have h1 := integral_mono ((integrable_const (l-r)).sub hii) hfi hlo
  have h2 := integral_mono hfi ((integrable_const (u+r)).add hii) hhi
  simp only [Pi.sub_apply,Pi.add_apply] at h1 h2
  rw [integral_sub (integrable_const (l-r)) hii,hie] at h1
  rw [integral_add (integrable_const (u+r)) hii,hie] at h2
  simpa only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using And.intro h1 h2

/-- Outer-probability conditional intervals give deterministic asymptotic
intervals for the average, with changing sampling laws. -/
theorem conditional_interval {E : Type*} [MeasurableSpace E]
    (P : ℕ → Measure E) [∀ n, IsProbabilityMeasure (P n)]
    (f : ℕ → E → ℝ) (hf : ∀ n, Measurable (f n))
    (hf01 : ∀ n e, 0 ≤ f n e ∧ f n e ≤ 1) (l u : ℝ) (hl : l ≤ 1) (hu : 0 ≤ u)
    (hc : ∀ r : ℝ, 0 < r → Tendsto (fun n ↦ P n {e | f n e < l-r ∨ u+r < f n e}) atTop (𝓝 0)) :
    ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
      l-r ≤ ∫ e, f n e ∂P n ∧ (∫ e, f n e ∂P n) ≤ u+r := by
  intro r hr
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hc (r/2) (by positivity))
  have hs : Tendsto (fun n ↦ (P n).real {e | f n e < l-r/2 ∨ u+r/2 < f n e}) atTop (𝓝 0) := by
    simpa only [Measure.real,ENNReal.toReal_zero,Function.comp_def] using ht
  filter_upwards [hs.eventually (gt_mem_nhds (by positivity : (0 : ℝ)<r/2))] with n hn
  have hb := mean_interval_bound (P n) (f n) (hf n) (hf01 n) l u (r/2) hl hu (by positivity)
  exact ⟨by linarith [hb.1],by linarith [hb.2]⟩

end ConditionalIntervalIntegration
end ResidualProcesses
