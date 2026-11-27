import ResidualProcesses.SingleRankReplacement

/-! Conditional probability limits transfer to unconditional rejection
probabilities even when the conditioning law changes with sample size. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace BoundedConditionalProbability

/-- A probability-valued measurable function is integrable under a
probability measure, and its deviations from another probability are bounded. -/
theorem probability_integrable {E : Type*} [MeasurableSpace E]
    (P : Measure E) [IsProbabilityMeasure P] (f : E → ℝ) (hf : Measurable f)
    (hf01 : ∀ e, 0 ≤ f e ∧ f e ≤ 1) : Integrable f P := by
  apply (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
  exact Eventually.of_forall (fun e ↦ by simpa only [Real.norm_eq_abs,abs_of_nonneg (hf01 e).1] using (hf01 e).2)

/-- Explicit bounded-error integration; no common probability space or
almost-sure convergence is required for its asymptotic use. -/
theorem mean_error_bound {E : Type*} [MeasurableSpace E]
    (P : Measure E) [IsProbabilityMeasure P] (f : E → ℝ) (hf : Measurable f)
    (hf01 : ∀ e, 0 ≤ f e ∧ f e ≤ 1) (q r : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) (hr : 0 ≤ r) :
    |(∫ e, f e ∂P)-q| ≤ r+P.real {e | r < |f e-q|} := by
  let S := {e | r < |f e-q|}
  have hS : MeasurableSet S := by dsimp [S]; measurability
  have hint := probability_integrable P f hf hf01
  have hconst : (∫ _ : E, q ∂P)=q := by simp
  have hind : (∫ e, S.indicator (fun _ ↦ (1 : ℝ)) e ∂P)=P.real S := integral_indicator_one hS
  calc
    _ = |∫ e, f e-q ∂P| := by rw [integral_sub hint (integrable_const q),hconst]
    _ ≤ ∫ e, |f e-q| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ e, r+S.indicator (fun _ ↦ (1 : ℝ)) e ∂P := by
      apply integral_mono (hint.sub (integrable_const q)).abs
        ((integrable_const r).add ((integrable_const 1).indicator hS))
      intro e
      change |f e-q| ≤ r+S.indicator (fun _ ↦ (1 : ℝ)) e
      by_cases he : e ∈ S
      · rw [Set.indicator_of_mem he]
        have h := hf01 e
        have hb : |f e-q| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
        linarith
      · rw [Set.indicator_of_notMem he,add_zero]
        exact le_of_not_gt he
    _ = _ := by
      rw [integral_add (integrable_const r) ((integrable_const 1).indicator hS),hind]
      simp [S]

/-- Bounded conditional calibration in probability implies convergence of
the actual averaged rejection probability, with a changing reference target. -/
theorem conditional_to_unconditional {E : Type*} [MeasurableSpace E]
    (P : ℕ → Measure E) [∀ n, IsProbabilityMeasure (P n)]
    (f : ℕ → E → ℝ) (hf : ∀ n, Measurable (f n))
    (hf01 : ∀ n e, 0 ≤ f n e ∧ f n e ≤ 1) (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n ∧ q n ≤ 1)
    (hprob : ∀ r : ℝ, 0 < r → Tendsto (fun n ↦ P n {e | r < |f n e-q n|}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (∫ e, f n e ∂P n)-q n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro a ha
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hprob (a/2) (by positivity))
  have hs : Tendsto (fun n ↦ (P n).real {e | a/2 < |f n e-q n|}) atTop (𝓝 0) := by
    change Tendsto (fun n ↦ ((P n) {e | a/2 < |f n e-q n|}).toReal) atTop (𝓝 (ENNReal.toReal 0)) at ht
    simpa only [Measure.real,ENNReal.toReal_zero] using ht
  filter_upwards [hs.eventually (gt_mem_nhds (by positivity : (0 : ℝ)<a/2))] with n hn
  rw [Real.dist_eq,sub_zero]
  have hb := mean_error_bound (P n) (f n) (hf n) (hf01 n) (q n) (a/2) (hq n) (by positivity)
  linarith

end BoundedConditionalProbability
end ResidualProcesses
