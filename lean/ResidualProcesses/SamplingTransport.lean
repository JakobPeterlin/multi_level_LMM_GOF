import ResidualProcesses.OuterWeakConvergence
import Mathlib.Probability.HasLaw

/-! Transport outer weak limits through measurable sampling maps.
No measurability of the empirical random paths in the nonseparable
supremum space is silently assumed. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace SamplingTransport

open OuterExpectation OuterWeakConvergence

theorem upper_integral_pullback_le
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {ν : Measure E} (φ : Ω → E) (hm : Measurable φ) (hφ : HasLaw φ ν P)
    (f : E → ℝ≥0∞) : upperIntegral P (fun ω ↦ f (φ ω)) ≤ upperIntegral ν f := by
  apply le_iInf
  intro g
  apply le_iInf
  intro hg
  apply le_iInf
  intro hfg
  calc
    _ ≤ ∫⁻ ω, g (φ ω) ∂P := upper_integral_le (hg.comp hm) (fun ω ↦ hfg (φ ω))
    _ = ∫⁻ e, g e ∂ν := hφ.lintegral_comp hg.aemeasurable

theorem upper_mean_pullback_le
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {ν : Measure E} [IsProbabilityMeasure ν]
    (φ : Ω → E) (hm : Measurable φ) (hφ : HasLaw φ ν P)
    (f : E → ℝ) (hf : ∀ e, f e ≤ 1) :
    upperMean P (fun ω ↦ f (φ ω)) ≤ upperMean ν f := by
  apply ENNReal.toReal_mono (ne_of_lt ((upper_integral_le_one ν f hf).trans_lt (by simp)))
  exact upper_integral_pullback_le φ hm hφ (fun e ↦ ENNReal.ofReal (f e))

theorem upper_integral_add_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f g : Ω → ℝ≥0∞) :
    upperIntegral P (fun ω ↦ f ω+g ω) ≤ upperIntegral P f+upperIntegral P g := by
  change _ ≤ (⨅ (h : Ω → ℝ≥0∞) (_ : Measurable h) (_ : ∀ ω, f ω ≤ h ω), ∫⁻ ω, h ω ∂P)+_
  simp_rw [ENNReal.iInf_add]
  apply le_iInf
  intro h
  apply le_iInf
  intro hh
  apply le_iInf
  intro hfh
  change _ ≤ _+(⨅ (k : Ω → ℝ≥0∞) (_ : Measurable k) (_ : ∀ ω, g ω ≤ k ω), ∫⁻ ω, k ω ∂P)
  simp_rw [ENNReal.add_iInf]
  apply le_iInf
  intro k
  apply le_iInf
  intro hk
  apply le_iInf
  intro hgk
  calc
    _ ≤ ∫⁻ ω, h ω+k ω ∂P := upper_integral_le (hh.add hk) (fun ω ↦ add_le_add (hfh ω) (hgk ω))
    _ = _ := lintegral_add_left hh _

/-- The upper and lower expectations enclose every unit-range
functional even when it is nonmeasurable. -/
theorem one_sub_upper_complement_le
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → ℝ) (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∀ ω, f ω ≤ 1) :
    1-upperMean P (fun ω ↦ 1-f ω) ≤ upperMean P f := by
  have heq (ω : Ω) : ENNReal.ofReal (f ω)+ENNReal.ofReal (1-f ω) = 1 := by
    rw [← ENNReal.ofReal_add (hf0 ω) (sub_nonneg.mpr (hf1 ω))]
    simp
  have h := upper_integral_add_le P (fun ω ↦ ENNReal.ofReal (f ω))
    (fun ω ↦ ENNReal.ofReal (1-f ω))
  simp_rw [heq,upper_integral_const] at h
  have hfne := ne_of_lt ((upper_integral_le_one P f hf1).trans_lt (by simp : (1:ℝ≥0∞) < ∞))
  have hgne := ne_of_lt ((upper_integral_le_one P (fun ω ↦ 1-f ω)
    (fun ω ↦ by linarith [hf0 ω])).trans_lt (by simp : (1:ℝ≥0∞) < ∞))
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfne,hgne⟩) h
  rw [ENNReal.toReal_one,ENNReal.toReal_add hfne hgne] at hr
  change 1 ≤ upperMean P f+upperMean P (fun ω ↦ 1-f ω) at hr
  linarith

/-- Weak convergence proved on a canonical sampling space also holds
on a source space having that sampling law. The two one-sided outer
expectation bounds suffice, without asserting an unjustified equality
of outer expectations under arbitrary pushforward maps. -/
theorem outer_weak_limit_pullback
    {Ω E Ω' S : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace Ω']
    [PseudoMetricSpace S]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (ν : ℕ → Measure E) [∀ n, IsProbabilityMeasure (ν n)]
    (P' : Measure Ω') [IsProbabilityMeasure P']
    (φ : ℕ → Ω → E) (hm : ∀ n, Measurable (φ n)) (hφ : ∀ n, HasLaw (φ n) (ν n) (P n))
    (X : ℕ → E → S) (Z : Ω' → S)
    (hZ : ∀ g : S → ℝ, Continuous g → Measurable (fun ω ↦ g (Z ω)))
    (hX : ∀ f : BoundedContinuousFunction S ℝ,
      Tendsto (fun n ↦ boundedUpperMean (ν n) (X n) f) atTop (𝓝 (∫ ω, f (Z ω) ∂P')))
    (f : BoundedContinuousFunction S ℝ) :
    Tendsto (fun n ↦ boundedUpperMean (P n) (fun ω ↦ X n (φ n ω)) f)
      atTop (𝓝 (∫ ω, f (Z ω) ∂P')) := by
  apply bounded_continuous_limit_of_lipschitz P P' (fun n ω ↦ X n (φ n ω)) Z hZ ?_ f
  intro g hg hg0 hg1
  have hunit (k : S → ℝ) (hk : Continuous k) (hk0 : ∀ x, 0 ≤ k x) (hk1 : ∀ x, k x ≤ 1) :
      Tendsto (fun n ↦ upperMean (ν n) (fun e ↦ k (X n e))) atTop
        (𝓝 (∫ ω, k (Z ω) ∂P')) := by
    let b := BoundedContinuousFunction.ofNormedAddCommGroup k hk 1 (fun x ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (hk0 x)]; exact hk1 x)
    have hb (x : S) : b x = k x := rfl
    have heq (n : ℕ) := bounded_upper_mean_valid_shift (ν n) (X n) b (M := 0)
      (fun e ↦ by change 0 ≤ k (X n e)+0; simpa using hk0 (X n e))
    simp only [hb,add_zero,sub_zero] at heq
    simpa only [heq,hb] using hX b
  have ht := hunit g hg.continuous hg0 hg1
  have htc := hunit (fun x ↦ 1-g x) (continuous_const.sub hg.continuous)
    (fun x ↦ sub_nonneg.mpr (hg1 x)) (fun x ↦ by linarith [hg0 x])
  have hint : Integrable (fun ω ↦ g (Z ω)) P' :=
    Integrable.of_bound (hZ g hg.continuous).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg (hg0 (Z ω))]; exact hg1 (Z ω))
  have heq : (∫ ω, 1-g (Z ω) ∂P') = 1-∫ ω, g (Z ω) ∂P' := by
    rw [integral_sub (integrable_const _) hint]
    simp
  rw [heq] at htc
  have hlo := (tendsto_const_nhds (x := (1:ℝ))).sub htc
  simp only [sub_sub_cancel] at hlo
  rw [upper_mean_eq_integral P' _ (hZ g hg.continuous) (fun ω ↦ hg0 (Z ω))]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo ht
  · intro n
    have hp := upper_mean_pullback_le (φ n) (hm n) (hφ n) (fun e ↦ 1-g (X n e))
      (fun e ↦ by linarith [hg0 (X n e)])
    exact (sub_le_sub_left hp 1).trans (one_sub_upper_complement_le (P n)
      (fun ω ↦ g (X n (φ n ω))) (fun ω ↦ hg0 _) (fun ω ↦ hg1 _))
  · intro n
    exact upper_mean_pullback_le (φ n) (hm n) (hφ n) (fun e ↦ g (X n e)) (fun e ↦ hg1 _)

end SamplingTransport
end ResidualProcesses
