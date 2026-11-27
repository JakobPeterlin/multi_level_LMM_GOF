import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! Gluing two real functions at a point preserves their derivative
when both values and derivatives agree there. This verifies the joins
in the paper's concrete compact-transition smoothing function. -/

open Filter Topology

namespace ResidualProcesses
namespace SmoothSplice

noncomputable def splice (a : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ := if x ≤ a then f x else g x

theorem splice_continuous (a : ℝ) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (heq : f a = g a) : Continuous (splice a f g) := by
  apply continuous_if_le continuous_id continuous_const hf.continuousOn hg.continuousOn
  intro x hx
  change x = a at hx
  simpa only [hx] using heq

theorem splice_hasDerivAt (a : ℝ) (f g df dg : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (df x) x) (hg : ∀ x, HasDerivAt g (dg x) x)
    (heq : f a = g a) (hdeq : df a = dg a) (x : ℝ) :
    HasDerivAt (splice a f g) (splice a df dg x) x := by
  rcases lt_trichotomy x a with hxa|hEq|hax
  · rw [splice,ite_eq_left hxa.le]
    apply (hf x).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hxa] with y hy
    simp [splice,hy.le]
  · subst x
    have hl : HasDerivWithinAt (splice a f g) (df a) (Set.Iic a) a :=
      (hf a).hasDerivWithinAt.congr_of_mem
        (fun y hy ↦ by simp only [splice,if_pos (show y ≤ a from hy)]) (by simp)
    have hr : HasDerivWithinAt (splice a f g) (df a) (Set.Ici a) a := by
      rw [hdeq]
      apply (hg a).hasDerivWithinAt.congr_of_mem _ (by simp)
      intro y hy
      by_cases hya : y ≤ a
      · have hyEq : y = a := le_antisymm hya hy
        subst y
        simp [splice,heq]
      · simp [splice,hya]
    have hh := hl.union hr
    simpa only [Set.Iic_union_Ici,hasDerivWithinAt_univ,splice,le_refl,ite_true] using hh
  · rw [splice,ite_eq_right (not_le.mpr hax)]
    apply (hg x).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hax] with y hy
    simp [splice,not_le.mpr hy]

theorem contDiff_two_of_derivatives (f df ddf : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (df x) x) (hdf : ∀ x, HasDerivAt df (ddf x) x)
    (hc : Continuous ddf) : ContDiff ℝ 2 f := by
  have hd : deriv f = df := funext (fun x ↦ (hf x).deriv)
  have hdd : deriv df = ddf := funext (fun x ↦ (hdf x).deriv)
  rw [show (2 : WithTop ℕ∞) = 1+1 from rfl,contDiff_succ_iff_deriv,hd]
  refine ⟨fun x ↦ (hf x).differentiableAt,by norm_num,?_⟩
  rw [contDiff_one_iff_deriv,hdd]
  exact ⟨fun x ↦ (hdf x).differentiableAt,hc⟩

end SmoothSplice
end ResidualProcesses
