import ResidualProcesses.CDFProbability

/-! Measurable supremum errors for random monotone functions. This
includes cdfs formed from fitted data-dependent orderings. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace UniformCDFError

noncomputable def error (F G : ℝ → ℝ) : ℝ := ⨆ t, |F t-G t|

theorem error_bounded (F G : ℝ → ℝ)
    (hF : ∀ t, 0 ≤ F t ∧ F t ≤ 1) (hG : ∀ t, 0 ≤ G t ∧ G t ≤ 1) :
    BddAbove (Set.range fun t ↦ |F t-G t|) := by
  refine ⟨1,?_⟩
  rintro _ ⟨t,rfl⟩
  exact abs_le.2 ⟨by linarith [(hF t).1,(hG t).2],by linarith [(hF t).2,(hG t).1]⟩

theorem error_bounds (F G : ℝ → ℝ)
    (hF : ∀ t, 0 ≤ F t ∧ F t ≤ 1) (hG : ∀ t, 0 ≤ G t ∧ G t ≤ 1) :
    0 ≤ error F G ∧ ∀ t, |F t-G t| ≤ error F G := by
  have hh := fun t ↦ le_ciSup (error_bounded F G hF hG) t
  exact ⟨(abs_nonneg _).trans (hh 0),hh⟩

theorem error_measurable {E : Type*} [MeasurableSpace E]
    (F : E → ℝ → ℝ) (G : ℝ → ℝ)
    (hF : ∀ e, Monotone (F e)) (hmF : ∀ t, Measurable (fun e ↦ F e t))
    (hcG : Continuous G) (hbF : ∀ e t, 0 ≤ F e t ∧ F e t ≤ 1)
    (hbG : ∀ t, 0 ≤ G t ∧ G t ≤ 1) : Measurable (fun e ↦ error (F e) G) := by
  apply measurable_of_Ioi
  intro δ
  change MeasurableSet {e | δ < error (F e) G}
  have heq (e : E) : δ < error (F e) G ↔ ∃ q : ℚ, δ < |F e q-G q| := by
    rw [error,lt_ciSup_iff (error_bounded (F e) G (hbF e) hbG)]
    exact CDFProbability.exists_error_iff_rational (F e) G (hF e) hcG δ
  simp_rw [heq]
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion (fun q ↦ measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((hmF q).sub_const (G q))))

theorem error_tendsto (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ)
    (hbF : ∀ n t, 0 ≤ F n t ∧ F n t ≤ 1) (hbG : ∀ t, 0 ≤ G t ∧ G t ≤ 1)
    (hlim : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t, |F n t-G t| < ε) :
    Tendsto (fun n ↦ error (F n) G) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  apply eventually_atTop.1
  filter_upwards [hlim (ε/2) (by positivity)] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (error_bounds _ _ (hbF n) hbG).1]
  have hh : error (F n) G ≤ ε/2 := ciSup_le (fun t ↦ (hn t).le)
  linarith

/-- The threshold map is right-continuous, including at its jump. -/
theorem threshold_right_limit (u t : ℝ) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 t)) (hrt : ∀ n, t ≤ r n) :
    Tendsto (fun n ↦ threshold u (r n)) atTop (𝓝 (threshold u t)) := by
  by_cases hut : u ≤ t
  · have heq (n : ℕ) : threshold u (r n) = 1 := ite_eq_left (hut.trans (hrt n))
    rw [show threshold u t = 1 from ite_eq_left hut]
    exact (tendsto_const_nhds (x := (1:ℝ))).congr'
      (Eventually.of_forall (fun n ↦ (heq n).symm))
  · have he : ∀ᶠ n in atTop, r n < u := (tendsto_order.1 hr).2 u (lt_of_not_ge hut)
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with n hn
    simp [threshold,hut,not_le.mpr hn]

/-- Right-continuity is sufficient for an uncountable exceedance event
to have a rational witness. No monotonicity of the error is required. -/
theorem right_limit_event_measurable {E : Type*} [MeasurableSpace E]
    (f : E → ℝ → ℝ) (hf : ∀ t, Measurable (fun e ↦ f e t))
    (hr : ∀ e t (r : ℕ → ℝ), Tendsto r atTop (𝓝 t) → (∀ n, t ≤ r n) →
      Tendsto (fun n ↦ f e (r n)) atTop (𝓝 (f e t))) (δ : ℝ) :
    MeasurableSet {e | ∃ t, δ < f e t} := by
  have heq (e : E) : (∃ t, δ < f e t) ↔ ∃ q : ℚ, δ < f e q := by
    constructor
    · rintro ⟨t,ht⟩
      have hrat : Monotone (fun q : ℚ ↦ (q:ℝ)) := by
        intro x y hxy
        change (x:ℝ) ≤ (y:ℝ)
        exact_mod_cast hxy
      obtain ⟨r,_,hrt,hconv⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto hrat t
      have hh := (tendsto_order.1 (hr e t (fun n ↦ (r n:ℝ)) hconv
        (fun n ↦ (hrt n).le))).1 δ ht
      obtain ⟨n,hn⟩ := hh.exists
      exact ⟨r n,hn⟩
    · rintro ⟨q,hq⟩
      exact ⟨q,hq⟩
  simp_rw [heq]
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion (fun q ↦ measurableSet_lt measurable_const (hf q))

end UniformCDFError
end ResidualProcesses
