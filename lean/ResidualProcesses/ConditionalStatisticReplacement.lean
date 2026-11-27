import ResidualProcesses.StatisticReplacement

/-! Uniform conditional cdf replacement for a changing family of laws.
The assumptions concern a coupled error and reference interval probabilities;
no cdf closeness or limiting Gaussian law is assumed. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace ConditionalStatisticReplacement

/-- Conditional coupling and conditional uniform anti-concentration imply
uniform cdf approximation in outer probability, also for changing dimensions. -/
theorem uniform_cdf_replacement {E : Type*} [MeasurableSpace E]
    (P : ℕ → Measure E) [∀ n, IsProbabilityMeasure (P n)]
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
    (Q : (n : ℕ) → E → Measure (Ω n)) [∀ n e, IsProbabilityMeasure (Q n e)]
    (X Y : (n : ℕ) → E → Ω n → ℝ)
    (herr : ∀ r γ : ℝ, 0 < r → 0 < γ →
      Tendsto (fun n ↦ P n {e | γ < (Q n e).real {z | r < |X n e z-Y n e z|}}) atTop (𝓝 0))
    (hac : ∀ η γ : ℝ, 0 < η → 0 < γ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
      P n {e | ∃ x : ℝ, η ≤ (Q n e).real {z | |Y n e z-x| ≤ r}}<ENNReal.ofReal γ) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {e | ∃ x : ℝ,
      ε < |(Q n e).real {z | X n e z ≤ x}-(Q n e).real {z | Y n e z ≤ x}|}) atTop (𝓝 0) := by
  intro ε hε
  apply ENNReal.tendsto_nhds_zero.mpr
  intro b hb
  by_cases hbtop : b=∞
  · simp [hbtop]
  have hb0 : 0 < b.toReal := ENNReal.toReal_pos hb.ne' hbtop
  obtain ⟨r,hr,hband⟩ := hac (ε/2) (b.toReal/2) (by positivity) (by positivity)
  have he := (herr r (ε/2) hr (by positivity)).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ≥0∞)<ENNReal.ofReal (b.toReal/2)))
  filter_upwards [hband,he] with n hn he
  have hsub : {e | ∃ x : ℝ,
      ε < |(Q n e).real {z | X n e z ≤ x}-(Q n e).real {z | Y n e z ≤ x}|} ⊆
      {e | ε/2 < (Q n e).real {z | r < |X n e z-Y n e z|}} ∪
      {e | ∃ x : ℝ, ε/2 ≤ (Q n e).real {z | |Y n e z-x| ≤ r}} := by
    rintro e ⟨x,hx⟩
    by_contra hh
    have h1 : (Q n e).real {z | r < |X n e z-Y n e z|} ≤ ε/2 :=
      le_of_not_gt (fun h ↦ hh (Or.inl h))
    have h2 : (Q n e).real {z | |Y n e z-x| ≤ r}<ε/2 :=
      lt_of_not_ge (fun h ↦ hh (Or.inr ⟨x,h⟩))
    have hh := StatisticReplacement.cdf_coupling_bound (Q n e) (X n e) (Y n e) x r
    linarith
  have hbound := (measure_mono (μ := P n) hsub).trans (measure_union_le _ _)
  have hsum : ENNReal.ofReal (b.toReal/2)+ENNReal.ofReal (b.toReal/2)=b := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    simpa only [add_halves] using ENNReal.ofReal_toReal hbtop
  exact hbound.trans ((add_le_add he.le hn.le).trans hsum.le)

end ConditionalStatisticReplacement
end ResidualProcesses
