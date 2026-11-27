import ResidualProcesses.ProjectedStatisticKernel

/-! Matching positive grid variance supplies actual reference atomlessness.
Random-grid nondegeneracy controls the probability of exceptional kernels. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace ProjectedKernelAtoms

open ProjectedStatisticKernel

/-- A nondegenerate fitted reference statistic kernel is atomless. This
follows from the proved uniform interval bound, including singular designs. -/
theorem kernel_atomless {E κ : Type*} [MeasurableSpace E] [Fintype κ] [DecidableEq κ]
    (n : ℕ) (hn : 0 < n) (useCvM : Bool)
    (G : E → Matrix (Fin n) κ ℝ) (hG : Measurable G)
    (w : E → Fin n → Fin n → ℝ) (hw : Measurable w)
    (hw01 : ∀ e t i, 0 ≤ w e t i ∧ w e t i ≤ 1)
    (ho : ∀ e s t, (∀ i, w e s i ≤ w e t i) ∨ (∀ i, w e t i ≤ w e s i))
    (e : E) (δ : ℝ) (hδ : 0 < δ) (hPN : Nondegenerate useCvM (G e) (w e) δ) :
    NullSingletonClass (statisticKernel useCvM G hG w hw e) := by
  constructor
  intro x
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  apply le_antisymm _ measureReal_nonneg
  apply le_of_forall_pos_le_add
  intro η hη
  obtain ⟨r,hr,hb⟩ := uniform_kernel_bound useCvM δ η hδ hη
  have hsub : ({x} : Set ℝ) ⊆ {y | |y-x| ≤ r} := by
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst y
    simpa using hr.le
  have hh := measureReal_mono (μ := statisticKernel useCvM G hG w hw e) hsub (measure_ne_top _ _)
  simpa only [zero_add] using (hh.trans (hb n hn G hG w hw hw01 ho e hPN x).le)

/-- Actual (PN) implies that the exceptional non-atomless kernels vanish
in outer probability. No almost-sure nondegeneracy is inserted. -/
theorem atom_exception_vanishes {E : Type*} [MeasurableSpace E]
    (P : ℕ → Measure E) [∀ k, IsProbabilityMeasure (P k)]
    (N : ℕ → ℕ) (hN : ∀ k, 0 < N k) (useCvM : Bool)
    (κ : ℕ → Type*) [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    (G : (k : ℕ) → E → Matrix (Fin (N k)) (κ k) ℝ) (hG : ∀ k, Measurable (G k))
    (w : (k : ℕ) → E → Fin (N k) → Fin (N k) → ℝ) (hw : ∀ k, Measurable (w k))
    (hw01 : ∀ k e t i, 0 ≤ w k e t i ∧ w k e t i ≤ 1)
    (ho : ∀ k e s t, (∀ i, w k e s i ≤ w k e t i) ∨ (∀ i, w k e t i ≤ w k e s i))
    (hPN : ∀ γ : ℝ, 0 < γ → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop,
      P k {e | ¬Nondegenerate useCvM (G k e) (w k e) δ}<ENNReal.ofReal γ) :
    Tendsto (fun k ↦ P k {e | ¬NullSingletonClass
      (statisticKernel useCvM (G k) (hG k) (w k) (hw k) e)}) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro b hb
  by_cases htop : b=∞
  · simp [htop]
  have hreal : 0 < b.toReal := ENNReal.toReal_pos hb.ne' htop
  obtain ⟨δ,hδ,hgood⟩ := hPN b.toReal hreal
  filter_upwards [hgood] with k hk
  have hs : {e | ¬NullSingletonClass (statisticKernel useCvM (G k) (hG k) (w k) (hw k) e)} ⊆
      {e | ¬Nondegenerate useCvM (G k e) (w k e) δ} := by
    intro e he hg
    exact he (kernel_atomless (N k) (hN k) useCvM (G k) (hG k) (w k) (hw k) (hw01 k) (ho k) e δ hδ hg)
  have hle := (measure_mono (μ := P k) hs).trans hk.le
  simpa only [ENNReal.ofReal_toReal htop] using hle

end ProjectedKernelAtoms
end ResidualProcesses
