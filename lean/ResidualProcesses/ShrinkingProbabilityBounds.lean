import ResidualProcesses.StochasticBounds
import Mathlib.Data.Nat.Find

/-! Convergence in probability supplies deterministic shrinking error
thresholds. No rate, moment bound, or estimator regularity is assumed. -/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace ShrinkingProbabilityBounds

theorem exists_shrinking_threshold {Ω E : Type*} [MeasurableSpace Ω] [Norm E]
    (P : ℕ → Measure Ω) (X : ℕ → Ω → E) (hX : StochasticBounds.Small P X) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ Antitone a ∧ Tendsto a atTop (𝓝 0) ∧
      Tendsto (fun n ↦ P n {ω | a n < ‖X n ω‖}) atTop (𝓝 0) := by
  classical
  let ε (k : ℕ) : ℝ := 1/((k:ℝ)+1)
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hex (k : ℕ) : ∃ N, ∀ n ≥ N,
      P n {ω | ε k < ‖X n ω‖} < ENNReal.ofReal (ε k) :=
    eventually_atTop.mp ((hX (ε k) (hε k)).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr (hε k))))
  choose N hN using hex
  let k (n : ℕ) := Nat.findGreatest (fun j ↦ N j ≤ n) n
  have hkmono : Monotone k := fun n m hnm ↦
    Nat.findGreatest_mono (fun _ h ↦ h.trans hnm) hnm
  have hkinf : Tendsto k atTop atTop := by
    apply tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop (max j (N j))] with n hn
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  have hkn : ∀ᶠ n in atTop, N (k n) ≤ n := by
    filter_upwards [eventually_ge_atTop (N 0)] with n hn
    exact Nat.findGreatest_spec (P := fun j ↦ N j ≤ n) (Nat.zero_le n) hn
  have heps : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ha : Tendsto (fun n ↦ ε (k n)) atTop (𝓝 0) := heps.comp hkinf
  refine ⟨fun n ↦ ε (k n),fun n ↦ hε (k n),?_,ha,?_⟩
  · intro n m hnm
    dsimp only [ε]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right (hkmono hnm) 1
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp ha)
      (Eventually.of_forall (fun _ ↦ bot_le))
    filter_upwards [hkn] with n hn
    exact (hN (k n) n hn).le

theorem deterministic_small {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) :
    StochasticBounds.Small P (fun n _ ↦ a n) := by
  intro ε hε
  apply tendsto_const_nhds.congr'
  filter_upwards [(ha.norm).eventually (gt_mem_nhds (by simpa using hε))] with n hn
  have he : {ω : Ω | ε < ‖a n‖} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
    exact not_lt_of_ge hn.le
  simp only [he,measure_empty]

end ShrinkingProbabilityBounds
end ResidualProcesses
