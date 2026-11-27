import ResidualProcesses.WeakRankCalibration

open MeasureTheory ProbabilityTheory
namespace P0.RankExample
open ResidualProcesses DataDrivenRanks FiniteRankCalibration ScaleRankStability

/-- Five columns and 999 reference draws at five percent, allowing arbitrary
dependence between columns of an exchangeable array. -/
theorem five_scales (μ : Measure (Fin 1000 → Fin 5 → ℝ)) [IsProbabilityMeasure μ]
    (hex : ∀ σ : Equiv.Perm (Fin 1000), μ.map (fun V ↦ V ∘ σ) = μ)
    (ties : ∀ᵐ V ∂μ, ∀ j, Function.Injective (fun b ↦ V b j)) :
    let p := μ.real {V | (rank (scaleScore V) 0 : ℝ)/1000 ≤ 0.05}
    0.046 ≤ p ∧ p ≤ 0.050 := by
  have h := WeakRankCalibration.minp_exchangeable 999 μ hex (α:=0.05) (by norm_num) (by norm_num)
  have lo := h.2 ties
  have hi := h.1
  have hf : ⌊(0.05:ℝ)*((999+1:ℕ):ℝ)⌋₊ = 50 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  rw [hf,Fintype.card_fin] at lo
  rw [hf] at hi
  exact ⟨(le_of_eq (by norm_num)).trans lo, hi.trans (le_of_eq (by norm_num))⟩
end P0.RankExample
