import ResidualProcesses.ScaleRankLaw

/-! Consistency of the minimum-p rule when one statistic detects the
alternative. All the other columns and rows may have ties. -/
open Finset
namespace P0.MinimumRankPower
open ResidualProcesses DataDrivenRanks FiniteRankCalibration ScaleRankStability
variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]

theorem count (T : I → J → ℝ) (obs : I) (j₀ : J)
    (h : ∀ i, i≠obs → T i j₀<T obs j₀) :
    rank (scaleScore T) obs ≤ Fintype.card J := by
  classical
  have eq : univ.filter (fun i ↦ -T i j₀ ≤ -T obs j₀)={obs} := by
    ext i; simp only [mem_filter,mem_univ,true_and,neg_le_neg_iff,mem_singleton]
    exact ⟨fun hi ↦ by_contra fun ne ↦ (h i ne).not_ge hi,fun e ↦ e ▸ le_rfl⟩
  have hr : rank (fun i ↦ -T i j₀) obs=1 := by simp only [rank,eq,card_singleton]
  have low : scaleScore T obs ≤ 1 := (inf'_le _ (mem_univ j₀)).trans (by exact_mod_cast hr.le)
  let S := fun j ↦ lowRanks (fun i ↦ -T i j) 1
  have sub : univ.filter (fun i ↦ scaleScore T i ≤ scaleScore T obs) ⊆ univ.biUnion S := by
    intro i hi
    obtain ⟨j,hj,he⟩ := exists_mem_eq_inf' univ_nonempty (fun j ↦ (rank (fun i ↦ -T i j) i : ℝ))
    have val : (rank (fun i ↦ -T i j) i : ℝ) ≤ 1 := by
      rw [← he]; exact (mem_filter.mp hi).2.trans low
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,by exact_mod_cast val⟩⟩
  apply (card_le_card sub).trans (card_biUnion_le.trans ?_)
  simpa using sum_le_sum (s:=univ) (fun j _ ↦ card_lowRanks_le (fun i ↦ -T i j) 1)

theorem pvalue (B : ℕ) (t : J → ℝ) (v : Fin B → J → ℝ) (j : J)
    (h : ∀ b, v b j < t j) :
    ScaleRankLaw.pvalue B (t,v) ≤ (Fintype.card J : ℝ)/(B+1 : ℕ) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast count (array B t v) 0 j (fun i hi ↦ by
    refine Fin.cases (fun h₀ ↦ False.elim (h₀ rfl)) (fun b _ ↦ h b) i hi)

end P0.MinimumRankPower
