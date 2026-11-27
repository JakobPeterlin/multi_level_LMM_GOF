import ResidualProcesses.QuantileMeasurability
import ResidualProcesses.FiniteRankCalibration

/-! The implemented plus-one rank rejection is a strict comparison with
one reference order statistic, including tied reference values. This exposes
a cdf comparison whose error need not grow with the number of reference rows. -/

open MeasureTheory ProbabilityTheory Finset

namespace ResidualProcesses
namespace RankThreshold

/-- Counting reference values above the primary value is equivalent to a
strict order-statistic cutoff. The formula retains ties exactly. -/
theorem count_cutoff {B : ℕ} (v : Fin B → ℝ) (x : ℝ) (k : ℕ)
    (hk : 0 < k) (hkB : k ≤ B) :
    1+(univ.filter (fun i ↦ x ≤ v i)).card ≤ k ↔
      v (Tuple.sort v ⟨B-k,by omega⟩)<x := by
  classical
  let j : Fin B := ⟨B-k,by omega⟩
  let f := fun i : Fin B ↦ v (Tuple.sort v i)
  have hc : (univ.filter (fun i ↦ x ≤ v i)).card=(univ.filter (fun i ↦ x ≤ f i)).card := by
    simpa only [Finset.card_filter] using (Equiv.sum_comp (Tuple.sort v) (fun i ↦ if x ≤ v i then (1 : ℕ) else 0)).symm
  rw [hc]
  constructor
  · intro h
    by_contra hx
    have hj : x ≤ f j := le_of_not_gt hx
    have hsub : Ici j ⊆ univ.filter (fun i ↦ x ≤ f i) := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,hj.trans (Tuple.monotone_sort v (mem_Ici.mp hi))⟩
    have hcard := card_le_card hsub
    have hcount : (Ici j).card=k := by
      rw [Fin.card_Ici]
      dsimp [j]
      omega
    rw [hcount] at hcard
    omega
  · intro hx
    have hsub : univ.filter (fun i ↦ x ≤ f i) ⊆ Ioi j := by
      intro i hi
      apply mem_Ioi.mpr
      by_contra hh
      have hi' : i ≤ j := le_of_not_gt hh
      have hle := (mem_filter.mp hi).2
      have hmono := Tuple.monotone_sort v hi'
      change f i ≤ f j at hmono
      change f j < x at hx
      linarith
    have hcard := card_le_card hsub
    rw [Fin.card_Ioi] at hcard
    dsimp [j] at hcard
    omega

end RankThreshold
end ResidualProcesses
