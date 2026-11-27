import ResidualProcesses.EmpiricalOrderQuantile

/-! Deterministic second-moment control of the implemented central range. -/

open Finset
open scoped BigOperators

namespace ResidualProcesses
namespace QuantileEnergy

open EmpiricalOrderQuantile

/-- A quantile with at least a*n indices on either side is controlled by
the empirical second moment, with no distributional assumptions. -/
theorem order_statistic_energy {n : ℕ} (v : Fin n → ℝ) (k : Fin n) (a : ℝ)
    (hlo : a*(n : ℝ) ≤ (k.val : ℝ)+1) (hhi : a*(n : ℝ) ≤ (n : ℝ)-(k.val : ℝ)) :
    a*(n : ℝ)*(v (Tuple.sort v k))^2 ≤ ∑ i, (v i)^2 := by
  let z := v (Tuple.sort v k)
  have hsum : (∑ j, (v (Tuple.sort v j))^2)=∑ i, (v i)^2 :=
    Equiv.sum_comp (Tuple.sort v) (fun i ↦ (v i)^2)
  by_cases hz : 0 ≤ z
  · have hp : ∀ j ∈ Ici k, z^2 ≤ (v (Tuple.sort v j))^2 := by
      intro j hj
      have hm := Tuple.monotone_sort v (Finset.mem_Ici.mp hj)
      change z ≤ v (Tuple.sort v j) at hm
      nlinarith
    calc
      _ ≤ ((n : ℝ)-(k.val : ℝ))*z^2 := mul_le_mul_of_nonneg_right hhi (sq_nonneg _)
      _ = ∑ _j ∈ Ici k, z^2 := by
        simp [Fin.card_Ici,Nat.cast_sub (Nat.le_of_lt k.isLt)]
      _ ≤ ∑ j ∈ Ici k, (v (Tuple.sort v j))^2 := Finset.sum_le_sum hp
      _ ≤ ∑ j, (v (Tuple.sort v j))^2 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun j _ _ ↦ sq_nonneg _)
      _ = _ := hsum
  · have hp : ∀ j ∈ Iic k, z^2 ≤ (v (Tuple.sort v j))^2 := by
      intro j hj
      have hm := Tuple.monotone_sort v (Finset.mem_Iic.mp hj)
      change v (Tuple.sort v j) ≤ z at hm
      have hz' := lt_of_not_ge hz
      nlinarith
    calc
      _ ≤ ((k.val : ℝ)+1)*z^2 := mul_le_mul_of_nonneg_right hlo (sq_nonneg _)
      _ = ∑ _j ∈ Iic k, z^2 := by simp [Fin.card_Iic]
      _ ≤ ∑ j ∈ Iic k, (v (Tuple.sort v j))^2 := Finset.sum_le_sum hp
      _ ≤ ∑ j, (v (Tuple.sort v j))^2 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun j _ _ ↦ sq_nonneg _)
      _ = _ := hsum

theorem quantile_energy {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ)
    (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (a : ℝ) (hap : a ≤ p) (haq : a ≤ 1-p) :
    a*(n : ℝ)*(quantile hn v p hp hp1)^2 ≤ ∑ i, (v i)^2 := by
  have hb := index_bounds n hn p hp hp1
  apply order_statistic_energy
  · exact (mul_le_mul_of_nonneg_right hap (Nat.cast_nonneg n)).trans hb.2
  · have h := mul_le_mul_of_nonneg_right haq (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    nlinarith [hb.1]

theorem central_range_energy {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) :
    (upper hn v-lower hn v)^2 ≤ 80*((∑ i, (v i)^2)/(n : ℝ)) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hl := quantile_energy hn v (1/20) (by norm_num) (by norm_num) (1/20)
    (by norm_num) (by norm_num)
  have hu := quantile_energy hn v (19/20) (by norm_num) (by norm_num) (1/20)
    (by norm_num) (by norm_num)
  change (1/20)*(n : ℝ)*(lower hn v)^2 ≤ _ at hl
  change (1/20)*(n : ℝ)*(upper hn v)^2 ≤ _ at hu
  have hl' : (lower hn v)^2/20 ≤ (∑ i, (v i)^2)/(n : ℝ) := by
    apply (le_div_iff₀ hnr).mpr
    nlinarith
  have hu' : (upper hn v)^2/20 ≤ (∑ i, (v i)^2)/(n : ℝ) := by
    apply (le_div_iff₀ hnr).mpr
    nlinarith
  nlinarith [sq_nonneg (upper hn v+lower hn v)]

/-- The zero-central-range fallback is exactly the full sorted range. -/
noncomputable def orderingInterval {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) : ℝ :=
  if 0 < upper hn v-lower hn v then upper hn v-lower hn v else
    v (Tuple.sort v ⟨n-1,by omega⟩)-v (Tuple.sort v ⟨0,hn⟩)

theorem ordering_interval_of_positive {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ)
    (h : 0 < upper hn v-lower hn v) : orderingInterval hn v=upper hn v-lower hn v := by
  simp [orderingInterval,h]

end QuantileEnergy
end ResidualProcesses
