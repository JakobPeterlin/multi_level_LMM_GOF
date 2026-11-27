import ResidualProcesses.CellIntervalMass
import Mathlib.Data.Fin.Tuple.Sort

/-! The implemented empirical quantile uses the ceiling order statistic,
without interpolation. Its central interval counts ties and multiplicities. -/

open Finset
open scoped BigOperators

namespace ResidualProcesses
namespace EmpiricalOrderQuantile

noncomputable def index (n : ℕ) (hn : 0 < n) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) : Fin n :=
  ⟨⌈p*(n : ℝ)⌉₊-1, by
    have hceil : ⌈p*(n : ℝ)⌉₊ ≤ n := Nat.ceil_le.mpr (by nlinarith)
    omega⟩

theorem index_bounds (n : ℕ) (hn : 0 < n) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    ((index n hn p hp hp1).val : ℝ) < p*(n : ℝ) ∧
    p*(n : ℝ) ≤ ((index n hn p hp hp1).val : ℝ)+1 := by
  have hpos : 0 < p*(n : ℝ) := mul_pos hp (by exact_mod_cast hn)
  have hc : 1 ≤ ⌈p*(n : ℝ)⌉₊ := Nat.one_le_ceil_iff.mpr hpos
  have hb := (Nat.ceil_eq_iff (by omega : ⌈p*(n : ℝ)⌉₊ ≠ 0)).mp rfl
  change ((⌈p*(n : ℝ)⌉₊-1 : ℕ) : ℝ) < p*(n : ℝ) ∧
    p*(n : ℝ) ≤ ((⌈p*(n : ℝ)⌉₊-1 : ℕ) : ℝ)+1
  constructor
  · exact hb.1
  · simpa only [Nat.cast_sub hc,Nat.cast_one,sub_add_cancel] using hb.2

theorem index_mono (n : ℕ) (hn : 0 < n) (p q : ℝ)
    (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1) (hpq : p ≤ q) :
    index n hn p hp hp1 ≤ index n hn q hq hq1 := by
  exact Nat.sub_le_sub_right (Nat.ceil_mono (mul_le_mul_of_nonneg_right hpq (Nat.cast_nonneg n))) 1

noncomputable def quantile {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ)
    (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) : ℝ :=
  v (Tuple.sort v (index n hn p hp hp1))

noncomputable def intervalMass {n : ℕ} (v : Fin n → ℝ) (l u : ℝ) : ℝ :=
  (∑ i, if l ≤ v i ∧ v i ≤ u then (1 : ℝ) else 0)/(n : ℝ)

/-- The interval between the implemented p and q order quantiles contains
strictly more than q-p of the observations, including all endpoint ties. -/
theorem quantile_interval_mass {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ)
    (p q : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1)
    (hpq : p ≤ q) :
    q-p < intervalMass v (quantile hn v p hp hp1) (quantile hn v q hq hq1) := by
  classical
  let lo := index n hn p hp hp1
  let hi := index n hn q hq hq1
  have hle : lo ≤ hi := index_mono n hn p q hp hp1 hq hq1 hpq
  let pred (i : Fin n) := quantile hn v p hp hp1 ≤ v i ∧ v i ≤ quantile hn v q hq hq1
  have hinside (j : Fin n) (hj : j ∈ Icc lo hi) : pred (Tuple.sort v j) := by
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hj
    exact ⟨Tuple.monotone_sort v hlo,Tuple.monotone_sort v hhi⟩
  have hsum : ((Icc lo hi).card : ℝ) ≤ ∑ i, if pred i then (1 : ℝ) else 0 := by
    rw [← Equiv.sum_comp (Tuple.sort v) (fun i ↦ if pred i then (1 : ℝ) else 0)]
    calc
      _ = ∑ j ∈ Icc lo hi, (1 : ℝ) := by simp
      _ = ∑ j ∈ Icc lo hi, if pred (Tuple.sort v j) then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [if_pos (hinside j hj)]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ ↦ by split_ifs <;> norm_num)
  have hc : ((Icc lo hi).card : ℝ)=(hi.val : ℝ)+1-(lo.val : ℝ) := by
    rw [Fin.card_Icc,Nat.cast_sub (by exact Nat.le_succ_of_le hle),Nat.cast_add,Nat.cast_one]
  have hb0 := (index_bounds n hn p hp hp1).1
  have hb1 := (index_bounds n hn q hq hq1).2
  have hcount : (q-p)*(n : ℝ) < ∑ i, if pred i then (1 : ℝ) else 0 := by
    rw [hc] at hsum
    change (lo.val : ℝ) < p*(n : ℝ) at hb0
    change q*(n : ℝ) ≤ (hi.val : ℝ)+1 at hb1
    nlinarith
  exact (lt_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mpr hcount

noncomputable def lower {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) : ℝ :=
  quantile hn v (1/20) (by norm_num) (by norm_num)

noncomputable def upper {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) : ℝ :=
  quantile hn v (19/20) (by norm_num) (by norm_num)

theorem central_mass {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) :
    9/10 < intervalMass v (lower hn v) (upper hn v) := by
  have h := quantile_interval_mass hn v (1/20) (19/20) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

end EmpiricalOrderQuantile
end ResidualProcesses
