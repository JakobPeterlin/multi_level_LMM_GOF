import ResidualProcesses.ObservedGridNondegeneracy

/-! Short intervals cannot absorb all three profiles of an active cell.
This is the finite geometric input for positive relative-scale ranges. -/

open Finset
open scoped BigOperators

namespace ResidualProcesses
namespace CellIntervalMass

open ThreeProfileDesign

variable {C : Type*} [Fintype C] [DecidableEq C]

theorem profile_separation (j k : Fin 3) (hne : j ≠ k) : 1 ≤ |profile j-profile k| := by
  fin_cases j <;> fin_cases k <;> norm_num [profile] at *

theorem cell_separation (A B : ℝ) (j k : Fin 3) (hne : j ≠ k) :
    |B| ≤ |(A+B*profile j)-(A+B*profile k)| := by
  have he : (A+B*profile j)-(A+B*profile k)=B*(profile j-profile k) := by ring
  rw [he,abs_mul]
  simpa using mul_le_mul_of_nonneg_left (profile_separation j k hne) (abs_nonneg B)

theorem one_profile_in_short_interval (A B l u : ℝ) (hwidth : u-l < |B|) :
    (∑ j : Fin 3, if l ≤ A+B*profile j ∧ A+B*profile j ≤ u then (1 : ℝ) else 0) ≤ 1 := by
  classical
  let S := (univ : Finset (Fin 3)).filter (fun j ↦ l ≤ A+B*profile j ∧ A+B*profile j ≤ u)
  have hc : S.card ≤ 1 := Finset.card_le_one.mpr (by
    intro j hj k hk
    by_contra hne
    obtain ⟨hjl,hju⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨hkl,hku⟩ := (Finset.mem_filter.mp hk).2
    have hab : |(A+B*profile j)-(A+B*profile k)| ≤ u-l := by
      rw [abs_le]
      constructor <;> linarith
    linarith [cell_separation A B j k hne])
  have he : (∑ j : Fin 3, if l ≤ A+B*profile j ∧ A+B*profile j ≤ u then (1 : ℝ) else 0)=
      (S.card : ℝ) := by simp [S,Finset.sum_boole]
  rw [he]
  exact_mod_cast hc

noncomputable def intervalMass (s : C → ℕ) (A B : C → ℝ) (l u : ℝ) : ℝ :=
  (∑ i : Obs s, if l ≤ cellSignal s A B i ∧ cellSignal s A B i ≤ u then (1 : ℝ) else 0)/size s

/-- Actual observation mass, counting repetitions and all ties, in an
interval shorter than the active-cell slope threshold. -/
theorem short_interval_mass (s : C → ℕ) (hn : 0 < size s) (A B : C → ℝ)
    (δ l u : ℝ) (cells : Finset C) (hB : ∀ c ∈ cells, δ ≤ |B c|)
    (hwidth : u-l < δ) :
    intervalMass s A B l u ≤ 1-(2/3)*(∑ c ∈ cells, weight s c) := by
  classical
  let count (c : C) : ℝ := ∑ j : Fin 3,
    if l ≤ A c+B c*profile j ∧ A c+B c*profile j ≤ u then 1 else 0
  have hcount (c : C) : count c ≤ 3-(if c ∈ cells then 2 else 0) := by
    by_cases hc : c ∈ cells
    · simp only [if_pos hc]
      have h := one_profile_in_short_interval (A c) (B c) l u (hwidth.trans_le (hB c hc))
      norm_num
      exact h
    · simp only [if_neg hc,sub_zero]
      calc
        _ ≤ ∑ _ : Fin 3, (1 : ℝ) := Finset.sum_le_sum (fun j _ ↦ by split_ifs <;> norm_num)
        _ = _ := by norm_num
  have he : intervalMass s A B l u=(∑ c, (s c : ℝ)*count c)/size s := by
    simp only [intervalMass,Fintype.sum_sigma,Fintype.sum_prod_type,cellSignal,count]
    congr 1
    apply Finset.sum_congr rfl
    intro c hc
    change (∑ _ : Fin (s c), count c)=(s c : ℝ)*count c
    simp
  have hsum := Finset.sum_le_sum (s := univ)
    (fun c _ ↦ mul_le_mul_of_nonneg_left (hcount c) (Nat.cast_nonneg (s c) : (0 : ℝ) ≤ s c))
  rw [he]
  calc
    _ ≤ (∑ c, (s c : ℝ)*(3-(if c ∈ cells then 2 else 0)))/size s :=
      div_le_div_of_nonneg_right hsum hn.le
    _ = 1-(2/3)*(∑ c ∈ cells, weight s c) := by
      simp only [mul_sub,mul_ite,mul_zero,Finset.sum_sub_distrib,Finset.sum_ite_mem,
        Finset.inter_univ,Finset.univ_inter,← Finset.sum_mul,weight,← Finset.sum_div,
        ← Finset.mul_sum]
      have hsize : size s=3*∑ c, (s c : ℝ) := rfl
      field_simp
      nlinarith

/-- Any interval containing more than five sixths of the observations
must span at least delta when active cells have weight at least one quarter. -/
theorem central_interval_positive (s : C → ℕ) (hn : 0 < size s) (A B : C → ℝ)
    (δ l u : ℝ) (cells : Finset C) (hB : ∀ c ∈ cells, δ ≤ |B c|)
    (hmass : 1/4 ≤ ∑ c ∈ cells, weight s c)
    (hcentral : 5/6 < intervalMass s A B l u) : δ ≤ u-l := by
  by_contra h
  have hshort := short_interval_mass s hn A B δ l u cells hB (lt_of_not_ge h)
  linarith

end CellIntervalMass
end ResidualProcesses
