import ResidualProcesses.WeightedGridMass

/-! A concrete finite partition of a compact interval, with a consistently
assigned final endpoint, and a weighted pigeonhole bound. -/

open Finset
open scoped BigOperators

namespace ResidualProcesses
namespace FiniteIntervalBins

noncomputable def bin (L w : ℝ) (H : ℕ) (hH : 0 < H) (x : ℝ) : Fin H :=
  ⟨min ⌊(x-L)/w⌋₊ (H-1), lt_of_le_of_lt (min_le_right _ _) (by omega)⟩

/-- Every point, including the right endpoint, lies within the assigned
closed bin. Closed bins may touch, but the index is a function. -/
theorem bin_bounds (L w : ℝ) (H : ℕ) (hH : 0 < H) (hw : 0 < w) (x : ℝ)
    (hx : L ≤ x) (hxH : x ≤ L+(H : ℝ)*w) :
    L+((bin L w H hH x).val : ℝ)*w ≤ x ∧
    x ≤ L+(((bin L w H hH x).val : ℝ)+1)*w := by
  have hu : 0 ≤ (x-L)/w := div_nonneg (sub_nonneg.mpr hx) hw.le
  have hlo := Nat.floor_le hu
  have hhi := Nat.lt_floor_add_one ((x-L)/w)
  have hcast : ((H-1 : ℕ) : ℝ)+1=(H : ℝ) := by
    have : H-1+1=H := by omega
    exact_mod_cast this
  simp only [bin]
  constructor
  · have hm : ((min ⌊(x-L)/w⌋₊ (H-1) : ℕ) : ℝ) ≤ (⌊(x-L)/w⌋₊ : ℝ) := by
      exact_mod_cast min_le_left ⌊(x-L)/w⌋₊ (H-1)
    have hb := (le_div_iff₀ hw).mp (hm.trans hlo)
    linarith
  · by_cases hmin : ⌊(x-L)/w⌋₊ ≤ H-1
    · rw [min_eq_left hmin]
      have hb := (div_lt_iff₀ hw).mp hhi
      linarith
    · rw [min_eq_right (le_of_lt (lt_of_not_ge hmin)),hcast]
      exact hxH

/-- Two points assigned to the same bin differ by at most its width. -/
theorem same_bin_distance (L w : ℝ) (H : ℕ) (hH : 0 < H) (hw : 0 < w)
    (x y : ℝ) (hx : L ≤ x) (hxH : x ≤ L+(H : ℝ)*w)
    (hy : L ≤ y) (hyH : y ≤ L+(H : ℝ)*w)
    (he : bin L w H hH x=bin L w H hH y) : |x-y| ≤ w := by
  obtain ⟨hx0,hx1⟩ := bin_bounds L w H hH hw x hx hxH
  obtain ⟨hy0,hy1⟩ := bin_bounds L w H hH hw y hy hyH
  rw [he] at hx0 hx1
  rw [abs_le]
  constructor <;> nlinarith

variable {C : Type*} [DecidableEq C]

/-- The cells in one bin carry at least the total good-cell weight divided
by the number of bins. -/
theorem exists_heavy_bin (cells : Finset C) (p : C → ℝ) (H : ℕ) (hH : 0 < H)
    (b : C → Fin H) :
    ∃ j : Fin H, (∑ c ∈ cells, p c)/(H : ℝ) ≤ ∑ c ∈ cells.filter (fun c ↦ b c=j), p c := by
  classical
  let q (j : Fin H) := ∑ c ∈ cells.filter (fun c ↦ b c=j), p c
  have hsum : ∑ j, q j=∑ c ∈ cells, p c := by
    simp only [q,Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  letI : Nonempty (Fin H) := ⟨⟨0,hH⟩⟩
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image Finset.univ q Finset.univ_nonempty
  refine ⟨j,?_⟩
  have h : (∑ c ∈ cells, p c) ≤ (H : ℝ)*q j := by
    rw [← hsum]
    calc
      _ ≤ ∑ _ : Fin H, q j := Finset.sum_le_sum (fun k hk ↦ hmax k hk)
      _ = _ := by simp
  exact (div_le_iff₀ (by exact_mod_cast hH : (0 : ℝ) < H)).mpr (by simpa [mul_comm] using h)

noncomputable def gridBins (M δ : ℝ) : ℕ := max 1 ⌈8*M/δ⌉₊

theorem grid_bins_pos (M δ : ℝ) : 0 < gridBins M δ := lt_of_lt_of_le (by omega) (le_max_left _ _)

theorem grid_bins_cover (M δ : ℝ) (hδ : 0 < δ) : 2*M ≤ (gridBins M δ : ℝ)*(δ/4) := by
  have hc := Nat.le_ceil (8*M/δ)
  have hm : (⌈8*M/δ⌉₊ : ℝ) ≤ (gridBins M δ : ℝ) := by
    exact_mod_cast (le_max_right 1 ⌈8*M/δ⌉₊)
  have h := (div_le_iff₀ hδ).mp (hc.trans hm)
  nlinarith

/-- Explicit binning for the bounded centres in the manuscript. -/
theorem bounded_same_bin (M δ x y : ℝ) (hδ : 0 < δ)
    (hx : |x| ≤ M) (hy : |y| ≤ M)
    (he : bin (-M) (δ/4) (gridBins M δ) (grid_bins_pos M δ) x=
      bin (-M) (δ/4) (gridBins M δ) (grid_bins_pos M δ) y) : |x-y| ≤ δ/4 := by
  have hcover := grid_bins_cover M δ hδ
  obtain ⟨hx0,hx1⟩ := abs_le.mp hx
  obtain ⟨hy0,hy1⟩ := abs_le.mp hy
  exact same_bin_distance (-M) (δ/4) _ (grid_bins_pos M δ) (by positivity) x y
    hx0 (by linarith) hy0 (by linarith) he

end FiniteIntervalBins
end ResidualProcesses
