import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! **Indicator patterns of affine halfspaces.** The number of distinct indicator
pattern pairs `({i | y i + ⟨w i, ζ⟩ ≤ t}, {i | y i ≤ t})` over all real `(t, ζ)` is
polynomial in `n`: at most `(2n+1)^(D+2)`. The patterns are sign patterns of closed
homogeneous halfspaces `{i | a ⬝ᵥ z i ≤ 0}` on `2n` lifted points `z i ∈ ℝ^(D+2)`.
Homogeneous halfspaces in `ℝ^m` shatter no `m+1` points (a linear relation among
`m+1` vectors is incompatible with the halfspace separating its positive and
negative coefficients), so the VC dimension is at most `m`, and Pajor's inequality
together with the Sauer--Shelah lemma bound the family by
`∑_{k ≤ m} C(N, k) ≤ (N+1)^m`. -/

open Finset Matrix
open scoped BigOperators

namespace ResidualProcesses
namespace HalfspacePatterns

variable {ι m : Type*} [Fintype ι] [Fintype m]

/-- The family of subsets of `ι` cut out by closed homogeneous halfspaces `{i | a ⬝ᵥ z i ≤ 0}`. -/
noncomputable def halfspaceFamily (z : ι → m → ℝ) : Finset (Finset ι) := by
  classical
  exact (Finset.univ : Finset (Finset ι)).filter
    (fun s ↦ ∃ a : m → ℝ, s = Finset.univ.filter (fun i ↦ a ⬝ᵥ z i ≤ 0))

theorem mem_halfspaceFamily {z : ι → m → ℝ} {s : Finset ι} :
    s ∈ halfspaceFamily z ↔ ∃ a : m → ℝ, s = Finset.univ.filter (fun i ↦ a ⬝ᵥ z i ≤ 0) := by
  unfold halfspaceFamily
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- If `s` is shattered by the halfspace family, then no linear relation
`∑_{i ∈ s} f i • z i = 0` can have a strictly positive coefficient: the halfspace
tracing the negative coefficients makes every term `f i * (a ⬝ᵥ z i)` nonnegative and
the positive one strictly positive. -/
theorem shatters_aux [DecidableEq ι] {z : ι → m → ℝ} {s : Finset ι}
    (hshat : (halfspaceFamily z).Shatters s) (f : ι → ℝ)
    (hf : ∑ i ∈ s, f i • z i = 0) {i₀ : ι} (hi₀ : i₀ ∈ s) (hpos : 0 < f i₀) : False := by
  obtain ⟨u, hu, hsu⟩ := hshat (Finset.filter_subset (fun i ↦ f i < 0) s)
  obtain ⟨a, rfl⟩ := mem_halfspaceFamily.mp hu
  have hiff : ∀ i ∈ s, (a ⬝ᵥ z i ≤ 0 ↔ f i < 0) := by
    intro i hi
    have h := congrArg (fun t ↦ i ∈ t) hsu
    simpa [hi] using h
  have hsum : ∑ i ∈ s, f i * (a ⬝ᵥ z i) = 0 := by
    have h := congrArg (fun v ↦ a ⬝ᵥ v) hf
    simpa [dotProduct_sum, dotProduct_smul] using h
  have hnonneg : ∀ i ∈ s, 0 ≤ f i * (a ⬝ᵥ z i) := by
    intro i hi
    rcases lt_trichotomy (f i) 0 with h | h | h
    · exact mul_nonneg_of_nonpos_of_nonpos h.le ((hiff i hi).mpr h)
    · simp [h]
    · have h' : 0 < a ⬝ᵥ z i := by
        by_contra hle
        exact absurd ((hiff i hi).mp (not_lt.mp hle)) (not_lt.mpr h.le)
      exact (mul_pos h h').le
  have hstrict : 0 < f i₀ * (a ⬝ᵥ z i₀) := by
    have h' : 0 < a ⬝ᵥ z i₀ := by
      by_contra hle
      exact absurd ((hiff i₀ hi₀).mp (not_lt.mp hle)) (not_lt.mpr hpos.le)
    exact mul_pos hpos h'
  have := Finset.sum_pos' hnonneg ⟨i₀, hi₀, hstrict⟩
  linarith

/-- No set of `card m + 1` indices is shattered (linear dependence of `card m + 1`
vectors in `m → ℝ`). -/
theorem not_shatters_of_card_gt [DecidableEq ι] (z : ι → m → ℝ) (s : Finset ι)
    (hs : Fintype.card m < s.card) : ¬ (halfspaceFamily z).Shatters s := by
  intro hshat
  obtain ⟨s', hs's, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hs)
  have hshat' : (halfspaceFamily z).Shatters s' := hshat.mono_right hs's
  have hdep : ¬ LinearIndepOn ℝ z (s' : Set ι) := by
    intro hli
    have h1 := LinearIndependent.fintype_card_le_finrank hli
    rw [Module.finrank_fintype_fun_eq_card] at h1
    simp only [Finset.coe_sort_coe, Fintype.card_coe] at h1
    omega
  obtain ⟨f, hf, i₀, hi₀, hne⟩ := not_linearIndepOn_finset_iff.mp hdep
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine shatters_aux hshat' (-f) ?_ hi₀ (by simpa using hneg)
    simpa [Finset.sum_neg_distrib] using hf
  · exact shatters_aux hshat' f hf hi₀ hpos

theorem vcDim_halfspaceFamily_le [DecidableEq ι] (z : ι → m → ℝ) :
    (halfspaceFamily z).vcDim ≤ Fintype.card m := by
  unfold Finset.vcDim
  refine Finset.sup_le fun s hs ↦ ?_
  by_contra h
  exact not_shatters_of_card_gt z s (not_le.mp h) (Finset.mem_shatterer.mp hs)

theorem card_halfspaceFamily_le_sum (z : ι → m → ℝ) :
    (halfspaceFamily z).card ≤ ∑ k ∈ Finset.Iic (Fintype.card m), (Fintype.card ι).choose k := by
  classical
  calc (halfspaceFamily z).card ≤ (halfspaceFamily z).shatterer.card :=
        Finset.card_le_card_shatterer _
    _ ≤ ∑ k ∈ Finset.Iic (halfspaceFamily z).vcDim, (Fintype.card ι).choose k :=
        Finset.card_shatterer_le_sum_vcDim
    _ ≤ ∑ k ∈ Finset.Iic (Fintype.card m), (Fintype.card ι).choose k :=
        Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr (vcDim_halfspaceFamily_le z))

theorem sum_pow_le_pow (N M : ℕ) : ∑ k ∈ Finset.range (M + 1), N ^ k ≤ (N + 1) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have h1 : N ^ (M + 1) ≤ (N + 1) ^ M * N := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right N (Nat.pow_le_pow_left (Nat.le_succ N) M)
    calc ∑ k ∈ Finset.range (M + 1), N ^ k + N ^ (M + 1)
        ≤ (N + 1) ^ M + (N + 1) ^ M * N := Nat.add_le_add ih h1
      _ = (N + 1) ^ (M + 1) := by ring

theorem sum_choose_le_pow (N M : ℕ) : ∑ k ∈ Finset.Iic M, N.choose k ≤ (N + 1) ^ M := by
  rw [← Nat.range_succ_eq_Iic]
  exact (Finset.sum_le_sum fun k _ ↦ Nat.choose_le_pow N k).trans (sum_pow_le_pow N M)

theorem card_halfspaceFamily_le (z : ι → m → ℝ) :
    (halfspaceFamily z).card ≤ (Fintype.card ι + 1) ^ (Fintype.card m) :=
  (card_halfspaceFamily_le_sum z).trans (sum_choose_le_pow _ _)

/-! ### Application: indicator pattern pairs of affine perturbations -/

variable {D : Type*} [Fintype D]

/-- Indicator pattern pairs `({i | y i + w i ⬝ ζ ≤ t}, {i | y i ≤ t})` over all real `(t, ζ)`. -/
def patternPairs {n : ℕ} (y : Fin n → ℝ) (W : Fin n → D → ℝ) :
    Set ((Fin n → Bool) × (Fin n → Bool)) :=
  Set.range (fun q : ℝ × (D → ℝ) ↦
    (fun i ↦ decide (y i + W i ⬝ᵥ q.2 ≤ q.1), fun i ↦ decide (y i ≤ q.1)))

theorem patternPairs_finite {n : ℕ} (y : Fin n → ℝ) (W : Fin n → D → ℝ) :
    (patternPairs y W).Finite :=
  Set.toFinite _

/-- The `2n` lifted points in `ℝ^(1 + D + 1)`: `(y i, w i, 1)` and `(y i, 0, 1)`. -/
def liftPoints {n : ℕ} (y : Fin n → ℝ) (W : Fin n → D → ℝ) :
    Fin n ⊕ Fin n → Unit ⊕ D ⊕ Unit → ℝ :=
  Sum.elim (fun i ↦ Sum.elim (fun _ ↦ y i) (Sum.elim (W i) (fun _ ↦ 1)))
    (fun i ↦ Sum.elim (fun _ ↦ y i) (Sum.elim 0 (fun _ ↦ 1)))

/-- The direction `(1, ζ, -t)` of the homogeneous halfspace encoding `(t, ζ)`. -/
def liftDirection (t : ℝ) (ζ : D → ℝ) : Unit ⊕ D ⊕ Unit → ℝ :=
  Sum.elim (fun _ ↦ 1) (Sum.elim ζ (fun _ ↦ -t))

theorem liftDirection_dot_inl {n : ℕ} (y : Fin n → ℝ) (W : Fin n → D → ℝ) (t : ℝ)
    (ζ : D → ℝ) (i : Fin n) :
    liftDirection t ζ ⬝ᵥ liftPoints y W (Sum.inl i) = y i + W i ⬝ᵥ ζ - t := by
  simp [liftDirection, liftPoints, dotProduct, Fintype.sum_sum_type, mul_comm]
  ring

theorem liftDirection_dot_inr {n : ℕ} (y : Fin n → ℝ) (W : Fin n → D → ℝ) (t : ℝ)
    (ζ : D → ℝ) (i : Fin n) :
    liftDirection t ζ ⬝ᵥ liftPoints y W (Sum.inr i) = y i - t := by
  simp [liftDirection, liftPoints, dotProduct, Fintype.sum_sum_type]
  ring

theorem ncard_patternPairs_le {n : ℕ} (y : Fin n → ℝ) (W : Fin n → D → ℝ) :
    (patternPairs y W).ncard ≤ (2 * n + 1) ^ (Fintype.card D + 2) := by
  classical
  let f : Finset (Fin n ⊕ Fin n) → (Fin n → Bool) × (Fin n → Bool) :=
    fun s ↦ (fun i ↦ decide (Sum.inl i ∈ s), fun i ↦ decide (Sum.inr i ∈ s))
  have hsub : patternPairs y W ⊆ ((halfspaceFamily (liftPoints y W)).image f : Set _) := by
    rintro p ⟨⟨t, ζ⟩, rfl⟩
    rw [Finset.coe_image]
    refine ⟨Finset.univ.filter (fun j ↦ liftDirection t ζ ⬝ᵥ liftPoints y W j ≤ 0),
      mem_halfspaceFamily.mpr ⟨_, rfl⟩, ?_⟩
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, liftDirection_dot_inl,
        sub_nonpos]
    · simp only [f, Finset.mem_filter, Finset.mem_univ, true_and, liftDirection_dot_inr,
        sub_nonpos]
  calc (patternPairs y W).ncard
      ≤ ((halfspaceFamily (liftPoints y W)).image f : Set _).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ((halfspaceFamily (liftPoints y W)).image f).card := Set.ncard_coe_finset _
    _ ≤ (halfspaceFamily (liftPoints y W)).card := Finset.card_image_le
    _ ≤ (Fintype.card (Fin n ⊕ Fin n) + 1) ^ Fintype.card (Unit ⊕ D ⊕ Unit) :=
        card_halfspaceFamily_le _
    _ = (2 * n + 1) ^ (Fintype.card D + 2) := by
        simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
        congr 1 <;> omega

theorem card_patternPairs_toFinset_le {n : ℕ} (y : Fin n → ℝ) (W : Fin n → D → ℝ) :
    (patternPairs_finite y W).toFinset.card ≤ (2 * n + 1) ^ (Fintype.card D + 2) := by
  rw [← Set.ncard_eq_toFinset_card _ (patternPairs_finite y W)]
  exact ncard_patternPairs_le y W

end HalfspacePatterns
end ResidualProcesses
