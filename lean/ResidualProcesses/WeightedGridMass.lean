import ResidualProcesses.SmoothedGridContrasts

/-! Finite weighted grid geometry, including ties. Pair counting gives
nondegeneracy on the observed midpoint grid without a limiting ordering
law or an assumed weighted median. -/

open Matrix Finset
open scoped BigOperators

namespace ResidualProcesses
namespace WeightedGridMass

variable {C : Type*} [DecidableEq C]

noncomputable def prefixMass (cells : Finset C) (p A : C → ℝ) (d : C) : ℝ :=
  ∑ c ∈ cells, if A c ≤ A d then p c else 0

/-- At least half the weighted ordered pairs have their first centre no
larger than their second. Tied pairs only strengthen the inequality. -/
theorem weighted_prefix_mass (cells : Finset C) (p A : C → ℝ)
    (hp : ∀ c ∈ cells, 0 ≤ p c) :
    (∑ c ∈ cells, p c)^2/2 ≤ ∑ d ∈ cells, p d*prefixMass cells p A d := by
  classical
  let T := ∑ d ∈ cells, ∑ c ∈ cells, if A c ≤ A d then p d*p c else 0
  have ht : (∑ d ∈ cells, p d*prefixMass cells p A d)=T := by
    simp only [prefixMass,Finset.mul_sum,T,mul_ite,mul_zero]
  have hs : (∑ d ∈ cells, ∑ c ∈ cells, if A d ≤ A c then p d*p c else 0)=T := by
    rw [Finset.sum_comm]
    simp only [T,mul_comm]
  have h : (∑ c ∈ cells, p c)^2 ≤ T+T := by
    calc
      _ = ∑ d ∈ cells, ∑ c ∈ cells, p d*p c := by
        simp only [← Finset.mul_sum,← Finset.sum_mul]; ring
      _ ≤ ∑ d ∈ cells, ∑ c ∈ cells,
          ((if A c ≤ A d then p d*p c else 0)+(if A d ≤ A c then p d*p c else 0)) := by
        apply Finset.sum_le_sum
        intro d hd
        apply Finset.sum_le_sum
        intro c hc
        have hpc := mul_nonneg (hp d hd) (hp c hc)
        by_cases hcd : A c ≤ A d
        · simp only [if_pos hcd]
          split_ifs <;> linarith
        · simp only [if_neg hcd,if_pos (le_of_lt (lt_of_not_ge hcd))]
          linarith
      _ = T+T := by simp only [Finset.sum_add_distrib]; rw [hs]
  rw [ht]
  linarith

/-- A prefix-variance bound implies an integrated bound over the actual
weighted centres. -/
theorem weighted_variance_lower (cells : Finset C) (p A V : C → ℝ) (a : ℝ)
    (hp : ∀ c ∈ cells, 0 ≤ p c) (ha : 0 ≤ a)
    (hV : ∀ d ∈ cells, a*prefixMass cells p A d ≤ V d) :
    a*(∑ c ∈ cells, p c)^2/2 ≤ ∑ d ∈ cells, p d*V d := by
  calc
    _ = a*((∑ c ∈ cells, p c)^2/2) := by ring
    _ ≤ a*(∑ d ∈ cells, p d*prefixMass cells p A d) :=
      mul_le_mul_of_nonneg_left (weighted_prefix_mass cells p A hp) ha
    _ = ∑ d ∈ cells, p d*(a*prefixMass cells p A d) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring
    _ ≤ _ := Finset.sum_le_sum (fun d hd ↦ mul_le_mul_of_nonneg_left (hV d hd) (hp d hd))

/-- One of the observed centres attains the corresponding maximum bound. -/
theorem exists_variance_lower (cells : Finset C) (p A V : C → ℝ) (a : ℝ)
    (hp : ∀ c ∈ cells, 0 ≤ p c) (ha : 0 ≤ a) (hw : 0 < ∑ c ∈ cells, p c)
    (hV : ∀ d ∈ cells, a*prefixMass cells p A d ≤ V d) :
    ∃ d ∈ cells, a*(∑ c ∈ cells, p c)/2 ≤ V d := by
  have hne : cells.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hw
    simp at hw
  obtain ⟨d,hd,hmax⟩ := Finset.exists_max_image cells V hne
  refine ⟨d,hd,?_⟩
  have hu : (∑ c ∈ cells, p c*V c) ≤ (∑ c ∈ cells, p c)*V d := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun c hc ↦ mul_le_mul_of_nonneg_left (hmax c hc) (hp c hc))
  have hl := (weighted_variance_lower cells p A V a hp ha hV).trans hu
  nlinarith

end WeightedGridMass
end ResidualProcesses
