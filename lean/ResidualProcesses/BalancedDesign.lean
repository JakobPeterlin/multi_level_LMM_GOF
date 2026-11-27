import ResidualProcesses.ThreeProfileDesign

/-! Complete equally weighted crossings: exact additive-design stability
for any finite number of grouping factors. -/

open Finset
open scoped BigOperators

namespace ResidualProcesses
namespace BalancedDesign

open ComponentPrediction

variable {L : Type*} [Fintype L] [DecidableEq L] (m : L → ℕ)

abbrev Cells := (l : L) → Fin (m l)

theorem centered_coordinate_sum (a : (l : L) → Fin (m l) → ℝ)
    (ha : ∀ l, ∑ k, a l k=0) (l : L) : ∑ c : Cells m, a l (c l)=0 := by
  let e := Equiv.piSplitAt l (fun j ↦ Fin (m j))
  rw [Fintype.sum_equiv e (fun c ↦ a l (c l)) (fun c ↦ a l c.1) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,ha,mul_zero]

theorem centered_cross_sum (a : (l : L) → Fin (m l) → ℝ)
    (ha : ∀ l, ∑ k, a l k=0) (l k : L) (hlk : l ≠ k) :
    ∑ c : Cells m, a l (c l)*a k (c k)=0 := by
  let e := Equiv.piSplitAt l (fun j ↦ Fin (m j))
  have he c : a l (c l)*a k (c k)=
      a l (e c).1*a k ((e c).2 ⟨k,hlk.symm⟩) := rfl
  rw [Fintype.sum_equiv e _ (fun c ↦ a l c.1*a k (c.2 ⟨k,hlk.symm⟩)) he,
    Fintype.sum_prod_type,Finset.sum_comm]
  simp only [← Finset.sum_mul,ha,zero_mul,Finset.sum_const_zero]

theorem sum_additive_sq (a₀ : ℝ) (a : (l : L) → Fin (m l) → ℝ)
    (ha : ∀ l, ∑ k, a l k=0) :
    (∑ c : Cells m, (a₀+∑ l, a l (c l))^2)=
      (Fintype.card (Cells m) : ℝ)*a₀^2+∑ l, ∑ c : Cells m, (a l (c l))^2 := by
  have hlinear : (∑ c : Cells m, ∑ l, a l (c l))=0 := by
    rw [Finset.sum_comm]
    simp only [centered_coordinate_sum m a ha,Finset.sum_const_zero]
  have hquadratic : (∑ c : Cells m, (∑ l, a l (c l))^2)=
      ∑ l, ∑ c : Cells m, (a l (c l))^2 := by
    simp_rw [pow_two,Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro l _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_single l
    · intro k _ hkl
      exact centered_cross_sum m a ha l k hkl.symm
    · simp
  have he (c : Cells m) : (a₀+∑ l, a l (c l))^2=
      a₀^2+2*a₀*(∑ l, a l (c l))+(∑ l, a l (c l))^2 := by ring
  simp_rw [he,Finset.sum_add_distrib]
  rw [← Finset.mul_sum,hlinear,hquadratic]
  simp

/-- The exact (DS) identity with constant one for complete equally
weighted L-way crossings. Empty collections of factors are also allowed. -/
theorem complete_crossing_stability (hm : ∀ l, 0 < m l)
    (a₀ : ℝ) (a : (l : L) → Fin (m l) → ℝ) (ha : ∀ l, ∑ k, a l k=0) :
    energy (fun _ : Cells m ↦ (Fintype.card (Cells m) : ℝ)⁻¹)
      (fun c ↦ a₀+∑ l, a l (c l))=
      a₀^2+∑ l, energy (fun _ : Cells m ↦ (Fintype.card (Cells m) : ℝ)⁻¹)
        (fun c ↦ a l (c l)) := by
  letI : Nonempty (Cells m) := ⟨fun l ↦ ⟨0,hm l⟩⟩
  have hn : (Fintype.card (Cells m) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [energy,← Finset.mul_sum]
  rw [sum_additive_sq m a₀ a ha,mul_add,← mul_assoc,inv_mul_cancel₀ hn,one_mul]

end BalancedDesign
end ResidualProcesses
