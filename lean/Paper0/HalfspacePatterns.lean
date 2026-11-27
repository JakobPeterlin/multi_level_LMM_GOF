import ResidualProcesses.GeneralProjection
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Polynomial growth of the deterministic class used for a fitted linear
ordering. A threshold is represented by augmenting the rows with a constant.
Weak cuts allow ties, so this count applies to the actual indicator. -/
open Finset
namespace P0.HalfspacePatterns

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℝ E]
  [FiniteDimensional ℝ E]

noncomputable def cuts (z : I → E) : Finset (Finset I) := by
  classical
  exact univ.filter fun s ↦ ∃ f : E →ₗ[ℝ] ℝ, ∀ i, i ∈ s ↔ f (z i) ≤ 0

omit [FiniteDimensional ℝ E] in
theorem realize {z : I → E} {s : Finset I} (hs : (cuts z).Shatters s)
    (choose : s → Prop) : ∃ f : E →ₗ[ℝ] ℝ, ∀ i : s, choose i ↔ f (z i) ≤ 0 := by
  classical
  let t := s.attach.filter choose
  let u := t.image (fun i : s ↦ (i:I))
  have hu : u ⊆ s := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact j.property
  obtain ⟨v,hv,he⟩ := hs hu
  obtain ⟨f,hf⟩ := (mem_filter.mp hv).2
  refine ⟨f, fun i ↦ ?_⟩
  have eq : (i:I) ∈ s ∩ v ↔ (i:I) ∈ u := by rw [he]
  simpa [u,t,hf,i.property] using eq.symm

omit [FiniteDimensional ℝ E] in
theorem shattered_independent {z : I → E} {s : Finset I} (hs : (cuts z).Shatters s) :
    LinearIndependent ℝ (fun i : s ↦ z i) := by
  classical
  by_contra h
  obtain ⟨a,ha,j,hj⟩ := Fintype.not_linearIndependent_iff.mp h
  obtain ⟨p,hp⟩ := realize hs (fun i ↦ a i ≤ 0)
  obtain ⟨q,hq⟩ := realize hs (fun i ↦ 0 ≤ a i)
  have zero (f : E →ₗ[ℝ] ℝ) : ∑ i, a i * f (z i) = 0 := by
    simpa using congrArg f ha
  have pos i (hi : a i ≠ 0) : 0 < a i * (p (z i)-q (z i)) := by
    rcases lt_or_gt_of_ne hi with hl|hl
    · exact mul_pos_of_neg_of_neg hl (sub_neg.mpr
        ((hp i |>.mp hl.le).trans_lt (lt_of_not_ge (fun h ↦ hl.not_ge ((hq i).mpr h)))))
    · exact mul_pos hl (sub_pos.mpr
        ((hq i |>.mp hl.le).trans_lt (lt_of_not_ge (fun h ↦ hl.not_ge ((hp i).mpr h)))))
  have hpos := sum_pos' (s := (univ : Finset s))
    (f := fun i ↦ a i * (p (z i)-q (z i)))
    (fun i _ ↦ by by_cases h : a i = 0; simp [h]; exact (pos i h).le)
    ⟨j,mem_univ _,pos j hj⟩
  simp only [mul_sub, sum_sub_distrib, zero p, zero q, sub_self, lt_self_iff_false] at hpos

theorem count (z : I → E) :
    (cuts z).card ≤ (Module.finrank ℝ E+1) * (Fintype.card I+1)^(Module.finrank ℝ E) := by
  classical
  let d := Module.finrank ℝ E
  have dim : (cuts z).vcDim ≤ d := by
    apply Finset.sup_le
    intro s hs
    simpa [d] using (shattered_independent (mem_shatterer.mp hs)).fintype_card_le_finrank
  calc _ ≤ (cuts z).shatterer.card := card_le_card_shatterer _
       _ ≤ _ := card_shatterer_le_sum_vcDim
       _ ≤ ∑ _k ∈ Iic (cuts z).vcDim, (Fintype.card I+1)^d := by
         apply sum_le_sum; intro k hk
         exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (by omega : Fintype.card I ≤ Fintype.card I+1) _).trans
            (Nat.pow_le_pow_right (by omega) ((mem_Iic.mp hk).trans dim)))
       _ ≤ _ := by simp [Nat.card_Iic]; gcongr

end P0.HalfspacePatterns
