import Paper0.RepeatedLayout
import ResidualProcesses.ContrastBasis

/-! Residual ranks of the two balanced designs. Each full-rank
parametrisation below represents every fitted mean, including the common
intercept and all centre intercepts in the nested design. -/
open Matrix Finset
namespace P0.BalancedRanks
open ResidualProcesses ContrastBasis
variable {G D : Type*} [Fintype G] [DecidableEq G] [Nonempty G] [Fintype D] [DecidableEq D]
variable (x : D → ℝ)

def nested : Matrix (G × D) (G ⊕ Unit) ℝ := fun p ↦ Sum.elim (fun g ↦ if g=p.1 then 1 else 0) (fun _ ↦ x p.2)

theorem nested_apply (b : G ⊕ Unit → ℝ) (g : G) (t : D) :
    (nested x *ᵥ b) (g,t) = b (.inl g)+b (.inr ())*x t := by
  simp [nested,mulVec,dotProduct,Fintype.sum_sum_type,ite_mul,mul_comm]

theorem nested_span {C : Type*} (centre : G → C) (base slope : ℝ) (c : C → ℝ) (u : G → ℝ) :
    ∃ b, ∀ g t, (nested x *ᵥ b) (g,t)=base+c (centre g)+u g+slope*x t :=
  ⟨Sum.elim (fun g ↦ base+c (centre g)+u g) (fun _ ↦ slope),fun g t ↦ nested_apply _ _ _ _⟩

private theorem identify {u v a b : ℝ} {i j : D} (diff : x i≠x j)
    (h₁ : u+a*x i=v+b*x i) (h₂ : u+a*x j=v+b*x j) : a=b := by
  have z : (a-b)*(x i-x j)=0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr diff))

theorem nested_rank {i j : D} (diff : x i≠x j) :
    Module.finrank ℝ (contrastSpace (nested (G:=G) x))=Fintype.card G*Fintype.card D-Fintype.card G-1 := by
  have inj : Function.Injective (nested (G:=G) x).mulVec := by
    intro b c e
    have h g t := congrFun e (g,t)
    simp only [nested_apply] at h
    let g : G := Classical.choice inferInstance
    have slope := identify x diff (h g i) (h g j)
    ext k
    cases k with
    | inl k => linarith [h k i,congrArg (fun a ↦ a*x i) slope]
    | inr k => exact slope
  have r := contrast_dimension (nested x) inj
  simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_prod] at r
  omega

def crossed (m : ℕ) : Matrix ((G × Fin (m+1)) × D) (G ⊕ (Fin m ⊕ Unit)) ℝ := fun p ↦
  Sum.elim (fun g ↦ if g=p.1.1 then 1 else 0) (Sum.elim (fun i ↦ if i.succ=p.1.2 then 1 else 0) (fun _ ↦ x p.2))

theorem crossed_first (m : ℕ) (b : G ⊕ (Fin m ⊕ Unit) → ℝ) (g : G) (t : D) :
    (crossed x m *ᵥ b) ((g,0),t)=b (.inl g)+b (.inr (.inr ()))*x t := by
  simp [crossed,mulVec,dotProduct,Fintype.sum_sum_type,ite_mul,mul_comm]

theorem crossed_succ {m : ℕ} (b : G ⊕ (Fin m ⊕ Unit) → ℝ) (g : G) (i : Fin m) (t : D) :
    (crossed x m *ᵥ b) ((g,i.succ),t)=b (.inl g)+b (.inr (.inl i))+b (.inr (.inr ()))*x t := by
  simp [crossed,mulVec,dotProduct,Fintype.sum_sum_type,ite_mul,mul_comm,add_assoc]

theorem crossed_span {m : ℕ} (base slope : ℝ) (u : G → ℝ) (v : Fin (m+1) → ℝ) :
    ∃ b, ∀ g i t, (crossed x m *ᵥ b) ((g,i),t)=base+u g+v i+slope*x t := by
  let b : G ⊕ (Fin m ⊕ Unit) → ℝ := Sum.elim (fun g ↦ base+u g+v 0) (Sum.elim (fun i ↦ v i.succ-v 0) (fun _ ↦ slope))
  refine ⟨b,?_⟩; intro g i t
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact crossed_first x m b g t
  · rw [crossed_succ]; dsimp [b]; ring

theorem crossed_rank {m : ℕ} {i j : D} (diff : x i≠x j) :
    Module.finrank ℝ (contrastSpace (crossed (G:=G) x m)) =
      (Fintype.card G*(m+1))*Fintype.card D-Fintype.card G-(m+1) := by
  have inj : Function.Injective (crossed (G:=G) x m).mulVec := by
    intro b c e
    have h g t := congrFun e ((g,0),t)
    simp only [crossed_first] at h
    let g : G := Classical.choice inferInstance
    have slope := identify x diff (h g i) (h g j)
    have subj k : b (.inl k)=c (.inl k) := by linarith [h k i,congrArg (fun a ↦ a*x i) slope]
    ext k; cases k with
    | inl k => exact subj k
    | inr k =>
      cases k with
      | inr k => exact slope
      | inl k =>
        have v := congrFun e ((g,k.succ),i)
        simpa only [crossed_succ,slope,subj,add_left_inj,add_right_inj] using v
  have r := contrast_dimension (crossed x m) inj
  simp only [Fintype.card_sum,Fintype.card_unit,Fintype.card_prod,Fintype.card_fin] at r
  omega
end P0.BalancedRanks
