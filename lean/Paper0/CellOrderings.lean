import Paper0.RMarks
import ResidualProcesses.ProjectionRemarks

/-! Section S1.3. Tied fitted ordering values factor through the indicator
matrix of their cells, at every scale and for every choice of marks. -/
open Matrix Finset
namespace P0.CellOrderings
open ResidualProcesses GeneralProjection
variable {I C B K T : Type*} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]

def incidence (g : I → C) : Matrix I C ℝ := fun i u ↦ if g i=u then 1 else 0

theorem weights (g : I → C) (a : C → ℝ) :
    incidence g *ᵥ a = a ∘ g := by ext i; simp [incidence,mulVec,dotProduct,ite_mul]

theorem joins (g : I → C) (coarser : C → B) :
    incidence (coarser ∘ g) = incidence g * incidence coarser := by
  ext i j
  change (if coarser (g i)=j then (1:ℝ) else 0) = ∑ c, (if g i=c then 1 else 0)*incidence coarser c j
  simp only [ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  rfl

theorem factor (G : Matrix I K ℝ) (g : I → C) (a : C → ℝ) (m : I → ℝ) :
    (a ∘ g) ⬝ᵥ (residualMatrix G *ᵥ m) =
      a ⬝ᵥ (incidence g).transpose *ᵥ (residualMatrix G *ᵥ m) := by
  rw [← weights g a,dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,dotProduct_comm]

theorem zero (G : Matrix I K ℝ) (g : I → C) (a : T → C → ℝ) (m : I → ℝ)
    (h : residualMatrix G * incidence g=0) : ∀ t, (a t ∘ g) ⬝ᵥ (residualMatrix G *ᵥ m) = 0 := by
  intro t
  have eq := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul,residual_matrix_symmetric,Matrix.transpose_zero] at eq
  rw [factor,mulVec_mulVec,eq,Matrix.zero_mulVec,dotProduct_zero]

theorem coarser_zero (G : Matrix I K ℝ) (g : I → C) (coarser : C → B)
    (span : ∀ u, ∃ v : K → ℝ, G *ᵥ v = fun i ↦ incidence g i u) :
    residualMatrix G * incidence (coarser ∘ g) = 0 := by
  classical
  choose v hv using span
  let V : Matrix K C ℝ := fun k u ↦ v u k
  have hv' : incidence g=G*V := by ext i u; exact (congrFun (hv u) i).symm
  rw [joins,hv',← Matrix.mul_assoc,← Matrix.mul_assoc,residual_matrix_annihilates,Matrix.zero_mul,Matrix.zero_mul]
end P0.CellOrderings
