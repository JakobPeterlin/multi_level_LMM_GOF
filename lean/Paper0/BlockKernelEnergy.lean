import Paper0.SphericalLeverage
import ResidualProcesses.MLREMLGeneralMatrix

/-! The variance bound in the proof of Proposition 8. Block diagonal
assembly is explicit, and the operator norm is the Euclidean operator norm. -/
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace P0.BlockKernelEnergy
open ResidualProcesses MLREMLGeneralMatrix
variable {I J K G : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype G]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

def energy (A : Matrix I J ℝ) := ∑ i, ∑ j, (A i j)^2

theorem transpose (A : Matrix I J ℝ) : energy A.transpose = energy A := by
  unfold energy; rw [sum_comm]; rfl

theorem left (A : Matrix I J ℝ) (D : Matrix J K ℝ) : energy (A*D) ≤ ‖A‖^2*energy D := by
  unfold energy
  rw [sum_comm, sum_comm (f:=fun j k ↦ D j k^2),mul_sum]
  apply sum_le_sum; intro k _
  exact sum_sq_mulVec_le A (fun j ↦ D j k)

theorem congruence (A : Matrix I J ℝ) (D : Matrix J J ℝ) :
    energy (A*D*A.transpose) ≤ ‖A.transpose*A‖^2*energy D := by
  have right : energy (A*D*A.transpose) ≤ ‖A‖^2*energy (A*D) := by
    rw [← transpose (A*D*A.transpose),Matrix.transpose_mul,Matrix.transpose_transpose]
    apply (left A _).trans_eq; rw [transpose]
  have normEq : ‖A.transpose*A‖=‖A‖*‖A‖ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose_mul_self A
  apply right.trans ((mul_le_mul_of_nonneg_left (left A D) (sq_nonneg _)).trans_eq ?_)
  rw [normEq]; ring

/-- Frobenius energy of the diagonal blocks c_U d_Uᵀ. A nonsymmetric
cross-product is allowed. -/
theorem blocks [DecidableEq G] (unit : I → G) (c d : I → ℝ) (b : ℝ)
    (bound : ∀ g, ∑ j ∈ univ.filter (fun j ↦ unit j=g), (d j)^2 ≤ b) :
    let D : Matrix I I ℝ := fun i j ↦ if unit j=unit i then c i*d j else 0
    energy D ≤ b*∑ i, (c i)^2 := by
  classical
  dsimp only; rw [mul_comm b,sum_mul]
  apply sum_le_sum; intro i _
  have eq : (∑ j, (if unit j=unit i then c i*d j else 0)^2) =
      (c i)^2*∑ j ∈ univ.filter (fun j ↦ unit j=unit i), (d j)^2 := by
    rw [mul_sum,sum_filter]; apply sum_congr rfl; intro j _
    split_ifs <;> simp [mul_pow]
  rw [eq]; gcongr; exact bound _

end P0.BlockKernelEnergy
