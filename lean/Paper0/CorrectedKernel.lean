import Paper0.GaussianBlockMoments

/-! The corrected covariance estimator as a quadratic form, with the
operator norm and maximal unit energy in Proposition 8. -/
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace P0.CorrectedKernel
open ResidualProcesses RandomLMMKernels BlockKernelEnergy
variable {I J U : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype U] [DecidableEq U]
variable (unit : I → U) (c d : I → ℝ)

noncomputable def productBlock : Matrix I I ℝ :=
  fun i j ↦ if unit j=unit i then c i*d j else 0

def contribution (c y : I → ℝ) (u : U) := ∑ i ∈ univ.filter (fun i ↦ unit i=u), c i*y i

theorem sum_eq (y : I → ℝ) :
    (∑ u, contribution unit c y u*contribution unit d y u) = y ⬝ᵥ (productBlock unit c d *ᵥ y) := by
  classical
  have row i : (productBlock unit c d *ᵥ y) i=c i*contribution unit d y (unit i) := by
    simp only [productBlock,mulVec,dotProduct,contribution,sum_filter,mul_sum]
    apply sum_congr rfl; intro j _; split_ifs <;> ring
  simp only [dotProduct,row]
  unfold contribution
  simp_rw [sum_mul,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  simp only [sum_filter,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]; ring

theorem quadratic (B : Matrix I J ℝ) (z : J → ℝ) :
    (∑ u, contribution unit c (B *ᵥ z) u*contribution unit d (B *ᵥ z) u) =
      z ⬝ᵥ ((B.transpose * productBlock unit c d * B) *ᵥ z) := by
  rw [sum_eq,dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,dotProduct_comm]
  simp only [mulVec_mulVec,Matrix.mul_assoc]

/-- The trace of the corrected fitted kernel is its known-variance mean.
The mean-square error is bounded by 16 χ² b times the total energy of c. -/
theorem gaussian_bound (B : Matrix I J ℝ) (b : ℝ)
    (bound : ∀ u, ∑ i ∈ univ.filter (fun i ↦ unit i=u), (d i)^2 ≤ b) :
    let H := B.transpose * productBlock unit c d * B
    (∫ z, ((∑ u, contribution unit c (B *ᵥ z) u*contribution unit d (B *ᵥ z) u)-H.trace)^2
      ∂standardNormalLaw J) ≤ 16*‖B*B.transpose‖^2*(b*∑ i, (c i)^2) := by
  dsimp only
  simp_rw [quadratic unit c d B]
  let H := B.transpose * productBlock unit c d * B
  have e z : z ⬝ᵥ (H *ᵥ z)=∑ i, ∑ j, z i*H i j*z j := by simp only [mulVec,dotProduct,mul_sum,mul_assoc]
  change (∫ z, (z ⬝ᵥ (H *ᵥ z)-H.trace)^2 ∂standardNormalLaw J) ≤ _
  simp_rw [e]
  apply (GaussianBlockMoments.quadratic_moment H).trans
  have hh := congruence B.transpose (productBlock unit c d)
  simp only [Matrix.transpose_transpose] at hh
  have hd := blocks unit c d b bound
  have hle := hh.trans (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ)≤16)).trans_eq (by ring)

end P0.CorrectedKernel
