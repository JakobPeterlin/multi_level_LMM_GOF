import Paper0.CorrectedScoreBounds
import ResidualProcesses.RandomInterceptVerification

/-! Assembly of the actual correction for an arbitrary partition, including
singular blocks. All coordinates on the right are in observation order. -/
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace P0.CorrectedPartition
open ResidualProcesses RandomLMMKernels GaussianSubspaces ProjectedLikelihood PredictionMatrices
  TildeCalibration SphericalLeverage CorrectedKernel
variable {N k m : ℕ} {I : Fin m → Type*} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
    (ids : (Σ u,I u) ≃ Fin N) (W : Matrix (Fin N) (Fin k) ℝ)
local notation "R" => noiseProjection W (noFixed N)
local notation "G" => standardNormalLaw (Fin N)

def unit (j : Fin N) := (ids.symm j).1

theorem fiber_sum (u : Fin m) (f : Fin N → ℝ) :
    (∑ j ∈ univ.filter (fun j ↦ unit ids j=u), f j) = ∑ i, f (ids ⟨u,i⟩) := by
  rw [sum_filter,← ids.sum_comp (fun j ↦ if unit ids j=u then f j else 0),Fintype.sum_sigma]
  simp only [unit,Equiv.symm_apply_apply]
  rw [Fintype.sum_eq_single u]; · simp
  intro v hv; simp [hv]

def selectRows (u : Fin m) : Matrix (I u) (Fin N) ℝ := fun i j ↦ if j=ids ⟨u,i⟩ then 1 else 0

theorem select_mulVec (u : Fin m) (v : Fin N → ℝ) :
    selectRows ids u *ᵥ v = fun i ↦ v (ids ⟨u,i⟩) := by
  ext i; simp [selectRows,mulVec,dotProduct,ite_mul]

noncomputable def row (q : Σ u,I u) : Fin N → ℝ :=
  let M := (R).submatrix (fun i ↦ ids ⟨q.1,i⟩) id
  (BlockLeverage.adjust M * selectRows ids q.1) q.2

noncomputable def matrix : Matrix (Fin N) (Fin N) ℝ := fun p ↦ row ids W (ids.symm p)

theorem matrix_row (p : Σ u,I u) : matrix ids W (ids p)=row ids W p :=
  congrArg (row ids W) (ids.symm_apply_apply p)

theorem action (u : Fin m) (v : Fin N → ℝ) :
    (fun i ↦ (matrix ids W *ᵥ v) (ids ⟨u,i⟩)) =
      BlockLeverage.adjust ((R).submatrix (fun i ↦ ids ⟨u,i⟩) id) *ᵥ (fun i ↦ v (ids ⟨u,i⟩)) := by
  ext i
  let M := (R).submatrix (fun i ↦ ids ⟨u,i⟩) id
  change (matrix ids W (ids ⟨u,i⟩)) ⬝ᵥ v=_
  rw [matrix_row]
  change ((BlockLeverage.adjust M * selectRows ids u) *ᵥ v) i=_
  rw [← mulVec_mulVec,select_mulVec]

theorem unit_score (u : Fin m) (w z : Fin N → ℝ) :
    contribution (unit ids) (R *ᵥ w) (matrix ids W *ᵥ z) u =
      let M := (R).submatrix (fun i ↦ ids ⟨u,i⟩) id
      (M *ᵥ w) ⬝ᵥ (BlockLeverage.adjust M *ᵥ (fun i ↦ z (ids ⟨u,i⟩))) := by
  unfold contribution
  rw [fiber_sum]
  apply sum_congr rfl; intro i _
  rw [← action]; rfl

theorem mean (hr : 0 < noiseDimension W (noFixed N)) (a b : Fin N → ℝ) :
    (∫ z, CorrectedScoreBounds.kernel (unit ids) (matrix ids W) (R *ᵥ a) (R *ᵥ b) (marks W z) / N ∂G) =
      ((R *ᵥ a) ⬝ᵥ (R *ᵥ b))/N := by
  simp only [CorrectedScoreBounds.kernel,unit_score]
  exact GaussianBlockMoments.partition_covariance W hr ids a b

theorem transpose_matrix : (matrix ids W).transpose=matrix ids W := by
  let A (u : Fin m) := BlockLeverage.adjust ((R).submatrix (fun i ↦ ids ⟨u,i⟩) id)
  have entry (u v : Fin m) (i : I u) (j : I v) :
      matrix ids W (ids ⟨u,i⟩) (ids ⟨v,j⟩) =
        ∑ l, if (⟨v,j⟩ : Σ u,I u)=⟨u,l⟩ then A u i l else 0 := by
    rw [matrix_row]; simp only [row,Matrix.mul_apply,selectRows,mul_ite,mul_one,mul_zero,Equiv.apply_eq_iff_eq]
    rfl
  ext p q
  obtain ⟨⟨u,i⟩,rfl⟩ := ids.surjective p
  obtain ⟨⟨v,j⟩,rfl⟩ := ids.surjective q
  rw [transpose_apply,entry,entry]
  by_cases h : u=v
  · subst v
    simp only [Sigma.mk.inj_iff,heq_eq_eq,true_and,sum_ite_eq',sum_ite_eq,mem_univ,ite_true]
    exact congrFun (congrFun (BlockLeverage.symmetric _) i) j
  · have ne (a : I u) (b : I v) : (⟨u,a⟩ : Σ u,I u)≠⟨v,b⟩ := fun e ↦ h (congrArg Sigma.fst e)
    simp [ne,fun a b ↦ (ne a b).symm]

theorem covariance_matrix :
    (matrix ids W*R)*(matrix ids W*R).transpose = matrix ids W*R*matrix ids W := by
  rw [Matrix.transpose_mul,transpose_matrix]
  have sym : (R).transpose=R := GeneralProjection.residual_matrix_symmetric _
  have idem : R*R=R := GeneralProjection.residual_matrix_idempotent _
  rw [sym,Matrix.mul_assoc,← Matrix.mul_assoc R,idem,Matrix.mul_assoc]

end P0.CorrectedPartition
