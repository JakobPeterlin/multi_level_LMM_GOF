import ResidualProcesses.REMLProjected

/-! Construction of REML contrasts from the fixed-design orthogonal complement. -/

open Matrix
open scoped BigOperators Real

namespace ResidualProcesses
namespace ContrastBasis

open GeneralProjection

variable {ι p : Type*} [Fintype ι] [Fintype p] [DecidableEq ι] [DecidableEq p]

noncomputable abbrev contrastSpace (X : Matrix ι p ℝ) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  (LinearMap.range (Matrix.toEuclideanLin X))ᗮ

noncomputable def contrastBasis (X : Matrix ι p ℝ) :=
  stdOrthonormalBasis ℝ (contrastSpace X)

noncomputable def contrastMatrix (X : Matrix ι p ℝ) :
    Matrix ι (Fin (Module.finrank ℝ (contrastSpace X))) ℝ :=
  fun i j ↦ (contrastBasis X j).val i

theorem contrast_matrix_orthonormal (X : Matrix ι p ℝ) :
    (contrastMatrix X).transpose*contrastMatrix X=1 := by
  ext i j
  have h := (orthonormal_iff_ite.mp (contrastBasis X).orthonormal) j i
  change inner ℝ ((contrastBasis X j).val) ((contrastBasis X i).val)=_ at h
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  simp only [star_trivial] at h
  change _ = if i=j then 1 else 0
  exact h.trans (if_congr (show (j=i) ↔ (i=j) from eq_comm) rfl rfl)

theorem contrast_matrix_spans (X : Matrix ι p ℝ) :
    contrastMatrix X*(contrastMatrix X).transpose=residualMatrix X := by
  apply Matrix.mulVec_injective
  funext x
  apply WithLp.toLp_injective 2
  rw [residual_matrix_apply,← Matrix.mulVec_mulVec]
  have h := (contrastBasis X).orthogonalProjectionOnto_apply_eq_sum (WithLp.toLp 2 x)
  have hh := congrArg (fun v : contrastSpace X ↦ (v : EuclideanSpace ℝ ι)) h
  change residualProjection X (WithLp.toLp 2 x)=_ at hh
  rw [hh]
  apply PiLp.ext
  intro i
  simp only [contrastMatrix,Matrix.mulVec,
    dotProduct,Matrix.transpose_apply,Submodule.coe_sum,Submodule.coe_smul,
    WithLp.ofLp_sum,WithLp.ofLp_smul,WithLp.ofLp_toLp,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_comm]

theorem contrast_dimension (X : Matrix ι p ℝ) (hX : Function.Injective X.mulVec) :
    Module.finrank ℝ (contrastSpace X)+Fintype.card p=Fintype.card ι := by
  have hinj : Function.Injective (Matrix.toEuclideanLin X) := by
    intro x y h
    apply WithLp.ofLp_injective
    exact hX (congrArg WithLp.ofLp h)
  have h := (LinearMap.range (Matrix.toEuclideanLin X)).finrank_add_finrank_orthogonal
  rw [LinearMap.finrank_range_of_inj hinj] at h
  dsimp only [contrastSpace]
  rw [add_comm]
  convert! h using 1 <;> simp only [finrank_euclideanSpace]

end ContrastBasis
end ResidualProcesses
