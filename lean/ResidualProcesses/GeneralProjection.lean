import ResidualProcesses.GaussianMatrixLaws
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! The full random-design residual projection, constructed from its
column space. No rank assumption, projection identity or contraction is
postulated. The Moore--Penrose formula is identified by its equations. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators Real

namespace ResidualProcesses
namespace GeneralProjection

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

noncomputable def residualProjection (G : Matrix ι κ ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (LinearMap.range (Matrix.toEuclideanLin G))ᗮ.starProjection

noncomputable def residualMatrix (G : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  Matrix.toEuclideanLin.symm (residualProjection G).toLinearMap

theorem residual_matrix_lin (G : Matrix ι κ ℝ) :
    Matrix.toEuclideanLin (residualMatrix G) = (residualProjection G).toLinearMap :=
  LinearEquiv.apply_symm_apply _ _

theorem residual_matrix_apply (G : Matrix ι κ ℝ) (x : ι → ℝ) :
    WithLp.toLp 2 (residualMatrix G *ᵥ x) = residualProjection G (WithLp.toLp 2 x) := by
  exact congrArg (fun f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι ↦
    f (WithLp.toLp 2 x)) (residual_matrix_lin G)

omit [DecidableEq ι] in
theorem residual_projection_zero :
    residualProjection (0 : Matrix ι κ ℝ) = ContinuousLinearMap.id ℝ _ := by
  simp only [residualProjection,map_zero,LinearMap.range_zero,
    Submodule.bot_orthogonal_eq_top,Submodule.starProjection_top]

omit [DecidableEq ι] in
theorem residual_projection_idempotent (G : Matrix ι κ ℝ) (x : EuclideanSpace ℝ ι) :
    residualProjection G (residualProjection G x) = residualProjection G x := by
  exact congrArg (fun f : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι ↦ f x)
    (Submodule.isIdempotentElem_starProjection (LinearMap.range (Matrix.toEuclideanLin G))ᗮ)

omit [DecidableEq ι] in
theorem residual_projection_symmetric (G : Matrix ι κ ℝ) (x y : EuclideanSpace ℝ ι) :
    inner ℝ (residualProjection G x) y = inner ℝ x (residualProjection G y) :=
  Submodule.inner_starProjection_left_eq_right _ x y

omit [DecidableEq ι] in
theorem residual_projection_contracts (G : Matrix ι κ ℝ) (x : EuclideanSpace ℝ ι) :
    ‖residualProjection G x‖ ≤ ‖x‖ := Submodule.norm_starProjection_apply_le _ x

theorem residual_matrix_idempotent (G : Matrix ι κ ℝ) :
    residualMatrix G*residualMatrix G = residualMatrix G := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin,Matrix.toLpLin_mul_same,← Matrix.toEuclideanLin,
    residual_matrix_lin]
  apply LinearMap.ext
  intro x
  exact residual_projection_idempotent G x

theorem residual_matrix_symmetric (G : Matrix ι κ ℝ) :
    (residualMatrix G).transpose = residualMatrix G := by
  have hh : (residualMatrix G).IsHermitian := Matrix.isSymmetric_toEuclideanLin_iff.1 (by
    rw [residual_matrix_lin]
    exact Submodule.starProjection_isSymmetric _)
  simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hh

theorem projection_norm_sq_matrix (G : Matrix ι κ ℝ) (x : ι → ℝ) :
    ‖residualProjection G (WithLp.toLp 2 x)‖^2 = x ⬝ᵥ (residualMatrix G *ᵥ x) := by
  rw [← real_inner_self_eq_norm_sq,residual_projection_symmetric,residual_projection_idempotent,
    ← residual_matrix_apply]
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  exact dotProduct_comm _ _

theorem residual_matrix_annihilates (G : Matrix ι κ ℝ) : residualMatrix G*G = 0 := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toEuclideanLin,Matrix.toLpLin_mul_same,← Matrix.toEuclideanLin,
    residual_matrix_lin,map_zero]
  apply LinearMap.ext
  intro x
  apply (Submodule.starProjection_apply_eq_zero_iff _).2
  exact Submodule.le_orthogonal_orthogonal _ ⟨x,rfl⟩

theorem residual_covariance_annihilates (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ) :
    residualMatrix G*(G*Λ*G.transpose) = 0 := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,residual_matrix_annihilates,
    Matrix.zero_mul,Matrix.zero_mul]

theorem residual_relative_covariance (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ) :
    residualMatrix G*(1+G*Λ*G.transpose)*(residualMatrix G).transpose = residualMatrix G := by
  rw [residual_matrix_symmetric,Matrix.mul_add,Matrix.mul_one,
    residual_covariance_annihilates,add_zero,residual_matrix_idempotent]

/-- Every Moore--Penrose inverse produces the constructed orthogonal
residual projection. Only its defining equations enter this identity. -/
theorem penrose_residual_eq (G : Matrix ι κ ℝ) (J : Matrix κ ι ℝ)
    (hGJG : G*J*G = G) (hSym : (G*J).transpose = G*J) :
    1-G*J = residualMatrix G := by
  apply Matrix.toEuclideanLin.injective
  rw [map_sub,Matrix.toEuclideanLin,Matrix.toLpLin_one,Matrix.toLpLin_mul_same,
    ← Matrix.toEuclideanLin,residual_matrix_lin]
  apply LinearMap.ext
  intro x
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · apply (Submodule.mem_orthogonal _ _).2
    rintro _ ⟨y,rfl⟩
    have hsym : (Matrix.toEuclideanLin (G*J)).IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.2 (by
        simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hSym)
    have hfix : Matrix.toEuclideanLin (G*J) (Matrix.toEuclideanLin G y) = Matrix.toEuclideanLin G y := by
      have hh := congrArg (fun A : Matrix ι κ ℝ ↦ Matrix.toEuclideanLin A y) hGJG
      simpa only [Matrix.toEuclideanLin,Matrix.toLpLin_mul_same,LinearMap.comp_apply] using hh
    have hmul : Matrix.toEuclideanLin (G*J) =
        (Matrix.toEuclideanLin G).comp (Matrix.toEuclideanLin J) := Matrix.toLpLin_mul_same _ _ _
    rw [hmul] at hsym hfix
    change inner ℝ (Matrix.toEuclideanLin G y)
      (x-(Matrix.toEuclideanLin G).comp (Matrix.toEuclideanLin J) x) = 0
    rw [inner_sub_right,← hsym,hfix,sub_self]
  · exact Submodule.le_orthogonal_orthogonal _ (by
      refine ⟨Matrix.toEuclideanLin J x,?_⟩
      change Matrix.toEuclideanLin G (Matrix.toEuclideanLin J x) =
        x-(x-Matrix.toEuclideanLin G (Matrix.toEuclideanLin J x))
      abel)

end GeneralProjection
end ResidualProcesses
