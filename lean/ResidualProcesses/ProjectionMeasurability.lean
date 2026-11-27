import ResidualProcesses.GeneralProjection
import ResidualProcesses.MatrixMeasurability
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecificLimits.Basic

/-! The residual projection is a measurable function of an arbitrary
design matrix, including rank changes. It is the pointwise limit of the
regularized inverses (I+k G G-transpose)^{-1}. -/

open MeasureTheory Matrix Filter Topology
open scoped BigOperators Real MatrixOrder

namespace ResidualProcesses
namespace ProjectionMeasurability

open GeneralProjection

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

noncomputable def gram (G : Matrix ι κ ℝ) : Matrix ι ι ℝ := G*G.transpose

noncomputable def regularizedProjection (G : Matrix ι κ ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  (1+(k:ℝ) • gram G)⁻¹

omit [DecidableEq ι] [DecidableEq κ] in
theorem gram_posSemidef (G : Matrix ι κ ℝ) : (gram G).PosSemidef := by
  simpa only [gram,Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose G

theorem gram_kernel (G : Matrix ι κ ℝ) :
    (LinearMap.range (Matrix.toEuclideanLin G))ᗮ =
      LinearMap.ker (Matrix.toEuclideanLin (gram G)) := by
  have htr : Matrix.toEuclideanLin G.transpose = (Matrix.toEuclideanLin G).adjoint := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint G
  rw [LinearMap.orthogonal_range,gram,Matrix.toEuclideanLin,Matrix.toLpLin_mul_same,
    ← Matrix.toEuclideanLin,htr,LinearMap.ker_self_comp_adjoint]

theorem projection_eigenvector (G : Matrix ι κ ℝ) (x : ι → ℝ) (lam : ℝ)
    (heig : gram G *ᵥ x = lam • x) :
    residualMatrix G *ᵥ x = (if lam = 0 then (1:ℝ) else 0) • x := by
  by_cases hlam : lam = 0
  · simp only [hlam,ite_eq_left,one_smul]
    apply (WithLp.toLp_injective 2).eq_iff.mp
    rw [residual_matrix_apply]
    apply Submodule.starProjection_eq_self_iff.mpr
    rw [gram_kernel,LinearMap.mem_ker]
    change WithLp.toLp 2 (gram G *ᵥ x) = 0
    simp [heig,hlam]
  · simp only [hlam,ite_false,zero_smul]
    have hh := congrArg (fun y ↦ residualMatrix G *ᵥ y) heig
    rw [Matrix.mulVec_mulVec,gram,← Matrix.mul_assoc,residual_matrix_annihilates,
      Matrix.zero_mul,Matrix.zero_mulVec,Matrix.mulVec_smul] at hh
    exact (smul_eq_zero.mp hh.symm).resolve_left hlam

omit [DecidableEq κ] in
theorem regularizer_posDef (G : Matrix ι κ ℝ) (k : ℕ) :
    (1+(k:ℝ) • gram G).PosDef :=
  Matrix.PosDef.one.add_posSemidef ((gram_posSemidef G).smul (Nat.cast_nonneg k))

omit [DecidableEq κ] in
theorem regularized_eigenvector (G : Matrix ι κ ℝ) (x : ι → ℝ) (lam : ℝ)
    (hlam : 0 ≤ lam) (heig : gram G *ᵥ x = lam • x) (k : ℕ) :
    regularizedProjection G k *ᵥ x = (1+(k:ℝ)*lam)⁻¹ • x := by
  have hc : 1+(k:ℝ)*lam ≠ 0 := ne_of_gt (by positivity)
  have he : (1+(k:ℝ) • gram G) *ᵥ ((1+(k:ℝ)*lam)⁻¹ • x) = x := by
    rw [Matrix.mulVec_smul,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,heig,
      smul_smul]
    have hsum : x+((k:ℝ)*lam) • x = (1+(k:ℝ)*lam) • x := by module
    rw [hsum,smul_smul,inv_mul_cancel₀ hc,one_smul]
  have hh := congrArg (fun y ↦ (1+(k:ℝ) • gram G)⁻¹ *ᵥ y) he
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).1 (regularizer_posDef G k).isUnit),Matrix.one_mulVec] at hh
  exact hh.symm

theorem regularized_eigenvector_tendsto (G : Matrix ι κ ℝ) (x : ι → ℝ) (lam : ℝ)
    (hlam : 0 ≤ lam) (heig : gram G *ᵥ x = lam • x) :
    Tendsto (fun k ↦ regularizedProjection G k *ᵥ x) atTop (𝓝 (residualMatrix G *ᵥ x)) := by
  have hs : Tendsto (fun k : ℕ ↦ (1+(k:ℝ)*lam)⁻¹) atTop
      (𝓝 (if lam = 0 then (1:ℝ) else 0)) := by
    by_cases h : lam = 0
    · simp [h]
    · simp only [h,ite_false]
      have ht : Tendsto (fun k : ℕ ↦ (lam*(k:ℝ)+1)⁻¹) atTop (𝓝 0) :=
        (tendsto_mul_add_inv_atTop_nhds_zero lam 1 h).comp
          (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [mul_comm,add_comm] using ht
  simpa only [regularized_eigenvector G x lam hlam heig,
    projection_eigenvector G x lam heig] using hs.smul_const x

/-- Expansion in an orthonormal eigenbasis proves convergence on every
vector. Zero eigenvalues are retained, and positive eigenvalues vanish. -/
theorem regularized_mulVec_tendsto (G : Matrix ι κ ℝ) (x : ι → ℝ) :
    Tendsto (fun k ↦ regularizedProjection G k *ᵥ x) atTop (𝓝 (residualMatrix G *ᵥ x)) := by
  let b := (gram_posSemidef G).isHermitian.eigenvectorBasis
  let c := b.repr (WithLp.toLp 2 x)
  have hx : (∑ i, c i • (b i).ofLp) = x := by
    simpa only [WithLp.ofLp_sum,WithLp.ofLp_smul,WithLp.ofLp_toLp] using
      congrArg WithLp.ofLp (b.sum_repr (WithLp.toLp 2 x))
  have heq (A : Matrix ι ι ℝ) : A *ᵥ x = ∑ i, c i • (A *ᵥ (b i).ofLp) := by
    change A.mulVecLin x = _
    rw [← hx,map_sum]
    simp only [map_smul]
    rfl
  have hi (i : ι) : Tendsto (fun k ↦ regularizedProjection G k *ᵥ (b i).ofLp) atTop
      (𝓝 (residualMatrix G *ᵥ (b i).ofLp)) :=
    regularized_eigenvector_tendsto G _ ((gram_posSemidef G).isHermitian.eigenvalues i)
      ((gram_posSemidef G).eigenvalues_nonneg i)
      ((gram_posSemidef G).isHermitian.mulVec_eigenvectorBasis i)
  simpa only [← heq] using
    (tendsto_finsetSum Finset.univ (fun i _ ↦ (hi i).const_smul (c i)))

theorem regularized_matrix_tendsto (G : Matrix ι κ ℝ) :
    Tendsto (regularizedProjection G) atTop (𝓝 (residualMatrix G)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have h := (tendsto_pi_nhds.mp (regularized_mulVec_tendsto G (Pi.single j 1))) i
  simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using h

omit [DecidableEq κ] in
theorem regularized_matrix_measurable (k : ℕ) :
    Measurable (fun G : Matrix ι κ ℝ ↦ regularizedProjection G k) := by
  have hg : Measurable (gram : Matrix ι κ ℝ → Matrix ι ι ℝ) :=
    MatrixMeasurability.measurable_matrix_mul id Matrix.transpose measurable_id (by fun_prop)
  apply MatrixMeasurability.measurable_inverse
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact measurable_const.add
    (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hg)).const_mul (k:ℝ))

/-- Measurability across rank changes follows by pointwise limits of
measurable inverses; no constant-rank restriction is required. -/
theorem residual_matrix_measurable :
    Measurable (residualMatrix : Matrix ι κ ℝ → Matrix ι ι ℝ) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  apply measurable_of_tendsto_metrizable
    (fun k ↦ (measurable_pi_apply j).comp
      ((measurable_pi_apply i).comp (regularized_matrix_measurable k)))
  exact tendsto_pi_nhds.mpr (fun G ↦ tendsto_pi_nhds.mp
    (tendsto_pi_nhds.mp (regularized_matrix_tendsto G) i) j)

theorem residual_projection_measurable :
    Measurable (residualProjection : Matrix ι κ ℝ →
      (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)) := by
  let T : Matrix ι ι ℝ →ₗ[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toEuclideanLin.toLinearMap
  have hT : Continuous T := T.continuous_of_finiteDimensional
  have heq : (fun G : Matrix ι κ ℝ ↦ T (residualMatrix G)) = residualProjection := by
    funext G
    apply ContinuousLinearMap.coe_injective
    change Matrix.toEuclideanLin (residualMatrix G) = (residualProjection G).toLinearMap
    exact residual_matrix_lin G
  rw [← heq]
  exact hT.measurable.comp residual_matrix_measurable

end ProjectionMeasurability
end ResidualProcesses
