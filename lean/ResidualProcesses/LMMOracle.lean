import ResidualProcesses.GeneralProjection
import ResidualProcesses.GaussianMatrixTransforms

/-! Exact oracle orthogonality for an arbitrary Gaussian mixed-model
design. The full random-effect design may be rank deficient and the
random-effect covariance may be singular. -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped BigOperators Real MatrixOrder

namespace ResidualProcesses
namespace LMMOracle

open GeneralProjection GaussianMatrixTransforms

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

noncomputable def contribution (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ) : Matrix ι ι ℝ :=
  G*Λ*G.transpose

noncomputable def relativeCovariance (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ) : Matrix ι ι ℝ :=
  1+contribution G Λ

noncomputable def predictor (G : Matrix ι κ ℝ) (Λ ΛS : Matrix κ κ ℝ) : Matrix ι ι ℝ :=
  contribution G ΛS*(relativeCovariance G Λ)⁻¹

omit [DecidableEq ι] [DecidableEq κ] in
theorem contribution_posSemidef (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ)
    (hΛ : Λ.PosSemidef) : (contribution G Λ).PosSemidef := by
  simpa only [contribution,Matrix.conjTranspose_eq_transpose_of_trivial] using
    hΛ.mul_mul_conjTranspose_same G

omit [DecidableEq κ] in
theorem relative_covariance_posDef (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ)
    (hΛ : Λ.PosSemidef) : (relativeCovariance G Λ).PosDef :=
  Matrix.PosDef.one.add_posSemidef (contribution_posSemidef G Λ hΛ)

omit [DecidableEq κ] in
theorem relative_covariance_symmetric (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ)
    (hΛ : Λ.PosSemidef) : (relativeCovariance G Λ).transpose = relativeCovariance G Λ := by
  simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using
    (relative_covariance_posDef G Λ hΛ).isHermitian

omit [DecidableEq κ] in
theorem relative_covariance_inverse (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ)
    (hΛ : Λ.PosSemidef) : relativeCovariance G Λ*(relativeCovariance G Λ)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1
    (relative_covariance_posDef G Λ hΛ).isUnit)

omit [DecidableEq κ] in
theorem predictor_cross_covariance (G : Matrix ι κ ℝ) (Λ ΛS : Matrix κ κ ℝ)
    (hΛ : Λ.PosSemidef) (hΛS : ΛS.transpose = ΛS) :
    relativeCovariance G Λ*(predictor G Λ ΛS).transpose = contribution G ΛS := by
  have hC : (contribution G ΛS).transpose = contribution G ΛS := by
    simp only [contribution,Matrix.transpose_mul,Matrix.transpose_transpose,hΛS,Matrix.mul_assoc]
  have hi : ((relativeCovariance G Λ)⁻¹).transpose = (relativeCovariance G Λ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv,relative_covariance_symmetric G Λ hΛ]
  exact blup_covariance (contribution G ΛS) (relativeCovariance G Λ) _ hC hi
    (relative_covariance_inverse G Λ hΛ)

theorem residual_predictor_cross_covariance (G : Matrix ι κ ℝ) (Λ ΛS : Matrix κ κ ℝ)
    (hΛ : Λ.PosSemidef) (hΛS : ΛS.transpose = ΛS) :
    residualMatrix G*relativeCovariance G Λ*(predictor G Λ ΛS).transpose = 0 := by
  rw [Matrix.mul_assoc,predictor_cross_covariance G Λ ΛS hΛ hΛS]
  exact residual_covariance_annihilates G ΛS

theorem residual_predictor_annihilates (G : Matrix ι κ ℝ) (Λ ΛS : Matrix κ κ ℝ) :
    residualMatrix G*predictor G Λ ΛS = 0 := by
  rw [predictor,contribution,← Matrix.mul_assoc,residual_covariance_annihilates,Matrix.zero_mul]

/-- The standardized residual has covariance Q, derived from the actual
mixed-model covariance and the constructed full-design projection. -/
theorem standardized_residual_covariance (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ)
    (σ : ℝ) (hσ : σ ≠ 0) :
    (σ⁻¹ • residualMatrix G)*(σ^2 • relativeCovariance G Λ)*
      (σ⁻¹ • residualMatrix G).transpose = residualMatrix G := by
  have hc : σ⁻¹*σ^2*σ⁻¹ = (1:ℝ) := by field_simp
  calc
    _ = (σ⁻¹*σ^2*σ⁻¹) •
        (residualMatrix G*relativeCovariance G Λ*(residualMatrix G).transpose) := by
      simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
      module
    _ = residualMatrix G := by
      rw [hc,one_smul]
      exact residual_relative_covariance G Λ

/-- The paper's two complete vectors are independent. The ordering
contains the same residual vector used to construct the marks; its
independence is a conclusion of Gaussian orthogonality. -/
theorem residual_ordering_independent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (R : Ω → ι → ℝ) (hR : HasGaussianLaw R P)
    (G : Matrix ι κ ℝ) (Λ ΛS : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef)
    (hΛS : ΛS.transpose = ΛS) (σ : ℝ) (μ : ι → ℝ)
    (hcov : covarianceMatrix R P = σ^2 • relativeCovariance G Λ) :
    IndepFun (fun ω ↦ (σ⁻¹ • residualMatrix G) *ᵥ R ω)
      (fun ω ↦ μ+predictor G Λ ΛS *ᵥ R ω) P := by
  have hz : (σ⁻¹ • residualMatrix G)*covarianceMatrix R P*(predictor G Λ ΛS).transpose = 0 := by
    simp only [hcov,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      residual_predictor_cross_covariance G Λ ΛS hΛ hΛS,smul_zero]
  have hi := matrix_transforms_independent R hR (σ⁻¹ • residualMatrix G) (predictor G Λ ΛS) hz
  exact hi.comp measurable_id (show Measurable (fun z : ι → ℝ ↦ μ+z) by fun_prop)

/-- The actual standardized residual has exactly the distribution of
Q times a fresh independent standard-normal vector, including singular Q. -/
theorem residual_standard_normal_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (R : Ω → ι → ℝ) (hmR : Measurable R) (hR : HasGaussianLaw R P)
    (hmean : ∀ i, (∫ ω, R ω i ∂P) = 0)
    (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ) (σ : ℝ) (hσ : σ ≠ 0)
    (hcov : covarianceMatrix R P = σ^2 • relativeCovariance G Λ)
    (ξ : ι → Ω' → ℝ) (hmξ : ∀ i, Measurable (ξ i)) (hiξ : iIndepFun ξ P')
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P') :
    IdentDistrib (fun ω ↦ (σ⁻¹ • residualMatrix G) *ᵥ R ω)
      (fun ω ↦ residualMatrix G *ᵥ (fun i ↦ ξ i ω)) P P' := by
  apply matrix_factor_law R hmR hR hmean _ _ ξ hmξ hiξ hξ
  rw [hcov,standardized_residual_covariance G Λ σ hσ,
    residual_matrix_symmetric,residual_matrix_idempotent]

end LMMOracle
end ResidualProcesses
