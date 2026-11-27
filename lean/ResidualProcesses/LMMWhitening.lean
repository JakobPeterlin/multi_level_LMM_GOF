import ResidualProcesses.LMMOracle

/-! The F-oracle's inverse-square-root whitening, derived from positive
definiteness of I+G Lambda G-transpose. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped Real MatrixOrder

namespace ResidualProcesses
namespace LMMWhitening

open LMMOracle GaussianMatrixTransforms

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

noncomputable def whitening (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ) : Matrix ι ι ℝ :=
  (CFC.sqrt (relativeCovariance G Λ))⁻¹

omit [DecidableEq κ] in
theorem sqrt_covariance_inverse (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) :
    whitening G Λ*CFC.sqrt (relativeCovariance G Λ) = 1 := by
  have hv := relative_covariance_posDef G Λ hΛ
  have hu : IsUnit (CFC.sqrt (relativeCovariance G Λ)) :=
    (CFC.isUnit_sqrt_iff _ hv.posSemidef.nonneg).2 hv.isUnit
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)

omit [DecidableEq κ] in
theorem whitening_symmetric (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ) :
    (whitening G Λ).transpose = whitening G Λ := by
  have hs : (CFC.sqrt (relativeCovariance G Λ)).transpose = CFC.sqrt (relativeCovariance G Λ) := by
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg (relativeCovariance G Λ)).star_eq
  rw [whitening,Matrix.transpose_nonsing_inv,hs]

omit [DecidableEq κ] in
theorem whitening_covariance (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) :
    whitening G Λ*relativeCovariance G Λ*(whitening G Λ).transpose = 1 := by
  have hv := (relative_covariance_posDef G Λ hΛ).posSemidef
  rw [← GaussianMatrixLaws.sqrt_gram _ hv,← Matrix.mul_assoc,sqrt_covariance_inverse G Λ hΛ,
    Matrix.one_mul,← Matrix.transpose_mul,sqrt_covariance_inverse G Λ hΛ,Matrix.transpose_one]

omit [DecidableEq κ] in
theorem standardized_whitening_covariance (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ)
    (hΛ : Λ.PosSemidef) (σ : ℝ) (hσ : σ ≠ 0) :
    (σ⁻¹ • whitening G Λ)*(σ^2 • relativeCovariance G Λ)*(σ⁻¹ • whitening G Λ).transpose = 1 := by
  have hc : σ⁻¹*σ^2*σ⁻¹ = (1:ℝ) := by field_simp
  calc
    _ = (σ⁻¹*σ^2*σ⁻¹) • (whitening G Λ*relativeCovariance G Λ*(whitening G Λ).transpose) := by
      simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
      module
    _ = 1 := by rw [hc,one_smul,whitening_covariance G Λ hΛ]

omit [DecidableEq κ] in
/-- The actual standardized F residual has the full independent
standard-normal vector law. -/
theorem whitened_standard_normal_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (R : Ω → ι → ℝ) (hmR : Measurable R) (hR : HasGaussianLaw R P)
    (hmean : ∀ i, (∫ ω, R ω i ∂P) = 0)
    (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (σ : ℝ) (hσ : σ ≠ 0)
    (hcov : covarianceMatrix R P = σ^2 • relativeCovariance G Λ)
    (ξ : ι → Ω' → ℝ) (hmξ : ∀ i, Measurable (ξ i)) (hiξ : iIndepFun ξ P')
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P') :
    IdentDistrib (fun ω ↦ (σ⁻¹ • whitening G Λ) *ᵥ R ω) (fun ω i ↦ ξ i ω) P P' := by
  have hh := matrix_factor_law R hmR hR hmean (σ⁻¹ • whitening G Λ) 1 ξ hmξ hiξ hξ (by
    rw [hcov,standardized_whitening_covariance G Λ hΛ σ hσ,Matrix.transpose_one,Matrix.one_mul])
  simpa only [Matrix.one_mulVec] using hh

end LMMWhitening
end ResidualProcesses
