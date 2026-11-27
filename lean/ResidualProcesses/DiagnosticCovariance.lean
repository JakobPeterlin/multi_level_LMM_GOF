import ResidualProcesses.DiagnosticDecomposition
import ResidualProcesses.RevisionChecks

/-! Covariance identities and contraction bounds for the actual fitted F
and O secondary mark matrices. No covariance identity is a premise. -/

open Matrix
open scoped Real MatrixOrder

namespace ResidualProcesses
namespace DiagnosticCovariance

open ProjectedLikelihood GeneralProjection ProjectionGeometry GLSProjections
  GLSCovariance LMMOracle LMMWhitening DiagnosticDecomposition

variable {ι κ p : Type*} [Fintype ι] [Fintype κ] [Fintype p]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]

theorem orthogonal_projection_nonneg (R : Matrix ι ι ℝ)
    (hRt : R.transpose=R) (hRR : R*R=R) : R.PosSemidef := by
  have h := Matrix.posSemidef_self_mul_conjTranspose R
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,hRt,hRR] using h

theorem orthogonal_projection_le_one (R : Matrix ι ι ℝ)
    (hRt : R.transpose=R) (hRR : R*R=R) : R ≤ 1 := by
  have hs : (1-R).transpose=1-R := by rw [Matrix.transpose_sub,Matrix.transpose_one,hRt]
  have hi : (1-R)*(1-R)=1-R := by
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,hRR]
    abel
  exact sub_nonneg.mp (orthogonal_projection_nonneg (1-R) hs hi).nonneg

theorem residual_covariance_formula (X : Matrix ι p ℝ) (V : Matrix ι ι ℝ)
    (hX : Function.Injective X.mulVec) (hV : V.PosDef) :
    residual X V*V*(residual X V).transpose=V-X*(information X V)⁻¹*X.transpose := by
  rw [residual_covariance X V hX hV,GLSProjections.residual,Matrix.sub_mul,
    Matrix.one_mul,Matrix.mul_assoc,estimator_times_covariance X V hV,← Matrix.mul_assoc]

theorem transformed_covariance_formula (X : Matrix ι p ℝ) (V W : Matrix ι ι ℝ)
    (hX : Function.Injective X.mulVec) (hV : V.PosDef) :
    (W*residual X V)*V*(W*residual X V).transpose =
      W*V*W.transpose-(W*X)*(information X V)⁻¹*(W*X).transpose := by
  calc
    _ = W*(residual X V*V*(residual X V).transpose)*W.transpose := by
      simp only [Matrix.transpose_mul,Matrix.mul_assoc]
    _ = W*(V-X*(information X V)⁻¹*X.transpose)*W.transpose := by
      rw [residual_covariance_formula X V hX hV]
    _ = _ := by
      rw [Matrix.mul_sub,Matrix.sub_mul]
      simp only [Matrix.transpose_mul,Matrix.mul_assoc]

/-- The fitted fixed-effect subtraction is nonnegative even when the
random-effect covariance estimate is singular. -/
theorem transformed_covariance_le (X : Matrix ι p ℝ) (V W : Matrix ι ι ℝ)
    (hX : Function.Injective X.mulVec) (hV : V.PosDef) :
    (W*residual X V)*V*(W*residual X V).transpose ≤ W*V*W.transpose := by
  rw [transformed_covariance_formula X V W hX hV]
  apply sub_le_self
  have h := (information_posDef X V hX hV).inv.posSemidef.mul_mul_conjTranspose_same (W*X)
  have hp : ((W*X)*(information X V)⁻¹*(W*X).transpose).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  exact hp.nonneg

noncomputable def secondaryF (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) := diagnosticF Z X G*CFC.sqrt (relativeCovariance Z G)

noncomputable def secondaryO (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) := diagnosticO Z X G*CFC.sqrt (relativeCovariance Z G)

theorem secondary_gram (A V : Matrix ι ι ℝ) (hV : V.PosSemidef) :
    (A*CFC.sqrt V)*(A*CFC.sqrt V).transpose=A*V*A.transpose := by
  rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (CFC.sqrt V),
    GaussianMatrixLaws.sqrt_gram V hV,← Matrix.mul_assoc]

theorem F_covariance (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (hG : G.PosSemidef) (hX : Function.Injective X.mulVec) :
    secondaryF Z X G*(secondaryF Z X G).transpose =
      1-(whitening Z G*X)*(information X (relativeCovariance Z G))⁻¹*
        (whitening Z G*X).transpose := by
  rw [secondaryF,secondary_gram _ _ (relative_covariance_posDef Z G hG).posSemidef,
    diagnosticF,transformed_covariance_formula X _ _ hX
      (relative_covariance_posDef Z G hG),whitening_covariance Z G hG]

theorem O_covariance (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (hG : G.PosSemidef) (hX : Function.Injective X.mulVec) :
    secondaryO Z X G*(secondaryO Z X G).transpose =
      residualMatrix Z-(residualMatrix Z*X)*(information X (relativeCovariance Z G))⁻¹*
        (residualMatrix Z*X).transpose := by
  have hp : residualMatrix Z*relativeCovariance Z G*(residualMatrix Z).transpose=residualMatrix Z :=
    residual_relative_covariance Z G
  rw [secondaryO,secondary_gram _ _ (relative_covariance_posDef Z G hG).posSemidef,
    diagnosticO,transformed_covariance_formula X _ _ hX
      (relative_covariance_posDef Z G hG),hp]

theorem secondary_covariances_le_one (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (hG : G.PosSemidef) (hX : Function.Injective X.mulVec) :
    secondaryF Z X G*(secondaryF Z X G).transpose ≤ 1 ∧
    secondaryO Z X G*(secondaryO Z X G).transpose ≤ 1 := by
  constructor
  · rw [secondaryF,secondary_gram _ _ (relative_covariance_posDef Z G hG).posSemidef]
    exact (transformed_covariance_le X _ _ hX (relative_covariance_posDef Z G hG)).trans_eq
      (whitening_covariance Z G hG)
  · rw [secondaryO,secondary_gram _ _ (relative_covariance_posDef Z G hG).posSemidef]
    apply (transformed_covariance_le X _ _ hX (relative_covariance_posDef Z G hG)).trans
    have hp : residualMatrix Z*relativeCovariance Z G*(residualMatrix Z).transpose=residualMatrix Z :=
      residual_relative_covariance Z G
    rw [hp]
    exact orthogonal_projection_le_one _ (residual_matrix_symmetric Z) (residual_matrix_idempotent Z)

theorem secondary_preserves_combined (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (hG : G.PosSemidef) :
    secondaryF Z X G*noiseProjection Z X=noiseProjection Z X ∧
    secondaryO Z X G*noiseProjection Z X=noiseProjection Z X := by
  obtain ⟨hF,_,hO,_⟩ := diagnostics_preserve_combined Z X G hG
  constructor
  · rw [secondaryF,Matrix.mul_assoc,sqrt_fixes_combined Z X G hG,hF]
  · rw [secondaryO,Matrix.mul_assoc,sqrt_fixes_combined Z X G hG,hO]

/-- The extra Gaussian covariance is exactly Sigma-R and is a positive
contraction. This supplies all three matrix claims in the general
conditional-law proposition. -/
theorem extra_covariance (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (J : Matrix ι ι ℝ) (hJ : J*noiseProjection Z X=noiseProjection Z X)
    (hJJ : J*J.transpose ≤ 1) :
    (J-noiseProjection Z X)*(J-noiseProjection Z X).transpose=
      J*J.transpose-noiseProjection Z X ∧
    (J*J.transpose-noiseProjection Z X).PosSemidef ∧
    J*J.transpose-noiseProjection Z X ≤ 1 := by
  have hs := residual_matrix_symmetric (Matrix.fromCols Z X)
  have hi := residual_matrix_idempotent (Matrix.fromCols Z X)
  have he := RevisionChecks.secondary_covariance_split J (noiseProjection Z X) hs hi hJ
  refine ⟨he,?_,?_⟩
  · rw [← he]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (J-noiseProjection Z X)
  · exact (sub_le_self _ (orthogonal_projection_nonneg _ hs hi).nonneg).trans hJJ


/-- Actual GLS residual formula, including its fitted coefficient map. -/
theorem residual_apply (X : Matrix ι p ℝ) (V : Matrix ι ι ℝ) (y : ι → ℝ) :
    residual X V *ᵥ y=y-X *ᵥ (estimator X V *ᵥ y) := by
  rw [GLSProjections.residual,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.mulVec_mulVec]

/-- A secondary pseudo-outcome with its actual GLS refit gives the
secondary matrix used above. The fitted mean and fitted scale cancel
algebraically; they are not assumed to be close to the truth. -/
theorem secondary_refit_identity (X : Matrix ι p ℝ) (V W : Matrix ι ι ℝ)
    (hX : Function.Injective X.mulVec) (hV : V.PosDef)
    (β : p → ℝ) (s : ℝ) (hs : s ≠ 0) (ξ : ι → ℝ) :
    let y := X *ᵥ β+s • (CFC.sqrt V *ᵥ ξ)
    s⁻¹ • (W *ᵥ (y-X *ᵥ (estimator X V *ᵥ y)))=
      (W*residual X V*CFC.sqrt V) *ᵥ ξ := by
  intro y
  rw [← residual_apply X V y]
  dsimp only [y]
  rw [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
    residual_annihilates_design X V hX hV,Matrix.zero_mulVec,zero_add,
    Matrix.mulVec_smul,smul_smul,inv_mul_cancel₀ hs,one_smul]
  simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]

end DiagnosticCovariance
end ResidualProcesses
