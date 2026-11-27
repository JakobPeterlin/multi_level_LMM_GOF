import ResidualProcesses.ProjectedConditional
import ResidualProcesses.LMMWhitening
import ResidualProcesses.GLSCovariance

/-! Actual F and O diagnostic matrices preserve the combined pure-error
space. These identities connect the spherical primary law to fitted GLS
residual diagnostics, including their structured offsets. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped Real MatrixOrder

namespace ResidualProcesses
namespace DiagnosticDecomposition

open ProjectedLikelihood GeneralProjection ProjectionGeometry GLSProjections
  GLSCovariance LMMOracle LMMWhitening LikelihoodSummaries

variable {ι κ p : Type*} [Fintype ι] [Fintype κ] [Fintype p]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]

/-- A positive matrix's principal square root preserves every vector fixed
by the matrix; proved by the invertibility of sqrt(V)+I. -/
theorem sqrt_fixes (V R : Matrix ι ι ℝ) (hV : V.PosSemidef) (hVR : V*R=R) :
    CFC.sqrt V*R=R := by
  have hp : (CFC.sqrt V+1).PosDef :=
    Matrix.PosDef.posSemidef_add (CFC.sqrt_nonneg V).posSemidef Matrix.PosDef.one
  have he : (CFC.sqrt V+1)*(CFC.sqrt V*R-R)=0 := by
    rw [Matrix.mul_sub,Matrix.add_mul,Matrix.add_mul,Matrix.one_mul,Matrix.one_mul,
      ← Matrix.mul_assoc,CFC.sqrt_mul_sqrt_self V hV.nonneg,hVR]
    abel
  have hi := congrArg (fun A : Matrix ι ι ℝ ↦ (CFC.sqrt V+1)⁻¹*A) he
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit),Matrix.one_mul,Matrix.mul_zero] at hi
  exact sub_eq_zero.mp hi

theorem sqrt_fixes_combined (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (hG : G.PosSemidef) :
    CFC.sqrt (relativeCovariance Z G)*noiseProjection Z X=noiseProjection Z X := by
  apply sqrt_fixes _ _ (relative_covariance_posDef Z G hG).posSemidef
  simpa only [Matrix.transpose_mul,noiseProjection,combinedProjection,
    residual_matrix_symmetric,relative_covariance_symmetric Z G hG] using
    congrArg Matrix.transpose (combined_covariance Z X G)

theorem whitening_fixes_combined (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (hG : G.PosSemidef) :
    whitening Z G*noiseProjection Z X=noiseProjection Z X := by
  calc
    _ = whitening Z G*(CFC.sqrt (relativeCovariance Z G)*noiseProjection Z X) := by
      rw [sqrt_fixes_combined Z X G hG]
    _ = _ := by rw [← Matrix.mul_assoc,sqrt_covariance_inverse Z G hG,Matrix.one_mul]

theorem projection_fixes_combined (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) :
    residualMatrix Z*noiseProjection Z X=noiseProjection Z X := by
  have h := annihilator_fixes_residual Z (noiseProjection Z X)
    (augmented_annihilates Z X).1
  simpa only [Matrix.transpose_mul,noiseProjection,residual_matrix_symmetric] using
    congrArg Matrix.transpose h

noncomputable def diagnosticF (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) := whitening Z G*residual X (relativeCovariance Z G)

noncomputable def diagnosticO (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) := residualMatrix Z*residual X (relativeCovariance Z G)

/-- Both sides are needed: the common noise is unchanged and the fitted
offset lies in the structured orthogonal complement. -/
theorem diagnostics_preserve_combined (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (hG : G.PosSemidef) :
    diagnosticF Z X G*noiseProjection Z X=noiseProjection Z X ∧
    noiseProjection Z X*diagnosticF Z X G=noiseProjection Z X ∧
    diagnosticO Z X G*noiseProjection Z X=noiseProjection Z X ∧
    noiseProjection Z X*diagnosticO Z X G=noiseProjection Z X := by
  have hMR : residual X (relativeCovariance Z G)*noiseProjection Z X=noiseProjection Z X :=
    residual_fixes_combined Z X G hG
  have hRM : noiseProjection Z X*residual X (relativeCovariance Z G)=noiseProjection Z X := by
    rw [GLSProjections.residual,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,
      show noiseProjection Z X*X=0 from (augmented_annihilates Z X).2,
      Matrix.zero_mul,sub_zero]
  have hRW : noiseProjection Z X*whitening Z G=noiseProjection Z X := by
    simpa only [Matrix.transpose_mul,noiseProjection,residual_matrix_symmetric,
      whitening_symmetric] using congrArg Matrix.transpose (whitening_fixes_combined Z X G hG)
  have hRP : noiseProjection Z X*residualMatrix Z=noiseProjection Z X :=
    annihilator_fixes_residual Z _ (augmented_annihilates Z X).1
  refine ⟨?_,?_,?_,?_⟩
  · rw [diagnosticF,Matrix.mul_assoc,hMR,whitening_fixes_combined Z X G hG]
  · rw [diagnosticF,← Matrix.mul_assoc,hRW,hRM]
  · rw [diagnosticO,Matrix.mul_assoc,hMR,projection_fixes_combined]
  · rw [diagnosticO,← Matrix.mul_assoc,hRP,hRM]

/-- Containment identifies the combined residual projector with the original
O projector, using a concrete coefficient matrix for the fixed design. -/
theorem contained_projection (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (H : Matrix κ p ℝ) (hX : X=Z*H) :
    noiseProjection Z X=residualMatrix Z := by
  symm
  apply residual_unique (Matrix.fromCols Z X) _ (residual_matrix_symmetric Z)
  · rw [Matrix.mul_fromCols,hX,← Matrix.mul_assoc,residual_matrix_annihilates,
      Matrix.zero_mul,Matrix.fromCols_zero]
  · intro y
    obtain ⟨b,hb⟩ := residual_decomposition Z y
    exact ⟨Sum.elim b 0,by simpa only [Matrix.fromCols_mulVec,Function.comp_def,
      Sum.elim_inl,Sum.elim_inr,Matrix.mulVec_zero,add_zero] using hb⟩

theorem contained_O_identity (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (H : Matrix κ p ℝ) (hX : X=Z*H) :
    diagnosticO Z X G=residualMatrix Z := by
  rw [diagnosticO,GLSProjections.residual,Matrix.mul_sub,Matrix.mul_one,
    ← Matrix.mul_assoc,hX,← Matrix.mul_assoc,residual_matrix_annihilates,
    Matrix.zero_mul,Matrix.zero_mul,sub_zero]

/-- Exact primary mark decomposition into a summary-measurable offset and
the common fitted pure-error marks. -/
theorem primary_decomposition (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (A : Matrix ι ι ℝ) (hA : A*noiseProjection Z X=noiseProjection Z X)
    (s : ℝ) (y : ι → ℝ) :
    s⁻¹ • (A *ᵥ y)=s⁻¹ • (A *ᵥ (summary Z X y).1)+
      s⁻¹ • (noiseProjection Z X *ᵥ y) := by
  have he : y=meanProjection Z X *ᵥ y+noiseProjection Z X *ᵥ y := by
    simp only [meanProjection,Matrix.sub_mulVec,Matrix.one_mulVec]
    abel
  conv_lhs => rw [he]
  simp only [Matrix.mulVec_add,smul_add,summary,Matrix.mulVec_mulVec,hA]

end DiagnosticDecomposition
end ResidualProcesses
