import ResidualProcesses.SecondaryDiagnosticLaw

/-! Invariance of the actual GLS residual operator, the combined projections,
the likelihood summary and the fitted F/O diagnostic and secondary matrices
under a nonsingular change of fixed-effect coordinates `X ↦ X T`. -/

open Matrix

namespace ResidualProcesses
namespace DesignReparametrization

open GeneralProjection ProjectionGeometry GLSProjections LMMOracle ProjectedLikelihood
  DiagnosticDecomposition DiagnosticCovariance LikelihoodSummaries

set_option linter.unusedSectionVars false

variable {ι κ p p' : Type*} [Fintype ι] [Fintype κ] [Fintype p] [Fintype p']
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p] [DecidableEq p']

theorem reparam_injective (X : Matrix ι p ℝ) (T : Matrix p p' ℝ) (T' : Matrix p' p ℝ)
    (hT'T : T'*T=1) (hX : Function.Injective X.mulVec) :
    Function.Injective (X*T).mulVec := by
  intro u v h
  have h1 : X *ᵥ (T *ᵥ u)=X *ᵥ (T *ᵥ v) := by
    simpa only [Matrix.mulVec_mulVec] using h
  have h2 := congrArg (fun z ↦ T' *ᵥ z) (hX h1)
  simpa only [Matrix.mulVec_mulVec,hT'T,Matrix.one_mulVec] using h2

theorem estimator_reparam (X : Matrix ι p ℝ) (T : Matrix p p' ℝ) (T' : Matrix p' p ℝ)
    (hTT' : T*T'=1) (hT'T : T'*T=1) (V : Matrix ι ι ℝ)
    (hX : Function.Injective X.mulVec) (hV : V.PosDef) :
    estimator (X*T) V=T'*estimator X V := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (information_posDef X V hX hV).isUnit
  have hinfo : information (X*T) V=T.transpose*information X V*T := by
    simp only [information,Matrix.transpose_mul,Matrix.mul_assoc]
  have hinv : (information (X*T) V)⁻¹=T'*(information X V)⁻¹*T'.transpose := by
    apply Matrix.inv_eq_right_inv
    rw [hinfo]
    calc
      T.transpose*information X V*T*(T'*(information X V)⁻¹*T'.transpose)
          =T.transpose*(information X V*(T*T')*(information X V)⁻¹)*T'.transpose := by
            simp only [Matrix.mul_assoc]
      _ = (T'*T).transpose := by
            rw [hTT',Matrix.mul_one,Matrix.mul_nonsing_inv _ hu,Matrix.mul_one,
              Matrix.transpose_mul]
      _ = 1 := by rw [hT'T,Matrix.transpose_one]
  rw [estimator,hinv,estimator,Matrix.transpose_mul]
  calc
    T'*(information X V)⁻¹*T'.transpose*(T.transpose*X.transpose)*V⁻¹
        =T'*(information X V)⁻¹*((T*T').transpose*X.transpose)*V⁻¹ := by
          simp only [Matrix.transpose_mul,Matrix.mul_assoc]
    _ = T'*((information X V)⁻¹*X.transpose*V⁻¹) := by
          rw [hTT',Matrix.transpose_one,Matrix.one_mul]
          simp only [Matrix.mul_assoc]

theorem residual_reparam (X : Matrix ι p ℝ) (T : Matrix p p' ℝ) (T' : Matrix p' p ℝ)
    (hTT' : T*T'=1) (hT'T : T'*T=1) (V : Matrix ι ι ℝ)
    (hX : Function.Injective X.mulVec) (hV : V.PosDef) :
    GLSProjections.residual (X*T) V=GLSProjections.residual X V := by
  rw [GLSProjections.residual,GLSProjections.residual,estimator_reparam X T T' hTT' hT'T V hX hV,
    Matrix.mul_assoc,← Matrix.mul_assoc T,hTT',Matrix.one_mul]

theorem noise_reparam (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (T : Matrix p p' ℝ)
    (T' : Matrix p' p ℝ) (hTT' : T*T'=1) :
    noiseProjection Z (X*T)=noiseProjection Z X := by
  symm
  apply residual_unique (Matrix.fromCols Z (X*T)) (noiseProjection Z X)
    (residual_matrix_symmetric _)
  · rw [Matrix.mul_fromCols,← Matrix.mul_assoc,noiseProjection,
      (augmented_annihilates Z X).1,(augmented_annihilates Z X).2,Matrix.zero_mul,
      Matrix.fromCols_zero]
  · intro x
    obtain ⟨a,b,hab⟩ := augmented_decomposition Z X x
    refine ⟨Sum.elim a (T' *ᵥ b),?_⟩
    rw [Matrix.fromCols_mulVec]
    simp only [Function.comp_def,Sum.elim_inl,Sum.elim_inr]
    change Z *ᵥ a+(X*T) *ᵥ (T' *ᵥ b)=x-noiseProjection Z X *ᵥ x
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,hTT',Matrix.mul_one,noiseProjection]
    exact hab

theorem mean_reparam (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (T : Matrix p p' ℝ)
    (T' : Matrix p' p ℝ) (hTT' : T*T'=1) :
    meanProjection Z (X*T)=meanProjection Z X := by
  rw [meanProjection,meanProjection,noise_reparam Z X T T' hTT']

theorem summary_reparam (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (T : Matrix p p' ℝ)
    (T' : Matrix p' p ℝ) (hTT' : T*T'=1) (y : ι → ℝ) :
    summary Z (X*T) y=summary Z X y := by
  rw [summary,summary,mean_reparam Z X T T' hTT',noise_reparam Z X T T' hTT']

theorem diagnosticO_reparam (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (T : Matrix p p' ℝ)
    (T' : Matrix p' p ℝ) (hTT' : T*T'=1) (hT'T : T'*T=1)
    (hX : Function.Injective X.mulVec) (G : Matrix κ κ ℝ) (hG : G.PosSemidef) :
    diagnosticO Z (X*T) G=diagnosticO Z X G := by
  rw [diagnosticO,diagnosticO,residual_reparam X T T' hTT' hT'T _ hX
    (relative_covariance_posDef Z G hG)]

theorem diagnosticF_reparam (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (T : Matrix p p' ℝ)
    (T' : Matrix p' p ℝ) (hTT' : T*T'=1) (hT'T : T'*T=1)
    (hX : Function.Injective X.mulVec) (G : Matrix κ κ ℝ) (hG : G.PosSemidef) :
    diagnosticF Z (X*T) G=diagnosticF Z X G := by
  rw [diagnosticF,diagnosticF,residual_reparam X T T' hTT' hT'T _ hX
    (relative_covariance_posDef Z G hG)]

theorem fittedDiagnostics_reparam (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (T : Matrix p p' ℝ)
    (T' : Matrix p' p ℝ) (hTT' : T*T'=1) (hT'T : T'*T=1)
    (hX : Function.Injective X.mulVec)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (hG : ∀ q, (G q).PosSemidef) (q : (ι → ℝ) × ℝ)
    (j : Bool) :
    GeneralConditionalMarks.fittedDiagnostics Z (X*T) G q j=
      GeneralConditionalMarks.fittedDiagnostics Z X G q j := by
  cases j
  · simp only [GeneralConditionalMarks.fittedDiagnostics,Bool.false_eq_true,ite_false]
    exact diagnosticO_reparam Z X T T' hTT' hT'T hX (G q) (hG q)
  · simp only [GeneralConditionalMarks.fittedDiagnostics,ite_true]
    exact diagnosticF_reparam Z X T T' hTT' hT'T hX (G q) (hG q)

theorem fittedSecondary_reparam (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (T : Matrix p p' ℝ)
    (T' : Matrix p' p ℝ) (hTT' : T*T'=1) (hT'T : T'*T=1)
    (hX : Function.Injective X.mulVec)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (hG : ∀ q, (G q).PosSemidef) (q : (ι → ℝ) × ℝ)
    (j : Bool) :
    SecondaryDiagnosticLaw.fittedSecondary Z (X*T) G q j=
      SecondaryDiagnosticLaw.fittedSecondary Z X G q j := by
  simp only [SecondaryDiagnosticLaw.fittedSecondary,
    fittedDiagnostics_reparam Z X T T' hTT' hT'T hX G hG q j]

end DesignReparametrization
end ResidualProcesses
