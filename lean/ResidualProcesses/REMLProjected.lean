import ResidualProcesses.MLPrediction

/-! Actual orthonormal-contrast REML objectives and their connection to
the profiled GLS quadratic in the original observation coordinates. -/

open Matrix Finset
open scoped BigOperators

namespace ResidualProcesses
namespace REMLProjected

open ProjectedLikelihood PredictionMatrices GeneralProjection ProjectionGeometry

variable {ι κ p r : Type*} [Fintype ι] [Fintype κ] [Fintype p] [Fintype r]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p] [DecidableEq r]

noncomputable def contrastCovariance (E : Matrix ι r ℝ) (C : Matrix ι ι ℝ) : Matrix r r ℝ :=
  E.transpose*C*E

noncomputable def contrastObjective (E : Matrix ι r ℝ) (C : Matrix ι ι ℝ) (y : ι → ℝ) :=
  Real.log (contrastCovariance E C).det+
    (E.transpose *ᵥ y) ⬝ᵥ ((contrastCovariance E C)⁻¹ *ᵥ (E.transpose *ᵥ y))

theorem contrast_injective (E : Matrix ι r ℝ) (hE : E.transpose*E=1) :
    Function.Injective E.mulVec := by
  intro u v huv
  have h := congrArg (fun w ↦ E.transpose *ᵥ w) huv
  simpa only [Matrix.mulVec_mulVec,hE,Matrix.one_mulVec] using h

theorem contrast_covariance_posDef (E : Matrix ι r ℝ) (C : Matrix ι ι ℝ)
    (hE : E.transpose*E=1) (hC : C.PosDef) : (contrastCovariance E C).PosDef := by
  simpa only [contrastCovariance,Matrix.conjTranspose_eq_transpose_of_trivial] using
    hC.conjTranspose_mul_mul_same (contrast_injective E hE)

theorem contrast_annihilates_design (X : Matrix ι p ℝ) (E : Matrix ι r ℝ)
    (hE : E.transpose*E=1) (hspan : E*E.transpose=residualMatrix X) : E.transpose*X=0 := by
  have h := congrArg (fun M : Matrix ι ι ℝ ↦ E.transpose*M*X) hspan
  rw [← Matrix.mul_assoc E.transpose E E.transpose,hE,Matrix.one_mul,
    Matrix.mul_assoc,residual_matrix_annihilates,Matrix.mul_zero] at h
  exact h

theorem contrast_covariance_form (Z : Matrix ι κ ℝ) (E : Matrix ι r ℝ)
    (G : Matrix κ κ ℝ) (t : ℝ) (hE : E.transpose*E=1) :
    contrastCovariance E (covariance Z G t)=covariance (E.transpose*Z) G t := by
  simp only [contrastCovariance,covariance,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hE,Matrix.transpose_mul,Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

/-- The contrast precision acts on y exactly as the inverse-covariance
GLS residual. No equivalence of likelihood objectives is assumed. -/
theorem contrast_gls_precision (X : Matrix ι p ℝ) (E : Matrix ι r ℝ)
    (C : Matrix ι ι ℝ) (hX : Function.Injective X.mulVec) (hC : C.PosDef)
    (hE : E.transpose*E=1) (hspan : E*E.transpose=residualMatrix X) (y : ι → ℝ) :
    C⁻¹ *ᵥ (y-X *ᵥ (GLSProjections.estimator X C *ᵥ y))=
      E *ᵥ ((contrastCovariance E C)⁻¹ *ᵥ (E.transpose *ᵥ y)) := by
  let e := y-X *ᵥ (GLSProjections.estimator X C *ᵥ y)
  let w := C⁻¹ *ᵥ e
  have hxw : X.transpose *ᵥ w=0 := by
    dsimp [w,e]
    rw [Matrix.mulVec_mulVec]
    exact ComponentPrediction.gls_score_zero X C hX hC y
  have hw : E *ᵥ (E.transpose *ᵥ w)=w := by
    rw [Matrix.mulVec_mulVec,hspan]
    exact residual_fixed_on_orthogonal X w hxw
  have hc : contrastCovariance E C *ᵥ (E.transpose *ᵥ w)=E.transpose *ᵥ y := by
    dsimp [contrastCovariance]
    rw [← Matrix.mulVec_mulVec,hw,← Matrix.mulVec_mulVec]
    dsimp [w]
    simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hC.det_pos.ne'),Matrix.mul_one]
    dsimp [e]
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,contrast_annihilates_design X E hE hspan,
      Matrix.zero_mulVec,sub_zero]
  have hc' := congrArg (fun v ↦ (contrastCovariance E C)⁻¹ *ᵥ v) hc
  rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (contrast_covariance_posDef E C hE hC).det_pos.ne'),Matrix.one_mulVec] at hc'
  change w=_
  rw [← hw,hc']

theorem contrast_gls_quadratic (X : Matrix ι p ℝ) (E : Matrix ι r ℝ)
    (C : Matrix ι ι ℝ) (hX : Function.Injective X.mulVec) (hC : C.PosDef)
    (hE : E.transpose*E=1) (hspan : E*E.transpose=residualMatrix X) (y : ι → ℝ) :
    (E.transpose *ᵥ y) ⬝ᵥ ((contrastCovariance E C)⁻¹ *ᵥ (E.transpose *ᵥ y))=
      (y-X *ᵥ (GLSProjections.estimator X C *ᵥ y)) ⬝ᵥ
        (C⁻¹ *ᵥ (y-X *ᵥ (GLSProjections.estimator X C *ᵥ y))) := by
  rw [contrast_gls_precision X E C hX hC hE hspan y]
  let v := (contrastCovariance E C)⁻¹ *ᵥ (E.transpose *ᵥ y)
  change (E.transpose *ᵥ y) ⬝ᵥ v=_
  rw [← dotProduct_transpose_mulVec E v (y-X *ᵥ (GLSProjections.estimator X C *ᵥ y)),Matrix.mulVec_sub,
    Matrix.mulVec_mulVec,contrast_annihilates_design X E hE hspan,Matrix.zero_mulVec,sub_zero]
  exact dotProduct_comm _ _

theorem reml_objective_decomposition (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (E : Matrix ι r ℝ) (G : Matrix κ κ ℝ) (t : ℝ)
    (hX : Function.Injective X.mulVec) (hG : G.PosSemidef) (ht : 0 < t)
    (hE : E.transpose*E=1) (hspan : E*E.transpose=residualMatrix X) (y : ι → ℝ) :
    contrastObjective E (covariance Z G t) y=
      (Fintype.card r : ℝ)*Real.log t+sqNorm (noiseProjection Z X *ᵥ y)/t+
      Real.log (1+t⁻¹ • ((E.transpose*Z)*G*(E.transpose*Z).transpose)).det+
      structuredQuadratic Z X (covariance Z G t)
        (GLSProjections.estimator X (covariance Z G t) *ᵥ y) y := by
  unfold contrastObjective
  rw [contrast_gls_quadratic X E _ hX (covariance_posDef Z G t hG ht) hE hspan y,
    contrast_covariance_form Z E G t hE,logdet_covariance (E.transpose*Z) G t hG ht,
    residual_quadratic_decomposition Z X G t hG ht]
  dsimp [structuredQuadratic]
  ring

/-- The true fixed coefficient supplies an upper bound for the actual
restricted likelihood, through GLS minimisation in observation space. -/
theorem reml_candidate_bound (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (E : Matrix ι r ℝ) (hX : Function.Injective X.mulVec)
    (hE : E.transpose*E=1) (hspan : E*E.transpose=residualMatrix X)
    (G : Matrix κ κ ℝ) (t : ℝ) (hG : G.PosSemidef) (ht : 0 < t)
    (y : ι → ℝ) (β : p → ℝ) :
    contrastObjective E (covariance Z G t) y ≤
      (Fintype.card r : ℝ)*Real.log t+sqNorm (noiseProjection Z X *ᵥ y)/t+
      Real.log (1+t⁻¹ • ((E.transpose*Z)*G*(E.transpose*Z).transpose)).det+
      structuredQuadratic Z X (covariance Z G t) β y := by
  unfold contrastObjective
  rw [contrast_gls_quadratic X E _ hX (covariance_posDef Z G t hG ht) hE hspan y]
  have hb := gls_quadratic_minimum X (covariance Z G t) hX
    (covariance_posDef Z G t hG ht) y β
  apply (add_le_add_right hb _).trans_eq
  rw [contrast_covariance_form Z E G t hE,logdet_covariance (E.transpose*Z) G t hG ht,
    residual_quadratic_decomposition Z X G t hG ht]
  dsimp [structuredQuadratic]
  ring

theorem reml_fitted_comparison (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (E : Matrix ι r ℝ) (hX : Function.Injective X.mulVec)
    (hE : E.transpose*E=1) (hspan : E*E.transpose=residualMatrix X)
    (G G₀ : Matrix κ κ ℝ) (t s δ : ℝ)
    (hG : G.PosSemidef) (hG₀ : G₀.PosSemidef) (ht : 0 < t) (hs : 0 < s)
    (y : ι → ℝ) (β : p → ℝ)
    (hfit : contrastObjective E (covariance Z G t) y ≤
      contrastObjective E (covariance Z G₀ s) y+δ) :
    (Fintype.card r : ℝ)*Real.log t+sqNorm (noiseProjection Z X *ᵥ y)/t+
      structuredQuadratic Z X (covariance Z G t)
        (GLSProjections.estimator X (covariance Z G t) *ᵥ y) y ≤
    (Fintype.card r : ℝ)*Real.log s+sqNorm (noiseProjection Z X *ᵥ y)/s+
      Real.log (1+s⁻¹ • ((E.transpose*Z)*G₀*(E.transpose*Z).transpose)).det+
      structuredQuadratic Z X (covariance Z G₀ s) β y+δ := by
  have hb := reml_candidate_bound Z X E hX hE hspan G₀ s hG₀ hs y β
  have hD := (LowRankDeterminant.logdet_rank_trace_bound
    ((E.transpose*Z)*G*(E.transpose*Z).transpose)
    (LMMOracle.contribution_posSemidef (E.transpose*Z) G hG) t ht).1
  rw [reml_objective_decomposition Z X E G t hX hG ht hE hspan] at hfit
  linarith

theorem reml_objective_bounded_below (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (E : Matrix ι r ℝ) (hX : Function.Injective X.mulVec)
    (hE : E.transpose*E=1) (hspan : E*E.transpose=residualMatrix X)
    (y : ι → ℝ) (hn : 0 < (Fintype.card r : ℝ))
    (henergy : 0 < sqNorm (noiseProjection Z X *ᵥ y))
    (F : Set (MLPrediction.CovarianceParameter κ)) :
    BddBelow (Set.range (fun θ : F ↦
      contrastObjective E (covariance Z θ.val.val.2 θ.val.val.1) y)) := by
  let a := sqNorm (noiseProjection Z X *ᵥ y)/(Fintype.card r : ℝ)
  refine ⟨(Fintype.card r : ℝ)*(Real.log a+1),?_⟩
  rintro _ ⟨θ,rfl⟩
  have hmin := RevisionChecks.noise_objective_minimum a θ.val.val.1
    (div_pos henergy hn) θ.val.property.1
  have hscaled := mul_le_mul_of_nonneg_left hmin hn.le
  have hD := (LowRankDeterminant.logdet_rank_trace_bound
    ((E.transpose*Z)*θ.val.val.2*(E.transpose*Z).transpose)
    (LMMOracle.contribution_posSemidef (E.transpose*Z) θ.val.val.2 θ.val.property.2)
    θ.val.val.1 θ.val.property.1).1
  have hJ := structured_quadratic_nonneg Z X (covariance Z θ.val.val.2 θ.val.val.1)
    (covariance_posDef Z θ.val.val.2 θ.val.val.1 θ.val.property.2 θ.val.property.1)
    (GLSProjections.estimator X (covariance Z θ.val.val.2 θ.val.val.1) *ᵥ y) y
  dsimp only
  rw [reml_objective_decomposition Z X E θ.val.val.2 θ.val.val.1 hX
    θ.val.property.2 θ.val.property.1 hE hspan]
  have ha : (Fintype.card r : ℝ)*a=sqNorm (noiseProjection Z X *ᵥ y) := by
    dsimp [a]
    field_simp
  simp only [mul_add, ← mul_div_assoc, ha] at hscaled
  linarith

/-- Compression to orthonormal contrasts cannot increase a covariance trace. -/
theorem contrast_trace_le (E : Matrix ι r ℝ) (A : Matrix ι ι ℝ)
    (hE : E.transpose*E=1) (hA : A.PosSemidef) :
    (E.transpose*A*E).trace ≤ A.trace := by
  let P := E*E.transpose
  let R : Matrix ι ι ℝ := 1-P
  have hP : P*P=P := by dsimp [P]; rw [Matrix.mul_assoc,← Matrix.mul_assoc E.transpose E,hE,Matrix.one_mul]
  have ht : R.transpose=R := by simp [R,P,Matrix.transpose_sub,Matrix.transpose_mul]
  have hi : R*R=R := by
    dsimp [R]
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.one_mul,Matrix.one_mul,
      Matrix.mul_one,hP]
    abel
  have hn : 0 ≤ (R*A*R).trace := by
    have hh := hA.conjTranspose_mul_mul_same R
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial,ht] at hh
    exact hh.trace_nonneg
  have he : (R*A*R).trace=A.trace-(E.transpose*A*E).trace := by
    rw [Matrix.trace_mul_cycle,hi]
    dsimp [R,P]
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub]
    congr 1
    rw [Matrix.mul_assoc,Matrix.trace_mul_comm]
  rw [he] at hn
  linarith

end REMLProjected
end ResidualProcesses
