import ResidualProcesses.REMLProjected
import ResidualProcesses.GaussianConditioning

/-! Exact dependence of actual profiled ML and contrast REML objectives
on the structured response and the residual energy. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

namespace ResidualProcesses
namespace LikelihoodSummaries

open ProjectedLikelihood GeneralProjection ProjectionGeometry PredictionMatrices

variable {ι κ p : Type*} [Fintype ι] [Fintype κ] [Fintype p]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]

noncomputable def summary (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (y : ι → ℝ) :=
  (meanProjection Z X *ᵥ y,sqNorm (noiseProjection Z X *ᵥ y))

theorem summary_measurable (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) :
    Measurable (summary Z X) := by
  unfold summary sqNorm
  fun_prop

theorem gls_annihilates_noise (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (t : ℝ) (hG : G.PosSemidef) (ht : 0 < t) :
    GLSProjections.estimator X (covariance Z G t)*noiseProjection Z X=0 := by
  have hx : X.transpose*noiseProjection Z X=0 := by
    have h := congrArg Matrix.transpose (augmented_annihilates Z X).2
    simpa only [Matrix.transpose_mul,residual_matrix_symmetric,Matrix.transpose_zero,
      noiseProjection] using h
  unfold GLSProjections.estimator
  rw [Matrix.mul_assoc, inverse_noise Z X G t hG ht,Matrix.mul_smul,
    Matrix.mul_assoc,hx,Matrix.mul_zero,smul_zero]

theorem gls_uses_summary (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (t : ℝ) (hG : G.PosSemidef) (ht : 0 < t) (y : ι → ℝ) :
    GLSProjections.estimator X (covariance Z G t) *ᵥ y=
      GLSProjections.estimator X (covariance Z G t) *ᵥ (summary Z X y).1 := by
  rw [summary,Matrix.mulVec_mulVec,meanProjection,Matrix.mul_sub,Matrix.mul_one,
    gls_annihilates_noise Z X G t hG ht,sub_zero]

noncomputable def summaryQuadratic (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (t : ℝ) (s : (ι → ℝ) × ℝ) :=
  s.2/t+(s.1-X *ᵥ (GLSProjections.estimator X (covariance Z G t) *ᵥ s.1)) ⬝ᵥ
    ((covariance Z G t)⁻¹ *ᵥ
      (s.1-X *ᵥ (GLSProjections.estimator X (covariance Z G t) *ᵥ s.1)))

/-- The residual direction never enters the actual profiled quadratic. -/
theorem profiled_quadratic_summary (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (t : ℝ) (hG : G.PosSemidef) (ht : 0 < t) (y : ι → ℝ) :
    (y-X *ᵥ (GLSProjections.estimator X (covariance Z G t) *ᵥ y)) ⬝ᵥ
      ((covariance Z G t)⁻¹ *ᵥ
        (y-X *ᵥ (GLSProjections.estimator X (covariance Z G t) *ᵥ y)))=
      summaryQuadratic Z X G t (summary Z X y) := by
  rw [residual_quadratic_decomposition Z X G t hG ht,Matrix.mulVec_sub,
    Matrix.mulVec_mulVec,(mean_projection_fixes_design Z X).2,
    gls_uses_summary Z X G t hG ht y]
  rfl

theorem ml_objective_summary (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (t : ℝ) (hG : G.PosSemidef) (ht : 0 < t) (y : ι → ℝ) :
    profiledObjective X (covariance Z G t) y=
      Real.log (covariance Z G t).det+summaryQuadratic Z X G t (summary Z X y) := by
  unfold profiledObjective
  rw [profiled_quadratic_summary Z X G t hG ht]

/-- The contrast determinant depends on the design and covariance only;
the entire response dependence is the same summary quadratic as for ML. -/
theorem reml_objective_summary {r : Type*} [Fintype r] [DecidableEq r]
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (E : Matrix ι r ℝ)
    (G : Matrix κ κ ℝ) (t : ℝ) (hX : Function.Injective X.mulVec)
    (hG : G.PosSemidef) (ht : 0 < t) (hE : E.transpose*E=1)
    (hspan : E*E.transpose=residualMatrix X) (y : ι → ℝ) :
    REMLProjected.contrastObjective E (covariance Z G t) y=
      Real.log (REMLProjected.contrastCovariance E (covariance Z G t)).det+
        summaryQuadratic Z X G t (summary Z X y) := by
  unfold REMLProjected.contrastObjective
  rw [REMLProjected.contrast_gls_quadratic X E _ hX
    (covariance_posDef Z G t hG ht) hE hspan,
    profiled_quadratic_summary Z X G t hG ht]

/-- Any measurable likelihood-summary selection rule is measurable in
the actual data summary. The rule is the explicit tie-breaking policy;
this theorem does not assert existence of a global minimizer. -/
theorem selected_fit_measurable {Θ : Type*} [MeasurableSpace Θ]
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (select : ((ι → ℝ) × ℝ) → Θ)
    (hs : Measurable select) : Measurable (fun y ↦ select (summary Z X y)) :=
  hs.comp (summary_measurable Z X)

noncomputable def partialOrderingMatrix (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G H : Matrix κ κ ℝ) (t : ℝ) :=
  X*GLSProjections.estimator X (covariance Z G t)+
    Z*H*Z.transpose*(covariance Z G t)⁻¹*
      (1-X*GLSProjections.estimator X (covariance Z G t))

/-- Every full or partial fitted BLUP ordering annihilates the pure-error
space; the selected contribution H need not be invertible or positive. -/
theorem partial_ordering_annihilates_noise (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G H : Matrix κ κ ℝ) (t : ℝ) (hG : G.PosSemidef) (ht : 0 < t) :
    partialOrderingMatrix Z X G H t*noiseProjection Z X=0 := by
  have hz : Z.transpose*noiseProjection Z X=0 := by
    have h := congrArg Matrix.transpose (augmented_annihilates Z X).1
    simpa only [Matrix.transpose_mul,residual_matrix_symmetric,Matrix.transpose_zero,
      noiseProjection] using h
  have hm : (1-X*GLSProjections.estimator X (covariance Z G t))*noiseProjection Z X=
      noiseProjection Z X := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,
      gls_annihilates_noise Z X G t hG ht,Matrix.mul_zero,sub_zero]
  unfold partialOrderingMatrix
  rw [Matrix.add_mul,Matrix.mul_assoc X,gls_annihilates_noise Z X G t hG ht,
    Matrix.mul_zero,zero_add,Matrix.mul_assoc,hm,Matrix.mul_assoc,
    inverse_noise Z X G t hG ht,Matrix.mul_smul,Matrix.mul_assoc,hz,
    Matrix.mul_zero,smul_zero]

theorem partial_ordering_uses_summary (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G H : Matrix κ κ ℝ) (t : ℝ) (hG : G.PosSemidef) (ht : 0 < t) (y : ι → ℝ) :
    partialOrderingMatrix Z X G H t *ᵥ y=
      partialOrderingMatrix Z X G H t *ᵥ (summary Z X y).1 := by
  rw [summary,Matrix.mulVec_mulVec,meanProjection,Matrix.mul_sub,Matrix.mul_one,
    partial_ordering_annihilates_noise Z X G H t hG ht,sub_zero]

/-- The matrix form is exactly the usual GLS plus selected BLUP formula. -/
theorem partial_ordering_formula (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G H : Matrix κ κ ℝ) (t : ℝ) (y : ι → ℝ) :
    partialOrderingMatrix Z X G H t *ᵥ y=
      X *ᵥ (GLSProjections.estimator X (covariance Z G t) *ᵥ y)+
        (Z*H*Z.transpose) *ᵥ ((covariance Z G t)⁻¹ *ᵥ
          (y-X *ᵥ (GLSProjections.estimator X (covariance Z G t) *ᵥ y))) := by
  simp only [partialOrderingMatrix,Matrix.add_mulVec,← Matrix.mulVec_mulVec,
    Matrix.sub_mulVec,Matrix.one_mulVec]

theorem matrix_add_measurable {D : Type*} [MeasurableSpace D]
    (A B : D → Matrix ι ι ℝ) (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun d ↦ A d+B d) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).add
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hB))

theorem matrix_sub_measurable {D : Type*} [MeasurableSpace D]
    (A B : D → Matrix ι ι ℝ) (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun d ↦ A d-B d) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hA)).sub
    ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hB))

theorem fitted_ordering_summary_measurable (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G H : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (t : ((ι → ℝ) × ℝ) → ℝ)
    (hG : Measurable G) (hH : Measurable H) (ht : Measurable t) :
    Measurable (fun s ↦ partialOrderingMatrix Z X (G s) (H s) (t s) *ᵥ s.1) := by
  open MatrixMeasurability in
  have hC : Measurable (fun s ↦ ProjectedLikelihood.covariance Z (G s) (t s)) := by
    exact matrix_add_measurable _ _ (ht.smul measurable_const)
      (measurable_matrix_mul _ _ (measurable_matrix_mul _ _ measurable_const hG) measurable_const)
  open MatrixMeasurability in
  have hI : Measurable (fun s ↦ GLSProjections.information X
      (ProjectedLikelihood.covariance Z (G s) (t s))) := by
    exact measurable_matrix_mul _ _
      (measurable_matrix_mul _ _ measurable_const (measurable_inverse _ hC)) measurable_const
  open MatrixMeasurability in
  have hL : Measurable (fun s ↦ GLSProjections.estimator X
      (ProjectedLikelihood.covariance Z (G s) (t s))) := by
    exact measurable_matrix_mul _ _
      (measurable_matrix_mul _ _ (measurable_inverse _ hI) measurable_const)
      (measurable_inverse _ hC)
  open MatrixMeasurability in
  have hA := measurable_matrix_mul (fun _ : (ι → ℝ) × ℝ ↦ X)
    (fun s ↦ GLSProjections.estimator X (ProjectedLikelihood.covariance Z (G s) (t s)))
    measurable_const hL
  open MatrixMeasurability in
  exact measurable_mulVec _ _
    (matrix_add_measurable _ _ hA (measurable_matrix_mul _ _
      (measurable_matrix_mul _ _
        (measurable_matrix_mul _ _ (measurable_matrix_mul _ _ measurable_const hH)
          measurable_const) (measurable_inverse _ hC))
      (matrix_sub_measurable _ _ measurable_const hA))) measurable_fst

/-- With a measurable feasible fitted covariance, the actual data-dependent
ordering factors through the same observed likelihood summaries. -/
theorem actual_fitted_ordering_summary (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G H : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (t : ((ι → ℝ) × ℝ) → ℝ)
    (hG : ∀ s, (G s).PosSemidef) (ht : ∀ s, 0 < t s) (y : ι → ℝ) :
    partialOrderingMatrix Z X (G (summary Z X y)) (H (summary Z X y))
      (t (summary Z X y)) *ᵥ y=
    partialOrderingMatrix Z X (G (summary Z X y)) (H (summary Z X y))
      (t (summary Z X y)) *ᵥ (summary Z X y).1 :=
  partial_ordering_uses_summary Z X _ _ _ (hG _) (ht _) y

end LikelihoodSummaries
end ResidualProcesses
