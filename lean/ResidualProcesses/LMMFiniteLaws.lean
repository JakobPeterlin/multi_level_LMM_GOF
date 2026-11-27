import ResidualProcesses.OriginalGaussianLimits

/-! Exact finite-vector covariance-mixture laws for the original
BLUP-ordered residual process. The Gaussian conditional representation
is derived from the mixed-model sampling law. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped Real MatrixOrder Matrix.Norms.L2Operator

namespace ResidualProcesses
namespace LMMFiniteLaws

open GeneralProjection RandomLMMKernels GaussianMatrixTransforms GaussianMatrixLaws
open MatrixMeasurability RandomLMMOracle OriginalGaussianLimits

variable {Ω E ι κ τ : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
variable [Fintype ι] [Fintype κ] [Fintype τ]
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

noncomputable def weightedCovariance (G : Matrix ι κ ℝ) (A : Matrix τ ι ℝ) : Matrix τ τ ℝ :=
  (A*residualMatrix G)*(A*residualMatrix G).transpose

omit [DecidableEq τ] in
theorem weighted_covariance_posSemidef (G : Matrix ι κ ℝ) (A : Matrix τ ι ℝ) :
    (weightedCovariance G A).PosSemidef := by
  simpa only [weightedCovariance,Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (A*residualMatrix G)

omit [Fintype τ] [DecidableEq τ] in
theorem weighted_covariance_eq (G : Matrix ι κ ℝ) (A : Matrix τ ι ℝ) :
    weightedCovariance G A = A*residualMatrix G*A.transpose := by
  simp only [weightedCovariance,Matrix.transpose_mul,residual_matrix_symmetric,
    Matrix.mul_assoc,← Matrix.mul_assoc (residualMatrix G) (residualMatrix G),
    residual_matrix_idempotent]

omit [DecidableEq τ] in
theorem weighted_covariance_measurable (G : E → Matrix ι κ ℝ) (A : E → Matrix τ ι ℝ)
    (hG : Measurable G) (hA : Measurable A) :
    Measurable (fun e ↦ weightedCovariance (G e) (A e)) := by
  have hB := measurable_matrix_mul A _ hA (ProjectionMeasurability.residual_matrix_measurable.comp hG)
  exact measurable_matrix_mul _ _ hB (by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    exact (measurable_pi_apply i).comp ((measurable_pi_apply j).comp hB))

omit [DecidableEq τ] in
theorem weighted_normal_kernel_model (G : E → Matrix ι κ ℝ) (hG : Measurable G)
    (A : Matrix τ ι ℝ) (e : E) :
    HasGaussianLaw (fun z ↦ A *ᵥ z) (normalMarkKernel G hG e) ∧
      (∀ i, (∫ z, (A *ᵥ z) i ∂normalMarkKernel G hG e) = 0) ∧
      covarianceMatrix (fun z ↦ A *ᵥ z) (normalMarkKernel G hG e) = weightedCovariance (G e) A := by
  refine ⟨matrix_gaussian id (normal_mark_kernel_gaussian G hG e) A,?_,?_⟩
  · intro i
    rw [normal_mark_kernel_apply,integral_map]
    · simpa only [← Matrix.mulVec_mulVec] using
        matrix_mean (A*residualMatrix (G e)) _ standard_normal_coordinate_law i
    · exact (residualMatrix (G e)).mulVecLin.toContinuousLinearMap.continuous.measurable.aemeasurable
    · exact ((measurable_pi_apply i).comp
        A.mulVecLin.toContinuousLinearMap.continuous.measurable).aestronglyMeasurable
  · ext i j
    unfold covarianceMatrix
    rw [normal_mark_kernel_apply,covariance_map]
    · simpa only [weightedCovariance,Function.comp_def,← Matrix.mulVec_mulVec] using
        matrix_covariance (A*residualMatrix (G e)) _ (standard_normal_independent ι)
          standard_normal_coordinate_law i j
    · exact ((measurable_pi_apply i).comp
        A.mulVecLin.toContinuousLinearMap.continuous.measurable).aestronglyMeasurable
    · exact ((measurable_pi_apply j).comp
        A.mulVecLin.toContinuousLinearMap.continuous.measurable).aestronglyMeasurable
    · exact (residualMatrix (G e)).mulVecLin.toContinuousLinearMap.continuous.measurable.aemeasurable

/-- Arbitrary measurable ordering-dependent weights are permitted.
The law uses the covariance computed from those very same orderings. -/
theorem original_weighted_factor_law
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Ω → E) (R : Ω → ι → ℝ)
    (hmD : Measurable D) (hmR : Measurable R)
    (G : E → Matrix ι κ ℝ) (Λ ΛS : E → Matrix κ κ ℝ) (σ : E → ℝ) (μ : E → ι → ℝ)
    (hG : Measurable G) (hΛ : Measurable Λ) (hΛS : Measurable ΛS)
    (hσ : Measurable σ) (hμ : Measurable μ)
    (hmodel : ∀ᵐ e ∂P.map D, (Λ e).PosSemidef ∧ (ΛS e).transpose = ΛS e ∧ σ e ≠ 0 ∧
      HasGaussianLaw id (condDistrib R D P e) ∧
      (∀ i, (∫ r : ι → ℝ, r i ∂condDistrib R D P e) = 0) ∧
      covarianceMatrix id (condDistrib R D P e) = (σ e)^2 • LMMOracle.relativeCovariance (G e) (Λ e))
    (A : E × (ι → ℝ) → Matrix τ ι ℝ) (hA : Measurable A) :
    let U := fun ω ↦ μ (D ω)+LMMOracle.predictor (G (D ω)) (Λ (D ω)) (ΛS (D ω)) *ᵥ R ω
    let Z := fun ω ↦ ((σ (D ω))⁻¹ • residualMatrix (G (D ω))) *ᵥ R ω
    P.map (fun ω ↦ A (D ω,U ω) *ᵥ Z ω) = (P.prod (standardNormalLaw τ)).map
      (fun p : Ω × (τ → ℝ) ↦ CFC.sqrt
        (weightedCovariance (G (D p.1)) (A (D p.1,U p.1))) *ᵥ p.2) := by
  intro U Z
  have hu : Measurable U :=
    (ordering_measurable G Λ ΛS μ Prod.snd hG hΛ hΛS hμ measurable_snd).comp (hmD.prodMk hmR)
  have hz : Measurable Z :=
    (marks_measurable G σ Prod.snd hG hσ measurable_snd).comp (hmD.prodMk hmR)
  apply original_factor_law P (fun ω ↦ (D ω,U ω)) Z (hmD.prodMk hu) hz
    ((normalMarkKernel G hG).prodMkRight (ι → ℝ))
    (LMMOriginalSpace.original_sample_conditional_kernel P D R hmD hmR
      G Λ ΛS σ μ hG hΛ hΛS hσ hμ hmodel)
    (fun p ↦ A p.1 *ᵥ p.2)
    (measurable_mulVec _ _ (hA.comp measurable_fst) measurable_snd)
    (fun e ↦ weightedCovariance (G e.1) (A e))
    (weighted_covariance_measurable _ A (hG.comp measurable_fst) hA)
  exact Eventually.of_forall (fun e ↦ ⟨weighted_covariance_posSemidef _ _,
    weighted_normal_kernel_model G hG (A e) e.1⟩)

end LMMFiniteLaws
end ResidualProcesses
