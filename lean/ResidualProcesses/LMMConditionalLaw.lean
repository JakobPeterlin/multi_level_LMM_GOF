import ResidualProcesses.LMMOracle
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Probability.Kernel.Disintegration.Basic

/-! The general oracle ordering/residual law disintegrates through an
explicit constant projected-normal kernel. A primitive independent-normal
construction derives the Gaussian residual law and covariance used here. -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped BigOperators Real MatrixOrder

namespace ResidualProcesses
namespace LMMConditionalLaw

open GeneralProjection GaussianMatrixTransforms LMMOracle

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

noncomputable def samplingFactor (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ) (σ : ℝ) :
    Matrix ι (ι ⊕ κ) ℝ := σ • Matrix.fromCols 1 (G*CFC.sqrt Λ)

theorem sampling_factor_covariance (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ)
    (hΛ : Λ.PosSemidef) (σ : ℝ) :
    samplingFactor G Λ σ*(samplingFactor G Λ σ).transpose = σ^2 • relativeCovariance G Λ := by
  simp only [samplingFactor,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Matrix.transpose_fromCols,Matrix.fromCols_mul_fromRows,Matrix.transpose_one,Matrix.one_mul,
    Matrix.transpose_mul]
  have heq : (G*CFC.sqrt Λ)*((CFC.sqrt Λ).transpose*G.transpose) = contribution G Λ := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc G,GaussianMatrixLaws.sqrt_gram Λ hΛ]
    rfl
  rw [heq,pow_two]
  rfl

/-- The factor is exactly observation error plus the random-effect
design times a covariance-square-root random effect, at scale sigma. -/
theorem sampling_factor_apply (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ) (σ : ℝ)
    (z : ι ⊕ κ → ℝ) :
    samplingFactor G Λ σ *ᵥ z =
      σ • ((fun i ↦ z (Sum.inl i))+G *ᵥ (CFC.sqrt Λ *ᵥ (fun j ↦ z (Sum.inr j)))) := by
  rw [samplingFactor,Matrix.smul_mulVec,Matrix.fromCols_mulVec,Matrix.one_mulVec,
    Matrix.mulVec_mulVec]
  rfl

theorem primitive_residual_law
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (σ : ℝ)
    (ξ : ι ⊕ κ → Ω → ℝ) (hmξ : ∀ i, Measurable (ξ i)) (hiξ : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) :
    let R := fun ω ↦ samplingFactor G Λ σ *ᵥ (fun i ↦ ξ i ω)
    Measurable R ∧ HasGaussianLaw R P ∧ (∀ i, (∫ ω, R ω i ∂P) = 0) ∧
      covarianceMatrix R P = σ^2 • relativeCovariance G Λ := by
  intro R
  refine ⟨?_,?_,?_,?_⟩
  · exact (samplingFactor G Λ σ).mulVecLin.toContinuousLinearMap.continuous.measurable.comp
      (Measurable.of_eval hmξ)
  · exact matrix_gaussian _ (iIndepFun.hasGaussianLaw (fun i ↦ (hξ i).hasGaussianLaw) hiξ) _
  · exact GaussianMatrixLaws.matrix_mean _ ξ hξ
  · ext i j
    change cov[fun ω ↦ R ω i,fun ω ↦ R ω j;P] = _
    rw [GaussianMatrixLaws.matrix_covariance _ ξ hiξ hξ,sampling_factor_covariance G Λ hΛ σ]

/-- Exact product law of the original ordering and residual vectors,
without assuming their independence or a conditional representation. -/
theorem oracle_joint_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (R : Ω → ι → ℝ) (hmR : Measurable R) (hR : HasGaussianLaw R P)
    (hmean : ∀ i, (∫ ω, R ω i ∂P) = 0)
    (G : Matrix ι κ ℝ) (Λ ΛS : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef)
    (hΛS : ΛS.transpose = ΛS) (σ : ℝ) (hσ : σ ≠ 0) (μ : ι → ℝ)
    (hcov : covarianceMatrix R P = σ^2 • relativeCovariance G Λ)
    (ξ : ι → Ω' → ℝ) (hmξ : ∀ i, Measurable (ξ i)) (hiξ : iIndepFun ξ P')
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P') :
    HasLaw (fun ω ↦ (μ+predictor G Λ ΛS *ᵥ R ω,(σ⁻¹ • residualMatrix G) *ᵥ R ω))
      ((P.map (fun ω ↦ μ+predictor G Λ ΛS *ᵥ R ω)).prod
        (P'.map (fun ω ↦ residualMatrix G *ᵥ (fun i ↦ ξ i ω)))) P := by
  have hmU : Measurable (fun ω ↦ μ+predictor G Λ ΛS *ᵥ R ω) :=
    measurable_const.add ((predictor G Λ ΛS).mulVecLin.toContinuousLinearMap.continuous.measurable.comp hmR)
  have hmark := residual_standard_normal_law R hmR hR hmean G Λ σ hσ hcov ξ hmξ hiξ hξ
  exact (residual_ordering_independent R hR G Λ ΛS hΛ hΛS σ μ hcov).symm.hasLaw_prod
    (hasLaw_map hmU.aemeasurable) ⟨hmark.aemeasurable_fst,hmark.map_eq⟩

/-- A genuine conditional kernel for the original oracle marks given
the original BLUP ordering. This establishes disintegration of their
joint law, not merely equality of coordinate covariances. -/
theorem oracle_conditional_kernel
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (R : Ω → ι → ℝ) (hmR : Measurable R) (hR : HasGaussianLaw R P)
    (hmean : ∀ i, (∫ ω, R ω i ∂P) = 0)
    (G : Matrix ι κ ℝ) (Λ ΛS : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef)
    (hΛS : ΛS.transpose = ΛS) (σ : ℝ) (hσ : σ ≠ 0) (μ : ι → ℝ)
    (hcov : covarianceMatrix R P = σ^2 • relativeCovariance G Λ)
    (ξ : ι → Ω' → ℝ) (hmξ : ∀ i, Measurable (ξ i)) (hiξ : iIndepFun ξ P')
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P') :
    (P.map (fun ω ↦ (μ+predictor G Λ ΛS *ᵥ R ω,(σ⁻¹ • residualMatrix G) *ᵥ R ω))).IsCondKernel
      (Kernel.const (ι → ℝ) (P'.map (fun ω ↦ residualMatrix G *ᵥ (fun i ↦ ξ i ω)))) := by
  have hLaw := oracle_joint_law R hmR hR hmean G Λ ΛS hΛ hΛS σ hσ μ hcov ξ hmξ hiξ hξ
  have hmU : Measurable (fun ω ↦ μ+predictor G Λ ΛS *ᵥ R ω) :=
    measurable_const.add ((predictor G Λ ΛS).mulVecLin.toContinuousLinearMap.continuous.measurable.comp hmR)
  have hmZ : Measurable (fun ω ↦ residualMatrix G *ᵥ (fun i ↦ ξ i ω)) :=
    (residualMatrix G).mulVecLin.toContinuousLinearMap.continuous.measurable.comp (Measurable.of_eval hmξ)
  have : IsProbabilityMeasure (P.map (fun ω ↦ μ+predictor G Λ ΛS *ᵥ R ω)) :=
    (Measure.isProbabilityMeasure_map_iff hmU.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P'.map (fun ω ↦ residualMatrix G *ᵥ (fun i ↦ ξ i ω))) :=
    (Measure.isProbabilityMeasure_map_iff hmZ.aemeasurable).mpr inferInstance
  rw [hLaw.map_eq]
  constructor
  rw [Measure.fst_prod,Measure.compProd_const]

/-- The conditional representation follows from the primitive Gaussian
mixed-model sample for every fixed design and every selected covariance
contribution in its full random-effect column space. -/
theorem primitive_oracle_conditional_kernel
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (G : Matrix ι κ ℝ) (Λ ΛS : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef)
    (hΛS : ΛS.transpose = ΛS) (σ : ℝ) (hσ : σ ≠ 0) (μ : ι → ℝ)
    (Z : ι ⊕ κ → Ω → ℝ) (hmZ : ∀ i, Measurable (Z i)) (hiZ : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (ξ : ι → Ω' → ℝ) (hmξ : ∀ i, Measurable (ξ i)) (hiξ : iIndepFun ξ P')
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P') :
    let R := fun ω ↦ samplingFactor G Λ σ *ᵥ (fun i ↦ Z i ω)
    (P.map (fun ω ↦ (μ+predictor G Λ ΛS *ᵥ R ω,(σ⁻¹ • residualMatrix G) *ᵥ R ω))).IsCondKernel
      (Kernel.const (ι → ℝ) (P'.map (fun ω ↦ residualMatrix G *ᵥ (fun i ↦ ξ i ω)))) := by
  intro R
  obtain ⟨hmR,hR,hmean,hcov⟩ := primitive_residual_law G Λ hΛ σ Z hmZ hiZ hZ
  exact oracle_conditional_kernel R hmR hR hmean G Λ ΛS hΛ hΛS σ hσ μ hcov ξ hmξ hiξ hξ

end LMMConditionalLaw
end ResidualProcesses
