import ResidualProcesses.ProjectionGeometry
import ResidualProcesses.LMMOracle

/-! Alternative residual projections with known covariance and ordinary
GLS estimation. The fixed-effect information is invertible because the
design has full column rank; all projection identities are derived. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped Real MatrixOrder

namespace ResidualProcesses
namespace GLSProjections

open GeneralProjection ProjectionGeometry LMMOracle GaussianMatrixTransforms

variable {ι κ p : Type*} [Fintype ι] [Fintype κ] [Fintype p]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]

noncomputable def information (X : Matrix ι p ℝ) (V : Matrix ι ι ℝ) : Matrix p p ℝ :=
  X.transpose*V⁻¹*X

noncomputable def estimator (X : Matrix ι p ℝ) (V : Matrix ι ι ℝ) : Matrix p ι ℝ :=
  (information X V)⁻¹*X.transpose*V⁻¹

noncomputable def residual (X : Matrix ι p ℝ) (V : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  1-X*estimator X V

noncomputable def combinedProjection (G : Matrix ι κ ℝ) (X : Matrix ι p ℝ) : Matrix ι ι ℝ :=
  residualMatrix (Matrix.fromCols G X)

omit [DecidableEq p] in
theorem information_posDef (X : Matrix ι p ℝ) (V : Matrix ι ι ℝ)
    (hX : Function.Injective X.mulVec) (hV : V.PosDef) :
    (information X V).PosDef := by
  simpa only [information,Matrix.conjTranspose_eq_transpose_of_trivial] using
    hV.inv.conjTranspose_mul_mul_same hX

theorem estimator_left_inverse (X : Matrix ι p ℝ) (V : Matrix ι ι ℝ)
    (hX : Function.Injective X.mulVec) (hV : V.PosDef) : estimator X V*X = 1 := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (information_posDef X V hX hV).isUnit
  change (information X V)⁻¹*X.transpose*V⁻¹*X = 1
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc X.transpose]
  exact Matrix.nonsing_inv_mul _ hu

theorem combined_covariance (G : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (Λ : Matrix κ κ ℝ) :
    combinedProjection G X*relativeCovariance G Λ = combinedProjection G X := by
  obtain ⟨hPG,_⟩ := augmented_annihilates G X
  unfold relativeCovariance contribution combinedProjection
  rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,← Matrix.mul_assoc,
    hPG,Matrix.zero_mul,Matrix.zero_mul,add_zero]

theorem inverse_fixes_combined (G : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (Λ : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) :
    (relativeCovariance G Λ)⁻¹*combinedProjection G X = combinedProjection G X := by
  have hVP : relativeCovariance G Λ*combinedProjection G X = combinedProjection G X := by
    simpa only [Matrix.transpose_mul,combinedProjection,residual_matrix_symmetric,
      relative_covariance_symmetric G Λ hΛ] using
      congrArg Matrix.transpose (combined_covariance G X Λ)
  have hViV := Matrix.nonsing_inv_mul (relativeCovariance G Λ)
    ((Matrix.isUnit_iff_isUnit_det _).mp (relative_covariance_posDef G Λ hΛ).isUnit)
  calc
    _ = (relativeCovariance G Λ)⁻¹*(relativeCovariance G Λ*combinedProjection G X) := by rw [hVP]
    _ = combinedProjection G X := by rw [← Matrix.mul_assoc,hViV,Matrix.one_mul]

theorem estimator_annihilates_combined (G : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (Λ : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) :
    estimator X (relativeCovariance G Λ)*combinedProjection G X = 0 := by
  have hXtP : X.transpose*combinedProjection G X = 0 := by
    simpa only [Matrix.transpose_mul,combinedProjection,residual_matrix_symmetric,
      Matrix.transpose_zero] using congrArg Matrix.transpose (augmented_annihilates G X).2
  rw [estimator,Matrix.mul_assoc,inverse_fixes_combined G X Λ hΛ,
    Matrix.mul_assoc,hXtP,Matrix.mul_zero]

/-- Both projections applied to the actual GLS residual give P1 r. -/
theorem alternative_projection_identity (G : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (Λ : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (hX : Function.Injective X.mulVec) :
    combinedProjection G X*residual X (relativeCovariance G Λ) = combinedProjection G X ∧
    residualMatrix (residual X (relativeCovariance G Λ)*G)*
      residual X (relativeCovariance G Λ) = combinedProjection G X := by
  exact fitted_projection_identity G X (estimator X (relativeCovariance G Λ))
    (estimator_left_inverse X _ hX (relative_covariance_posDef G Λ hΛ))
    (estimator_annihilates_combined G X Λ hΛ)

theorem residual_fixes_combined (G : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (Λ : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) :
    residual X (relativeCovariance G Λ)*combinedProjection G X = combinedProjection G X := by
  rw [residual,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,
    estimator_annihilates_combined G X Λ hΛ,Matrix.mul_zero,sub_zero]

theorem predictor_annihilates_combined (G : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (Λ ΛS : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) :
    predictor G Λ ΛS*combinedProjection G X = 0 := by
  have hGtP : G.transpose*combinedProjection G X = 0 := by
    simpa only [Matrix.transpose_mul,combinedProjection,residual_matrix_symmetric,
      Matrix.transpose_zero] using congrArg Matrix.transpose (augmented_annihilates G X).1
  rw [predictor,Matrix.mul_assoc,inverse_fixes_combined G X Λ hΛ,contribution,
    Matrix.mul_assoc,hGtP,Matrix.mul_zero]

theorem combined_standardized_covariance (G : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (Λ : Matrix κ κ ℝ) (σ : ℝ) (hσ : σ ≠ 0) :
    (σ⁻¹ • combinedProjection G X)*(σ^2 • relativeCovariance G Λ)*
      (σ⁻¹ • combinedProjection G X).transpose = combinedProjection G X := by
  have hc : σ⁻¹*σ^2*σ⁻¹ = (1:ℝ) := by field_simp
  calc
    _ = (σ⁻¹*σ^2*σ⁻¹) •
      (combinedProjection G X*relativeCovariance G Λ*(combinedProjection G X).transpose) := by
      simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
      module
    _ = combinedProjection G X := by
      rw [hc,one_smul,combined_covariance,combinedProjection,residual_matrix_symmetric,
        residual_matrix_idempotent]

noncomputable def fittedOrderingMap (G : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (Λ ΛS : Matrix κ κ ℝ) : Matrix ι ι ℝ :=
  X*estimator X (relativeCovariance G Λ)+predictor G Λ ΛS*residual X (relativeCovariance G Λ)

theorem fitted_ordering_annihilates_combined (G : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (Λ ΛS : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) :
    fittedOrderingMap G X Λ ΛS*combinedProjection G X = 0 := by
  rw [fittedOrderingMap,Matrix.add_mul,Matrix.mul_assoc,
    estimator_annihilates_combined G X Λ hΛ,Matrix.mul_zero,zero_add,
    Matrix.mul_assoc,residual_fixes_combined G X Λ hΛ,
    predictor_annihilates_combined G X Λ ΛS hΛ]

/-- The corrected residual has the law of P1 times independent standard
normals, including singular P1. -/
theorem corrected_residual_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (r : Ω → ι → ℝ) (hmr : Measurable r) (hr : HasGaussianLaw r P)
    (hmean : ∀ i, (∫ ω, r ω i ∂P) = 0)
    (G : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (Λ : Matrix κ κ ℝ) (σ : ℝ) (hσ : σ ≠ 0)
    (hcov : covarianceMatrix r P = σ^2 • relativeCovariance G Λ)
    (ξ : ι → Ω' → ℝ) (hmξ : ∀ i, Measurable (ξ i)) (hiξ : iIndepFun ξ P')
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P') :
    IdentDistrib (fun ω ↦ (σ⁻¹ • combinedProjection G X) *ᵥ r ω)
      (fun ω ↦ combinedProjection G X *ᵥ (fun i ↦ ξ i ω)) P P' := by
  apply matrix_factor_law r hmr hr hmean _ _ ξ hmξ hiξ hξ
  rw [hcov,combined_standardized_covariance G X Λ σ hσ,combinedProjection,
    residual_matrix_symmetric,residual_matrix_idempotent]

/-- Independence holds jointly for the fitted coefficient vector and
every ordering in a finite family, all computed from the same outcome. -/
theorem corrected_residual_fitted_joint_independent
    {Ω s : Type*} [MeasurableSpace Ω] [Fintype s]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (r : Ω → ι → ℝ) (hr : HasGaussianLaw r P)
    (G : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (Λ : Matrix κ κ ℝ)
    (ΛS : s → Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (σ : ℝ) (β : p → ℝ)
    (hcov : covarianceMatrix r P = σ^2 • relativeCovariance G Λ) :
    IndepFun (fun ω ↦ (σ⁻¹ • combinedProjection G X) *ᵥ r ω)
      (fun ω ↦ (β+estimator X (relativeCovariance G Λ) *ᵥ r ω,
        fun j ↦ X *ᵥ β+fittedOrderingMap G X Λ (ΛS j) *ᵥ r ω)) P := by
  let F : Matrix (s × ι) ι ℝ := fun j k ↦ fittedOrderingMap G X Λ (ΛS j.1) j.2 k
  let B := Matrix.fromRows (estimator X (relativeCovariance G Λ)) F
  have hFP : F*combinedProjection G X = 0 := by
    ext ⟨j,i⟩ k
    exact congrArg (fun A : Matrix ι ι ℝ ↦ A i k)
      (fitted_ordering_annihilates_combined G X Λ (ΛS j) hΛ)
  have hBP : B*combinedProjection G X = 0 := by
    change Matrix.fromRows (estimator X (relativeCovariance G Λ)) F*combinedProjection G X = 0
    rw [Matrix.fromRows_mul,estimator_annihilates_combined G X Λ hΛ,hFP,Matrix.fromRows_zero]
  have hPB : combinedProjection G X*B.transpose = 0 := by
    simpa only [Matrix.transpose_mul,combinedProjection,residual_matrix_symmetric,
      Matrix.transpose_zero] using congrArg Matrix.transpose hBP
  have hzero : (σ⁻¹ • combinedProjection G X)*covarianceMatrix r P*B.transpose = 0 := by
    rw [hcov,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.smul_mul,
      combined_covariance,hPB,smul_zero]
  have hi := matrix_transforms_independent r hr (σ⁻¹ • combinedProjection G X) B hzero
  let f : (p ⊕ (s × ι) → ℝ) → (p → ℝ) × (s → ι → ℝ) :=
    fun z ↦ (fun i ↦ β i+z (Sum.inl i),fun j i ↦ (X *ᵥ β) i+z (Sum.inr (j,i)))
  have hmf : Measurable f := by fun_prop
  convert hi.comp measurable_id hmf using 1
  · rfl
  · funext ω
    apply Prod.ext
    · funext i
      rfl
    · funext j i
      rfl

end GLSProjections
end ResidualProcesses
