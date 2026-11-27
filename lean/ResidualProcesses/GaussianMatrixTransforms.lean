import ResidualProcesses.GaussianMatrixLaws

/-! Full-vector Gaussian transformations and independence, starting from
a Gaussian residual vector rather than an already independent ordering
and mark representation. -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped BigOperators

namespace ResidualProcesses
namespace GaussianMatrixTransforms

noncomputable def covarianceMatrix {Ω ι : Type*} [MeasurableSpace Ω]
    (R : Ω → ι → ℝ) (P : Measure Ω) : Matrix ι ι ℝ :=
  fun i j ↦ cov[fun ω ↦ R ω i,fun ω ↦ R ω j;P]

theorem matrix_gaussian {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} (R : Ω → κ → ℝ) (hR : HasGaussianLaw R P) (A : Matrix ι κ ℝ) :
    HasGaussianLaw (fun ω ↦ A *ᵥ R ω) P :=
  hR.map A.mulVecLin.toContinuousLinearMap

theorem matrix_pair_gaussian {Ω ι κ τ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] [Fintype τ] {P : Measure Ω}
    (R : Ω → κ → ℝ) (hR : HasGaussianLaw R P) (A : Matrix ι κ ℝ) (B : Matrix τ κ ℝ) :
    HasGaussianLaw (fun ω ↦ (A *ᵥ R ω,B *ᵥ R ω)) P :=
  hR.map (A.mulVecLin.prod B.mulVecLin).toContinuousLinearMap

theorem matrix_cross_covariance {Ω ι κ τ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (R : Ω → κ → ℝ) (hR : ∀ k, MemLp (fun ω ↦ R ω k) 2 P)
    (A : Matrix ι κ ℝ) (B : Matrix τ κ ℝ) (i : ι) (j : τ) :
    cov[fun ω ↦ (A *ᵥ R ω) i,fun ω ↦ (B *ᵥ R ω) j;P] =
      (A*covarianceMatrix R P*B.transpose) i j := by
  simp only [Matrix.mulVec,dotProduct]
  rw [covariance_fun_sum_fun_sum (fun k ↦ (hR k).const_mul (A i k))
    (fun k ↦ (hR k).const_mul (B j k))]
  simp only [covariance_const_mul_left,covariance_const_mul_right,
    Matrix.mul_apply,Matrix.transpose_apply,covarianceMatrix,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  apply sum_congr rfl
  intro l hl
  ring

theorem matrix_centered {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} (R : Ω → κ → ℝ)
    (hR : ∀ k, Integrable (fun ω ↦ R ω k) P)
    (hm : ∀ k, (∫ ω, R ω k ∂P) = 0) (A : Matrix ι κ ℝ) (i : ι) :
    (∫ ω, (A *ᵥ R ω) i ∂P) = 0 := by
  simp only [Matrix.mulVec,dotProduct]
  rw [integral_finsetSum _ (fun k _ ↦ (hR k).const_mul _)]
  simp only [integral_const_mul,hm,mul_zero,sum_const_zero]

/-- Zero cross-covariance of two linear transformations of one Gaussian
vector implies independence of the complete transformed vectors. -/
theorem matrix_transforms_independent {Ω ι κ τ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] [Fintype τ] {P : Measure Ω} [IsProbabilityMeasure P]
    (R : Ω → κ → ℝ) (hR : HasGaussianLaw R P) (A : Matrix ι κ ℝ) (B : Matrix τ κ ℝ)
    (hzero : A*covarianceMatrix R P*B.transpose = 0) :
    IndepFun (fun ω ↦ A *ᵥ R ω) (fun ω ↦ B *ᵥ R ω) P := by
  apply (matrix_pair_gaussian R hR A B).indepFun_of_covariance_eval
  intro i j
  rw [matrix_cross_covariance R (fun k ↦ (hR.eval k).memLp_two),hzero]
  rfl

theorem scalar_projection_gaussian {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} (R : Ω → ι → ℝ) (hR : HasGaussianLaw R P) (a : ι → ℝ) :
    HasGaussianLaw (fun ω ↦ ∑ i, a i*R ω i) P := by
  have hh := hR.map (∑ i, a i • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ))
  change HasGaussianLaw (fun ω ↦
    (∑ i, a i • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)) (R ω)) P at hh
  simpa only [_root_.sum_apply,_root_.smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul] using hh

/-- A centered Gaussian vector transformed to covariance BB-transpose
has exactly the law of B times independent standard normals. -/
theorem matrix_factor_law {Ω Ω' ι κ τ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Fintype ι] [Fintype κ] [Fintype τ]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (R : Ω → κ → ℝ) (hmR : Measurable R) (hR : HasGaussianLaw R P)
    (hmean : ∀ k, (∫ ω, R ω k ∂P) = 0)
    (A : Matrix ι κ ℝ) (B : Matrix ι τ ℝ)
    (ξ : τ → Ω' → ℝ) (hmξ : ∀ k, Measurable (ξ k)) (hiξ : iIndepFun ξ P')
    (hξ : ∀ k, HasLaw (ξ k) (gaussianReal 0 1) P')
    (hcov : A*covarianceMatrix R P*A.transpose = B*B.transpose) :
    IdentDistrib (fun ω ↦ A *ᵥ R ω) (fun ω ↦ B *ᵥ (fun k ↦ ξ k ω)) P P' := by
  apply GaussianVectorLaws.centered_gaussian_identDistrib
  · exact A.mulVecLin.toContinuousLinearMap.continuous.measurable.comp hmR
  · apply Measurable.of_eval
    intro i
    exact Finset.measurable_sum _ (fun k _ ↦ (hmξ k).const_mul (B i k))
  · exact scalar_projection_gaussian _ (matrix_gaussian R hR A)
  · exact GaussianMatrixLaws.matrix_projection_gaussian B ξ hiξ hξ
  · exact matrix_centered R (fun k ↦ (hR.eval k).integrable) hmean A
  · exact GaussianMatrixLaws.matrix_mean B ξ hξ
  · intro i j
    rw [matrix_cross_covariance R (fun k ↦ (hR.eval k).memLp_two),
      GaussianMatrixLaws.matrix_covariance B ξ hiξ hξ,hcov]

end GaussianMatrixTransforms
end ResidualProcesses
