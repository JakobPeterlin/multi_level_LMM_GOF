import ResidualProcesses.EmpiricalBridge
import Mathlib.Analysis.Matrix.Order

/-! A Gaussian matrix factor can be replaced by any other factor with
the same Gram matrix, including the positive semidefinite square root.
These are exact finite-sample laws, also valid for singular covariances. -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped NNReal ENNReal BigOperators Real MatrixOrder

namespace ResidualProcesses
namespace GaussianMatrixLaws

theorem matrix_projection_gaussian
    {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Matrix ι κ ℝ) (ξ : κ → Ω → ℝ) (hi : iIndepFun ξ P)
    (hξ : ∀ j, HasLaw (ξ j) (gaussianReal 0 1) P) (a : ι → ℝ) :
    HasGaussianLaw (fun ω ↦ ∑ i, a i*(A *ᵥ (fun j ↦ ξ j ω)) i) P := by
  convert EmpiricalBridge.weighted_normal_gaussian ξ hi hξ (fun j ↦ ∑ i, a i*A i j) using 1
  funext ω
  simp only [Matrix.mulVec,dotProduct,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem matrix_mean
    {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Matrix ι κ ℝ) (ξ : κ → Ω → ℝ)
    (hξ : ∀ j, HasLaw (ξ j) (gaussianReal 0 1) P) (i : ι) :
    (∫ ω, (A *ᵥ (fun j ↦ ξ j ω)) i ∂P) = 0 := by
  simp only [Matrix.mulVec,dotProduct]
  rw [integral_finsetSum _ (fun j _ ↦ (hξ j).hasGaussianLaw.integrable.const_mul _)]
  have hm (j : κ) : (∫ ω, ξ j ω ∂P) = 0 := by rw [(hξ j).integral_eq]; simp
  simp only [integral_const_mul,hm,mul_zero,sum_const_zero]

theorem matrix_covariance
    {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (A : Matrix ι κ ℝ) (ξ : κ → Ω → ℝ) (hi : iIndepFun ξ P)
    (hξ : ∀ j, HasLaw (ξ j) (gaussianReal 0 1) P) (i j : ι) :
    cov[fun ω ↦ (A *ᵥ (fun k ↦ ξ k ω)) i,fun ω ↦ (A *ᵥ (fun k ↦ ξ k ω)) j;P] =
      (A*A.transpose) i j := by
  exact EmpiricalBridge.weighted_normal_covariance ξ hi hξ (A i) (A j)

/-- The exact law depends on the covariance, not on the selected factor. -/
theorem gram_identDistrib
    {Ω Ω' ι κ κ' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Fintype ι] [Fintype κ] [Fintype κ']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (A : Matrix ι κ ℝ) (B : Matrix ι κ' ℝ)
    (ξ : κ → Ω → ℝ) (ζ : κ' → Ω' → ℝ)
    (hmξ : ∀ j, Measurable (ξ j)) (hmζ : ∀ j, Measurable (ζ j))
    (hiξ : iIndepFun ξ P) (hiζ : iIndepFun ζ P')
    (hξ : ∀ j, HasLaw (ξ j) (gaussianReal 0 1) P)
    (hζ : ∀ j, HasLaw (ζ j) (gaussianReal 0 1) P')
    (hGram : A*A.transpose = B*B.transpose) :
    IdentDistrib (fun ω ↦ A *ᵥ (fun j ↦ ξ j ω))
      (fun ω ↦ B *ᵥ (fun j ↦ ζ j ω)) P P' := by
  apply GaussianVectorLaws.centered_gaussian_identDistrib
  · apply Measurable.of_eval
    intro i
    exact Finset.measurable_sum _ (fun j _ ↦ (hmξ j).const_mul (A i j))
  · apply Measurable.of_eval
    intro i
    exact Finset.measurable_sum _ (fun j _ ↦ (hmζ j).const_mul (B i j))
  · exact matrix_projection_gaussian A ξ hiξ hξ
  · exact matrix_projection_gaussian B ζ hiζ hζ
  · exact matrix_mean A ξ hξ
  · exact matrix_mean B ζ hζ
  · intro i j
    rw [matrix_covariance A ξ hiξ hξ,matrix_covariance B ζ hiζ hζ,hGram]

theorem sqrt_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (hS : S.PosSemidef) :
    CFC.sqrt S * (CFC.sqrt S).transpose = S := by
  have hs : (CFC.sqrt S).transpose = CFC.sqrt S := by
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg S).star_eq
  rw [hs,CFC.sqrt_mul_sqrt_self S hS.nonneg]

end GaussianMatrixLaws
end ResidualProcesses
