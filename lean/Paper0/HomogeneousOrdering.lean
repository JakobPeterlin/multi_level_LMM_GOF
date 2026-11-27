import ResidualProcesses.MeanFunction
import ResidualProcesses.ProjectionGeometry

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped MatrixOrder
namespace P0.HomogeneousOrdering
open ResidualProcesses MeanFunction RandomLMMKernels GeneralProjection LMMOracle
  GaussianMatrixLaws QuinticSmoothing

/-- Equal one-dimensional ordering laws and zero projected bias imply zero
mean of the whole oracle quintic curve under any response covariance. -/
theorem quintic {n : ℕ} {κ γ : Type*} [Fintype κ] [Fintype γ] [DecidableEq γ]
    (G : Matrix (Fin n) γ ℝ) (Λ ΛS : Matrix γ γ ℝ)
    (Ω : Matrix (Fin n) (Fin n) ℝ) (hΩ : Ω.PosSemidef)
    (X : Matrix (Fin n) κ ℝ) (β : κ → ℝ) (μ : Fin n → ℝ) (σ : ℝ)
    (hw : bias (residualMatrix G) X β μ σ = 0)
    (L : Measure ℝ)
    (laws : ∀ i, HasLaw (fun ξ ↦ fitted (predictor G Λ ΛS) Ω X β μ ξ i)
      L (standardNormalLaw (Fin n))) (lam t : ℝ) :
    meanFunction (sigma lam) (residualMatrix G) (predictor G Λ ΛS) Ω X β μ σ t = 0 := by
  let d (x : ℝ) := lam * baseFirst (lam*(x-t))
  have hd : Continuous d := continuous_const.mul (baseFirst_continuous.comp (by fun_prop))
  have deriv i : (∫ ξ, lam * baseFirst (lam * (fitted (predictor G Λ ΛS) Ω X β μ ξ i-t))
      ∂standardNormalLaw (Fin n)) = ∫ x, d x ∂L :=
    (laws i).integral_comp hd.aestronglyMeasurable
  rw [mean_function_quintic _ _ _ _ _ _ _ hΩ, hw]
  simp only [Pi.zero_apply, zero_mul, zero_add, deriv, ← Finset.sum_mul,
    projected_covariance_sum_zero, zero_mul, zero_div]
/-- For a design containing the fixed predictor and a nonzero scale, zero
projected bias is equivalent to membership of the true mean in its span. -/
theorem bias_iff {n : ℕ} {κ γ : Type*} [Fintype κ] [Fintype γ] [DecidableEq γ]
    (G : Matrix (Fin n) γ ℝ) (X : Matrix (Fin n) κ ℝ) (β : κ → ℝ) (μ : Fin n → ℝ)
    (σ : ℝ) (hs : σ≠0) (hX : ∃ a, G *ᵥ a=X *ᵥ β) :
    bias (residualMatrix G) X β μ σ=0 ↔ ∃ a, G *ᵥ a=μ := by
  obtain ⟨b,hb⟩ := hX
  have h0 : residualMatrix G *ᵥ (X *ᵥ β)=0 := by
    rw [←hb,Matrix.mulVec_mulVec,residual_matrix_annihilates,Matrix.zero_mulVec]
  rw [bias,Matrix.mulVec_sub,h0,sub_zero,smul_eq_zero]
  simp only [inv_eq_zero,hs,false_or]
  constructor
  · intro h
    simpa only [h,sub_zero] using ProjectionGeometry.residual_decomposition G μ
  · rintro ⟨a,rfl⟩
    rw [Matrix.mulVec_mulVec,residual_matrix_annihilates,Matrix.zero_mulVec]

end P0.HomogeneousOrdering
