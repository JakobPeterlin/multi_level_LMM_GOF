import ResidualProcesses.RandomLMMKernels

/-! Random-design oracle results from primitive independent normal
observation errors and random-effect coordinates. The derived residual's
Gaussian law, mean, covariance, measurability and conditional mark law
are conclusions, not additional data assumptions. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped Real MatrixOrder

namespace ResidualProcesses
namespace RandomLMMPrimitive

open LMMConditionalLaw LMMOracle RandomLMMOracle RandomLMMWhitening RandomLMMKernels
open GaussianMatrixTransforms MatrixMeasurability

variable {E Ω ι κ : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem sampling_factor_measurable (G : E → Matrix ι κ ℝ) (Λ : E → Matrix κ κ ℝ)
    (σ : E → ℝ) (hG : Measurable G) (hΛ : Measurable Λ) (hσ : Measurable σ) :
    Measurable (fun e ↦ samplingFactor (G e) (Λ e) (σ e)) := by
  have hM := measurable_matrix_mul G (fun e ↦ CFC.sqrt (Λ e)) hG
    (matrix_sqrt_measurable.comp hΛ)
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  cases j with
  | inl j => exact hσ.mul_const ((1 : Matrix ι ι ℝ) i j)
  | inr j => exact hσ.mul ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hM))

noncomputable def primitiveResidual (G : E → Matrix ι κ ℝ) (Λ : E → Matrix κ κ ℝ)
    (σ : E → ℝ) (Z : E × Ω → ι ⊕ κ → ℝ) (p : E × Ω) : ι → ℝ :=
  samplingFactor (G p.1) (Λ p.1) (σ p.1) *ᵥ Z p

theorem primitive_residual_measurable (G : E → Matrix ι κ ℝ) (Λ : E → Matrix κ κ ℝ)
    (σ : E → ℝ) (Z : E × Ω → ι ⊕ κ → ℝ)
    (hG : Measurable G) (hΛ : Measurable Λ) (hσ : Measurable σ) (hmZ : Measurable Z) :
    Measurable (primitiveResidual G Λ σ Z) :=
  measurable_mulVec _ _ ((sampling_factor_measurable G Λ σ hG hΛ hσ).comp measurable_fst) hmZ

theorem primitive_model_conditions
    (ν : Measure E) (η : Kernel E Ω) [IsMarkovKernel η]
    (G : E → Matrix ι κ ℝ) (Λ ΛS : E → Matrix κ κ ℝ)
    (σ : E → ℝ) (Z : E × Ω → ι ⊕ κ → ℝ) (hmZ : Measurable Z)
    (hsampling : ∀ᵐ e ∂ν, (Λ e).PosSemidef ∧ (ΛS e).transpose = ΛS e ∧ σ e ≠ 0 ∧
      iIndepFun (fun j ω ↦ Z (e,ω) j) (η e) ∧
      ∀ j, HasLaw (fun ω ↦ Z (e,ω) j) (gaussianReal 0 1) (η e)) :
    let R := primitiveResidual G Λ σ Z
    ∀ᵐ e ∂ν, (Λ e).PosSemidef ∧ (ΛS e).transpose = ΛS e ∧ σ e ≠ 0 ∧
      HasGaussianLaw (fun ω ↦ R (e,ω)) (η e) ∧
      (∀ i, (∫ ω, R (e,ω) i ∂η e) = 0) ∧
      covarianceMatrix (fun ω ↦ R (e,ω)) (η e) = (σ e)^2 • relativeCovariance (G e) (Λ e) := by
  intro R
  filter_upwards [hsampling] with e he
  obtain ⟨hΛe,hΛSe,hσe,hi,hZ⟩ := he
  obtain ⟨_,hg,hm,hc⟩ := primitive_residual_law (G e) (Λ e) hΛe (σ e)
    (fun j ω ↦ Z (e,ω) j)
    (fun j ↦ (measurable_pi_apply j).comp (hmZ.comp (measurable_const.prodMk measurable_id))) hi hZ
  exact ⟨hΛe,hΛSe,hσe,hg,hm,hc⟩

theorem primitive_random_conditional_kernel
    (ν : Measure E) [IsProbabilityMeasure ν] (η : Kernel E Ω) [IsMarkovKernel η]
    (G : E → Matrix ι κ ℝ) (Λ ΛS : E → Matrix κ κ ℝ)
    (σ : E → ℝ) (μ : E → ι → ℝ) (Z : E × Ω → ι ⊕ κ → ℝ)
    (hG : Measurable G) (hΛ : Measurable Λ) (hΛS : Measurable ΛS)
    (hσ : Measurable σ) (hμ : Measurable μ) (hmZ : Measurable Z)
    (hsampling : ∀ᵐ e ∂ν, (Λ e).PosSemidef ∧ (ΛS e).transpose = ΛS e ∧ σ e ≠ 0 ∧
      iIndepFun (fun j ω ↦ Z (e,ω) j) (η e) ∧
      ∀ j, HasLaw (fun ω ↦ Z (e,ω) j) (gaussianReal 0 1) (η e)) :
    let R := primitiveResidual G Λ σ Z
    ((ν ⊗ₘ η).map (fun p ↦ ((p.1,ordering G Λ ΛS μ R p),marks G σ R p))).IsCondKernel
      ((normalMarkKernel G hG).prodMkRight (ι → ℝ)) := by
  intro R
  exact original_random_conditional_kernel ν η G Λ ΛS σ μ R hG hΛ hΛS hσ hμ
    (primitive_residual_measurable G Λ σ Z hG hΛ hσ hmZ)
    (primitive_model_conditions ν η G Λ ΛS σ Z hmZ hsampling)

/-- Both original oracle processes satisfy the universal indicator bound
from primitive random-design Gaussian sampling alone. -/
theorem primitive_random_oracle_moduli {n : ℕ}
    (ν : Measure E) [IsProbabilityMeasure ν] (η : Kernel E Ω) [IsMarkovKernel η]
    (G : E → Matrix (Fin n) κ ℝ) (Λ ΛS : E → Matrix κ κ ℝ)
    (σ : E → ℝ) (μ : E → Fin n → ℝ) (Z : E × Ω → Fin n ⊕ κ → ℝ)
    (hG : Measurable G) (hΛ : Measurable Λ) (hΛS : Measurable ΛS)
    (hσ : Measurable σ) (hμ : Measurable μ) (hmZ : Measurable Z)
    (hsampling : ∀ᵐ e ∂ν, (Λ e).PosSemidef ∧ (ΛS e).transpose = ΛS e ∧ σ e ≠ 0 ∧
      iIndepFun (fun j ω ↦ Z (e,ω) j) (η e) ∧
      ∀ j, HasLaw (fun ω ↦ Z (e,ω) j) (gaussianReal 0 1) (η e)) (K : ℕ) :
    let R := primitiveResidual G Λ σ Z
    let U := ordering G Λ ΛS μ R
    let V := marks G σ R
    let F := whitenedMarks G Λ σ R
    ((ν ⊗ₘ η) {p | ∃ s t : ℝ, LMMIndicatorOracle.canonicalMetric (G p.1) (U p) s t ≤ 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K <
        |LMMIndicatorOracle.indicatorProcess (U p) (V p) s-LMMIndicatorOracle.indicatorProcess (U p) (V p) t|} ≤
          ENNReal.ofReal (60/(2:ℝ)^K)) ∧
    ((ν ⊗ₘ η) {p | ∃ s t : ℝ, LMMWhitenedIndicators.whitenedMetric (μ p.1) s t ≤ 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K <
        |LMMIndicatorOracle.indicatorProcess (μ p.1) (F p) s-LMMIndicatorOracle.indicatorProcess (μ p.1) (F p) t|} ≤
          ENNReal.ofReal (60/(2:ℝ)^K)) := by
  intro R U V F
  have hmR := primitive_residual_measurable G Λ σ Z hG hΛ hσ hmZ
  have hmodel := primitive_model_conditions ν η G Λ ΛS σ Z hmZ hsampling
  refine ⟨random_design_modulus ν η G Λ ΛS σ μ R hG hΛ hΛS hσ hμ hmR hmodel K,?_⟩
  apply random_design_whitened_modulus ν η G Λ σ μ R hG hΛ hσ hμ hmR _ K
  filter_upwards [hmodel] with e he
  exact ⟨he.1,he.2.2⟩

end RandomLMMPrimitive
end ResidualProcesses
