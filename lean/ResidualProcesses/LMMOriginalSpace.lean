import ResidualProcesses.RandomLMMPrimitive
import Mathlib.Probability.Kernel.CondDistrib

/-! Transfer from the constructed conditional sampling measure back to
the original probability space. The design/outcome disintegration is
mathlib's actual conditional distribution, not an assumed coupling. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped Real

namespace ResidualProcesses
namespace LMMOriginalSpace

open RandomLMMOracle RandomLMMKernels LMMOracle LMMIndicatorOracle GaussianMatrixTransforms

variable {Ω E ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem original_sample_conditional_kernel
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Ω → E) (R : Ω → ι → ℝ)
    (hmD : Measurable D) (hmR : Measurable R)
    (G : E → Matrix ι κ ℝ) (Λ ΛS : E → Matrix κ κ ℝ) (σ : E → ℝ) (μ : E → ι → ℝ)
    (hG : Measurable G) (hΛ : Measurable Λ) (hΛS : Measurable ΛS)
    (hσ : Measurable σ) (hμ : Measurable μ)
    (hmodel : ∀ᵐ e ∂P.map D, (Λ e).PosSemidef ∧ (ΛS e).transpose = ΛS e ∧ σ e ≠ 0 ∧
      HasGaussianLaw id (condDistrib R D P e) ∧
      (∀ i, (∫ r : ι → ℝ, r i ∂condDistrib R D P e) = 0) ∧
      covarianceMatrix id (condDistrib R D P e) = (σ e)^2 • relativeCovariance (G e) (Λ e)) :
    (P.map (fun ω ↦ ((D ω,μ (D ω)+predictor (G (D ω)) (Λ (D ω)) (ΛS (D ω)) *ᵥ R ω),
      ((σ (D ω))⁻¹ • GeneralProjection.residualMatrix (G (D ω))) *ᵥ R ω))).IsCondKernel
        ((normalMarkKernel G hG).prodMkRight (ι → ℝ)) := by
  have : IsProbabilityMeasure (P.map D) :=
    (Measure.isProbabilityMeasure_map_iff hmD.aemeasurable).mpr inferInstance
  have h := original_random_conditional_kernel (P.map D) (condDistrib R D P)
    G Λ ΛS σ μ Prod.snd hG hΛ hΛS hσ hμ measurable_snd hmodel
  rw [compProd_map_condDistrib hmD.aemeasurable hmR.aemeasurable] at h
  have hu := ordering_measurable G Λ ΛS μ (Prod.snd : E × (ι → ℝ) → ι → ℝ)
    hG hΛ hΛS hμ measurable_snd
  have hz := marks_measurable G σ (Prod.snd : E × (ι → ℝ) → ι → ℝ) hG hσ measurable_snd
  rw [Measure.map_map ((measurable_fst.prodMk hu).prodMk hz) (hmD.prodMk hmR)] at h
  exact h

theorem original_sample_modulus {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Ω → E) (R : Ω → Fin n → ℝ)
    (hmD : Measurable D) (hmR : Measurable R)
    (G : E → Matrix (Fin n) κ ℝ) (Λ ΛS : E → Matrix κ κ ℝ)
    (σ : E → ℝ) (μ : E → Fin n → ℝ)
    (hG : Measurable G) (hΛ : Measurable Λ) (hΛS : Measurable ΛS)
    (hσ : Measurable σ) (hμ : Measurable μ)
    (hmodel : ∀ᵐ e ∂P.map D, (Λ e).PosSemidef ∧ (ΛS e).transpose = ΛS e ∧ σ e ≠ 0 ∧
      HasGaussianLaw id (condDistrib R D P e) ∧
      (∀ i, (∫ r : Fin n → ℝ, r i ∂condDistrib R D P e) = 0) ∧
      covarianceMatrix id (condDistrib R D P e) = (σ e)^2 • relativeCovariance (G e) (Λ e)) (K : ℕ) :
    let U := fun ω ↦ μ (D ω)+predictor (G (D ω)) (Λ (D ω)) (ΛS (D ω)) *ᵥ R ω
    let Z := fun ω ↦ ((σ (D ω))⁻¹ • GeneralProjection.residualMatrix (G (D ω))) *ᵥ R ω
    P {ω | ∃ s t : ℝ, canonicalMetric (G (D ω)) (U ω) s t ≤ 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K < |indicatorProcess (U ω) (Z ω) s-indicatorProcess (U ω) (Z ω) t|} ≤
        ENNReal.ofReal (60/(2:ℝ)^K) := by
  intro U Z
  have : IsProbabilityMeasure (P.map D) :=
    (Measure.isProbabilityMeasure_map_iff hmD.aemeasurable).mpr inferInstance
  have h := random_design_modulus (P.map D) (condDistrib R D P)
    G Λ ΛS σ μ Prod.snd hG hΛ hΛS hσ hμ measurable_snd hmodel K
  dsimp only at h
  rw [compProd_map_condDistrib hmD.aemeasurable hmR.aemeasurable] at h
  have hu := ordering_measurable G Λ ΛS μ (Prod.snd : E × (Fin n → ℝ) → Fin n → ℝ)
    hG hΛ hΛS hμ measurable_snd
  have hz := marks_measurable G σ (Prod.snd : E × (Fin n → ℝ) → Fin n → ℝ) hG hσ measurable_snd
  rw [Measure.map_apply (hmD.prodMk hmR)
    (random_modulus_measurable (fun p : E × (Fin n → ℝ) ↦ G p.1) _ _
      (hG.comp measurable_fst) hu hz _ _)] at h
  exact h

theorem original_sample_whitened_modulus {n : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Ω → E) (R : Ω → Fin n → ℝ)
    (hmD : Measurable D) (hmR : Measurable R)
    (G : E → Matrix (Fin n) κ ℝ) (Λ : E → Matrix κ κ ℝ)
    (σ : E → ℝ) (μ : E → Fin n → ℝ)
    (hG : Measurable G) (hΛ : Measurable Λ) (hσ : Measurable σ) (hμ : Measurable μ)
    (hmodel : ∀ᵐ e ∂P.map D, (Λ e).PosSemidef ∧ σ e ≠ 0 ∧
      HasGaussianLaw id (condDistrib R D P e) ∧
      (∀ i, (∫ r : Fin n → ℝ, r i ∂condDistrib R D P e) = 0) ∧
      covarianceMatrix id (condDistrib R D P e) = (σ e)^2 • relativeCovariance (G e) (Λ e)) (K : ℕ) :
    let Z := fun ω ↦ ((σ (D ω))⁻¹ • LMMWhitening.whitening (G (D ω)) (Λ (D ω))) *ᵥ R ω
    P {ω | ∃ s t : ℝ, LMMWhitenedIndicators.whitenedMetric (μ (D ω)) s t ≤ 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K <
        |indicatorProcess (μ (D ω)) (Z ω) s-indicatorProcess (μ (D ω)) (Z ω) t|} ≤
          ENNReal.ofReal (60/(2:ℝ)^K) := by
  intro Z
  have : IsProbabilityMeasure (P.map D) :=
    (Measure.isProbabilityMeasure_map_iff hmD.aemeasurable).mpr inferInstance
  have h := RandomLMMWhitening.random_design_whitened_modulus (P.map D) (condDistrib R D P)
    G Λ σ μ Prod.snd hG hΛ hσ hμ measurable_snd hmodel K
  dsimp only at h
  rw [compProd_map_condDistrib hmD.aemeasurable hmR.aemeasurable] at h
  have hz := RandomLMMWhitening.whitened_marks_measurable G Λ σ
    (Prod.snd : E × (Fin n → ℝ) → Fin n → ℝ) hG hΛ hσ measurable_snd
  rw [Measure.map_apply (hmD.prodMk hmR)
    (RandomLMMWhitening.random_whitened_modulus_measurable (fun p : E × (Fin n → ℝ) ↦ μ p.1) _
      (hμ.comp measurable_fst) hz _ _)] at h
  exact h

end LMMOriginalSpace
end ResidualProcesses
