import ResidualProcesses.SmoothMatrices
import ResidualProcesses.ConditionalEventBounds

/-! The smooth Gaussian modulus for the original BLUP ordering and marks,
including arbitrary measurable random designs and covariance rank changes.
The conditional representation is derived from the Gaussian mixed model. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped Real ENNReal

namespace ResidualProcesses
namespace SmoothOriginalModulus

open SmoothWeights SmoothMatrices LMMOracle RandomLMMOracle GeneralProjection
open RandomLMMKernels GaussianMatrixTransforms

theorem original_smooth_modulus
    {Ω E κ : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype κ] [DecidableEq κ]
    {n : ℕ} (w : Weight) (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Ω → E) (R : Ω → Fin n → ℝ) (hmD : Measurable D) (hmR : Measurable R)
    (G : E → Matrix (Fin n) κ ℝ) (Λ ΛS : E → Matrix κ κ ℝ)
    (σ : E → ℝ) (μ : E → Fin n → ℝ)
    (hG : Measurable G) (hΛ : Measurable Λ) (hΛS : Measurable ΛS)
    (hσ : Measurable σ) (hμ : Measurable μ)
    (hmodel : ∀ᵐ e ∂P.map D, (Λ e).PosSemidef ∧ (ΛS e).transpose = ΛS e ∧ σ e ≠ 0 ∧
      HasGaussianLaw id (condDistrib R D P e) ∧
      (∀ i, (∫ r : Fin n → ℝ, r i ∂condDistrib R D P e) = 0) ∧
      covarianceMatrix id (condDistrib R D P e) = (σ e)^2 • relativeCovariance (G e) (Λ e))
    (K : ℕ) :
    let U := fun ω ↦ μ (D ω)+predictor (G (D ω)) (Λ (D ω)) (ΛS (D ω)) *ᵥ R ω
    let Z := fun ω ↦ ((σ (D ω))⁻¹ • residualMatrix (G (D ω))) *ᵥ R ω
    P {ω | ∃ s t, canonicalMetric w (G (D ω)) (U ω) s t < 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K < |process w (U ω) (Z ω) s-process w (U ω) (Z ω) t|} ≤
        ENNReal.ofReal (60/(2:ℝ)^K) := by
  intro U Z
  have hu : Measurable U :=
    (ordering_measurable G Λ ΛS μ Prod.snd hG hΛ hΛS hμ measurable_snd).comp (hmD.prodMk hmR)
  have hz : Measurable Z :=
    (marks_measurable G σ Prod.snd hG hσ measurable_snd).comp (hmD.prodMk hmR)
  let A : Set ((E × (Fin n → ℝ)) × (Fin n → ℝ)) :=
    {p | ∃ s t, canonicalMetric w (G p.1.1) p.1.2 s t < 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K < |process w p.1.2 p.2 s-process w p.1.2 p.2 t|}
  have hmA : MeasurableSet A := modulus_measurable
    (Ω := (E × (Fin n → ℝ)) × (Fin n → ℝ)) w (fun p ↦ G p.1.1)
    (fun p ↦ p.1.2) Prod.snd (hG.comp (measurable_fst.comp measurable_fst))
    (measurable_snd.comp measurable_fst) measurable_snd
    (1/(2:ℝ)^K) ((96*(K:ℝ)+160)/(2:ℝ)^K)
  apply ConditionalEventBounds.original_event_bound P (fun ω ↦ (D ω,U ω)) Z
    (hmD.prodMk hu) hz ((normalMarkKernel G hG).prodMkRight (Fin n → ℝ))
    (LMMOriginalSpace.original_sample_conditional_kernel P D R hmD hmR G Λ ΛS σ μ
      hG hΛ hΛS hσ hμ hmodel) A hmA _
  apply Eventually.of_forall
  intro e
  rw [Kernel.prodMkRight_apply]
  exact normal_mark_modulus w G hG e.1 e.2 K

end SmoothOriginalModulus
end ResidualProcesses
