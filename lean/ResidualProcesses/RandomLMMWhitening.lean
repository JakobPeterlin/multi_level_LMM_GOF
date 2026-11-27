import ResidualProcesses.RandomLMMEquicontinuity
import ResidualProcesses.LMMWhitenedIndicators
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable

/-! Measurability of covariance square roots and whitening, with the
F-oracle bound integrated over arbitrary measurable random designs. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped Real MatrixOrder Matrix.Norms.L2Operator

namespace ResidualProcesses
namespace RandomLMMWhitening

open RandomLMMOracle LMMOracle LMMWhitening LMMIndicatorOracle LMMWhitenedIndicators
open GaussianMatrixTransforms MatrixMeasurability

theorem matrix_sqrt_measurable {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (CFC.sqrt : Matrix ι ι ℝ → Matrix ι ι ℝ) := CFC.measurable_sqrt

theorem whitening_measurable
    {E ι κ : Type*} [MeasurableSpace E] [Fintype ι] [Fintype κ] [DecidableEq ι]
    (G : E → Matrix ι κ ℝ) (Λ : E → Matrix κ κ ℝ)
    (hG : Measurable G) (hΛ : Measurable Λ) :
    Measurable (fun e ↦ whitening (G e) (Λ e)) :=
  measurable_inverse _ (matrix_sqrt_measurable.comp (relative_covariance_measurable G Λ hG hΛ))

noncomputable def whitenedMarks
    {E Ω ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (G : E → Matrix ι κ ℝ) (Λ : E → Matrix κ κ ℝ) (σ : E → ℝ)
    (R : E × Ω → ι → ℝ) (p : E × Ω) : ι → ℝ :=
  ((σ p.1)⁻¹ • whitening (G p.1) (Λ p.1)) *ᵥ R p

theorem whitened_marks_measurable
    {E Ω ι κ : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] [DecidableEq ι]
    (G : E → Matrix ι κ ℝ) (Λ : E → Matrix κ κ ℝ) (σ : E → ℝ)
    (R : E × Ω → ι → ℝ) (hG : Measurable G) (hΛ : Measurable Λ)
    (hσ : Measurable σ) (hR : Measurable R) : Measurable (whitenedMarks G Λ σ R) := by
  apply measurable_mulVec _ _ _ hR
  exact (hσ.comp measurable_fst).inv.smul
    ((whitening_measurable G Λ hG hΛ).comp measurable_fst)

theorem random_whitened_modulus_measurable {A : Type*} [MeasurableSpace A] {n : ℕ}
    (u z : A → Fin n → ℝ) (hu : Measurable u) (hz : Measurable z) (r b : ℝ) :
    MeasurableSet {a | ∃ s t : ℝ, whitenedMetric (u a) s t ≤ r ∧
      b < |indicatorProcess (u a) (z a) s-indicatorProcess (u a) (z a) t|} := by
  have h := random_modulus_measurable (fun _ : A ↦ (0 : Matrix (Fin n) (Fin 0) ℝ))
    u z measurable_const hu hz r b
  simpa only [canonicalMetric,GeneralProjection.residual_projection_zero,whitenedMetric] using h

theorem random_design_whitened_modulus
    {E Ω κ : Type*} [MeasurableSpace E] [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ] {n : ℕ}
    (ν : Measure E) [IsProbabilityMeasure ν] (η : Kernel E Ω) [IsMarkovKernel η]
    (G : E → Matrix (Fin n) κ ℝ) (Λ : E → Matrix κ κ ℝ)
    (σ : E → ℝ) (μ : E → Fin n → ℝ) (R : E × Ω → Fin n → ℝ)
    (hG : Measurable G) (hΛ : Measurable Λ) (hσ : Measurable σ)
    (hμ : Measurable μ) (hmR : Measurable R)
    (hmodel : ∀ᵐ e ∂ν, (Λ e).PosSemidef ∧ σ e ≠ 0 ∧
      HasGaussianLaw (fun ω ↦ R (e,ω)) (η e) ∧
      (∀ i, (∫ ω, R (e,ω) i ∂η e) = 0) ∧
      covarianceMatrix (fun ω ↦ R (e,ω)) (η e) = (σ e)^2 • relativeCovariance (G e) (Λ e))
    (K : ℕ) :
    let Z := whitenedMarks G Λ σ R
    (ν ⊗ₘ η) {p | ∃ s t : ℝ, whitenedMetric (μ p.1) s t ≤ 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K <
        |indicatorProcess (μ p.1) (Z p) s-indicatorProcess (μ p.1) (Z p) t|} ≤
          ENNReal.ofReal (60/(2:ℝ)^K) := by
  intro Z
  have hmZ := whitened_marks_measurable G Λ σ R hG hΛ hσ hmR
  rw [Measure.compProd_apply (random_whitened_modulus_measurable (fun p : E × Ω ↦ μ p.1)
    Z (hμ.comp measurable_fst) hmZ _ _)]
  calc
    _ ≤ ∫⁻ _e, ENNReal.ofReal (60/(2:ℝ)^K) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hmodel] with e he
      obtain ⟨hΛe,hσe,hRe,hmeane,hcove⟩ := he
      exact original_whitened_modulus (fun ω ↦ R (e,ω))
        (hmR.comp (measurable_const.prodMk measurable_id)) hRe hmeane
        (G e) (Λ e) hΛe (σ e) hσe (μ e) hcove K
    _ = _ := by simp

theorem original_whitened_array_equicontinuity
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : ℕ → Measure E) [∀ m, IsProbabilityMeasure (ν m)]
    (η : ℕ → Kernel E Ω) [∀ m, IsMarkovKernel (η m)] (N J : ℕ → ℕ)
    (G : ∀ m, E → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Λ : ∀ m, E → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σ : ℕ → E → ℝ) (μ : ∀ m, E → Fin (N m) → ℝ)
    (R : ∀ m, E × Ω → Fin (N m) → ℝ)
    (hG : ∀ m, Measurable (G m)) (hΛ : ∀ m, Measurable (Λ m))
    (hσ : ∀ m, Measurable (σ m)) (hμ : ∀ m, Measurable (μ m)) (hmR : ∀ m, Measurable (R m))
    (hmodel : ∀ m, ∀ᵐ e ∂ν m, (Λ m e).PosSemidef ∧ σ m e ≠ 0 ∧
      HasGaussianLaw (fun ω ↦ R m (e,ω)) (η m e) ∧
      (∀ i, (∫ ω, R m (e,ω) i ∂η m e) = 0) ∧
      covarianceMatrix (fun ω ↦ R m (e,ω)) (η m e) =
        (σ m e)^2 • relativeCovariance (G m e) (Λ m e))
    (d : ℝ → ℝ → ℝ) (hd : ∀ s t, 0 ≤ d s t) (ζ : ℕ → E × Ω → ℝ)
    (hcmp : ∀ m p s t, (whitenedMetric (μ m p.1) s t)^2 ≤ (d s t)^2+ζ m p)
    (hζ : ∀ r : ℝ, 0 < r → Tendsto (fun m ↦ (ν m ⊗ₘ η m) {p | r < ζ m p}) atTop (𝓝 0))
    {ε δ₀ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ₀) :
    let Z := fun m ↦ whitenedMarks (G m) (Λ m) (σ m) (R m)
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in atTop,
      (ν m ⊗ₘ η m) {p | ∃ s t : ℝ, d s t ≤ δ ∧
        ε < |indicatorProcess (μ m p.1) (Z m p) s-indicatorProcess (μ m p.1) (Z m p) t|} <
          ENNReal.ofReal δ₀ := by
  intro Z
  exact RandomLMMEquicontinuity.array_equicontinuity_of_modulus (fun m ↦ ν m ⊗ₘ η m)
    (fun m p ↦ whitenedMetric (μ m p.1))
    (fun m t p ↦ indicatorProcess (μ m p.1) (Z m p) t)
    (fun m K ↦ random_design_whitened_modulus (ν m) (η m) (G m) (Λ m) (σ m) (μ m) (R m)
      (hG m) (hΛ m) (hσ m) (hμ m) (hmR m) (hmodel m) K)
    d hd ζ (fun m ↦ Eventually.of_forall (hcmp m)) hζ hε hδ₀

end RandomLMMWhitening
end ResidualProcesses
