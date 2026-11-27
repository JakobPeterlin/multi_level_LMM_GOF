import ResidualProcesses.LMMIndicatorOracle
import ResidualProcesses.LMMWhitening

/-! The F-oracle's indicator bound follows from the derived joint
standard-normal law of its actual inverse-square-root residual vector. -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped BigOperators Real

namespace ResidualProcesses
namespace LMMWhitenedIndicators

open LMMIndicatorOracle LMMConditionalLaw LMMOracle LMMWhitening GaussianMatrixTransforms GaussianLinear

noncomputable def whitenedMetric {n : ℕ} (u : Fin n → ℝ) (s t : ℝ) : ℝ :=
  dist (projectedCoefficient u (ContinuousLinearMap.id ℝ _) s)
    (projectedCoefficient u (ContinuousLinearMap.id ℝ _) t)

theorem identity_indicator_process {n : ℕ} (u x : Fin n → ℝ) (t : ℝ) :
    linearProcess (projectedCoefficient u (ContinuousLinearMap.id ℝ _))
      (fun i (z : Fin n → ℝ) ↦ z i) t x = indicatorProcess u x t := by
  simp only [linearProcess,projectedCoefficient,ContinuousLinearMap.id_apply,
    PiLp.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  rfl

theorem whitened_modulus_measurable {n : ℕ} (u : Fin n → ℝ) (r b : ℝ) :
    MeasurableSet {z : Fin n → ℝ | ∃ s t : ℝ, whitenedMetric u s t ≤ r ∧
      b < |indicatorProcess u z s-indicatorProcess u z t|} := by
  have h := ConditionalIndicators.indicator_modulus_measurable
    (fun _ : Unit ↦ u) (fun _ ↦ measurable_const)
    (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) measurable_const
    (fun i (p : Unit × (Fin n → ℝ)) ↦ p.2 i)
    (fun i ↦ (measurable_pi_apply i).comp measurable_snd) r b
  have hp : Measurable (fun z : Fin n → ℝ ↦ ((),z)) := measurable_const.prodMk measurable_id
  convert h.preimage hp using 1
  ext z
  simp only [Set.mem_preimage,Set.mem_ofPred_eq]
  change (∃ s t : ℝ, whitenedMetric u s t ≤ r ∧
    b < |indicatorProcess u z s-indicatorProcess u z t|) ↔
    (∃ s t : ℝ, whitenedMetric u s t ≤ r ∧ b <
      |linearProcess (projectedCoefficient u (ContinuousLinearMap.id ℝ _))
        (fun i (x : Fin n → ℝ) ↦ x i) s z-
       linearProcess (projectedCoefficient u (ContinuousLinearMap.id ℝ _))
        (fun i (x : Fin n → ℝ) ↦ x i) t z|)
  simp only [identity_indicator_process]

theorem original_whitened_modulus
    {n : ℕ} {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (R : Ω → Fin n → ℝ) (hmR : Measurable R) (hR : HasGaussianLaw R P)
    (hmean : ∀ i, (∫ ω, R ω i ∂P) = 0)
    (G : Matrix (Fin n) κ ℝ) (Λ : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef)
    (σ : ℝ) (hσ : σ ≠ 0) (μ : Fin n → ℝ)
    (hcov : covarianceMatrix R P = σ^2 • relativeCovariance G Λ) (K : ℕ) :
    P {ω | ∃ s t : ℝ, whitenedMetric μ s t ≤ 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K <
        |indicatorProcess μ ((σ⁻¹ • whitening G Λ) *ᵥ R ω) s-
          indicatorProcess μ ((σ⁻¹ • whitening G Λ) *ᵥ R ω) t|} ≤
      ENNReal.ofReal (60/(2:ℝ)^K) := by
  let P' : Measure (Fin n → ℝ) := Measure.pi (fun _ ↦ gaussianReal 0 1)
  let ξ : Fin n → (Fin n → ℝ) → ℝ := fun i z ↦ z i
  have hmξ : ∀ i, Measurable (ξ i) := fun i ↦ measurable_pi_apply i
  have hiξ : iIndepFun ξ P' := iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P' :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).hasLaw
  have hLaw := whitened_standard_normal_law R hmR hR hmean G Λ hΛ σ hσ hcov ξ hmξ hiξ hξ
  have heq := hLaw.measure_mem_eq
    (whitened_modulus_measurable μ (1/(2:ℝ)^K) ((96*(K:ℝ)+160)/(2:ℝ)^K))
  simp only [Set.preimage_ofPred_eq] at heq
  rw [heq]
  have hbound := projected_indicator_modulus μ (ContinuousLinearMap.id ℝ _)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) ξ hiξ hξ K
  simpa only [ξ,identity_indicator_process,whitenedMetric] using hbound

end LMMWhitenedIndicators
end ResidualProcesses
