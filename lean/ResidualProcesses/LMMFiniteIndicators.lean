import ResidualProcesses.LMMFiniteLimits

/-! Indicator specialization of the general finite-dimensional oracle
limit, with the exact kernel n-inverse times h(s)-transpose Q h(t). -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Finset
open scoped Real MatrixOrder Matrix.Norms.L2Operator

namespace ResidualProcesses
namespace LMMFiniteIndicators

open LMMFiniteLaws LMMOracle LMMIndicatorOracle RandomLMMKernels GeneralProjection
open GaussianMatrixTransforms

noncomputable def indicatorWeights {n : ℕ} {τ : Type*}
    (u : Fin n → ℝ) (t : τ → ℝ) : Matrix τ (Fin n) ℝ :=
  fun j i ↦ (Real.sqrt (n:ℝ))⁻¹ * threshold (u i) (t j)

theorem indicator_weights_measurable {n : ℕ} {E τ : Type*} [MeasurableSpace E]
    (u : E → Fin n → ℝ) (hu : Measurable u) (t : τ → ℝ) :
    Measurable (fun e ↦ indicatorWeights (u e) t) := by
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro i
  exact (ConditionalIndicators.random_threshold_measurable _ _
    ((measurable_pi_apply i).comp hu) measurable_const).const_mul _

theorem indicator_vector_eq {n : ℕ} {τ : Type*}
    (u z : Fin n → ℝ) (t : τ → ℝ) :
    indicatorWeights u t *ᵥ z = fun j ↦ indicatorProcess u z (t j) := by
  ext j
  simp only [indicatorWeights,indicatorProcess,Matrix.mulVec,dotProduct,
    mul_assoc,← Finset.mul_sum]

/-- This is exactly the empirical covariance kernel in the manuscript,
including tied thresholds and singular residual projections. -/
theorem indicator_covariance_entry {n : ℕ} {κ τ : Type*}
    [Fintype κ] [DecidableEq κ] (G : Matrix (Fin n) κ ℝ)
    (u : Fin n → ℝ) (t : τ → ℝ) (j k : τ) :
    weightedCovariance G (indicatorWeights u t) j k =
      ((fun i ↦ threshold (u i) (t j)) ⬝ᵥ
        (residualMatrix G *ᵥ (fun i ↦ threshold (u i) (t k))))/(n:ℝ) := by
  rw [weighted_covariance_eq]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,indicatorWeights,
    Matrix.mulVec,dotProduct,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro l hl
  have hn : (Real.sqrt (n:ℝ))⁻¹*(Real.sqrt (n:ℝ))⁻¹ = (n:ℝ)⁻¹ := by
    rw [← _root_.mul_inv_rev,Real.mul_self_sqrt (Nat.cast_nonneg n)]
  calc
    _ = ((Real.sqrt (n:ℝ))⁻¹*(Real.sqrt (n:ℝ))⁻¹)*
      (threshold (u i) (t j)*residualMatrix G i l*threshold (u l) (t k)) := by ring
    _ = _ := by rw [hn]; ring

/-- O2 implies the original indicator oracle's finite-dimensional
mixed-Gaussian limit. No conditional Gaussian output law is assumed. -/
theorem original_indicator_limit
    {Ω τ : Type*} [MeasurableSpace Ω] [Fintype τ] [DecidableEq τ]
    {E : ℕ → Type*} [∀ m, MeasurableSpace (E m)] (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (R : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (hmD : ∀ m, Measurable (D m)) (hmR : ∀ m, Measurable (R m))
    (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Λ ΛS : (m : ℕ) → E m → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σ : (m : ℕ) → E m → ℝ) (μ : (m : ℕ) → E m → Fin (N m) → ℝ)
    (hG : ∀ m, Measurable (G m)) (hΛ : ∀ m, Measurable (Λ m))
    (hΛS : ∀ m, Measurable (ΛS m)) (hσ : ∀ m, Measurable (σ m))
    (hμ : ∀ m, Measurable (μ m))
    (hmodel : ∀ m, ∀ᵐ e ∂P.map (D m), (Λ m e).PosSemidef ∧
      (ΛS m e).transpose = ΛS m e ∧ σ m e ≠ 0 ∧
      HasGaussianLaw id (condDistrib (R m) (D m) P e) ∧
      (∀ i, (∫ r : Fin (N m) → ℝ, r i ∂condDistrib (R m) (D m) P e) = 0) ∧
      covarianceMatrix id (condDistrib (R m) (D m) P e) =
        (σ m e)^2 • relativeCovariance (G m e) (Λ m e))
    (t : τ → ℝ) (S₀ : Ω → Matrix τ τ ℝ) (hmS₀ : Measurable S₀)
    (hpos₀ : ∀ᵐ ω ∂P, (S₀ ω).PosSemidef) :
    let U := fun m ω ↦ μ m (D m ω)+predictor (G m (D m ω)) (Λ m (D m ω))
      (ΛS m (D m ω)) *ᵥ R m ω
    let Z := fun m ω ↦ ((σ m (D m ω))⁻¹ • residualMatrix (G m (D m ω))) *ᵥ R m ω
    TendstoInMeasure P
      (fun m ω ↦ weightedCovariance (G m (D m ω)) (indicatorWeights (U m ω) t))
      atTop S₀ →
    TendstoInDistribution (fun m ω j ↦ indicatorProcess (U m ω) (Z m ω) (t j)) atTop
      (fun p : Ω × (τ → ℝ) ↦ CFC.sqrt (S₀ p.1) *ᵥ p.2)
      (fun _ ↦ P) (P.prod (standardNormalLaw τ)) := by
  intro U Z hc
  have h := LMMFiniteLimits.original_weighted_limit N J P D R hmD hmR G Λ ΛS σ μ
    hG hΛ hΛS hσ hμ hmodel (fun _ e ↦ indicatorWeights e.2 t)
    (fun _ ↦ indicator_weights_measurable Prod.snd measurable_snd t) S₀ hmS₀ hpos₀ hc
  simpa only [indicator_vector_eq] using h

end LMMFiniteIndicators
end ResidualProcesses
