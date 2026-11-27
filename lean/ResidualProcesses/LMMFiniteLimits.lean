import ResidualProcesses.LMMFiniteLaws

/-! The general original-space finite-dimensional oracle limit from
conditional Gaussian mixed-model sampling and covariance convergence
in probability. Observation and design dimensions may grow freely. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped Real MatrixOrder Matrix.Norms.L2Operator

namespace ResidualProcesses
namespace LMMFiniteLimits

open LMMFiniteLaws LMMOracle RandomLMMOracle RandomLMMKernels
open GaussianMatrixTransforms MatrixMeasurability GeneralProjection

/-- All Gaussian and law-factorization premises are discharged from the
original mixed-model assumptions. The sole asymptotic hypothesis is O2
for the finite covariance matrix. -/
theorem original_weighted_limit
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
    (A : (m : ℕ) → E m × (Fin (N m) → ℝ) → Matrix τ (Fin (N m)) ℝ)
    (hA : ∀ m, Measurable (A m))
    (S₀ : Ω → Matrix τ τ ℝ) (hmS₀ : Measurable S₀)
    (hpos₀ : ∀ᵐ ω ∂P, (S₀ ω).PosSemidef) :
    let U := fun m ω ↦ μ m (D m ω)+predictor (G m (D m ω)) (Λ m (D m ω))
      (ΛS m (D m ω)) *ᵥ R m ω
    let Z := fun m ω ↦ ((σ m (D m ω))⁻¹ • residualMatrix (G m (D m ω))) *ᵥ R m ω
    TendstoInMeasure P (fun m ω ↦ weightedCovariance (G m (D m ω)) (A m (D m ω,U m ω)))
      atTop S₀ →
    TendstoInDistribution (fun m ω ↦ A m (D m ω,U m ω) *ᵥ Z m ω) atTop
      (fun p : Ω × (τ → ℝ) ↦ CFC.sqrt (S₀ p.1) *ᵥ p.2)
      (fun _ ↦ P) (P.prod (standardNormalLaw τ)) := by
  intro U Z hc
  have hu (m : ℕ) : Measurable (U m) :=
    (ordering_measurable (G m) (Λ m) (ΛS m) (μ m) Prod.snd
      (hG m) (hΛ m) (hΛS m) (hμ m) measurable_snd).comp ((hmD m).prodMk (hmR m))
  have hz (m : ℕ) : Measurable (Z m) :=
    (marks_measurable (G m) (σ m) Prod.snd (hG m) (hσ m) measurable_snd).comp
      ((hmD m).prodMk (hmR m))
  refine MixedGaussianLimits.distribution_limit_of_factor_laws (fun _ ↦ P) _
    (fun m ↦ measurable_mulVec _ _ ((hA m).comp ((hmD m).prodMk (hu m))) (hz m))
    P _ S₀ ?_ hmS₀ ?_ hpos₀ hc ?_
  · intro m
    exact weighted_covariance_measurable _ _ ((hG m).comp (hmD m))
      ((hA m).comp ((hmD m).prodMk (hu m)))
  · intro m
    exact Eventually.of_forall (fun ω ↦ weighted_covariance_posSemidef _ _)
  · intro m
    exact original_weighted_factor_law P (D m) (R m) (hmD m) (hmR m)
      (G m) (Λ m) (ΛS m) (σ m) (μ m) (hG m) (hΛ m) (hΛS m) (hσ m) (hμ m)
      (hmodel m) (A m) (hA m)

end LMMFiniteLimits
end ResidualProcesses
