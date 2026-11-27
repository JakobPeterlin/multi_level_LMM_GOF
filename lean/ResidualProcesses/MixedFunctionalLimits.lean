import ResidualProcesses.PrecompactFunctionalLimits
import ResidualProcesses.MixedGaussianConstruction

/-! Constructed full mixed-Gaussian limits from finite covariance
convergence and asymptotic equicontinuity in a totally bounded semimetric.
There is no candidate-process or candidate-tightness premise. -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace ResidualProcesses
namespace MixedFunctionalLimits

open BoundedProcesses MixedGaussianConstruction RandomLMMKernels

theorem finite_limit_to_mixture
    {I E Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace E] [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (X : ℕ → Ω → I → ℝ) (S : E → Matrix I I ℝ) (hS : Measurable S)
    (hlim : TendstoInDistribution X atTop
      (fun p : E × (I → ℝ) ↦ CFC.sqrt (S p.1) *ᵥ p.2)
      μ (ν.prod (standardNormalLaw I))) :
    TendstoInDistribution X atTop id μ (FiniteGaussianLaws.centeredKernel S hS ∘ₘ ν) := by
  refine ⟨hlim.forall_aemeasurable,aemeasurable_id,?_⟩
  have heq : FiniteGaussianLaws.centeredKernel S hS ∘ₘ ν =
      (ν.prod (standardNormalLaw I)).map (fun p ↦ CFC.sqrt (S p.1) *ᵥ p.2) := by
    rw [← Measure.snd_compProd]
    change (ν ⊗ₘ FiniteGaussianLaws.centeredKernel S hS).map Prod.snd = _
    rw [FiniteGaussianLaws.centeredKernel,MixedGaussianLimits.parameter_map_marginal,
      Measure.compProd_const]
  simpa only [Measure.map_id,heq] using hlim.tendsto

/-- Finite covariance convergence supplies the finite laws. The global
equicontinuity criterion constructs the measurable tight limit, proves
uniform continuity of its paths, and identifies every finite marginal. -/
theorem exists_mixed_functional_limit
    {I Ω E : Type*} [PseudoMetricSpace I] [Nonempty I] [DecidableEq I]
    [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    (htot : TotallyBounded (Set.univ : Set I))
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (X : ℕ → Ω → BoundedPath I) (hX : ∀ n t, Measurable (fun ω ↦ X n ω t))
    (K : E → I → I → ℝ) (hK : ∀ s t, Measurable (fun e ↦ K e s t))
    (hpos : ∀ S : Finset I, ∀ᵐ e ∂ν, (finiteCovariance (K e) S).PosSemidef)
    (C : (S : Finset I) → ℕ → E → Matrix S S ℝ)
    (hC : ∀ S n, Measurable (C S n))
    (hposC : ∀ S n, ∀ᵐ e ∂ν, (C S n e).PosSemidef)
    (hconv : ∀ S, TendstoInMeasure ν (C S) atTop (fun e ↦ finiteCovariance (K e) S))
    (hLaw : ∀ (S : Finset I) n, (μ n).map (fun ω (i : S) ↦ X n ω i.val) =
      (ν.prod (standardNormalLaw S)).map (fun p ↦ CFC.sqrt (C S n p.1) *ᵥ p.2))
    (hmod : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, μ n {ω | ∃ s t, dist s t ≤ δ ∧ ε < |X n ω s-X n ω t|} <
        ENNReal.ofReal η) :
    ∃ (Q : Measure (ℕ → ℝ)) (Z : (ℕ → ℝ) → BoundedPath I) (hQ : IsProbabilityMeasure Q),
      letI := hQ
      Measurable Z ∧ IsTightMeasureSet {Q.map Z} ∧
      (∀ ω, UniformContinuous (fun t ↦ Z ω t)) ∧
      (∀ S : Finset I, HasLaw (fun ω (i : S) ↦ Z ω i.val) (mixedFamily ν K hK S) Q) ∧
      ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
        Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean (μ n) (X n) f) atTop
          (𝓝 (∫ ω, f (Z ω) ∂Q)) := by
  refine PrecompactFunctionalLimits.exists_precompact_functional_limit htot μ X hX
    (mixedFamily ν K hK) (mixed_family_projective ν K hK hpos) ?_ hmod
  intro S
  have hf := MixedGaussianLimits.distribution_limit_of_factor_laws μ
    (fun n ω (i : S) ↦ X n ω i.val)
    (fun n ↦ Measurable.of_eval (fun i ↦ hX n i.val)) ν (C S)
    (fun e ↦ finiteCovariance (K e) S) (hC S) (finite_covariance_measurable K hK S)
    (hposC S) (hpos S) (hconv S) (hLaw S)
  exact finite_limit_to_mixture μ ν _ _ (finite_covariance_measurable K hK S) hf

end MixedFunctionalLimits
end ResidualProcesses
