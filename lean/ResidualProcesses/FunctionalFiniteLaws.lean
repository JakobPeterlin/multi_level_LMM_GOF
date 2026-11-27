import ResidualProcesses.BoundedProcesses
import ResidualProcesses.OuterWeakConvergence

/-! Identification of all finite marginals of an outer weak limit.
Measurable coordinates of the original processes suffice; their full
bounded-path maps need not be measurable. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace FunctionalFiniteLaws

open BoundedProcesses

theorem finite_evaluation_continuous {I J : Type*} (r : J → I) :
    Continuous (fun z : BoundedPath I ↦ fun j ↦ z (r j)) :=
  continuous_pi (fun j ↦ (lp.evalCLM ℝ (fun _ : I ↦ ℝ) ∞ (r j)).continuous)

theorem finite_distribution_of_outer_limit
    {I J Ω Ω' : Type*} [Fintype J] [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ω') [IsProbabilityMeasure ν]
    (X : ℕ → Ω → BoundedPath I) (Z : Ω' → BoundedPath I)
    (hX : ∀ n t, Measurable (fun ω ↦ X n ω t)) (hZ : Measurable Z)
    (hlim : ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
      Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean (μ n) (X n) f) atTop
        (𝓝 (∫ ω, f (Z ω) ∂ν))) (r : J → I) :
    TendstoInDistribution (fun n ω j ↦ X n ω (r j)) atTop
      (fun ω j ↦ Z ω (r j)) μ ν := by
  apply (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ (Measurable.of_eval (fun j ↦ hX n (r j))).aemeasurable)
    ((finite_evaluation_continuous r).measurable.comp hZ).aemeasurable).mpr
  intro f
  let g := f.compContinuous ⟨_,finite_evaluation_continuous r⟩
  have hg (n : ℕ) : Measurable (fun ω ↦ g (X n ω)) :=
    f.continuous.measurable.comp (Measurable.of_eval (fun j ↦ hX n (r j)))
  have h := hlim g
  simp_rw [OuterWeakConvergence.bounded_upper_mean_eq_integral (μ _) (X _) g (hg _)] at h
  exact h

/-- A previously established finite-dimensional limit identifies the
constructed functional candidate by uniqueness of weak limits. -/
theorem finite_law_of_outer_limit
    {I J Ω Ω' : Type*} [Fintype J] [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ω') [IsProbabilityMeasure ν]
    (X : ℕ → Ω → BoundedPath I) (Z : Ω' → BoundedPath I)
    (hX : ∀ n t, Measurable (fun ω ↦ X n ω t)) (hZ : Measurable Z)
    (hlim : ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
      Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean (μ n) (X n) f) atTop
        (𝓝 (∫ ω, f (Z ω) ∂ν))) (r : J → I)
    (m : Measure (J → ℝ)) [IsProbabilityMeasure m]
    (hfinite : TendstoInDistribution (fun n ω j ↦ X n ω (r j)) atTop id μ m) :
    HasLaw (fun ω j ↦ Z ω (r j)) m ν := by
  refine ⟨((finite_evaluation_continuous r).measurable.comp hZ).aemeasurable,?_⟩
  have h := tendstoInDistribution_unique _
    (finite_distribution_of_outer_limit μ ν X Z hX hZ hlim r) hfinite
  simpa only [Measure.map_id] using h

end FunctionalFiniteLaws
end ResidualProcesses
