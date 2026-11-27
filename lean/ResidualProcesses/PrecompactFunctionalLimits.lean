import ResidualProcesses.ConstructedFunctionalLimits
import ResidualProcesses.ReindexedLaws
import ResidualProcesses.FunctionalFiniteLaws
import Mathlib.Topology.MetricSpace.Completion

/-! The full finite-law/equicontinuity criterion on a totally bounded
semimetric index set. Completion supplies the compact space; the limiting
bounded path, its measurability and tightness are constructed in the proof. -/

open MeasureTheory ProbabilityTheory Filter Topology UniformSpace
open scoped ENNReal

namespace ResidualProcesses
namespace PrecompactFunctionalLimits

open BoundedProcesses ContinuousPaths

theorem compact_completion {I : Type*} [PseudoMetricSpace I]
    (htot : TotallyBounded (Set.univ : Set I)) : CompactSpace (Completion I) := by
  have hi : TotallyBounded (Set.range ((↑) : I → Completion I)) := by
    simpa only [Set.image_univ] using htot.image Completion.coe_isometry.uniformContinuous
  have hc := hi.closure
  rw [Completion.denseRange_coe.closure_range] at hc
  exact ⟨hc.isCompact_of_isClosed isClosed_univ⟩

theorem dense_completion_sequence {I : Type*} [PseudoMetricSpace I] [Nonempty I]
    (htot : TotallyBounded (Set.univ : Set I)) :
    ∃ q : ℕ → I, DenseRange (fun n ↦ (q n : Completion I)) := by
  let : TopologicalSpace.SeparableSpace I := TopologicalSpace.isSeparable_univ_iff.mp htot.isSeparable
  obtain ⟨q,hq⟩ := TopologicalSpace.exists_dense_seq I
  exact ⟨q,Completion.denseRange_coe.comp hq (Completion.continuous_coe I)⟩

theorem reindexed_finite_limit
    {I Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ℕ → Ω → I → ℝ)
    (m : (S : Finset I) → Measure (S → ℝ)) [∀ S, IsProbabilityMeasure (m S)]
    (hfinite : ∀ S : Finset I, TendstoInDistribution
      (fun n ω (i : S) ↦ X n ω i.val) atTop id μ (m S))
    (q : ℕ → I) (J : Finset ℕ) :
    TendstoInDistribution (fun n ω (i : J) ↦ X n ω (q i.val)) atTop id μ
      (ReindexedLaws.family q m J) := by
  classical
  have hc : Continuous (ReindexedLaws.coordinates q J) :=
    continuous_pi (fun i ↦ continuous_apply _)
  have h := (hfinite (J.image q)).continuous_comp hc
  refine ⟨h.forall_aemeasurable,aemeasurable_id,?_⟩
  have heq (n : ℕ) : ReindexedLaws.coordinates q J ∘
      (fun ω (i : J.image q) ↦ X n ω i.val) = (fun ω (i : J) ↦ X n ω (q i.val)) := rfl
  have ht := h.tendsto
  simp only [heq,Function.comp_id] at ht
  simpa only [ReindexedLaws.family,Measure.map_id] using ht

/-- Full outer weak convergence to a measurable tight random bounded
path with uniformly continuous sample paths. This proves the general
global tightness criterion rather than assuming its limiting process. -/
theorem exists_precompact_functional_limit
    {I Ω : Type*} [PseudoMetricSpace I] [Nonempty I] [MeasurableSpace Ω]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    (htot : TotallyBounded (Set.univ : Set I))
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ℕ → Ω → BoundedPath I) (hX : ∀ n t, Measurable (fun ω ↦ X n ω t))
    (m : (S : Finset I) → Measure (S → ℝ)) [∀ S, IsProbabilityMeasure (m S)]
    (hm : IsProjectiveMeasureFamily (α := fun _ : I ↦ ℝ) m)
    (hfinite : ∀ S : Finset I, TendstoInDistribution
      (fun n ω (i : S) ↦ X n ω i.val) atTop id μ (m S))
    (hmod : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, μ n {ω | ∃ s t, dist s t ≤ δ ∧ ε < |X n ω s-X n ω t|} <
        ENNReal.ofReal η) :
    ∃ (Q : Measure (ℕ → ℝ)) (Z : (ℕ → ℝ) → BoundedPath I) (hQ : IsProbabilityMeasure Q),
      letI := hQ
      Measurable Z ∧ IsTightMeasureSet {Q.map Z} ∧
      (∀ ω, UniformContinuous (fun t ↦ Z ω t)) ∧
      (∀ S : Finset I, HasLaw (fun ω (i : S) ↦ Z ω i.val) (m S) Q) ∧
      ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
        Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean (μ n) (X n) f) atTop
          (𝓝 (∫ ω, f (Z ω) ∂Q)) := by
  let : CompactSpace (Completion I) := compact_completion htot
  obtain ⟨q,hq⟩ := dense_completion_sequence htot
  have heq (s t : I) : dist (s : Completion I) t = dist s t := Completion.dist_eq s t
  obtain ⟨Q,Y,hQ,hY,hproj,heval,hmY,htight,hlim⟩ :=
    ConstructedFunctionalLimits.exists_tight_functional_limit μ
      ((↑) : I → Completion I) q hq X hX (ReindexedLaws.family q m)
      (ReindexedLaws.family_projective q m hm)
      (fun J ↦ reindexed_finite_limit μ (fun n ω t ↦ X n ω t) m hfinite q J)
      (by simpa only [heq] using hmod)
  let := hQ
  refine ⟨Q,(fun ω ↦ indexedPath ((↑) : I → Completion I) (Y ω)),hQ,hmY,htight,?_,?_,hlim⟩
  · intro ω
    exact (CompactSpace.uniformContinuous_of_continuous (Y ω).continuous).comp
      Completion.coe_isometry.uniformContinuous
  · intro S
    exact FunctionalFiniteLaws.finite_law_of_outer_limit μ Q X _ hX hmY hlim
      (fun i : S ↦ i.val) (m S) (hfinite S)

end PrecompactFunctionalLimits
end ResidualProcesses
