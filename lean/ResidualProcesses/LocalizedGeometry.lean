import ResidualProcesses.PrecompactFunctionalLimits
import Mathlib.Topology.Metrizable.Uniformity

/-! Countably many totally bounded comparison geometries can be combined
into one totally bounded geometry. This lets a localized modulus bound
use a different comparison metric at each probability tolerance. -/

open MeasureTheory ProbabilityTheory Filter Topology UniformSpace
open scoped ENNReal

namespace ResidualProcesses
namespace LocalizedGeometry

open BoundedProcesses

/-- Pull back a compatible metric on the compact product of completions.
Small distances in the resulting geometry control each chosen coordinate
geometry. No domination constants or common metric are assumed. -/
theorem exists_precompact_geometry
    {I : Type*} {T : ℕ → Type*} [∀ k, PseudoMetricSpace (T k)]
    (htot : ∀ k, TotallyBounded (Set.univ : Set (T k))) (j : ∀ k, I → T k) :
    ∃ d : PseudoMetricSpace I, letI := d
      TotallyBounded (Set.univ : Set I) ∧
      ∀ k (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ s t, dist s t ≤ δ → dist (j k s) (j k t) ≤ ε := by
  let C := fun k ↦ Completion (T k)
  let : ∀ k, CompactSpace (C k) := fun k ↦
    PrecompactFunctionalLimits.compact_completion (htot k)
  let P := (k : ℕ) → C k
  let : MetricSpace P := UniformSpace.metricSpace P
  let f : I → P := fun i k ↦ (j k i : Completion (T k))
  let d : PseudoMetricSpace I := PseudoMetricSpace.induced f inferInstance
  let := d
  have hf : Isometry f := PseudoMetricSpace.isometry_induced f
  refine ⟨d,?_,?_⟩
  · simpa only [Set.preimage_univ] using
      totallyBounded_preimage hf.isUniformInducing (isCompact_univ (X := P)).totallyBounded
  · intro k ε hε
    have hc : UniformContinuous (fun p : P ↦ p k) :=
      CompactSpace.uniformContinuous_of_continuous (continuous_apply k)
    obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff_le.mp hc ε hε
    refine ⟨δ,hδ,fun s t hst ↦ ?_⟩
    have h := hd (a := f s) (b := f t) (by simpa only [hf.dist_eq] using hst)
    change dist (j k s : Completion (T k)) (j k t : Completion (T k)) ≤ ε at h
    rwa [Completion.dist_eq] at h

/-- Local equicontinuity may use a different deterministic totally
bounded geometry at each error tolerance. A single suitable geometry
and a measurable tight functional limit are constructed from these data. -/
theorem exists_localized_functional_limit
    {I Ω : Type*} [Nonempty I] [MeasurableSpace Ω]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    {T : ℕ → Type*} [∀ k, PseudoMetricSpace (T k)]
    (htot : ∀ k, TotallyBounded (Set.univ : Set (T k))) (j : ∀ k, I → T k)
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ℕ → Ω → BoundedPath I) (hX : ∀ n t, Measurable (fun ω ↦ X n ω t))
    (m : (S : Finset I) → Measure (S → ℝ)) [∀ S, IsProbabilityMeasure (m S)]
    (hm : IsProjectiveMeasureFamily (α := fun _ : I ↦ ℝ) m)
    (hfinite : ∀ S : Finset I, TendstoInDistribution
      (fun n ω (i : S) ↦ X n ω i.val) atTop id μ (m S))
    (hmod : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ᶠ n in atTop, μ n {ω | ∃ s t, dist (j k s) (j k t) ≤ δ ∧
        ε < |X n ω s-X n ω t|} < ENNReal.ofReal η) :
    ∃ (Q : Measure (ℕ → ℝ)) (Z : (ℕ → ℝ) → BoundedPath I) (hQ : IsProbabilityMeasure Q),
      letI := hQ
      Measurable Z ∧ IsTightMeasureSet {Q.map Z} ∧
      (∀ S : Finset I, HasLaw (fun ω (i : S) ↦ Z ω i.val) (m S) Q) ∧
      ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
        Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean (μ n) (X n) f) atTop
          (𝓝 (∫ ω, f (Z ω) ∂Q)) := by
  obtain ⟨d,ht,hcontrol⟩ := exists_precompact_geometry htot j
  let := d
  have hmod' : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, μ n {ω | ∃ s t, dist s t ≤ δ ∧ ε < |X n ω s-X n ω t|} <
        ENNReal.ofReal η := by
    intro ε η hε hη
    obtain ⟨k,r,hr,hbound⟩ := hmod ε η hε hη
    obtain ⟨δ,hδ,hδr⟩ := hcontrol k r hr
    refine ⟨δ,hδ,hbound.mono (fun n hn ↦ ?_)⟩
    apply lt_of_le_of_lt (measure_mono ?_) hn
    rintro ω ⟨s,t,hst,hev⟩
    exact ⟨s,t,hδr s t hst,hev⟩
  obtain ⟨Q,Z,hQ,hZ,htight,huc,hlaws,hlim⟩ :=
    PrecompactFunctionalLimits.exists_precompact_functional_limit ht μ X hX m hm hfinite hmod'
  exact ⟨Q,Z,hQ,hZ,htight,hlaws,hlim⟩

end LocalizedGeometry
end ResidualProcesses
