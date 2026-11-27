import ResidualProcesses.GaussianRegularity
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Topology.Sequences
import Mathlib.Topology.ContinuousMap.Compact

/-! Measurable continuous versions built from countable dense coordinates.
The null exceptional set is replaced by a measurable null superset, so
the resulting random element is genuinely measurable, even when the
original sample-path regularity event was only known in outer measure. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace ContinuousVersion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The dense-coordinate construction also works for an enumeration,
which may repeat points. The source uniformity is induced by the index
map; uniform continuity therefore enforces agreement at repeated points. -/
theorem exists_continuous_version_of_denseRange
    {D T : Type*} [UniformSpace D] [MetricSpace T]
    [SecondCountableTopology T] [LocallyCompactSpace T]
    (q : D → T) (hq : IsUniformInducing q) (hd : DenseRange q)
    (X : D → Ω → ℝ) (hm : ∀ t, Measurable (X t))
    (huc : ∀ᵐ ω ∂P, UniformContinuous (fun t ↦ X t ω)) :
    ∃ Y : Ω → C(T,ℝ), Measurable Y ∧
      (∀ᵐ ω ∂P, ∀ t : D, Y ω (q t) = X t ω) := by
  classical
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp huc)
  have hgood (ω : Ω) (hω : ω ∉ N) : UniformContinuous (fun t ↦ X t ω) := by
    by_contra h
    exact hω (hN h)
  let Y : Ω → C(T,ℝ) := fun ω ↦ if h : ω ∈ N then 0 else
    ⟨(hq.isDenseInducing hd).extend (fun t ↦ X t ω),
      (uniformContinuous_uniformly_extend hq hd (hgood ω h)).continuous⟩
  have heval (t : D) (ω : Ω) : Y ω (q t) = if ω ∈ N then 0 else X t ω := by
    by_cases hω : ω ∈ N
    · simp [Y,hω]
    · simp [Y,hω,uniformly_extend_of_ind hq hd (hgood ω hω)]
  have hmdense (t : D) : Measurable (fun ω ↦ Y ω (q t)) := by
    simp_rw [heval]
    exact Measurable.ite hNm measurable_const (hm t)
  refine ⟨Y,ContinuousMap.measurable_iff_eval.mpr ?_,?_⟩
  · intro t
    obtain ⟨u,hu,hut⟩ := mem_closure_iff_seq_limit.mp (hd t)
    choose v hv using hu
    have hmseq (n : ℕ) : Measurable (fun ω ↦ Y ω (u n)) := by
      rw [← hv n]
      exact hmdense (v n)
    apply measurable_of_tendsto_metrizable hmseq
    exact tendsto_pi_nhds.mpr (fun ω ↦ (Y ω).continuous.continuousAt.tendsto.comp hut)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN0] with ω hω
    intro t
    simp only [heval,ite_eq_right hω]

/-- Extend uniformly continuous sample paths on a dense set and set the
exceptional paths to zero. Measurability of the resulting continuous-map
valued random variable follows by taking measurable coordinate limits. -/
theorem exists_measurable_continuous_version
    {T : Type*} [MetricSpace T] [SecondCountableTopology T] [LocallyCompactSpace T]
    {s : Set T} (hs : Dense s) (X : s → Ω → ℝ)
    (hm : ∀ t, Measurable (X t))
    (huc : ∀ᵐ ω ∂P, UniformContinuous (fun t ↦ X t ω)) :
    ∃ Y : Ω → C(T,ℝ), Measurable Y ∧
      (∀ᵐ ω ∂P, ∀ t : s, Y ω t.val = X t ω) := by
  classical
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp huc)
  have hgood (ω : Ω) (hω : ω ∉ N) : UniformContinuous (fun t ↦ X t ω) := by
    by_contra h
    exact hω (hN h)
  let Y : Ω → C(T,ℝ) := fun ω ↦ if h : ω ∈ N then 0 else
    ⟨hs.extend (fun t ↦ X t ω),(hs.uniformContinuous_extend (hgood ω h)).continuous⟩
  have heval (t : s) (ω : Ω) : Y ω t.val = if ω ∈ N then 0 else X t ω := by
    by_cases hω : ω ∈ N
    · simp [Y,hω]
    · simp [Y,hω,hs.extend_of_ind (hgood ω hω)]
  have hmdense (t : s) : Measurable (fun ω ↦ Y ω t.val) := by
    simp_rw [heval]
    exact Measurable.ite hNm measurable_const (hm t)
  refine ⟨Y,ContinuousMap.measurable_iff_eval.mpr ?_,?_⟩
  · intro t
    obtain ⟨q,hq,hqt⟩ := mem_closure_iff_seq_limit.mp (hs t)
    apply measurable_of_tendsto_metrizable
      (fun n ↦ hmdense ⟨q n,hq n⟩)
    exact tendsto_pi_nhds.mpr (fun ω ↦ (Y ω).continuous.continuousAt.tendsto.comp hqt)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN0] with ω hω
    intro t
    simp only [heval,ite_eq_right hω]

/-- On a compact metric index space, the constructed continuous path law
is tight in the supremum norm. This follows from the complete separable
continuous-function space, not a tightness assumption on the process. -/
theorem continuous_law_tight [IsFiniteMeasure P]
    {T : Type*} [MetricSpace T] [CompactSpace T] [SecondCountableTopology T]
    (Y : Ω → C(T,ℝ)) : IsTightMeasureSet {P.map Y} := by
  exact isTightMeasureSet_singleton

/-- A uniformly controlled covariance semimetric transfers the Gaussian
path modulus to the topology of the index space. The control is purely
deterministic; for Brownian time it is `ρ(s,t)=sqrt(dist(s,t))`. -/
theorem gaussian_ae_uniformContinuous [IsProbabilityMeasure P]
    {T : Type*} [PseudoMetricSpace T] [Countable T]
    (F : T → ℝ) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1)
    (ρ : T → T → ℝ)
    (hρ0 : ∀ s t, 0 ≤ ρ s t) (hρsym : ∀ s t, ρ s t = ρ t s)
    (hρtri : ∀ s t u, ρ s u ≤ ρ s t+ρ t u)
    (hdom : ∀ s t, (ρ s t)^2 ≤ |F s-F t|)
    (hcontrol : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ s t, dist s t < δ → ρ s t ≤ ε)
    (X : T → Ω → ℝ)
    (hX : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω-X t ω)
      (Real.toNNReal ((ρ s t)^2)) P) :
    ∀ᵐ ω ∂P, UniformContinuous (fun t ↦ X t ω) := by
  filter_upwards [GaussianRegularity.ae_uniform_modulus
    F h0 h1 ρ hρ0 hρsym hρtri hdom X hX] with ω hω
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨r,hr,h⟩ := hω ε hε
  obtain ⟨δ,hδ,hd⟩ := hcontrol r hr
  refine ⟨δ,hδ,?_⟩
  intro s t hst
  simpa only [Real.dist_eq] using h s t (hd s t hst)

/-- A continuous Gaussian version exists under cdf-dominated increments
on a countable dense set. In particular, sample-path regularity is not
assumed in this existence statement. The finite-dimensional Gaussian
process on the dense set is an input, to be constructed in applications. -/
theorem exists_gaussian_continuous_version [IsProbabilityMeasure P]
    {T : Type*} [MetricSpace T] [SecondCountableTopology T] [LocallyCompactSpace T]
    {s : Set T} [Countable s] (hs : Dense s)
    (F : s → ℝ) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1)
    (ρ : s → s → ℝ)
    (hρ0 : ∀ u v, 0 ≤ ρ u v) (hρsym : ∀ u v, ρ u v = ρ v u)
    (hρtri : ∀ u v w, ρ u w ≤ ρ u v+ρ v w)
    (hdom : ∀ u v, (ρ u v)^2 ≤ |F u-F v|)
    (hcontrol : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ u v, dist u v < δ → ρ u v ≤ ε)
    (X : s → Ω → ℝ) (hm : ∀ t, Measurable (X t))
    (hX : ∀ u v, HasSubgaussianMGF (fun ω ↦ X u ω-X v ω)
      (Real.toNNReal ((ρ u v)^2)) P) :
    ∃ Y : Ω → C(T,ℝ), Measurable Y ∧
      (∀ᵐ ω ∂P, ∀ t : s, Y ω t.val = X t ω) :=
  exists_measurable_continuous_version hs X hm
    (gaussian_ae_uniformContinuous F h0 h1 ρ hρ0 hρsym hρtri hdom hcontrol X hX)

end ContinuousVersion
end ResidualProcesses
