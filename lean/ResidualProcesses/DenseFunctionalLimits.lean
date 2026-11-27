import ResidualProcesses.ContinuousLimitConstruction

/-! Dense-coordinate finite laws suffice for outer weak convergence in
the full supremum-norm space. Finite nets are chosen from the same dense
coordinates used to construct the candidate. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace ResidualProcesses
namespace DenseFunctionalLimits

open BoundedProcesses ContinuousPaths

theorem finite_limit_on_range
    {I Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ω') [IsProbabilityMeasure ν]
    (q : ℕ → I) (X : ℕ → Ω → I → ℝ) (Y : Ω' → I → ℝ)
    (hfinite : ∀ J : Finset ℕ, TendstoInDistribution
      (fun n ω (j : J) ↦ X n ω (q j.val)) atTop (fun ω (j : J) ↦ Y ω (q j.val)) μ ν)
    (S : Finset I) (hS : ∀ s ∈ S, ∃ n, q n = s) :
    TendstoInDistribution (fun n ω (s : S) ↦ X n ω s.val) atTop
      (fun ω (s : S) ↦ Y ω s.val) μ ν := by
  classical
  choose r hr using fun s : S ↦ hS s.val s.property
  let J := univ.image r
  let rj (s : S) : J := ⟨r s,mem_image_of_mem r (mem_univ s)⟩
  let g : (J → ℝ) → S → ℝ := fun z s ↦ z (rj s)
  have hg : Continuous g := continuous_pi (fun s ↦ continuous_apply (rj s))
  have h := (hfinite J).continuous_comp hg
  simpa only [g,rj,Function.comp_def,hr] using h

/-- A compact space has finite nets inside any specified dense range. -/
theorem dense_range_finite_net
    {I T : Type*} [MetricSpace T] [CompactSpace T]
    (j : I → T) (q : ℕ → I) (hq : DenseRange (j ∘ q)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset I, (∀ s ∈ S, ∃ n, q n = s) ∧
      ∀ t, ∃ s ∈ S, dist (j t) (j s) ≤ δ := by
  classical
  have hcover : (Set.univ : Set T) ⊆ ⋃ n, Metric.ball (j (q n)) δ := by
    intro t ht
    obtain ⟨x,⟨n,rfl⟩,hn⟩ := Metric.mem_closure_iff.mp (hq t) δ hδ
    exact Set.mem_iUnion.mpr ⟨n,hn⟩
  obtain ⟨J,hJ⟩ := isCompact_univ.elim_finite_subcover
    (fun n ↦ Metric.ball (j (q n)) δ) (fun _ ↦ Metric.isOpen_ball) hcover
  refine ⟨J.image q,?_,?_⟩
  · intro s hs
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hs
    exact ⟨n,rfl⟩
  · intro t
    obtain ⟨n,hn,hnt⟩ := Set.mem_iUnion₂.mp (hJ (Set.mem_univ (j t)))
    exact ⟨q n,mem_image_of_mem q hn,hnt.le⟩

/-- Finite-dimensional convergence is needed only on a countable dense
set. The resulting conclusion still concerns every bounded continuous
test on the whole supremum-norm space. -/
theorem dense_indexed_outer_weak_limit
    {I T Ω Ω' : Type*} [MetricSpace T] [CompactSpace T]
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ω') [IsProbabilityMeasure ν]
    (j : I → T) (q : ℕ → I) (hq : DenseRange (j ∘ q))
    (X : ℕ → Ω → BoundedPath I) (Y : Ω' → C(T,ℝ))
    (hX : ∀ n t, Measurable (fun ω ↦ X n ω t)) (hY : Measurable Y)
    (hfinite : ∀ S : Finset ℕ, TendstoInDistribution
      (fun n ω (i : S) ↦ X n ω (q i.val)) atTop
      (fun ω (i : S) ↦ Y ω (j (q i.val))) μ ν)
    (hmod : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, μ n {ω | ∃ s t, dist (j s) (j t) ≤ δ ∧ ε < |X n ω s-X n ω t|} <
        ENNReal.ofReal η)
    (f : BoundedContinuousFunction (BoundedPath I) ℝ) :
    Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean (μ n) (X n) f) atTop
      (𝓝 (∫ ω, f (indexedPath j (Y ω)) ∂ν)) := by
  classical
  have hn (k : ℕ) : ∃ (S : Finset I) (π : I → S),
      (∀ s ∈ S, ∃ n, q n = s) ∧
      ∀ t, dist (j t) (j (π t).val) ≤ GaussianChaining.dyadicRadius k := by
    obtain ⟨S,hS,hcover⟩ := dense_range_finite_net j q hq (GaussianChaining.dyadic_radius_pos k)
    choose π hmem herr using hcover
    exact ⟨S,fun t ↦ ⟨π t,hmem t⟩,hS,herr⟩
  choose S π hS hπ using hn
  have hr : Tendsto GaussianChaining.dyadicRadius atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ ↦ 1/(2:ℝ)^k) atTop (𝓝 0)
    simpa only [div_pow,one_pow] using
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1/2:ℝ)| < 1))
  apply OuterWeakConvergence.bounded_continuous_limit_of_lipschitz
    μ ν X (fun ω ↦ indexedPath j (Y ω)) ?_ ?_ f
  · intro g hg
    exact (hg.comp (indexed_path_continuous j)).measurable.comp hY
  · intro g hg hg0 hg1
    refine finite_approximation_upper_mean_limit μ ν X (fun ω ↦ indexedPath j (Y ω))
      hX (fun t ↦ (ContinuousMap.measurable_eval (j t)).comp hY) S π
      (fun k ↦ finite_limit_on_range μ ν q (fun n ω t ↦ X n ω t)
        (fun ω t ↦ Y ω (j t)) hfinite (S k) (hS k)) ?_ ?_ g hg hg0 hg1
    · intro δ η hδ hη
      exact ProcessApproximation.net_sequence_approximation μ (fun n t ω ↦ X n ω t)
        (fun s t ↦ dist (j s) (j t)) (fun k t ↦ (π k t).val)
        GaussianChaining.dyadicRadius hr hπ hmod hδ hη
    · intro δ hδ
      exact indexed_random_net_approximation ν j Y hY (fun k t ↦ (π k t).val)
        GaussianChaining.dyadicRadius hr hπ hδ

end DenseFunctionalLimits
end ResidualProcesses
