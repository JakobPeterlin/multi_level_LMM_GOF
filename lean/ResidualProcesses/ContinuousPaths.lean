import ResidualProcesses.ContinuousVersion
import ResidualProcesses.BoundedProcesses
import ResidualProcesses.OuterWeakConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Continuous limit paths as elements of the paper's supremum-norm space.
Finite-net approximation of the limit is proved from continuity and
compactness, so it need not be assumed in the functional limit theorem. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace ContinuousPaths

open BoundedProcesses

variable {T : Type*} [MetricSpace T] [CompactSpace T]

/-- The canonical embedding of continuous paths into bounded paths. -/
noncomputable def toBounded (f : C(T,ℝ)) : BoundedPath T :=
  ⟨fun t ↦ f t,memℓp_infty ⟨‖f‖,by rintro _ ⟨t,rfl⟩; exact f.norm_coe_le_norm t⟩⟩

theorem to_bounded_isometry : Isometry (toBounded (T := T)) := by
  apply Isometry.of_dist_eq
  intro f g
  apply le_antisymm
  · apply (path_dist_le_iff _ _ dist_nonneg).mpr
    intro t
    exact ContinuousMap.dist_apply_le_dist (f := f) (g := g) t
  · apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro t
    rw [dist_eq_norm,dist_eq_norm]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (toBounded f-toBounded g) t

/-- Uniform convergence of deterministic net approximations for every
continuous sample path. The net maps themselves need not be continuous. -/
theorem continuous_net_approximation (f : C(T,ℝ))
    (π : ℕ → T → T) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hnet : ∀ k t, dist t (π k t) ≤ r k) :
    Tendsto (fun k ↦ dist (toBounded f) (precompose (π k) (toBounded f))) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous)
    (ε/2) (by positivity)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hr.eventually (gt_mem_nhds hδ))
  refine ⟨K,?_⟩
  intro k hk
  have hb : dist (toBounded f) (precompose (π k) (toBounded f)) ≤ ε/2 := by
    apply (path_dist_le_iff _ _ (by positivity)).mpr
    intro t
    convert! (hd ((hnet k t).trans_lt (hK k hk))).le using 1
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  linarith

/-- Finite approximation of a measurable continuous limit holds in
probability in the actual supremum metric. -/
theorem continuous_random_net_approximation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (Y : Ω → C(T,ℝ)) (hY : Measurable Y)
    (π : ℕ → T → T) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hnet : ∀ k t, dist t (π k t) ≤ r k)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ P {ω | ∃ t, ε < |Y ω t-Y ω (π k t)|}) atTop (𝓝 0) := by
  let D (k : ℕ) (f : C(T,ℝ)) :=
    dist (toBounded f) (precomposeCLM (π k) (toBounded f))
  have hm (k : ℕ) : Measurable (fun ω ↦ D k (Y ω)) := by
    have hcont : Continuous (D k) := to_bounded_isometry.continuous.dist
      ((precomposeCLM (π k)).continuous.comp to_bounded_isometry.continuous)
    exact hcont.measurable.comp hY
  have hc : TendstoInMeasure P (fun k ω ↦ D k (Y ω)) atTop (fun _ ↦ (0:ℝ)) :=
    tendstoInMeasure_of_tendsto_ae (fun k ↦ (hm k).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ continuous_net_approximation (Y ω) π r hr hnet)
  have ht := tendstoInMeasure_iff_dist.mp hc ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ zero_le)
  intro k
  apply measure_mono
  intro ω hω
  have hb : ε < D k (Y ω) :=
    (path_dist_gt_iff _ _ hε.le).mpr hω
  simpa only [Set.mem_ofPred_eq,Real.dist_eq,sub_zero,
    abs_of_nonneg (show 0 ≤ D k (Y ω) from dist_nonneg)]
    using hb.le

/-- Compactness constructs a single sequence of deterministic finite
nets with vanishing mesh. No finite-approximation premise is postulated. -/
theorem compact_net_sequence :
    ∃ (S : ℕ → Finset T) (π : ∀ k, T → S k),
      ∀ k t, dist t (π k t).val ≤ GaussianChaining.dyadicRadius k := by
  classical
  have h (k : ℕ) : ∃ (S : Finset T) (π : T → S),
      ∀ t, dist t (π t).val ≤ GaussianChaining.dyadicRadius k := by
    obtain ⟨A,hA,hcover⟩ := Metric.totallyBounded_iff.mp
      (isCompact_univ (X := T)).totallyBounded
      (GaussianChaining.dyadicRadius k) (GaussianChaining.dyadic_radius_pos k)
    have hc (t : T) : ∃ a : hA.toFinset, dist t a.val ≤ GaussianChaining.dyadicRadius k := by
      have ht := hcover (Set.mem_univ t)
      obtain ⟨a,ha,hat⟩ := Set.mem_iUnion₂.mp ht
      exact ⟨⟨a,hA.mem_toFinset.mpr ha⟩,hat.le⟩
    choose π hπ using hc
    exact ⟨hA.toFinset,π,hπ⟩
  choose S π hπ using h
  exact ⟨S,π,hπ⟩

/-- A functional convergence criterion on a compact metric index space.
Finite-dimensional distribution limits and asymptotic equicontinuity
imply bounded-Lipschitz upper-expectation convergence in `lp(∞)` to a
measurable continuous candidate. Both finite-approximation hypotheses of
the earlier convergence-together theorem are derived here. -/
theorem compact_index_functional_limit
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ω') [IsProbabilityMeasure ν]
    (X : ℕ → Ω → BoundedPath T) (Y : Ω' → C(T,ℝ))
    (hX : ∀ n t, Measurable (fun ω ↦ X n ω t)) (hY : Measurable Y)
    (hfinite : ∀ S : Finset T, TendstoInDistribution
      (fun n ω (i : S) ↦ X n ω i.val) atTop (fun ω (i : S) ↦ Y ω i.val) μ ν)
    (hmod : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, μ n {ω | ∃ s t, dist s t ≤ δ ∧ ε < |X n ω s-X n ω t|} <
        ENNReal.ofReal η)
    (f : BoundedPath T → ℝ) (hf : LipschitzWith 1 f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    Tendsto (fun n ↦ OuterExpectation.upperMean (μ n) (fun ω ↦ f (X n ω)))
      atTop (𝓝 (OuterExpectation.upperMean ν (fun ω ↦ f (toBounded (Y ω))))) := by
  obtain ⟨S,π,hπ⟩ := compact_net_sequence (T := T)
  have hr : Tendsto GaussianChaining.dyadicRadius atTop (𝓝 0) := by
    change Tendsto (fun k : ℕ ↦ 1/(2:ℝ)^k) atTop (𝓝 0)
    simpa only [div_pow,one_pow] using
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1/2:ℝ)| < 1))
  refine finite_approximation_upper_mean_limit μ ν X (fun ω ↦ toBounded (Y ω))
    hX (fun t ↦ (ContinuousMap.measurable_eval t).comp hY) S π
    (fun k ↦ hfinite (S k)) ?_ ?_ f hf hf0 hf1
  · intro δ η hδ hη
    exact ProcessApproximation.net_sequence_approximation μ (fun n t ω ↦ X n ω t)
      dist (fun k t ↦ (π k t).val) GaussianChaining.dyadicRadius hr hπ hmod hδ hη
  · intro δ hδ
    exact continuous_random_net_approximation ν Y hY (fun k t ↦ (π k t).val)
      GaussianChaining.dyadicRadius hr hπ hδ

/-- The full bounded-continuous test conclusion on the supremum-norm
space. This removes the bounded-Lipschitz restriction from the preceding
functional theorem, without assuming measurability of the sample paths
as random elements of the generally nonseparable space `lp(∞)`. -/
theorem compact_index_outer_weak_limit
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ω') [IsProbabilityMeasure ν]
    (X : ℕ → Ω → BoundedPath T) (Y : Ω' → C(T,ℝ))
    (hX : ∀ n t, Measurable (fun ω ↦ X n ω t)) (hY : Measurable Y)
    (hfinite : ∀ S : Finset T, TendstoInDistribution
      (fun n ω (i : S) ↦ X n ω i.val) atTop (fun ω (i : S) ↦ Y ω i.val) μ ν)
    (hmod : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, μ n {ω | ∃ s t, dist s t ≤ δ ∧ ε < |X n ω s-X n ω t|} <
        ENNReal.ofReal η)
    (f : BoundedContinuousFunction (BoundedPath T) ℝ) :
    Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean (μ n) (X n) f) atTop
      (𝓝 (∫ ω, f (toBounded (Y ω)) ∂ν)) := by
  apply OuterWeakConvergence.bounded_continuous_limit_of_lipschitz
    μ ν X (fun ω ↦ toBounded (Y ω)) ?_ ?_ f
  · intro g hg
    exact (hg.comp to_bounded_isometry.continuous).measurable.comp hY
  · intro g hg hg0 hg1
    exact compact_index_functional_limit μ ν X Y hX hY hfinite hmod g hg hg0 hg1

/-- A continuous path on a compact space may be indexed by any set,
including the real thresholds in the paper. The index map need not be
continuous or measurable, because the target uses all bounded paths. -/
noncomputable def indexedPath {I : Type*} (j : I → T) (f : C(T,ℝ)) : BoundedPath I :=
  precompose j (toBounded f)

theorem indexed_path_continuous {I : Type*} (j : I → T) :
    Continuous (indexedPath j) :=
  (precomposeCLM j).continuous.comp to_bounded_isometry.continuous

/-- The candidate remains a tight Borel law in the full bounded-function
space, even when that ambient space is nonseparable. -/
theorem indexed_law_tight [SecondCountableTopology T]
    {I Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    (P : Measure Ω) [IsFiniteMeasure P]
    (j : I → T) (Y : Ω → C(T,ℝ)) (hY : Measurable Y) :
    IsTightMeasureSet {P.map (fun ω ↦ indexedPath j (Y ω))} := by
  have h := (ContinuousVersion.continuous_law_tight (P := P) Y).map
    (indexed_path_continuous j)
  simpa only [Set.image_singleton,Measure.map_map (indexed_path_continuous j).measurable hY,
    Function.comp_def] using h

theorem indexed_net_approximation {I : Type*} (j : I → T) (f : C(T,ℝ))
    (π : ℕ → I → I) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hnet : ∀ k t, dist (j t) (j (π k t)) ≤ r k) :
    Tendsto (fun k ↦ dist (indexedPath j f) (precompose (π k) (indexedPath j f)))
      atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous)
    (ε/2) (by positivity)
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hr.eventually (gt_mem_nhds hδ))
  refine ⟨K,?_⟩
  intro k hk
  have hb : dist (indexedPath j f) (precompose (π k) (indexedPath j f)) ≤ ε/2 := by
    apply (path_dist_le_iff _ _ (by positivity)).mpr
    intro t
    convert! (hd ((hnet k t).trans_lt (hK k hk))).le using 1
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  linarith

theorem indexed_random_net_approximation
    {I Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (j : I → T) (Y : Ω → C(T,ℝ)) (hY : Measurable Y)
    (π : ℕ → I → I) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hnet : ∀ k t, dist (j t) (j (π k t)) ≤ r k)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ P {ω | ∃ t, ε < |Y ω (j t)-Y ω (j (π k t))|}) atTop (𝓝 0) := by
  let D (k : ℕ) (f : C(T,ℝ)) :=
    dist (indexedPath j f) (precomposeCLM (π k) (indexedPath j f))
  have hm (k : ℕ) : Measurable (fun ω ↦ D k (Y ω)) := by
    have hcont : Continuous (D k) := (indexed_path_continuous j).dist
      ((precomposeCLM (π k)).continuous.comp (indexed_path_continuous j))
    exact hcont.measurable.comp hY
  have hc : TendstoInMeasure P (fun k ω ↦ D k (Y ω)) atTop (fun _ ↦ (0:ℝ)) :=
    tendstoInMeasure_of_tendsto_ae (fun k ↦ (hm k).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ indexed_net_approximation j (Y ω) π r hr hnet)
  have ht := tendstoInMeasure_iff_dist.mp hc ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ zero_le)
  intro k
  apply measure_mono
  intro ω hω
  have hb : ε < D k (Y ω) := (path_dist_gt_iff _ _ hε.le).mpr hω
  simpa only [Set.mem_ofPred_eq,Real.dist_eq,sub_zero,
    abs_of_nonneg (show 0 ≤ D k (Y ω) from dist_nonneg)] using hb.le

/-- Compactness yields finite comparison-metric nets even when the index
set has no topology and the map into the compact space is arbitrary. -/
theorem compact_image_finite_net {I : Type*} (j : I → T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset I, ∀ t, ∃ s ∈ S, dist (j t) (j s) ≤ δ := by
  classical
  have htot : TotallyBounded (Set.range j) :=
    (isCompact_univ (X := T)).totallyBounded.subset (Set.subset_univ _)
  obtain ⟨A,hAr,hAf,hcover⟩ := Metric.finite_approx_of_totallyBounded htot δ hδ
  let : Fintype A := hAf.fintype
  have ha (a : A) : ∃ i, j i = a.val := hAr a.property
  choose rep hrep using ha
  refine ⟨Finset.univ.image rep,?_⟩
  intro t
  obtain ⟨a,ha,hat⟩ := Set.mem_iUnion₂.mp (hcover ⟨t,rfl⟩)
  refine ⟨rep ⟨a,ha⟩,Finset.mem_image_of_mem rep (Finset.mem_univ _),?_⟩
  rw [hrep]
  exact hat.le

/-- Full outer weak convergence for an arbitrary index set represented
in a compact metric space. Finite comparison-metric nets are constructed
inside the proof. No continuity or Borel measurability of the source
random paths in `lp(∞)` is required. -/
theorem indexed_outer_weak_limit
    {I Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ω') [IsProbabilityMeasure ν]
    (j : I → T) (X : ℕ → Ω → BoundedPath I) (Y : Ω' → C(T,ℝ))
    (hX : ∀ n t, Measurable (fun ω ↦ X n ω t)) (hY : Measurable Y)
    (hfinite : ∀ S : Finset I, TendstoInDistribution
      (fun n ω (i : S) ↦ X n ω i.val) atTop (fun ω (i : S) ↦ Y ω (j i.val)) μ ν)
    (hmod : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, μ n {ω | ∃ s t, dist (j s) (j t) ≤ δ ∧ ε < |X n ω s-X n ω t|} <
        ENNReal.ofReal η)
    (f : BoundedContinuousFunction (BoundedPath I) ℝ) :
    Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean (μ n) (X n) f) atTop
      (𝓝 (∫ ω, f (indexedPath j (Y ω)) ∂ν)) := by
  classical
  have hn (k : ℕ) : ∃ (S : Finset I) (π : I → S),
      ∀ t, dist (j t) (j (π t).val) ≤ GaussianChaining.dyadicRadius k := by
    obtain ⟨S,hS⟩ := compact_image_finite_net j (GaussianChaining.dyadic_radius_pos k)
    choose π hmem herr using hS
    exact ⟨S,fun t ↦ ⟨π t,hmem t⟩,herr⟩
  choose S π hπ using hn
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
      (fun k ↦ hfinite (S k)) ?_ ?_ g hg hg0 hg1
    · intro δ η hδ hη
      exact ProcessApproximation.net_sequence_approximation μ (fun n t ω ↦ X n ω t)
        (fun s t ↦ dist (j s) (j t)) (fun k t ↦ (π k t).val)
        GaussianChaining.dyadicRadius hr hπ hmod hδ hη
    · intro δ hδ
      exact indexed_random_net_approximation ν j Y hY (fun k t ↦ (π k t).val)
        GaussianChaining.dyadicRadius hr hπ hδ

end ContinuousPaths
end ResidualProcesses
