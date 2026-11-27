import ResidualProcesses.LocalizedGeometry

/-! **Lemma `lem:localized-geometries`** (sections/si-lemmas.tex), with the
path continuity of the limit.

The printed lemma asserts the conclusion of Lemma `lem:constructed-functional`
(a Borel measurable tight limit with uniformly continuous paths and the
prescribed finite-dimensional laws) in the single semimetric obtained by
pulling a metric of the compact product of the completions of `(T, ρ_k)` back
to `T`.  `ResidualProcesses.LocalizedGeometry.exists_localized_functional_limit`
states measurability, tightness, the finite-dimensional laws and the weak
limit, but drops the uniform continuity of the paths that
`PrecompactFunctionalLimits.exists_precompact_functional_limit` provides,
because the combined semimetric is not exposed by
`LocalizedGeometry.exists_precompact_geometry`.

Here the combined semimetric is constructed again with a two-sided comparison
(`exists_two_sided_geometry`): it controls every `ρ_k`, and it is controlled by
finitely many of the `ρ_k`.  Uniform continuity in the combined semimetric is
therefore the explicit statement: for every `ε > 0` there are finitely many
indices `k` and a radius `r > 0` such that `|G(s) − G(t)| < ε` whenever
`ρ_k(s, t) < r` for these `k`.  `exists_localized_functional_limit_continuous`
is the printed lemma with this clause. -/

open MeasureTheory ProbabilityTheory Filter Topology UniformSpace
open scoped ENNReal Uniformity

namespace P0.AssembledGeometry

open ResidualProcesses ResidualProcesses.BoundedProcesses

/-- The combined semimetric of `LocalizedGeometry.exists_precompact_geometry`
(the pull-back of a metric of the compact product of the completions), with
the comparison in both directions: small combined distance controls each
coordinate semimetric, and finitely many coordinate semimetrics control the
combined distance.  The first two clauses are proved as in
`exists_precompact_geometry`; the third unfolds the product uniformity. -/
theorem exists_two_sided_geometry
    {I : Type*} {T : ℕ → Type*} [∀ k, PseudoMetricSpace (T k)]
    (htot : ∀ k, TotallyBounded (Set.univ : Set (T k))) (j : ∀ k, I → T k) :
    ∃ d : PseudoMetricSpace I, letI := d
      TotallyBounded (Set.univ : Set I) ∧
      (∀ k (ε : ℝ), 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ s t, dist s t ≤ δ → dist (j k s) (j k t) ≤ ε) ∧
      (∀ δ : ℝ, 0 < δ → ∃ (K : Finset ℕ) (r : ℝ), 0 < r ∧
        ∀ s t, (∀ k ∈ K, dist (j k s) (j k t) < r) → dist s t < δ) := by
  let C := fun k ↦ Completion (T k)
  let : ∀ k, CompactSpace (C k) := fun k ↦
    PrecompactFunctionalLimits.compact_completion (htot k)
  let P := (k : ℕ) → C k
  let : MetricSpace P := UniformSpace.metricSpace P
  let f : I → P := fun i k ↦ (j k i : Completion (T k))
  let d : PseudoMetricSpace I := PseudoMetricSpace.induced f inferInstance
  let := d
  have hf : Isometry f := PseudoMetricSpace.isometry_induced f
  refine ⟨d,?_,?_,?_⟩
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
  · intro δ hδ
    have hU : {p : P × P | dist p.1 p.2 < δ} ∈
        ⨅ k : ℕ, Filter.comap (fun a : P × P ↦ (a.1 k, a.2 k)) (𝓤 (C k)) := by
      have h := Metric.dist_mem_uniformity (α := P) hδ
      have he : 𝓤 P = ⨅ k : ℕ, Filter.comap (fun a : P × P ↦ (a.1 k, a.2 k)) (𝓤 (C k)) :=
        Pi.uniformity C
      rwa [he] at h
    obtain ⟨⟨Ks,r⟩,⟨hfin,hr⟩,hsub⟩ := (Filter.HasBasis.iInf' (fun k : ℕ ↦
      (Metric.uniformity_basis_dist (α := C k)).comap
        (fun a : P × P ↦ (a.1 k, a.2 k)))).mem_iff.mp hU
    obtain ⟨r₀,hr₀,hle⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ k ∈ hfin.toFinset, r₀ ≤ r k := by
      by_cases hne : hfin.toFinset.Nonempty
      · exact ⟨hfin.toFinset.inf' hne r,
          (Finset.lt_inf'_iff hne).mpr (fun k hk ↦ hr k (hfin.mem_toFinset.mp hk)),
          fun k hk ↦ Finset.inf'_le r hk⟩
      · exact ⟨1,one_pos,fun k hk ↦ absurd ⟨k,hk⟩ hne⟩
    refine ⟨hfin.toFinset,r₀,hr₀,fun s t hst ↦ ?_⟩
    have hmem : (f s,f t) ∈ {p : P × P | dist p.1 p.2 < δ} := by
      apply hsub
      refine Set.mem_iInter₂.mpr (fun k hk ↦ ?_)
      have h1 := hst k (hfin.mem_toFinset.mpr hk)
      change dist (j k s : Completion (T k)) (j k t : Completion (T k)) < r k
      rw [Completion.dist_eq]
      exact lt_of_lt_of_le h1 (hle k (hfin.mem_toFinset.mpr hk))
    change dist (f s) (f t) < δ at hmem
    rwa [hf.dist_eq] at hmem

/-- **Lemma `lem:localized-geometries`, with path continuity.**  Under the
printed hypotheses (deterministic semimetrics `ρ_k`, each making the index set
totally bounded; bounded paths with measurable coordinates; convergence of the
finite-dimensional laws to a consistent family; for every `ε, η > 0` some `k`
and `δ > 0` with, eventually, `P{∃ s t, ρ_k(s,t) ≤ δ, |X_n(s) − X_n(t)| > ε} < η`)
there is a Borel measurable tight limit `Z` with the prescribed
finite-dimensional laws, to which `X_n` converges weakly, and whose paths are
uniformly continuous in the combined semimetric: for every `ε > 0` there are
finitely many `k` and `r > 0` such that `|Z(s) − Z(t)| < ε` whenever
`ρ_k(s,t) < r` for these `k`.

Combines `exists_two_sided_geometry` with
`PrecompactFunctionalLimits.exists_precompact_functional_limit`, as in the
proof of `LocalizedGeometry.exists_localized_functional_limit`, keeping the
uniform continuity of the paths. -/
theorem exists_localized_functional_limit_continuous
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
      (∀ ω (ε : ℝ), 0 < ε → ∃ (K : Finset ℕ) (r : ℝ), 0 < r ∧
        ∀ s t, (∀ k ∈ K, dist (j k s) (j k t) < r) → |Z ω s-Z ω t| < ε) ∧
      (∀ S : Finset I, HasLaw (fun ω (i : S) ↦ Z ω i.val) (m S) Q) ∧
      ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
        Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean (μ n) (X n) f) atTop
          (𝓝 (∫ ω, f (Z ω) ∂Q)) := by
  obtain ⟨d,ht,hcontrol,hrev⟩ := exists_two_sided_geometry htot j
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
  refine ⟨Q,Z,hQ,hZ,htight,?_,hlaws,hlim⟩
  intro ω ε hε
  obtain ⟨δ,hδ,hδε⟩ := Metric.uniformContinuous_iff.mp (huc ω) ε hε
  obtain ⟨K,r,hr,hK⟩ := hrev δ hδ
  refine ⟨K,r,hr,fun s t hst ↦ ?_⟩
  have h := hδε (hK s t hst)
  rwa [Real.dist_eq] at h

end P0.AssembledGeometry
