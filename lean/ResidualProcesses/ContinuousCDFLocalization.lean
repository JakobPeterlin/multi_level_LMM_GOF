import ResidualProcesses.CDFCompactDistance
import ResidualProcesses.ShrinkingProbabilityBounds
import ResidualProcesses.OrderingLocalization

/-! O1 with an almost surely continuous random limiting cdf implies O3-L.
The tight law, compact family, shrinking thresholds, observed-data events,
and totally bounded geometry are all constructed from these premises. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace ContinuousCDFLocalization

open BoundedProcesses CDFCompactDistance

theorem continuous_random_limit_localization
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℕ → Ω → StieltjesFunction ℝ) (G : Ω → StieltjesFunction ℝ)
    (hF : ∀ n ω t, 0 ≤ F n ω t ∧ F n ω t ≤ 1)
    (hG : ∀ ω t, 0 ≤ G ω t ∧ G ω t ≤ 1)
    (hmF : ∀ n t, Measurable (fun ω ↦ F n ω t))
    (hmG : ∀ t, Measurable (fun ω ↦ G ω t))
    (hcG : ∀ᵐ ω ∂P, Continuous (fun t ↦ G ω t))
    (hbot : ∀ ω, Tendsto (fun t ↦ G ω t) atBot (𝓝 0))
    (htop : ∀ ω, Tendsto (fun t ↦ G ω t) atTop (𝓝 1))
    (hΔ : StochasticBounds.Small (fun _ ↦ P)
      (fun n ω ↦ UniformCDFError.error (F n ω) (G ω)))
    (ρ : ℕ → Ω → ℝ → ℝ → ℝ)
    (hρ : ∀ n ω s t, (ρ n ω s t)^2 ≤ |F n ω s-F n ω t|) :
    OrderingLocalization.LocalizedDomination (fun _ ↦ P) ρ := by
  classical
  obtain ⟨Z,hZ,hZG⟩ := ContinuousCDFLaw.exists_measurable_extension P
    (fun ω t ↦ G ω t) hmG hcG hbot htop
  have htight : IsTightMeasureSet {P.map Z} := isTightMeasureSet_singleton
  obtain ⟨a,ha0,_,ha,hatail⟩ := ShrinkingProbabilityBounds.exists_shrinking_threshold
    (fun _ ↦ P) (fun n ω ↦ UniformCDFError.error (F n ω) (G ω)) hΔ
  intro γ hγ
  obtain ⟨C0,hC0,hC0bad⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    htight (ENNReal.ofReal γ) (ENNReal.ofReal_pos.mpr hγ)
  let C := insert (0 : C(EReal,ℝ)) C0
  have hC : IsCompact C := hC0.insert 0
  have hCbad : P {ω | Z ω ∉ C} ≤ ENNReal.ofReal γ := by
    have h := hC0bad (P.map Z) (Set.mem_singleton _)
    rw [Measure.map_apply hZ hC0.isClosed.measurableSet.compl] at h
    apply le_trans (measure_mono ?_) h
    exact fun ω hω hc ↦ hω (Set.mem_insert_of_mem _ hc)
  let D := ContinuousCDFLaw.restrict '' C
  have hD : IsCompact D := hC.image ContinuousCDFLaw.restrict_continuous
  have hDne : D.Nonempty := ⟨ContinuousCDFLaw.restrict 0,0,Set.mem_insert _ _,rfl⟩
  have hDc : ∀ g ∈ D, Continuous (fun t : ℝ ↦ g t) := by
    rintro _ ⟨g,_,rfl⟩
    exact g.continuous.comp continuous_coe_real_ereal
  let E (n : ℕ) := {ω | Metric.infDist (asPath (F n ω) (hF n ω)) D ≤ a n}
  have hmE (n : ℕ) : MeasurableSet (E n) := measurableSet_le
    (compact_distance_measurable (F n) (hF n) (hmF n) D hD hDc) measurable_const
  have hsmall : StochasticBounds.Small (fun _ ↦ P) (fun n _ ↦ 2*a n) :=
    ShrinkingProbabilityBounds.deterministic_small (fun _ ↦ P) _
      (by simpa using tendsto_const_nhds.mul ha)
  have hbad (n : ℕ) : P (E n)ᶜ ≤ P {ω | Z ω ∉ C}+
      P {ω | a n < ‖UniformCDFError.error (F n ω) (G ω)‖} := by
    apply le_trans (measure_mono_ae ?_) (measure_union_le _ _)
    filter_upwards [hZG] with ω hω
    intro hnot
    by_cases hmem : Z ω ∈ C
    · apply Or.inr
      by_contra htail
      apply hnot
      have hdist : dist (asPath (F n ω) (hF n ω)) (ContinuousCDFLaw.restrict (Z ω)) ≤ a n := by
        apply (path_dist_le_iff _ _ (ha0 n).le).mpr
        intro t
        change |F n ω t-Z ω (t : EReal)| ≤ a n
        rw [hω t]
        have hb := (UniformCDFError.error_bounds _ _ (hF n ω) (hG ω)).2 t
        exact hb.trans ((le_abs_self _).trans (le_of_not_gt htail))
      have hmemD : ContinuousCDFLaw.restrict (Z ω) ∈ D := ⟨Z ω,hmem,rfl⟩
      exact (Metric.infDist_le_dist_of_mem hmemD).trans hdist
    · exact Or.inl hmem
  have hlimbad : limsup (fun n ↦ P (E n)ᶜ) atTop ≤ ENNReal.ofReal γ := by
    have hh := limsup_le_limsup (f := atTop) (Eventually.of_forall hbad)
    have hlim : Tendsto (fun n ↦ P {ω | Z ω ∉ C}+
        P {ω | a n < ‖UniformCDFError.error (F n ω) (G ω)‖}) atTop
        (𝓝 (P {ω | Z ω ∉ C})) := by
      simpa only [add_zero] using tendsto_const_nhds.add hatail
    rw [hlim.limsup_eq] at hh
    exact hh.trans hCbad
  refine ⟨CompactFamilyGeometry.geometry D hD,
    CompactFamilyGeometry.geometry_totally_bounded D hD,E,fun n _ ↦ 2*a n,
    hmE,fun n _ ↦ mul_nonneg (by norm_num) (ha0 n).le,
    fun _ ↦ measurable_const,hsmall,hlimbad,?_⟩
  intro n ω hω s t
  exact (hρ n ω s t).trans (compact_increment_bound (F n ω) (hF n ω) D hD hDne
    (a n) hω s t)

end ContinuousCDFLocalization
end ResidualProcesses
