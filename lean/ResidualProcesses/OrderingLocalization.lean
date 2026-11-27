import ResidualProcesses.OrderingDomination

/-! Compact containment of a random environment gives O3-L.
The exceptional events, measurable errors, and comparison geometry
are constructed from the stated cdf approximation and local envelopes. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Real ENNReal

namespace ResidualProcesses
namespace OrderingLocalization

open OrderingDomination CDFGeometry

def LocalizedDomination {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (ρ : ℕ → Ω → ℝ → ℝ → ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ → ∃ d : PseudoMetricSpace ℝ, letI := d
    TotallyBounded (Set.univ : Set ℝ) ∧ ∃ (E : ℕ → Set Ω) (ζ : ℕ → Ω → ℝ),
      (∀ n, MeasurableSet (E n)) ∧ (∀ n ω, 0 ≤ ζ n ω) ∧
      (∀ n, Measurable (ζ n)) ∧ StochasticBounds.Small P ζ ∧
      limsup (fun n ↦ P n (E n)ᶜ) atTop ≤ ENNReal.ofReal γ ∧
      ∀ n, ∀ ω ∈ E n, ∀ s t, (ρ n ω s t)^2 ≤ (dist s t)^2+ζ n ω

theorem global_implies_localized {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (ρ : ℕ → Ω → ℝ → ℝ → ℝ)
    (h : GlobalDomination P ρ) : LocalizedDomination P ρ := by
  intro γ hγ
  obtain ⟨d,ht,ζ,hζ0,hmζ,hζ,hcmp⟩ := h
  exact ⟨d,ht,fun _ ↦ Set.univ,ζ,fun _ ↦ MeasurableSet.univ,hζ0,hmζ,hζ,
    by simp,fun n ω _ s t ↦ hcmp n ω s t⟩

theorem compact_environment_localization
    {Ω Θ : Type*} [MeasurableSpace Ω] [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (P : ℕ → Measure Ω) (θ : ℕ → Ω → Θ) (hmθ : ∀ n, Measurable (θ n))
    (hcontain : ∀ γ : ℝ, 0 < γ → ∃ C : Set Θ, IsCompact C ∧
      limsup (fun n ↦ P n {ω | θ n ω ∉ C}) atTop ≤ ENNReal.ofReal γ)
    (F : ℕ → Ω → StieltjesFunction ℝ) (G : Θ → StieltjesFunction ℝ)
    (hF : ∀ n ω t, 0 ≤ F n ω t ∧ F n ω t ≤ 1)
    (hG : ∀ e t, 0 ≤ G e t ∧ G e t ≤ 1)
    (hmΔ : ∀ n, Measurable (fun ω ↦ UniformCDFError.error (F n ω) (G (θ n ω))))
    (hΔ : StochasticBounds.Small P (fun n ω ↦ UniformCDFError.error (F n ω) (G (θ n ω))))
    (henv : ∀ C : Set Θ, IsCompact C →
      ∃ (F0 : StieltjesFunction ℝ) (c α : ℝ), 0 < c ∧ 0 < α ∧ α ≤ 2 ∧
        (∀ t, 0 ≤ F0 t ∧ F0 t ≤ 1) ∧
        ∀ e ∈ C, ∀ s t, s ≤ t → G e t-G e s ≤ c*|F0 t-F0 s|^α)
    (ρ : ℕ → Ω → ℝ → ℝ → ℝ)
    (hρ : ∀ n ω s t, (ρ n ω s t)^2 ≤ |F n ω s-F n ω t|) :
    LocalizedDomination P ρ := by
  intro γ hγ
  obtain ⟨C,hC,hbad⟩ := hcontain γ hγ
  obtain ⟨F0,c,α,hc,hα,hα2,hF0,henvelope⟩ := henv C hC
  refine ⟨cdfPseudoMetric F0 c α hα hα2,
    cdf_geometry_totally_bounded F0 hF0 c α hc hα hα2,
    fun n ↦ {ω | θ n ω ∈ C},fun n ω ↦ 2*UniformCDFError.error (F n ω) (G (θ n ω)),
    fun n ↦ (hC.isClosed.measurableSet.preimage (hmθ n)),
    fun n ω ↦ mul_nonneg (by norm_num) (UniformCDFError.error_bounds _ _ (hF n ω) (hG _)).1,
    fun n ↦ (hmΔ n).const_mul 2,StochasticBounds.small_const_mul P _ hΔ 2,hbad,?_⟩
  intro n ω hω s t
  change (ρ n ω s t)^2 ≤ (cdfDistance F0 c α s t)^2+_
  rw [cdf_distance_sq F0 c α hc.le]
  exact (hρ n ω s t).trans (empirical_domination _ _ _ _ _ hc.le (hF n ω) (hG _)
    (henvelope (θ n ω) hω) s t)

theorem real_scale_measurable {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → ℝ) (hm : Measurable f) (c : ℝ) : Measurable (fun ω ↦ c*f ω) :=
  hm.const_mul c

/-- Uniform kernel error gives the alternative O3 route without an
ordering-distribution envelope. -/
theorem uniform_kernel_domination {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (d : PseudoMetricSpace ℝ)
    (htot : @TotallyBounded ℝ d.toUniformSpace Set.univ)
    (K : ℕ → Ω → ℝ → ℝ → ℝ) (L : Ω → ℝ → ℝ → ℝ)
    (δ : ℕ → Ω → ℝ) (hδ0 : ∀ n ω, 0 ≤ δ n ω) (hmδ : ∀ n, Measurable (δ n))
    (hδ : StochasticBounds.Small P δ)
    (herr : ∀ n ω s t, |K n ω s t-L ω s t| ≤ δ n ω)
    (hlimit : ∀ ω s t, L ω s s+L ω t t-2*L ω s t ≤ (@dist ℝ d.toDist s t)^2)
    (ρ : ℕ → Ω → ℝ → ℝ → ℝ)
    (hρ : ∀ n ω s t, (ρ n ω s t)^2 = K n ω s s+K n ω t t-2*K n ω s t) :
    GlobalDomination P ρ := by
  have hm4 : ∀ n, Measurable (fun ω ↦ 4*δ n ω) :=
    fun n ↦ real_scale_measurable (δ n) (hmδ n) 4
  have hs4 := StochasticBounds.small_const_mul P δ hδ 4
  refine ⟨d,htot,fun n ω ↦ 4*δ n ω,
    fun n ω ↦ mul_nonneg (by norm_num) (hδ0 n ω),
    hm4,hs4,?_⟩
  intro n ω s t
  rw [hρ]
  exact (kernel_increment_error (K n ω) (L ω) (δ n ω) (herr n ω) s t).trans
    (add_le_add (hlimit ω s t) (le_refl _))

/-- The kernel route retains the paper's almost-sure qualification,
simultaneously for all threshold pairs. Its observed-data error is still
exactly four times the given measurable uniform kernel error. -/
theorem uniform_kernel_ae_domination {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (d : PseudoMetricSpace ℝ)
    (htot : @TotallyBounded ℝ d.toUniformSpace Set.univ)
    (K : ℕ → Ω → ℝ → ℝ → ℝ) (L : Ω → ℝ → ℝ → ℝ)
    (δ : ℕ → Ω → ℝ) (hδ0 : ∀ n ω, 0 ≤ δ n ω) (hmδ : ∀ n, Measurable (δ n))
    (hδ : StochasticBounds.Small P δ)
    (herr : ∀ n, ∀ᵐ ω ∂P n, ∀ s t, |K n ω s t-L ω s t| ≤ δ n ω)
    (hlimit : ∀ n, ∀ᵐ ω ∂P n, ∀ s t,
      L ω s s+L ω t t-2*L ω s t ≤ (@dist ℝ d.toDist s t)^2)
    (ρ : ℕ → Ω → ℝ → ℝ → ℝ)
    (hρ : ∀ n ω s t, (ρ n ω s t)^2 = K n ω s s+K n ω t t-2*K n ω s t) :
    @TotallyBounded ℝ d.toUniformSpace Set.univ ∧
      (∀ n ω, 0 ≤ 4*δ n ω) ∧ (∀ n, Measurable (fun ω ↦ 4*δ n ω)) ∧
      StochasticBounds.Small P (fun n ω ↦ 4*δ n ω) ∧
      ∀ n, ∀ᵐ ω ∂P n, ∀ s t,
        (ρ n ω s t)^2 ≤ (@dist ℝ d.toDist s t)^2+4*δ n ω := by
  refine ⟨htot,fun n ω ↦ mul_nonneg (by norm_num) (hδ0 n ω),
    fun n ↦ real_scale_measurable (δ n) (hmδ n) 4,
    StochasticBounds.small_const_mul P δ hδ 4,?_⟩
  intro n
  filter_upwards [herr n,hlimit n] with ω he hl
  intro s t
  rw [hρ]
  exact (kernel_increment_error (K n ω) (L ω) (δ n ω) he s t).trans
    (add_le_add (hl s t) (le_refl _))

end OrderingLocalization
end ResidualProcesses
