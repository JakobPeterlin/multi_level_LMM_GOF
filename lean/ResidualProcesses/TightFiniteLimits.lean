import ResidualProcesses.CompactPathApproximation
import ResidualProcesses.OuterWeakConvergence

/-! Finite-dimensional limits and arbitrary deterministic finite
approximations imply a full outer weak limit when the specified candidate
is measurable and tight. Common refinements construct the same finite
approximations for source and candidate. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace TightFiniteLimits

open BoundedProcesses CompactPathApproximation

def FiniteApproximation {I Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (X : ℕ → Ω → BoundedPath I) : Prop :=
  ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ (S : Finset I) (π : I → I),
    (∀ t, π t ∈ S) ∧ ∀ᶠ n in atTop,
      P n {ω | ε < dist (X n ω) (precompose π (X n ω))} < ENNReal.ofReal η

theorem common_approximations_at_scale
    {I Ω Ω' : Type*} [Nonempty I] [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    (P : ℕ → Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure Q]
    (X : ℕ → Ω → BoundedPath I) (Y : Ω' → BoundedPath I) (hY : Measurable Y)
    (htight : IsTightMeasureSet {Q.map Y}) (happrox : FiniteApproximation P X)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ (S : Finset I) (π : I → S),
      (∀ᶠ n in atTop, P n {ω | 2*ε < dist (X n ω)
        (precompose (fun t ↦ (π t).val) (X n ω))} < ENNReal.ofReal η) ∧
      Q {ω | 2*ε < dist (Y ω) (precompose (fun t ↦ (π t).val) (Y ω))} < ENNReal.ofReal η := by
  obtain ⟨S,π,hπ,hx⟩ := happrox ε η hε hη
  obtain ⟨T,ρ,hρ,hy⟩ := tight_finite_approximation Q Y hY htight hε hη
  obtain ⟨U,σ,hσ,hsπ,hsρ⟩ := common_two_net_maps S T π ρ hπ hρ
  refine ⟨U,(fun t ↦ ⟨σ t,hσ t⟩),?_,?_⟩
  · filter_upwards [hx] with n hn
    apply lt_of_le_of_lt (measure_mono ?_) hn
    intro ω hω
    change ε < dist (X n ω) (precompose π (X n ω))
    by_contra hh
    exact not_lt_of_ge (refinement_error (X n ω) σ π hsπ hε.le (le_of_not_gt hh)) hω
  · apply lt_of_le_of_lt (measure_mono ?_) hy
    intro ω hω
    change ε < dist (Y ω) (precompose ρ (Y ω))
    by_contra hh
    exact not_lt_of_ge (refinement_error (Y ω) σ ρ hsρ hε.le (le_of_not_gt hh)) hω

/-- This criterion needs only the finite-dimensional limits specified
in E2. It does not replace them with a joint function-space premise. -/
theorem functional_limit_of_finite_approximation
    {I Ω Ω' : Type*} [Nonempty I] [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure Ω') [IsProbabilityMeasure Q]
    (X : ℕ → Ω → BoundedPath I) (Y : Ω' → BoundedPath I)
    (hX : ∀ n t, Measurable (fun ω ↦ X n ω t)) (hY : Measurable Y)
    (htight : IsTightMeasureSet {Q.map Y}) (happrox : FiniteApproximation P X)
    (hfinite : ∀ S : Finset I, TendstoInDistribution
      (fun n ω (s : S) ↦ X n ω s.val) atTop (fun ω (s : S) ↦ Y ω s.val) P Q)
    (f : BoundedContinuousFunction (BoundedPath I) ℝ) :
    Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean (P n) (X n) f) atTop
      (𝓝 (∫ ω, f (Y ω) ∂Q)) := by
  classical
  let r : ℕ → ℝ := fun k ↦ (1/2:ℝ)^k
  have hrpos (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose S π hx hy using (fun k ↦ common_approximations_at_scale P Q X Y hY htight happrox
    (hrpos k) (hrpos k))
  have htwice : Tendsto (fun k ↦ 2*r k) atTop (𝓝 0) := by simpa using hr.const_mul 2
  apply OuterWeakConvergence.bounded_continuous_limit_of_lipschitz P Q X Y
    (fun g hg ↦ hg.measurable.comp hY) ?_ f
  intro g hg hg0 hg1
  apply finite_approximation_upper_mean_limit P Q X Y hX
    (fun t ↦ (lp.evalCLM ℝ (fun _ : I ↦ ℝ) ∞ t).continuous.measurable.comp hY)
    S π (fun k ↦ hfinite (S k)) ?_ ?_ g hg hg0 hg1
  · intro δ η hδ hη
    obtain ⟨K,hK⟩ := eventually_atTop.mp
      ((htwice.eventually (gt_mem_nhds hδ)).and (hr.eventually (gt_mem_nhds hη)))
    refine ⟨K,fun k hk ↦ ?_⟩
    filter_upwards [hx k] with n hn
    apply (lt_of_le_of_lt (measure_mono ?_) hn).trans_le
      (ENNReal.ofReal_le_ofReal (hK k hk).2.le)
    intro ω hω
    have hb : δ < dist (X n ω) (precompose (fun t ↦ (π k t).val) (X n ω)) :=
      (path_dist_gt_iff _ _ hδ.le).mpr hω
    exact (hK k hk).1.trans hb
  · intro δ hδ
    have hevent := htwice.eventually (gt_mem_nhds hδ)
    have hupper : ∀ᶠ k in atTop,
        Q {ω | ∃ t, δ < |Y ω t-Y ω (π k t).val|} ≤ ENNReal.ofReal (r k) := by
      filter_upwards [hevent] with k hk
      apply (measure_mono ?_).trans (hy k).le
      intro ω hω
      exact hk.trans ((path_dist_gt_iff _ _ hδ.le).mpr hω)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [Function.comp_def,ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hr)
      (Eventually.of_forall fun _ ↦ zero_le) hupper

end TightFiniteLimits
end ResidualProcesses
