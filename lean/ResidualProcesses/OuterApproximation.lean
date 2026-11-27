import ResidualProcesses.TightFiniteLimits

/-! A full outer weak limit with a tight candidate supplies deterministic
finite-coordinate approximation of the original processes. The proof
uses bounded continuous cutoff tests, not source-map measurability. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace OuterApproximation

open BoundedProcesses CompactPathApproximation TightFiniteLimits OuterExpectation OuterWeakConvergence

theorem outer_event_le_upper_mean {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : Set Ω) (f : Ω → ℝ)
    (hf1 : ∀ ω, f ω ≤ 1) (hs : ∀ ω ∈ s, f ω = 1) :
    P.real s ≤ upperMean P f := by
  have hle : s.indicator (fun _ ↦ (1:ℝ≥0∞)) ≤ (fun ω ↦ ENNReal.ofReal (f ω)) := by
    intro ω
    by_cases hω : ω ∈ s
    · simp [Set.indicator_of_mem hω,hs ω hω]
    · simp [Set.indicator_of_notMem hω]
  have h := upper_integral_mono (μ := P) hle
  rw [upper_integral_indicator] at h
  exact ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.one_ne_top (upper_integral_le_one P f hf1)) h

/-- Oracle weak convergence and tightness already imply the finite
approximation premise used in the general estimation transfer theorem. -/
theorem finite_approximation_of_outer_limit
    {I Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure Ω') [IsProbabilityMeasure Q]
    (X : ℕ → Ω → BoundedPath I) (Y : Ω' → BoundedPath I)
    (hY : Measurable Y) (htight : IsTightMeasureSet {Q.map Y})
    (hlim : ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
      Tendsto (fun n ↦ boundedUpperMean (P n) (X n) f) atTop (𝓝 (∫ ω, f (Y ω) ∂Q))) :
    FiniteApproximation P X := by
  intro ε η hε hη
  let δ := ε*(η/4)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨S,π,hπ,hy⟩ := tight_finite_approximation Q Y hY htight hδ
    (by positivity : 0 < η/4)
  let f : BoundedPath I → ℝ := fun x ↦ min 1 (dist x (precompose π x)/ε)
  have hf0 (x : BoundedPath I) : 0 ≤ f x := le_min zero_le_one (by positivity)
  have hf1 (x : BoundedPath I) : f x ≤ 1 := min_le_left _ _
  have hfc : Continuous f := continuous_const.min
    ((continuous_id.dist (precomposeCLM π).continuous).div_const ε)
  let g : BoundedContinuousFunction (BoundedPath I) ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨f,hfc⟩ 1 (by
      intro x y
      change dist (f x) (f y) ≤ 1
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [hf0 x,hf0 y,hf1 x,hf1 y])
  have hg (x : BoundedPath I) : g x = f x := rfl
  have htarget : (∫ ω, g (Y ω) ∂Q) < η := by
    have hb := upper_mean_perturbation Q (fun ω ↦ f (Y ω)) (fun _ ↦ 0)
      (fun ω ↦ hf1 (Y ω)) (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
      (show 0 ≤ η/4 by positivity) {ω | δ < dist (Y ω) (precompose π (Y ω))} (by
        intro ω hω
        have hd : dist (Y ω) (precompose π (Y ω)) ≤ δ := le_of_not_gt hω
        change min 1 (dist (Y ω) (precompose π (Y ω))/ε) ≤ 0+η/4
        apply (min_le_right _ _).trans
        rw [zero_add,div_le_iff₀ hε]
        dsimp [δ] at hd
        nlinarith)
    have hz : upperMean Q (fun _ ↦ (0:ℝ)) = 0 := by simp [upperMean,upper_integral_const]
    have hm : Measurable (fun ω ↦ f (Y ω)) := hfc.measurable.comp hY
    rw [hz,zero_add,upper_mean_eq_integral Q (fun ω ↦ f (Y ω)) hm
      (fun ω ↦ hf0 (Y ω))] at hb
    have hp : Q.real {ω | δ < dist (Y ω) (precompose π (Y ω))} < η/4 := by
      have ht := (ENNReal.toReal_lt_toReal (measure_ne_top Q _) ENNReal.ofReal_ne_top).mpr hy
      simpa only [Measure.real,ENNReal.toReal_ofReal (by positivity : 0 ≤ η/4)] using ht
    simp only [hg]
    linarith
  have hmeans (n : ℕ) : boundedUpperMean (P n) (X n) g =
      upperMean (P n) (fun ω ↦ f (X n ω)) := by
    have h := bounded_upper_mean_valid_shift (P n) (X n) g (M := 0)
      (fun ω ↦ by simpa only [add_zero,hg] using hf0 (X n ω))
    simpa only [add_zero,sub_zero,hg] using h
  have hbound := (hlim g).eventually (gt_mem_nhds htarget)
  refine ⟨S,π,hπ,?_⟩
  filter_upwards [hbound] with n hn
  rw [hmeans] at hn
  have hb := outer_event_le_upper_mean (P n)
    {ω | ε < dist (X n ω) (precompose π (X n ω))} (fun ω ↦ f (X n ω))
    (fun ω ↦ hf1 (X n ω)) (by
      intro ω hω
      change min 1 (dist (X n ω) (precompose π (X n ω))/ε) = 1
      apply min_eq_left
      apply (le_div_iff₀ hε).mpr
      simpa only [one_mul] using hω.le)
  apply (ENNReal.toReal_lt_toReal (measure_ne_top (P n) _) ENNReal.ofReal_ne_top).mp
  simpa only [Measure.real,ENNReal.toReal_ofReal hη.le] using hb.trans_lt hn

end OuterApproximation
end ResidualProcesses
