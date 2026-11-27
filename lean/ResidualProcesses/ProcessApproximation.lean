import ResidualProcesses.ConditionalIndicators

/-! Deterministic finite approximation and random-index replacement in
outer probability. The random index maps may depend on the whole sample,
including the Gaussian marks and the fitted ML/REML estimates. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped BigOperators NNReal ENNReal

namespace ResidualProcesses
namespace ProcessApproximation

/-- A uniformly negligible perturbation preserves asymptotic
equicontinuity. The bound uses outer measures and requires no
measurability or independence of either process. -/
theorem equicontinuity_of_uniform_replacement
    {Ω T : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (X Y : ℕ → Ω → T → ℝ) (d : T → T → ℝ)
    (hmod : ∀ ε γ : ℝ, 0 < ε → 0 < γ → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, μ n {ω | ∃ s t, d s t ≤ δ ∧ ε < |Y n ω s-Y n ω t|} <
        ENNReal.ofReal γ)
    (herr : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n ↦ μ n {ω | ∃ t, ε < |X n ω t-Y n ω t|}) atTop (𝓝 0))
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      μ n {ω | ∃ s t, d s t ≤ δ ∧ ε < |X n ω s-X n ω t|} < ENNReal.ofReal γ := by
  obtain ⟨δ,hδ,hm⟩ := hmod (ε/2) (γ/2) (by positivity) (by positivity)
  have he := (herr (ε/4) (by positivity)).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (show 0 < γ/2 by positivity)))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hm,he] with n hn hne
  have hsub : {ω | ∃ s t, d s t ≤ δ ∧ ε < |X n ω s-X n ω t|} ⊆
      {ω | ∃ s t, d s t ≤ δ ∧ ε/2 < |Y n ω s-Y n ω t|} ∪
      {ω | ∃ t, ε/4 < |X n ω t-Y n ω t|} := by
    rintro ω ⟨s,t,hst,ht⟩
    by_cases hm : ε/2 < |Y n ω s-Y n ω t|
    · exact Or.inl ⟨s,t,hst,hm⟩
    by_cases he : ∃ u, ε/4 < |X n ω u-Y n ω u|
    · exact Or.inr he
    push Not at he
    have hs := abs_le.mp (he s)
    have ht' := abs_le.mp (he t)
    have hy := abs_le.mp (le_of_not_gt hm)
    have hb : |X n ω s-X n ω t| ≤ ε := abs_le.mpr ⟨by linarith,by linarith⟩
    exact (not_lt_of_ge hb ht).elim
  calc
    _ ≤ _ := (measure_mono hsub).trans (measure_union_le _ _)
    _ < ENNReal.ofReal (γ/2)+ENNReal.ofReal (γ/2) := ENNReal.add_lt_add hn hne
    _ = ENNReal.ofReal γ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- A small stochastic modulus controls a data-dependent index change.
This set inclusion uses no measurability or independence of the maps. -/
theorem random_index_event_inclusion
    {Ω T S : Type*} (X : T → Ω → ℝ) (d : T → T → ℝ)
    (p q : Ω → S → T) (δ ε : ℝ) :
    {ω | ∃ t, ε < |X (p ω t) ω-X (q ω t) ω|} ⊆
      {ω | ∃ t, δ < d (p ω t) (q ω t)} ∪
      {ω | ∃ s t, d s t ≤ δ ∧ ε < |X s ω-X t ω|} := by
  rintro ω ⟨t,ht⟩
  by_cases h : δ < d (p ω t) (q ω t)
  · exact Or.inl ⟨t,h⟩
  · exact Or.inr ⟨p ω t,q ω t,le_of_not_gt h,ht⟩

/-- Asymptotic equicontinuity and uniform index convergence imply uniform
marked-process replacement. Both events are interpreted as outer measure. -/
theorem random_index_replacement
    {Ω T S : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (X : ℕ → T → Ω → ℝ) (d : T → T → ℝ)
    (p q : ℕ → Ω → S → T)
    (hmod : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, μ n {ω | ∃ s t, d s t ≤ δ ∧ ε < |X n s ω-X n t ω|} <
        ENNReal.ofReal η)
    (hindex : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n ↦ μ n {ω | ∃ t, δ < d (p n ω t) (q n ω t)}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ μ n {ω | ∃ t, ε < |X n (p n ω t) ω-X n (q n ω t) ω|})
      atTop (𝓝 0) := by
  have hsmall (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop,
      μ n {ω | ∃ t, ε < |X n (p n ω t) ω-X n (q n ω t) ω|} < ENNReal.ofReal η := by
    have hhalf : 0 < η/2 := by positivity
    obtain ⟨δ,hδ,hm⟩ := hmod ε (η/2) hε hhalf
    have hi := (hindex δ hδ).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hhalf))
    filter_upwards [hm,hi] with n hm hi
    calc
      _ ≤ μ n ({ω | ∃ t, δ < d (p n ω t) (q n ω t)} ∪
          {ω | ∃ s t, d s t ≤ δ ∧ ε < |X n s ω-X n t ω|}) :=
        measure_mono (random_index_event_inclusion (X n) d (p n) (q n) δ ε)
      _ ≤ μ n {ω | ∃ t, δ < d (p n ω t) (q n ω t)}+
          μ n {ω | ∃ s t, d s t ≤ δ ∧ ε < |X n s ω-X n t ω|} := measure_union_le _ _
      _ < ENNReal.ofReal (η/2)+ENNReal.ofReal (η/2) := ENNReal.add_lt_add hi hm
      _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add hhalf.le hhalf.le]
        congr 1
        ring
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  by_cases ht : η = ∞
  · simp [ht]
  · have hr := ENNReal.toReal_pos hη.ne' ht
    filter_upwards [hsmall η.toReal hr] with n hn
    simpa only [ENNReal.ofReal_toReal ht] using hn.le

/-- Total boundedness expressed by finite nets constructs a deterministic
finite-range map. No measurable selection is required for outer bounds. -/
theorem finite_net_map {T : Type*} (d : T → T → ℝ) (δ : ℝ)
    (hnet : ∃ S : Finset T, ∀ t, ∃ s ∈ S, d t s ≤ δ) :
    ∃ (S : Finset T) (π : T → T), (∀ t, π t ∈ S) ∧ ∀ t, d t (π t) ≤ δ := by
  classical
  obtain ⟨S,hs⟩ := hnet
  choose π hmem herr using hs
  exact ⟨S,π,hmem,herr⟩

/-- Uniform equicontinuity gives deterministic finite approximations at
every requested error and probability tolerance. This is the input to
the function-space tightness criterion, not that criterion as an axiom. -/
theorem finite_approximation_of_equicontinuity
    {Ω T : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (X : ℕ → T → Ω → ℝ) (d : T → T → ℝ)
    (hnet : ∀ δ : ℝ, 0 < δ → ∃ S : Finset T, ∀ t, ∃ s ∈ S, d t s ≤ δ)
    (hmod : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, μ n {ω | ∃ s t, d s t ≤ δ ∧ ε < |X n s ω-X n t ω|} <
        ENNReal.ofReal η)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ (S : Finset T) (π : T → T), (∀ t, π t ∈ S) ∧ ∀ᶠ n in atTop,
      μ n {ω | ∃ t, ε < |X n t ω-X n (π t) ω|} < ENNReal.ofReal η := by
  obtain ⟨δ,hδ,hm⟩ := hmod ε η hε hη
  obtain ⟨S,π,hmem,herr⟩ := finite_net_map d δ (hnet δ hδ)
  refine ⟨S,π,hmem,?_⟩
  filter_upwards [hm] with n hn
  apply lt_of_le_of_lt (measure_mono ?_) hn
  rintro ω ⟨t,ht⟩
  exact ⟨t,π t,herr t,ht⟩

/-- A sequence of deterministic nets with vanishing mesh gives the
uniform-in-resolution approximation premise of convergence together. -/
theorem net_sequence_approximation
    {Ω T : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (X : ℕ → T → Ω → ℝ) (d : T → T → ℝ)
    (π : ℕ → T → T) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hnet : ∀ k t, d t (π k t) ≤ r k)
    (hmod : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, μ n {ω | ∃ s t, d s t ≤ δ ∧ ε < |X n s ω-X n t ω|} <
        ENNReal.ofReal η)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ᶠ n in atTop,
      μ n {ω | ∃ t, ε < |X n t ω-X n (π k t) ω|} < ENNReal.ofReal η := by
  obtain ⟨δ,hδ,hm⟩ := hmod ε η hε hη
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hr.eventually (gt_mem_nhds hδ))
  refine ⟨K,?_⟩
  intro k hk
  filter_upwards [hm] with n hn
  apply lt_of_le_of_lt (measure_mono ?_) hn
  rintro ω ⟨t,ht⟩
  exact ⟨t,π k t,(hnet k t).trans (hK k hk).le,ht⟩

end ProcessApproximation
end ResidualProcesses
