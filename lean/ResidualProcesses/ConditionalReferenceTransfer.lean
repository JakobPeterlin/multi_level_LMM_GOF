import ResidualProcesses.ConditionalStatisticReplacement

/-! The actual secondary law inherits anti-concentration from its coupled
Gaussian core. A second coupling joins primary and secondary directly, so
growing-bootstrap calibration need not replace every reference row. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace ConditionalReferenceTransfer

/-- Closed concentration intervals transfer through a coupling, with a
larger core interval and the probability of a large coupling error. -/
theorem interval_coupling_bound {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (X Y : Ω → ℝ) (x r : ℝ) :
    Q.real {ω | |X ω-x| ≤ r} ≤
      Q.real {ω | r < |X ω-Y ω|}+Q.real {ω | |Y ω-x| ≤ 2*r} := by
  have hs : {ω | |X ω-x| ≤ r} ⊆ {ω | r < |X ω-Y ω|} ∪ {ω | |Y ω-x| ≤ 2*r} := by
    intro ω hω
    by_cases he : r < |X ω-Y ω|
    · exact Or.inl he
    · right
      have ht := abs_sub_le (Y ω) (X ω) x
      rw [abs_sub_comm (Y ω) (X ω)] at ht
      change |X ω-x| ≤ r at hω
      have hh := le_of_not_gt he
      change |Y ω-x| ≤ 2*r
      linarith
  exact (measureReal_mono (μ := Q) hs (measure_ne_top Q _)).trans (measureReal_union_le _ _)

/-- Uniform conditional anti-concentration passes to the actual secondary
law from a coupled core with vanishing conditional error probability. -/
theorem uniform_anti_concentration_transfer {E : Type*} [MeasurableSpace E]
    (P : ℕ → Measure E) [∀ n, IsProbabilityMeasure (P n)]
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
    (Q : (n : ℕ) → E → Measure (Ω n)) [∀ n e, IsProbabilityMeasure (Q n e)]
    (X Y : (n : ℕ) → E → Ω n → ℝ)
    (herr : ∀ r γ : ℝ, 0 < r → 0 < γ →
      Tendsto (fun n ↦ P n {e | γ < (Q n e).real {z | r < |X n e z-Y n e z|}}) atTop (𝓝 0))
    (hac : ∀ η γ : ℝ, 0 < η → 0 < γ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
      P n {e | ∃ x : ℝ, η ≤ (Q n e).real {z | |Y n e z-x| ≤ r}}<ENNReal.ofReal γ) :
    ∀ η γ : ℝ, 0 < η → 0 < γ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
      P n {e | ∃ x : ℝ, η ≤ (Q n e).real {z | |X n e z-x| ≤ r}}<ENNReal.ofReal γ := by
  intro η γ hη hγ
  obtain ⟨r,hr,hband⟩ := hac (η/2) (γ/2) (by positivity) (by positivity)
  have he := (herr (r/2) (η/2) (by positivity) (by positivity)).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ≥0∞)<ENNReal.ofReal (γ/2)))
  refine ⟨r/2,by positivity,?_⟩
  filter_upwards [hband,he] with n hn he
  have hsub : {e | ∃ x : ℝ, η ≤ (Q n e).real {z | |X n e z-x| ≤ r/2}} ⊆
      {e | η/2 < (Q n e).real {z | r/2 < |X n e z-Y n e z|}} ∪
      {e | ∃ x : ℝ, η/2 ≤ (Q n e).real {z | |Y n e z-x| ≤ r}} := by
    rintro e ⟨x,hx⟩
    by_contra hh
    have h1 : (Q n e).real {z | r/2 < |X n e z-Y n e z|} ≤ η/2 :=
      le_of_not_gt (fun h ↦ hh (Or.inl h))
    have h2 : (Q n e).real {z | |Y n e z-x| ≤ r}<η/2 :=
      lt_of_not_ge (fun h ↦ hh (Or.inr ⟨x,h⟩))
    have hb := interval_coupling_bound (Q n e) (X n e) (Y n e) x (r/2)
    rw [show 2*(r/2)=r by ring] at hb
    linarith
  calc
    _ ≤ P n {e | η/2 < (Q n e).real {z | r/2 < |X n e z-Y n e z|}}+
        P n {e | ∃ x : ℝ, η/2 ≤ (Q n e).real {z | |Y n e z-x| ≤ r}} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ < ENNReal.ofReal (γ/2)+ENNReal.ofReal (γ/2) := ENNReal.add_lt_add he hn
    _ = ENNReal.ofReal γ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves]

/-- Two conditional couplings to a common core give one direct vanishing
primary--secondary error. This is independent of bootstrap sample size. -/
theorem conditional_coupling_transitive {E : Type*} [MeasurableSpace E]
    (P : ℕ → Measure E) [∀ n, IsProbabilityMeasure (P n)]
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
    (Q : (n : ℕ) → E → Measure (Ω n)) [∀ n e, IsProbabilityMeasure (Q n e)]
    (X Y Z : (n : ℕ) → E → Ω n → ℝ)
    (hXY : ∀ r γ : ℝ, 0 < r → 0 < γ →
      Tendsto (fun n ↦ P n {e | γ < (Q n e).real {z | r < |X n e z-Y n e z|}}) atTop (𝓝 0))
    (hYZ : ∀ r γ : ℝ, 0 < r → 0 < γ →
      Tendsto (fun n ↦ P n {e | γ < (Q n e).real {z | r < |Y n e z-Z n e z|}}) atTop (𝓝 0)) :
    ∀ r γ : ℝ, 0 < r → 0 < γ →
      Tendsto (fun n ↦ P n {e | γ < (Q n e).real {z | r < |X n e z-Z n e z|}}) atTop (𝓝 0) := by
  intro r γ hr hγ
  have hi n e : (Q n e).real {z | r < |X n e z-Z n e z|} ≤
      (Q n e).real {z | r/2 < |X n e z-Y n e z|}+(Q n e).real {z | r/2 < |Y n e z-Z n e z|} := by
    apply (measureReal_mono (μ := Q n e) ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    intro z hz
    by_cases h : r/2 < |X n e z-Y n e z|
    · exact Or.inl h
    · right
      have hle := le_of_not_gt h
      have ht := abs_sub_le (X n e z) (Y n e z) (Z n e z)
      change r < |X n e z-Z n e z| at hz
      change r/2 < |Y n e z-Z n e z|
      linarith
  have ho n : P n {e | γ < (Q n e).real {z | r < |X n e z-Z n e z|}} ≤
      P n {e | γ/2 < (Q n e).real {z | r/2 < |X n e z-Y n e z|}}+
      P n {e | γ/2 < (Q n e).real {z | r/2 < |Y n e z-Z n e z|}} := by
    apply (measure_mono ?_).trans (measure_union_le _ _)
    intro e he
    by_cases h : γ/2 < (Q n e).real {z | r/2 < |X n e z-Y n e z|}
    · exact Or.inl h
    · right
      have hle := le_of_not_gt h
      have hh := hi n e
      change γ < (Q n e).real {z | r < |X n e z-Z n e z|} at he
      change γ/2 < (Q n e).real {z | r/2 < |Y n e z-Z n e z|}
      linarith
  have hh := (hXY (r/2) (γ/2) (by positivity) (by positivity)).add
    (hYZ (r/2) (γ/2) (by positivity) (by positivity))
  simp only [add_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ ↦ bot_le) ho

end ConditionalReferenceTransfer
end ResidualProcesses
