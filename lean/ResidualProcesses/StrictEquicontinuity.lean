import ResidualProcesses.LocalizedEquicontinuity

/-! The deterministic comparison actually gives a strict canonical-radius
bound. This permits rational-pair measurability for continuous smooth
paths, while retaining the indicator chaining constants and O3/O3-L. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace StrictEquicontinuity

theorem outer_strict_modulus_comparison
    {Ω T : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : Ω → T → T → ℝ) (X : T → Ω → ℝ)
    (d : T → T → ℝ) (hd : ∀ s t, 0 ≤ d s t) (ζ : Ω → ℝ)
    (hcmp : ∀ᵐ ω ∂P, ∀ s t, (ρ ω s t)^2 ≤ (d s t)^2+ζ ω)
    (r b : ℝ) (hr : 0 < r) :
    P {ω | ∃ s t, d s t ≤ r/2 ∧ b < |X s ω-X t ω|} ≤
      P {ω | (r/2)^2 < ζ ω}+
        P {ω | ∃ s t, ρ ω s t < r ∧ b < |X s ω-X t ω|} := by
  apply (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hcmp] with ω hω
  rintro ⟨s,t,hst,hval⟩
  by_cases he : (r/2)^2 < ζ ω
  · exact Or.inl he
  · apply Or.inr
    refine ⟨s,t,?_,hval⟩
    have hz : ζ ω ≤ (r/2)^2 := le_of_not_gt he
    have hsquare := pow_le_pow_left₀ (hd s t) hst 2
    have hc := hω s t
    nlinarith

theorem array_equicontinuity_of_strict_modulus
    {A T : Type*} [MeasurableSpace A] (P : ℕ → Measure A)
    (ρ : ℕ → A → T → T → ℝ) (X : ℕ → T → A → ℝ)
    (hmod : ∀ m K : ℕ, P m {a | ∃ s t, ρ m a s t < 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K < |X m s a-X m t a|} ≤ ENNReal.ofReal (60/(2:ℝ)^K))
    (d : T → T → ℝ) (hd : ∀ s t, 0 ≤ d s t) (ζ : ℕ → A → ℝ)
    (hcmp : ∀ m, ∀ᵐ a ∂P m, ∀ s t, (ρ m a s t)^2 ≤ (d s t)^2+ζ m a)
    (hζ : ∀ r : ℝ, 0 < r → Tendsto (fun m ↦ P m {a | r < ζ m a}) atTop (𝓝 0))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in atTop,
      P m {a | ∃ s t : T, d s t ≤ δ ∧ ε < |X m s a-X m t a|} < ENNReal.ofReal η := by
  have hηhalf : 0 < η/2 := by positivity
  obtain ⟨K,hb,hp⟩ := GaussianChaining.exists_modulus_scale hε hηhalf
  rw [GaussianChaining.modulus_budget_eq] at hb
  rw [GaussianChaining.modulus_failure_eq] at hp
  let δ := (1/(2:ℝ)^K)/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,?_⟩
  have htail := (hζ (δ^2) (sq_pos_of_pos hδ)).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hηhalf))
  filter_upwards [htail] with m hm
  have hbound := (outer_strict_modulus_comparison (P m) (ρ m) (X m)
    d hd (ζ m) (hcmp m) (1/(2:ℝ)^K) ((96*(K:ℝ)+160)/(2:ℝ)^K) (by positivity)).trans
      (add_le_add (le_refl _) (hmod m K))
  have hsub : {a | ∃ s t : T, d s t ≤ δ ∧ ε < |X m s a-X m t a|} ⊆
      {a | ∃ s t : T, d s t ≤ δ ∧ (96*(K:ℝ)+160)/(2:ℝ)^K < |X m s a-X m t a|} := by
    rintro a ⟨s,t,hst,hval⟩
    exact ⟨s,t,hst,hb.trans hval⟩
  calc
    _ ≤ P m {a | δ^2 < ζ m a}+ENNReal.ofReal (60/(2:ℝ)^K) :=
      (measure_mono hsub).trans hbound
    _ < ENNReal.ofReal (η/2)+ENNReal.ofReal (η/2) := ENNReal.add_lt_add hm hp
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add hηhalf.le hηhalf.le]
      congr 1
      ring

theorem outer_local_strict_modulus_comparison
    {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : Ω → I → I → ℝ) (X : I → Ω → ℝ)
    (d : I → I → ℝ) (hd : ∀ s t, 0 ≤ d s t) (ζ : Ω → ℝ) (E : Set Ω)
    (hcmp : ∀ ω ∈ E, ∀ s t, (ρ ω s t)^2 ≤ (d s t)^2+ζ ω)
    (r b : ℝ) (hr : 0 < r) :
    P {ω | ∃ s t, d s t ≤ r/2 ∧ b < |X s ω-X t ω|} ≤
      P Eᶜ+(P {ω | (r/2)^2 < ζ ω}+
        P {ω | ∃ s t, ρ ω s t < r ∧ b < |X s ω-X t ω|}) := by
  apply (measure_mono ?_).trans
    ((measure_union_le Eᶜ _).trans (add_le_add (le_refl _) (measure_union_le _ _)))
  rintro ω ⟨s,t,hst,hval⟩
  by_cases he : ω ∈ E
  · apply Or.inr
    by_cases hz : (r/2)^2 < ζ ω
    · exact Or.inl hz
    · apply Or.inr
      refine ⟨s,t,?_,hval⟩
      have hζ := le_of_not_gt hz
      have hsquare := pow_le_pow_left₀ (hd s t) hst 2
      have hc := hcmp ω he s t
      nlinarith
  · exact Or.inl he

/-- A vanishing sequence of exceptional-event tolerances is sufficient.
The limit superior in O3-L supplies the required eventual probability
bound, while the covariance error and Gaussian modulus have separate
vanishing bounds. No common comparison geometry is required. -/
theorem array_local_equicontinuity_of_strict_modulus
    {Ω I : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω)
    (ρ : ℕ → Ω → I → I → ℝ) (X : ℕ → I → Ω → ℝ)
    (hmod : ∀ n K : ℕ, P n {ω | ∃ s t, ρ n ω s t < 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K < |X n s ω-X n t ω|} ≤ ENNReal.ofReal (60/(2:ℝ)^K))
    (d : ℕ → I → I → ℝ) (hd : ∀ k s t, 0 ≤ d k s t)
    (γ : ℕ → ℝ) (hγ : Tendsto γ atTop (𝓝 0))
    (E : ℕ → ℕ → Set Ω) (ζ : ℕ → ℕ → Ω → ℝ)
    (hbad : ∀ k, limsup (fun n ↦ P n (E k n)ᶜ) atTop ≤ ENNReal.ofReal (γ k))
    (hcmp : ∀ k n, ∀ ω ∈ E k n, ∀ s t, (ρ n ω s t)^2 ≤ (d k s t)^2+ζ k n ω)
    (hζ : ∀ k (r : ℝ), 0 < r → Tendsto (fun n ↦ P n {ω | r < ζ k n ω}) atTop (𝓝 0))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧ ∀ᶠ n in atTop,
      P n {ω | ∃ s t, d k s t ≤ δ ∧ ε < |X n s ω-X n t ω|} < ENNReal.ofReal η := by
  have hηthird : 0 < η/3 := by positivity
  obtain ⟨k,hk⟩ := (hγ.eventually (gt_mem_nhds hηthird)).exists
  have hevent : ∀ᶠ n in atTop, P n (E k n)ᶜ < ENNReal.ofReal (η/3) :=
    eventually_lt_of_limsup_lt
      ((hbad k).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hηthird).mpr hk))
  obtain ⟨K,hb,hp⟩ := GaussianChaining.exists_modulus_scale hε hηthird
  rw [GaussianChaining.modulus_budget_eq] at hb
  rw [GaussianChaining.modulus_failure_eq] at hp
  let δ := (1/(2:ℝ)^K)/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨k,δ,hδ,?_⟩
  have htail := (hζ k (δ^2) (sq_pos_of_pos hδ)).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hηthird))
  filter_upwards [hevent,htail] with n hen htn
  have hbound := (outer_local_strict_modulus_comparison (P n) (ρ n) (X n)
    (d k) (hd k) (ζ k n) (E k n) (hcmp k n)
    (1/(2:ℝ)^K) ((96*(K:ℝ)+160)/(2:ℝ)^K) (by positivity)).trans
      (add_le_add (le_refl _) (add_le_add (le_refl _) (hmod n K)))
  have hsub : {ω | ∃ s t, d k s t ≤ δ ∧ ε < |X n s ω-X n t ω|} ⊆
      {ω | ∃ s t, d k s t ≤ δ ∧ (96*(K:ℝ)+160)/(2:ℝ)^K < |X n s ω-X n t ω|} := by
    rintro ω ⟨s,t,hst,hval⟩
    exact ⟨s,t,hst,hb.trans hval⟩
  calc
    _ ≤ P n (E k n)ᶜ+(P n {ω | δ^2 < ζ k n ω}+ENNReal.ofReal (60/(2:ℝ)^K)) :=
      (measure_mono hsub).trans hbound
    _ < ENNReal.ofReal (η/3)+(ENNReal.ofReal (η/3)+ENNReal.ofReal (η/3)) :=
      ENNReal.add_lt_add hen (ENNReal.add_lt_add htn hp)
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add hηthird.le hηthird.le,
        ← ENNReal.ofReal_add hηthird.le (by positivity)]
      congr 1
      ring

end StrictEquicontinuity
end ResidualProcesses
