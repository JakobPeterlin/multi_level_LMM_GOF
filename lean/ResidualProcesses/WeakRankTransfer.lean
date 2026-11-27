import ResidualProcesses.WeakRankCalibration

/-! Transfer of primary and conditional limits through statistic maps, used for
the finite-grid proposition (`prop:finite-grid-extension`).

* `continuitySet_map`, `conditional_map`: continuous mapping for convergence on
  continuity sets, primary and conditional;
* `slutsky_law`: if `Y_n ⇝ G` and `V_n → v` in probability (a deterministic
  limit), then `(V_n, Y_n) ⇝ δ_v ⊗ G`;
* `slutsky_conditional`: if the conditional laws `L_n(ω)` converge to `G` in
  bounded-Lipschitz distance in probability and the data-measurable parameters
  `V_n → v` in probability, then `δ_{V_n(ω)} ⊗ L_n(ω) → δ_v ⊗ G` in
  bounded-Lipschitz distance in probability ("conditional Slutsky"). -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ResidualProcesses
namespace WeakRankTransfer

open WeakRankContinuity WeakRankJoint

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A bounded continuous function of a measurable statistic is integrable. -/
theorem bcf_integrable_comp {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure Ω) [IsFiniteMeasure μ] (h : X →ᵇ ℝ) {f : Ω → X}
    (hf : Measurable f) : Integrable (fun ω ↦ h (f ω)) μ :=
  Integrable.of_bound (h.continuous.measurable.comp hf).aestronglyMeasurable ‖h‖
    (Eventually.of_forall (fun _ ↦ h.norm_coe_le_norm _))

section ContinuousMapping

variable {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F]

/-- Continuous mapping for the primary statistic, on continuity sets. -/
theorem continuitySet_map (P : ℕ → Measure Ω) (Y : ℕ → Ω → E) (G : Measure E)
    (hY : ContinuitySetConverges P Y G) (Φ : E → F) (hΦ : Continuous Φ) :
    ContinuitySetConverges P (fun n ω ↦ Φ (Y n ω)) (G.map Φ) := by
  intro A hA hfr
  have hpre : MeasurableSet (Φ ⁻¹' A) := hΦ.measurable hA
  have hfr' : G (frontier (Φ ⁻¹' A)) = 0 := by
    refine measure_mono_null (hΦ.frontier_preimage_subset A) ?_
    rw [← Measure.map_apply hΦ.measurable isClosed_frontier.measurableSet]
    exact hfr
  have h := hY (Φ ⁻¹' A) hpre hfr'
  have he : (G.map Φ).real A = G.real (Φ ⁻¹' A) := by
    rw [Measure.real, Measure.map_apply hΦ.measurable hA]; rfl
  rw [he]
  exact h

/-- Continuous mapping for the conditional laws, on continuity sets. -/
theorem conditional_map (P : ℕ → Measure Ω) (L : ℕ → Ω → Measure E) (G : Measure E)
    (hL : ConditionalContinuity P L G) (Φ : E → F) (hΦ : Continuous Φ) :
    ConditionalContinuity P (fun n ω ↦ (L n ω).map Φ) (G.map Φ) := by
  intro A hA hfr ε hε
  have hpre : MeasurableSet (Φ ⁻¹' A) := hΦ.measurable hA
  have hfr' : G (frontier (Φ ⁻¹' A)) = 0 := by
    refine measure_mono_null (hΦ.frontier_preimage_subset A) ?_
    rw [← Measure.map_apply hΦ.measurable isClosed_frontier.measurableSet]
    exact hfr
  have h := hL (Φ ⁻¹' A) hpre hfr' ε hε
  refine h.congr (fun n ↦ ?_)
  congr 1
  ext ω
  simp only [mem_ofPred_eq, Measure.real, Measure.map_apply hΦ.measurable hA]

end ContinuousMapping

section Slutsky

variable {W E : Type*} [PseudoMetricSpace W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W]
  [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Bounded random variables tending to zero in probability have vanishing
expectations (general bound `C`). -/
theorem integral_tendsto_zero_bound (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (h : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (h n)) (C : ℝ) (h0 : ∀ n ω, 0 ≤ h n ω)
    (h1 : ∀ n ω, h n ω ≤ C)
    (hp : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω | ε < h n ω}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, h n ω ∂P n) atTop (𝓝 0) := by
  by_cases hC : C ≤ 0
  · have hz : ∀ n ω, h n ω = 0 := fun n ω ↦ le_antisymm ((h1 n ω).trans hC) (h0 n ω)
    simp [hz]
  push Not at hC
  have hsc := integral_tendsto_zero P (fun n ω ↦ h n ω / C) (fun n ↦ (hm n).div_const C)
    (fun n ω ↦ div_nonneg (h0 n ω) hC.le) (fun n ω ↦ (div_le_one hC).mpr (h1 n ω))
    (fun ε hε ↦ by
      have hh := hp (ε*C) (by positivity)
      refine hh.congr (fun n ↦ ?_)
      congr 1
      ext ω
      simp only [mem_ofPred_eq]
      rw [lt_div_iff₀ hC])
  have hmul := hsc.const_mul C
  simp only [mul_zero] at hmul
  refine hmul.congr (fun n ↦ ?_)
  rw [← integral_const_mul]
  congr 1
  funext ω
  field_simp

omit [SecondCountableTopology E] in
theorem integral_dirac_prod (v : W) (G : Measure E) [IsProbabilityMeasure G] (f : W × E → ℝ)
    (hf : Continuous f) :
    (∫ x, f x ∂(Measure.dirac v).prod G) = ∫ y, f (v, y) ∂G := by
  rw [Measure.dirac_prod, integral_map (measurable_prodMk_left).aemeasurable
    hf.measurable.aestronglyMeasurable]

/-- **Slutsky's lemma** for a deterministic parameter limit. -/
theorem slutsky_law (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (V : ℕ → Ω → W) (hV : ∀ n, Measurable (V n)) (v : W)
    (hVv : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω | ε < dist (V n ω) v}) atTop (𝓝 0))
    (Y : ℕ → Ω → E) (hY : ∀ n, Measurable (Y n)) (G : Measure E) [IsProbabilityMeasure G]
    (hconv : LawConverges P Y G) :
    LawConverges P (fun n ω ↦ (V n ω, Y n ω)) ((Measure.dirac v).prod G) := by
  have hm : ∀ n, Measurable (fun ω ↦ (V n ω, Y n ω)) := fun n ↦ (hV n).prodMk (hY n)
  have hlim : Tendsto (fun n ↦ lawProb (P n) (fun ω ↦ (V n ω, Y n ω))) atTop
      (𝓝 (limitProb ((Measure.dirac v).prod G))) := by
    rw [tendsto_iff_forall_lipschitz_integral_tendsto]
    intro f ⟨C, hC⟩ ⟨K, hK⟩
    have hfc : Continuous f := hK.continuous
    have hlaw : ∀ n, (∫ x, f x ∂((lawProb (P n) (fun ω ↦ (V n ω, Y n ω)) :
        ProbabilityMeasure (W × E)) : Measure (W × E))) = ∫ ω, f (V n ω, Y n ω) ∂P n := by
      intro n
      change (∫ x, f x ∂(P n).map (fun ω ↦ (V n ω, Y n ω))) = _
      exact integral_map (hm n).aemeasurable hfc.aestronglyMeasurable
    simp only [hlaw, limitProb_toMeasure, integral_dirac_prod v G f hfc]
    -- the section at `v` is a bounded continuous function
    set g : E →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun y ↦ f (v, y), hfc.comp (continuous_const.prodMk continuous_id)⟩ C
      (fun x y ↦ hC _ _) with hg
    have hmain := hconv g
    have hdiff : Tendsto (fun n ↦ ∫ ω, |f (V n ω, Y n ω) - f (v, Y n ω)| ∂P n) atTop (𝓝 0) := by
      apply integral_tendsto_zero_bound P (fun n ω ↦ |f (V n ω, Y n ω) - f (v, Y n ω)|)
        (fun n ↦ ((hfc.measurable.comp (hm n)).sub
          (hfc.measurable.comp (measurable_const.prodMk (hY n)))).abs) C
        (fun n ω ↦ abs_nonneg _)
      · intro n ω
        have := hC (V n ω, Y n ω) (v, Y n ω)
        rwa [Real.dist_eq] at this
      · intro ε hε
        by_cases hK0 : (K : ℝ) = 0
        · have hz : ∀ n, {ω | ε < |f (V n ω, Y n ω) - f (v, Y n ω)|} = ∅ := by
            intro n
            ext ω
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
            have := hK.dist_le_mul (V n ω, Y n ω) (v, Y n ω)
            rw [hK0, zero_mul, Real.dist_eq] at this
            linarith
          simp [hz]
        have hKpos : 0 < (K : ℝ) := lt_of_le_of_ne K.coe_nonneg (Ne.symm hK0)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (hVv (ε / K) (by positivity)) (fun _ ↦ zero_le) (fun n ↦ measure_mono ?_)
        intro ω hω
        simp only [mem_ofPred_eq] at hω ⊢
        have := hK.dist_le_mul (V n ω, Y n ω) (v, Y n ω)
        rw [Real.dist_eq, dist_prod_same_right] at this
        rw [div_lt_iff₀ hKpos]
        nlinarith
    have hint : ∀ n, Integrable (fun ω ↦ f (V n ω, Y n ω) - f (v, Y n ω)) (P n) := by
      intro n
      apply Integrable.of_bound ((hfc.measurable.comp (hm n)).sub
          (hfc.measurable.comp (measurable_const.prodMk (hY n)))).aestronglyMeasurable C
      exact Eventually.of_forall (fun ω ↦ by
        rw [Real.norm_eq_abs]
        have := hC (V n ω, Y n ω) (v, Y n ω)
        rwa [Real.dist_eq] at this)
    have hsmall : Tendsto (fun n ↦ ∫ ω, (f (V n ω, Y n ω) - f (v, Y n ω)) ∂P n) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n ↦ norm_integral_le_integral_norm _) hdiff
    have hsum := hsmall.add hmain
    rw [zero_add] at hsum
    refine hsum.congr (fun n ↦ ?_)
    have hgi : Integrable (fun ω ↦ g (Y n ω)) (P n) := bcf_integrable_comp (P n) g (hY n)
    rw [← integral_add (hint n) hgi]
    congr 1
    funext ω
    simp [hg]
  intro f
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) f
  have hlaw : ∀ n, (∫ x, f x ∂((lawProb (P n) (fun ω ↦ (V n ω, Y n ω)) :
      ProbabilityMeasure (W × E)) : Measure (W × E))) = ∫ ω, f (V n ω, Y n ω) ∂P n := by
    intro n
    change (∫ x, f x ∂(P n).map (fun ω ↦ (V n ω, Y n ω))) = _
    exact integral_map (hm n).aemeasurable f.continuous.aestronglyMeasurable
  simpa only [hlaw, limitProb_toMeasure] using h

/-- **Conditional Slutsky** in the bounded-Lipschitz formulation. -/
theorem slutsky_conditional (P : ℕ → Measure Ω) (V : ℕ → Ω → W) (v : W)
    (hVv : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω | ε < dist (V n ω) v}) atTop (𝓝 0))
    (L : ℕ → Ω → Measure E) [∀ n ω, IsProbabilityMeasure (L n ω)]
    (G : Measure E) [IsProbabilityMeasure G] (hBL : ConditionalBL P L G) :
    ConditionalBL P (fun n ω ↦ (Measure.dirac (V n ω)).prod (L n ω))
      ((Measure.dirac v).prod G) := by
  intro ε hε
  have hsum := (hVv (ε/2) (by positivity)).add (hBL (ε/2) (by positivity))
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) (fun n ↦ (measure_mono ?_).trans (measure_union_le _ _))
  rintro ω ⟨h, hl, hb, hgap⟩
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_exists, not_and] at hcon
  obtain ⟨hdist, hBLω⟩ := hcon
  have hcont : Continuous (fun y : E ↦ (v, y)) := continuous_const.prodMk continuous_id
  set h' : E →ᵇ ℝ := h.compContinuous ⟨fun y ↦ (v, y), hcont⟩ with hh'
  have hl' : LipschitzWith 1 h' := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have := hl.dist_le_mul (v, x) (v, y)
    simpa [hh', dist_prod_same_left] using this
  have hb' : ∀ y, |h' y| ≤ 1 := fun y ↦ hb _
  have h1 := hBLω h' hl' hb'
  have hcV : Continuous (fun y : E ↦ (V n ω, y)) := continuous_const.prodMk continuous_id
  rw [integral_dirac_prod (V n ω) (L n ω) h h.continuous,
    integral_dirac_prod v G h h.continuous] at hgap
  have hshift : |(∫ y, h (V n ω, y) ∂L n ω) - ∫ y, h (v, y) ∂L n ω| ≤ dist (V n ω) v := by
    rw [← integral_sub (bcf_integrable_comp (L n ω) h hcV.measurable)
      (bcf_integrable_comp (L n ω) h hcont.measurable)]
    calc |∫ y, (h (V n ω, y) - h (v, y)) ∂L n ω| ≤ ∫ y, |h (V n ω, y) - h (v, y)| ∂L n ω :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _y, dist (V n ω) v ∂L n ω := by
          apply integral_mono_of_nonneg (Eventually.of_forall (fun _ ↦ abs_nonneg _))
            (integrable_const _)
          apply Eventually.of_forall
          intro y
          have := hl.dist_le_mul (V n ω, y) (v, y)
          simpa [Real.dist_eq, dist_prod_same_right] using this
      _ = dist (V n ω) v := by simp
  have h1' : |(∫ y, h (v, y) ∂L n ω) - ∫ y, h (v, y) ∂G| ≤ ε/2 := by simpa [hh'] using h1
  have htri := abs_sub_le (∫ y, h (V n ω, y) ∂L n ω) (∫ y, h (v, y) ∂L n ω) (∫ y, h (v, y) ∂G)
  linarith

end Slutsky

end WeakRankTransfer
end ResidualProcesses
