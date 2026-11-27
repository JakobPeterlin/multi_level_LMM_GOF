import ResidualProcesses.ScaleUnconditionalCalibration
import ResidualProcesses.GaussianSeminorm

/-! Continuity sets for the weak-convergence assembly of the data-driven
scale corollary (`cor:data-driven-minp`, main-text `cor:scale-main`).

The corollary assumes that the primary statistic vectors converge in law and
that the conditional law of a secondary vector converges, in probability and
in bounded-Lipschitz distance, to the same deterministic law `Q`.  Every
argument below only uses the consequences of these hypotheses for
`Q`-continuity sets, i.e. measurable sets whose frontier is `Q`-null:

* `bl_continuity_set`: bounded-Lipschitz closeness to `Q` forces closeness of
  the probabilities of a fixed `Q`-continuity set (via thickened indicators);
* `conditional_of_bl`: hence the paper's conditional bounded-Lipschitz
  hypothesis implies conditional convergence on every continuity set;
* `primary_of_law`: convergence in law of the primary statistic implies
  convergence on every continuity set (portmanteau);
* `law_of_primary`: conversely, convergence on continuity sets implies
  convergence of all bounded continuous expectations (portmanteau). -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ResidualProcesses
namespace WeakRankContinuity

section Thickening

variable {E : Type*} [PseudoMetricSpace E]

/-- The thickened indicator of `F` at radius `δ`, multiplied by `δ`: a real
bounded continuous function with values in `[0, δ]` and Lipschitz constant one. -/
noncomputable def scaledThick {δ : ℝ} (hδ : 0 < δ) (F : Set E) : E →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ δ * ((thickenedIndicator hδ F x : ℝ≥0) : ℝ),
      continuous_const.mul (NNReal.continuous_coe.comp (thickenedIndicator hδ F).continuous)⟩
    δ (by
      intro x y
      have hx0 : (0 : ℝ) ≤ (thickenedIndicator hδ F x : ℝ) := NNReal.coe_nonneg _
      have hy0 : (0 : ℝ) ≤ (thickenedIndicator hδ F y : ℝ) := NNReal.coe_nonneg _
      have hx1 : (thickenedIndicator hδ F x : ℝ) ≤ 1 := by
        exact_mod_cast thickenedIndicator_le_one hδ F x
      have hy1 : (thickenedIndicator hδ F y : ℝ) ≤ 1 := by
        exact_mod_cast thickenedIndicator_le_one hδ F y
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      rw [abs_le]
      constructor <;> nlinarith)

theorem scaledThick_apply {δ : ℝ} (hδ : 0 < δ) (F : Set E) (x : E) :
    scaledThick hδ F x = δ * ((thickenedIndicator hδ F x : ℝ≥0) : ℝ) := rfl

theorem scaledThick_nonneg {δ : ℝ} (hδ : 0 < δ) (F : Set E) (x : E) :
    0 ≤ scaledThick hδ F x :=
  mul_nonneg hδ.le (NNReal.coe_nonneg _)

theorem scaledThick_le {δ : ℝ} (hδ : 0 < δ) (F : Set E) (x : E) :
    scaledThick hδ F x ≤ δ := by
  rw [scaledThick_apply]
  have h1 : (thickenedIndicator hδ F x : ℝ) ≤ 1 := by
    exact_mod_cast thickenedIndicator_le_one hδ F x
  nlinarith [NNReal.coe_nonneg (thickenedIndicator hδ F x)]

theorem scaledThick_lipschitz {δ : ℝ} (hδ : 0 < δ) (F : Set E) :
    LipschitzWith 1 (scaledThick hδ F) := by
  have hl := lipschitzWith_thickenedIndicator hδ F
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := hl.dist_le_mul x y
  rw [scaledThick_apply, scaledThick_apply, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hδ]
  have hc : dist (thickenedIndicator hδ F x) (thickenedIndicator hδ F y) =
      |((thickenedIndicator hδ F x : ℝ≥0) : ℝ) - ((thickenedIndicator hδ F y : ℝ≥0) : ℝ)| := by
    rw [NNReal.dist_eq]
  rw [hc] at h
  have hinv : ((δ.toNNReal⁻¹ : ℝ≥0) : ℝ) = δ⁻¹ := by
    rw [NNReal.coe_inv, Real.coe_toNNReal _ hδ.le]
  rw [hinv] at h
  calc δ * |((thickenedIndicator hδ F x : ℝ≥0) : ℝ) - ((thickenedIndicator hδ F y : ℝ≥0) : ℝ)|
      ≤ δ * (δ⁻¹ * dist x y) := mul_le_mul_of_nonneg_left h hδ.le
    _ = ((1 : ℝ≥0) : ℝ) * dist x y := by field_simp; simp

theorem scaledThick_abs_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (F : Set E) (y : E) :
    |scaledThick hδ F y| ≤ 1 := by
  rw [abs_of_nonneg (scaledThick_nonneg hδ F y)]
  exact (scaledThick_le hδ F y).trans hδ1

/-- `δ` times the indicator of `F` lies below the scaled thickened indicator. -/
theorem indicator_le_scaledThick {δ : ℝ} (hδ : 0 < δ) (F : Set E) (x : E) :
    F.indicator (fun _ ↦ δ) x ≤ scaledThick hδ F x := by
  by_cases hx : x ∈ F
  · rw [indicator_of_mem hx, scaledThick_apply]
    have h := indicator_le_thickenedIndicator hδ F x
    rw [indicator_of_mem hx] at h
    have h' : (1 : ℝ) ≤ (thickenedIndicator hδ F x : ℝ) := by exact_mod_cast h
    nlinarith
  · rw [indicator_of_notMem hx]
    exact scaledThick_nonneg hδ F x

variable [MeasurableSpace E] [OpensMeasurableSpace E]

/-- A probability measure that is bounded-Lipschitz close to `Q` gives a closed
set at most slightly more mass than `Q` does.  The closeness threshold depends
only on `Q`, the set and the tolerance. -/
theorem closed_upper (Q : Measure E) [IsProbabilityMeasure Q] {F : Set E} (hF : IsClosed F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ ρ : Measure E, IsProbabilityMeasure ρ →
      (∀ h : E →ᵇ ℝ, LipschitzWith 1 h → (∀ y, |h y| ≤ 1) →
        |(∫ x, h x ∂ρ) - ∫ x, h x ∂Q| ≤ d) →
      ρ.real F ≤ Q.real F + ε := by
  have hlim := tendsto_integral_thickenedIndicator_of_isClosed Q hF
    (δs := fun n : ℕ ↦ 1/((n : ℝ)+1)) (fun n ↦ by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (by linarith : Q.real F < Q.real F + ε/2))).exists
  set δ : ℝ := 1/((n : ℝ)+1) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδdef, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine ⟨δ*ε/2, by positivity, ?_⟩
  intro ρ hρ hBL
  have hS := hBL (scaledThick hδ F) (scaledThick_lipschitz hδ F) (scaledThick_abs_le hδ hδ1 F)
  -- the integral of the scaled test under `Q`
  have hQS : (∫ x, scaledThick hδ F x ∂Q) =
      δ * ∫ x, ((thickenedIndicator hδ F x : ℝ≥0) : ℝ) ∂Q := by
    simp only [scaledThick_apply]
    rw [integral_const_mul]
  -- the indicator lower bound under `ρ`
  have hρS : δ * ρ.real F ≤ ∫ x, scaledThick hδ F x ∂ρ := by
    have hint : (∫ x, F.indicator (fun _ ↦ δ) x ∂ρ) = δ * ρ.real F := by
      rw [integral_indicator_const _ hF.measurableSet, smul_eq_mul, mul_comm]
    rw [← hint]
    apply integral_mono ((integrable_const δ).indicator hF.measurableSet)
      ((scaledThick hδ F).integrable ρ)
    exact indicator_le_scaledThick hδ F
  have hup := (abs_le.mp hS).2
  have hfin : δ * ρ.real F < δ * (Q.real F + ε) := by
    have hn' : (∫ x, ((thickenedIndicator hδ F x : ℝ≥0) : ℝ) ∂Q) < Q.real F + ε/2 := hn
    have := mul_lt_mul_of_pos_left hn' hδ
    nlinarith
  exact (mul_le_mul_iff_right₀ hδ).mp hfin.le

/-- **Continuity sets and bounded-Lipschitz closeness.**  If `Q(∂A) = 0`, then
every probability measure that is sufficiently close to `Q` in bounded-Lipschitz
distance gives `A` almost the same mass. -/
theorem bl_continuity_set (Q : Measure E) [IsProbabilityMeasure Q] {A : Set E}
    (hA : MeasurableSet A) (hfr : Q (frontier A) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ ρ : Measure E, IsProbabilityMeasure ρ →
      (∀ h : E →ᵇ ℝ, LipschitzWith 1 h → (∀ y, |h y| ≤ 1) →
        |(∫ x, h x ∂ρ) - ∫ x, h x ∂Q| ≤ d) →
      |ρ.real A - Q.real A| ≤ ε := by
  obtain ⟨d₁, hd₁, h₁⟩ := closed_upper Q (isClosed_closure (s := A)) hε
  obtain ⟨d₂, hd₂, h₂⟩ := closed_upper Q (isClosed_closure (s := Aᶜ)) hε
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, ?_⟩
  intro ρ hρ hBL
  have hc₁ : Q.real (closure A) = Q.real A := by
    simp only [Measure.real, measure_closure_of_null_frontier hfr]
  have hc₂ : Q.real (closure Aᶜ) = Q.real Aᶜ := by
    have hfr' : Q (frontier Aᶜ) = 0 := by rwa [frontier_compl]
    simp only [Measure.real, measure_closure_of_null_frontier hfr']
  have hu₁ := h₁ ρ hρ (fun h hl hb ↦ (hBL h hl hb).trans (min_le_left _ _))
  have hu₂ := h₂ ρ hρ (fun h hl hb ↦ (hBL h hl hb).trans (min_le_right _ _))
  have hA₁ : ρ.real A ≤ ρ.real (closure A) := measureReal_mono subset_closure
  have hA₂ : ρ.real Aᶜ ≤ ρ.real (closure Aᶜ) := measureReal_mono subset_closure
  have hρc : ρ.real Aᶜ = 1 - ρ.real A := by rw [measureReal_compl hA]; simp
  have hQc : Q.real Aᶜ = 1 - Q.real A := by rw [measureReal_compl hA]; simp
  rw [abs_le]
  constructor <;> linarith

end Thickening

section Sequences

variable {Ω : Type*} [MeasurableSpace Ω]
variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- Conditional convergence of the random laws `L n ω` to the fixed law `Q`
along every `Q`-continuity set, in probability.  This is the only consequence of
the conditional secondary limit used by the weak-convergence assembly. -/
def ConditionalContinuity (P : ℕ → Measure Ω) (L : ℕ → Ω → Measure E) (Q : Measure E) : Prop :=
  ∀ A : Set E, MeasurableSet A → Q (frontier A) = 0 → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n ↦ P n {ω | ε < |(L n ω).real A - Q.real A|}) atTop (𝓝 0)

/-- The paper's conditional limit: the conditional laws converge to `Q` in
bounded-Lipschitz distance, in (outer) probability.  `BL₁` is the class of
functions bounded by one in absolute value with Lipschitz constant at most one,
exactly as in `PValues.ks_conditional`. -/
def ConditionalBL (P : ℕ → Measure Ω) (L : ℕ → Ω → Measure E) (Q : Measure E) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω |
    ∃ h : E →ᵇ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
      ε < |(∫ y, h y ∂(L n ω)) - ∫ y, h y ∂Q|}) atTop (𝓝 0)

/-- The paper's bounded-Lipschitz conditional limit implies convergence on
every continuity set of the limit law. -/
theorem conditional_of_bl (P : ℕ → Measure Ω) (L : ℕ → Ω → Measure E)
    [∀ n ω, IsProbabilityMeasure (L n ω)] (Q : Measure E) [IsProbabilityMeasure Q]
    (hBL : ConditionalBL P L Q) : ConditionalContinuity P L Q := by
  intro A hA hfr ε hε
  obtain ⟨d, hd, hD⟩ := bl_continuity_set Q hA hfr hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hBL d hd)
    (fun _ ↦ zero_le) (fun n ↦ measure_mono ?_)
  intro ω hω
  by_contra hcon
  simp only [mem_ofPred_eq, not_exists, not_and, not_lt] at hcon
  exact absurd hω (not_lt.mpr (hD (L n ω) inferInstance hcon))

/-- Convergence in law: expectations of all bounded continuous functions converge. -/
def LawConverges (P : ℕ → Measure Ω) (X : ℕ → Ω → E) (Q : Measure E) : Prop :=
  ∀ f : E →ᵇ ℝ, Tendsto (fun n ↦ ∫ ω, f (X n ω) ∂P n) atTop (𝓝 (∫ x, f x ∂Q))

/-- Convergence of the probabilities of all continuity sets of the limit. -/
def ContinuitySetConverges (P : ℕ → Measure Ω) (X : ℕ → Ω → E) (Q : Measure E) : Prop :=
  ∀ A : Set E, MeasurableSet A → Q (frontier A) = 0 →
    Tendsto (fun n ↦ (P n).real (X n ⁻¹' A)) atTop (𝓝 (Q.real A))

/-- The laws of measurable statistics as probability measures. -/
noncomputable def lawProb (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) :
    ProbabilityMeasure E :=
  ⟨P.map X, inferInstance⟩

/-- A fixed limit law as a probability measure. -/
noncomputable def limitProb (Q : Measure E) [IsProbabilityMeasure Q] : ProbabilityMeasure E :=
  ⟨Q, inferInstance⟩

omit [PseudoMetricSpace E] [OpensMeasurableSpace E] in
@[simp] theorem limitProb_toMeasure (Q : Measure E) [IsProbabilityMeasure Q] :
    ((limitProb Q : ProbabilityMeasure E) : Measure E) = Q := rfl

theorem lawProb_tendsto (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → E) (hX : ∀ n, Measurable (X n)) (Q : Measure E) [IsProbabilityMeasure Q]
    (hconv : LawConverges P X Q) :
    Tendsto (fun n ↦ lawProb (P n) (X n)) atTop (𝓝 (limitProb Q)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have he n : (∫ x, f x ∂((lawProb (P n) (X n) : ProbabilityMeasure E) : Measure E)) =
      ∫ ω, f (X n ω) ∂P n := by
    change (∫ x, f x ∂(P n).map (X n)) = _
    exact integral_map (hX n).aemeasurable f.continuous.aestronglyMeasurable
  simp only [he]
  exact hconv f

/-- **Portmanteau** for the primary statistic: convergence in law gives
convergence of the probability of every continuity set of the limit law. -/
theorem primary_of_law [HasOuterApproxClosed E] (P : ℕ → Measure Ω)
    [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → E) (hX : ∀ n, Measurable (X n)) (Q : Measure E) [IsProbabilityMeasure Q]
    (hconv : LawConverges P X Q) : ContinuitySetConverges P X Q := by
  intro A hA hfr
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (lawProb_tendsto P X hX Q hconv) (E := A) hfr
  have he n : ((lawProb (P n) (X n) : ProbabilityMeasure E) : Measure E) A =
      P n (X n ⁻¹' A) := Measure.map_apply (hX n) hA
  simp only [he] at h
  have h' := (ENNReal.tendsto_toReal (measure_ne_top Q A)).comp h
  simpa only [Function.comp_def, Measure.real] using h'

/-- **Portmanteau**, converse: convergence on all continuity sets of the limit
gives convergence in law. -/
theorem law_of_primary [SecondCountableTopology E] (P : ℕ → Measure Ω)
    [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → E) (hX : ∀ n, Measurable (X n)) (Q : Measure E) [IsProbabilityMeasure Q]
    (hcs : ContinuitySetConverges P X Q) : LawConverges P X Q := by
  have hlim : Tendsto (fun n ↦ lawProb (P n) (X n)) atTop (𝓝 (limitProb Q)) := by
    apply tendsto_of_forall_isOpen_le_liminf
    intro G hG
    have hmeas : ∀ {A : Set E}, MeasurableSet A → Q (frontier A) = 0 →
        Tendsto (fun n ↦ ((P n).map (X n)) A) atTop (𝓝 (Q A)) := by
      intro A hA hfr
      have h := hcs A hA hfr
      have he n : ((P n).map (X n)) A = ENNReal.ofReal ((P n).real (X n ⁻¹' A)) := by
        rw [Measure.map_apply (hX n) hA, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      simp only [he]
      have hQ : Q A = ENNReal.ofReal (Q.real A) := by
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [hQ]
      exact ENNReal.tendsto_ofReal h
    have hle := le_liminf_measure_open_of_forall_tendsto_measure
      (μs := fun n ↦ (P n).map (X n)) (μ := Q) (L := atTop)
      (fun hA hfr ↦ by
        exact hmeas hA hfr) G hG
    have hQG : ((limitProb Q) G : ℝ≥0∞) = Q G :=
      ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure _ G
    have hnG : ∀ n, ((lawProb (P n) (X n) G : ℝ≥0) : ℝ≥0∞) = ((P n).map (X n)) G :=
      fun n ↦ ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure _ G
    rw [← ENNReal.coe_le_coe, hQG]
    refine hle.trans_eq ?_
    rw [ENNReal.ofNNReal_liminf (isCoboundedUnder_ge_of_le atTop (x := 1)
      (fun n ↦ ProbabilityMeasure.apply_le_one _ _))]
    simp only [hnG]
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at hlim
  intro f
  have h := hlim f
  have he n : (∫ x, f x ∂((lawProb (P n) (X n) : ProbabilityMeasure E) : Measure E)) =
      ∫ ω, f (X n ω) ∂P n := by
    change (∫ x, f x ∂(P n).map (X n)) = _
    exact integral_map (hX n).aemeasurable f.continuous.aestronglyMeasurable
  simp only [he] at h
  exact h

end Sequences

end WeakRankContinuity
end ResidualProcesses
