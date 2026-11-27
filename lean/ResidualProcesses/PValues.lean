import ResidualProcesses.OuterWeakConvergence
import ResidualProcesses.BoundedProcesses

/-! Kolmogorov--Smirnov statistics and p-values (Proposition `prop:pvalues`).
The statistic is the supremum norm of a path. Its primary and conditional
limits are deduced from the process limits by composing test functions with
the norm; bounded-Lipschitz closeness of laws on the line is converted into
uniform closeness of distribution functions when the limit cdf is continuous;
p-values are expanded around the oracle tail probability; and the
probability integral transform gives asymptotically uniform p-values, in the
outer sense since the p-value need not be measurable. -/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace ResidualProcesses
namespace PValues

open OuterExpectation OuterWeakConvergence BoundedProcesses

/-! ### Composition with the supremum norm -/

/-- A bounded continuous test on the line composed with the supremum norm. -/
noncomputable def normTest {I : Type*} (h : BoundedContinuousFunction ℝ ℝ) :
    BoundedContinuousFunction (BoundedPath I) ℝ :=
  h.compContinuous ⟨fun x ↦ ‖x‖, continuous_norm⟩

@[simp] theorem normTest_apply {I : Type*} (h : BoundedContinuousFunction ℝ ℝ)
    (x : BoundedPath I) : normTest h x = h ‖x‖ := rfl

theorem normTest_lipschitz {I : Type*} (h : BoundedContinuousFunction ℝ ℝ)
    (hl : LipschitzWith 1 h) : LipschitzWith 1 (normTest (I := I) h) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [normTest_apply, NNReal.coe_one, one_mul]
  calc
    dist (h ‖x‖) (h ‖y‖) ≤ 1*dist ‖x‖ ‖y‖ := hl.dist_le_mul _ _
    _ ≤ dist x y := by
      rw [one_mul]
      simpa only [NNReal.coe_one, one_mul] using lipschitzWith_one_norm.dist_le_mul x y

/-- **Proposition `prop:pvalues`**, part (A): the primary Kolmogorov--Smirnov
statistic inherits the outer weak limit of the primary process under the
supremum norm. -/
theorem ks_primary {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (Q' : Measure Ω')
    (What : ℕ → Ω → BoundedPath I) (Y : Ω' → BoundedPath I)
    (hconv : ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
      Tendsto (fun m ↦ boundedUpperMean P (What m) f) atTop (𝓝 (∫ ω, f (Y ω) ∂Q')))
    (h : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun m ↦ boundedUpperMean P (fun ω ↦ ‖What m ω‖) h) atTop
      (𝓝 (∫ ω, h ‖Y ω‖ ∂Q')) := by
  have heq (m : ℕ) : boundedUpperMean P (fun ω ↦ ‖What m ω‖) h =
      boundedUpperMean P (What m) (normTest h) := by
    rw [bounded_upper_mean_valid_shift P _ h (M := ‖normTest (I := I) h‖) (fun ω ↦ by
      have := (normTest (I := I) h).neg_norm_le_apply (What m ω)
      simp only [normTest_apply] at this
      linarith)]
    rfl
  simp_rw [heq]
  exact hconv (normTest h)

/-- Part (A) restated against the law of the limiting statistic, in the
form consumed by part (F); this is where measurability of `Y` is used. -/
theorem ks_primary_law {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q' : Measure Ω')
    (What : ℕ → Ω → BoundedPath I) (Y : Ω' → BoundedPath I) (hY : Measurable Y)
    (hconv : ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
      Tendsto (fun m ↦ boundedUpperMean P (What m) f) atTop (𝓝 (∫ ω, f (Y ω) ∂Q')))
    (h : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun m ↦ boundedUpperMean P (fun ω ↦ ‖What m ω‖) h) atTop
      (𝓝 (∫ x, h x ∂(Q'.map (fun ω ↦ ‖Y ω‖)))) := by
  rw [integral_map hY.norm.aemeasurable h.continuous.measurable.aestronglyMeasurable]
  exact ks_primary P Q' What Y hconv h

/-- **Proposition `prop:pvalues`**, part (B): the conditional bounded-Lipschitz
limit of the secondary process transfers to the secondary Kolmogorov--Smirnov
statistic, with the same conditional limit law pushed through the norm. -/
theorem ks_conditional {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {Ξ : ℕ → Type*} [∀ m, MeasurableSpace (Ξ m)]
    (P : Measure Ω) (ν : (m : ℕ) → Measure (Ξ m))
    (Wsec : (m : ℕ) → Ω → Ξ m → BoundedPath I)
    (κω : Ω → Measure Ω') (Glim : Ω → Ω' → BoundedPath I)
    (hconv : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ h : BoundedContinuousFunction (BoundedPath I) ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (Wsec m ω ξ) ∂ν m)-(∫ x, h (Glim ω x) ∂κω ω)|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h ‖Wsec m ω ξ‖ ∂ν m)-(∫ x, h ‖Glim ω x‖ ∂κω ω)|}) atTop (𝓝 0) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconv ε hε)
    (fun _ ↦ bot_le) (fun m ↦ measure_mono ?_)
  rintro ω ⟨h, hl, hb, hgap⟩
  refine ⟨normTest h, normTest_lipschitz h hl, fun y ↦ hb _, ?_⟩
  simpa only [normTest_apply] using hgap

/-! ### Distribution functions on the line -/

/-- The distribution function `x ↦ ρ(-∞, x]` of a law on the line. -/
noncomputable def cdfReal (ρ : Measure ℝ) (x : ℝ) : ℝ := ρ.real (Set.Iic x)

theorem cdfReal_mono (ρ : Measure ℝ) [IsFiniteMeasure ρ] : Monotone (cdfReal ρ) :=
  fun _ _ hxy ↦ measureReal_mono (Set.Iic_subset_Iic.mpr hxy)

theorem cdfReal_nonneg (ρ : Measure ℝ) (x : ℝ) : 0 ≤ cdfReal ρ x := measureReal_nonneg

theorem cdfReal_le_one (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (x : ℝ) :
    cdfReal ρ x ≤ 1 := measureReal_le_one

theorem tendsto_cdfReal_atTop (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    Tendsto (cdfReal ρ) atTop (𝓝 1) := by
  have h := (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp (tendsto_measure_Iic_atTop ρ)
  unfold cdfReal
  simpa [measureReal_def, Function.comp_def] using h

theorem tendsto_cdfReal_atBot (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    Tendsto (cdfReal ρ) atBot (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ ρ.real (Set.Ici (x+1))) atBot (𝓝 1) := by
    have h := (ENNReal.tendsto_toReal (measure_ne_top ρ _)).comp
      ((tendsto_measure_Ici_atBot ρ).comp (tendsto_atBot_add_const_right _ 1 tendsto_id))
    simpa [measureReal_def, Function.comp_def] using h
  have h2 : Tendsto (fun x : ℝ ↦ 1-ρ.real (Set.Ici (x+1))) atBot (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun x ↦ cdfReal_nonneg ρ x) (fun x ↦ ?_)
  have hsub : Set.Ici (x+1) ⊆ (Set.Iic x)ᶜ := by
    intro y hy
    simp only [Set.mem_Ici] at hy
    simp only [Set.mem_compl_iff, Set.mem_Iic, not_le]
    linarith
  have := measureReal_mono (μ := ρ) hsub
  have hu : ρ.real Set.univ = 1 := by simp
  rw [measureReal_compl measurableSet_Iic, hu] at this
  unfold cdfReal
  linarith

/-- A monotone continuous function with limits at both ends of the line is
uniformly continuous; the modulus is made explicit. -/
theorem uniformly_continuous_of_limits (Φ : ℝ → ℝ) (hmono : Monotone Φ) (hc : Continuous Φ)
    (h0 : ∀ x, 0 ≤ Φ x) (h1 : ∀ x, Φ x ≤ 1)
    (hbot : Tendsto Φ atBot (𝓝 0)) (htop : Tendsto Φ atTop (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ x y, |x-y| ≤ δ → |Φ x-Φ y| ≤ ε := by
  have hq : 0 < ε/4 := by positivity
  obtain ⟨M₁, hM₁⟩ := eventually_atBot.mp (hbot.eventually (gt_mem_nhds hq))
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
    (htop.eventually (lt_mem_nhds (by linarith : 1-ε/4 < 1)))
  obtain ⟨δ', hδ', hδ'u⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc (M₁-1) (M₂+1))
      hc.continuousOn) ε hε
  refine ⟨min (δ'/2) 1, by positivity, min_le_right _ _, ?_⟩
  have key : ∀ x y, x ≤ y → y-x ≤ min (δ'/2) 1 → |Φ x-Φ y| ≤ ε := by
    intro x y hxy hd
    have hd1 : y-x ≤ 1 := hd.trans (min_le_right _ _)
    have hd2 : y-x ≤ δ'/2 := hd.trans (min_le_left _ _)
    have hΦ := hmono hxy
    by_cases hx : x < M₁-1
    · have := hM₁ y (by linarith)
      have := h0 x
      rw [abs_le]
      constructor <;> linarith
    by_cases hy : M₂+1 < y
    · have := hM₂ x (by linarith)
      have := h1 y
      rw [abs_le]
      constructor <;> linarith
    rw [not_lt] at hx hy
    have hxs : x ∈ Set.Icc (M₁-1) (M₂+1) := ⟨hx, hxy.trans hy⟩
    have hys : y ∈ Set.Icc (M₁-1) (M₂+1) := ⟨hx.trans hxy, hy⟩
    have hdist : dist x y < δ' := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    have := hδ'u x hxs y hys hdist
    rw [Real.dist_eq] at this
    exact this.le
  intro x y hxy
  rcases le_total x y with h | h
  · refine key x y h ?_
    rwa [abs_sub_comm, abs_of_nonneg (by linarith)] at hxy
  · rw [abs_sub_comm]
    refine key y x h ?_
    rwa [abs_of_nonneg (by linarith)] at hxy

/-- **Proposition `prop:pvalues`**, part (C), preliminary: a continuous
distribution function on the line is uniformly continuous. -/
theorem cdf_uniformly_continuous (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hc : Continuous (cdfReal ρ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ x y, |x-y| ≤ δ → |cdfReal ρ x-cdfReal ρ y| ≤ ε :=
  uniformly_continuous_of_limits (cdfReal ρ) (cdfReal_mono ρ) hc (cdfReal_nonneg ρ)
    (cdfReal_le_one ρ) (tendsto_cdfReal_atBot ρ) (tendsto_cdfReal_atTop ρ) hε

/-! ### Step tests and closeness of distribution functions -/

/-- The unit-Lipschitz step `y ↦ max 0 (min δ (c + δ - y))`, equal to `δ` on
`(-∞, c]` and to `0` on `[c + δ, ∞)`. -/
noncomputable def stepTest (c δ : ℝ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y ↦ max 0 (min δ (c+δ-y)))
    (continuous_const.max (continuous_const.min (continuous_const.sub continuous_id)))
    |δ| (fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le (abs_nonneg δ) ((min_le_left _ _).trans (le_abs_self δ)))

theorem stepTest_apply (c δ y : ℝ) : stepTest c δ y = max 0 (min δ (c+δ-y)) := rfl

theorem stepTest_nonneg (c δ y : ℝ) : 0 ≤ stepTest c δ y := le_max_left _ _

theorem stepTest_le (c : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (y : ℝ) : stepTest c δ y ≤ δ :=
  max_le hδ (min_le_left _ _)

theorem stepTest_abs_le (c : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (y : ℝ) :
    |stepTest c δ y| ≤ 1 := by
  rw [abs_of_nonneg (stepTest_nonneg c δ y)]
  exact (stepTest_le c hδ0 y).trans hδ1

theorem stepTest_lipschitz (c δ : ℝ) : LipschitzWith 1 (stepTest c δ) := by
  have hlin : LipschitzWith 1 (fun y : ℝ ↦ c+δ-y) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [show c+δ-x-(c+δ-y) = -(x-y) by ring, abs_neg]
  exact (hlin.const_min δ).const_max 0

theorem stepTest_of_le (c : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {y : ℝ} (hy : y ≤ c) :
    stepTest c δ y = δ := by
  rw [stepTest_apply, min_eq_left (by linarith), max_eq_right hδ]

theorem stepTest_of_ge (c δ : ℝ) {y : ℝ} (hy : c+δ ≤ y) : stepTest c δ y = 0 := by
  rw [stepTest_apply, max_eq_left]
  exact (min_le_right _ _).trans (by linarith)

theorem indicator_le_stepTest (c : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (y : ℝ) :
    (Set.Iic c).indicator (fun _ ↦ δ) y ≤ stepTest c δ y := by
  by_cases hy : y ∈ Set.Iic c
  · rw [Set.indicator_of_mem hy, stepTest_of_le c hδ hy]
  · rw [Set.indicator_of_notMem hy]
    exact stepTest_nonneg c δ y

theorem stepTest_le_indicator (c : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (y : ℝ) :
    stepTest c δ y ≤ (Set.Iio (c+δ)).indicator (fun _ ↦ δ) y := by
  by_cases hy : y ∈ Set.Iio (c+δ)
  · rw [Set.indicator_of_mem hy]
    exact stepTest_le c hδ y
  · rw [Set.indicator_of_notMem hy, stepTest_of_ge c δ (not_lt.mp hy)]

theorem stepTest_integral_ge (μ : Measure ℝ) [IsFiniteMeasure μ] (c : ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) : δ*μ.real (Set.Iic c) ≤ ∫ y, stepTest c δ y ∂μ := by
  have h := integral_mono (μ := μ) ((integrable_const δ).indicator measurableSet_Iic)
    ((stepTest c δ).integrable μ) (fun y ↦ indicator_le_stepTest c hδ y)
  rwa [integral_indicator_const δ measurableSet_Iic, smul_eq_mul, mul_comm] at h

theorem stepTest_integral_le (μ : Measure ℝ) [IsFiniteMeasure μ] (c : ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) : ∫ y, stepTest c δ y ∂μ ≤ δ*μ.real (Set.Iio (c+δ)) := by
  have h := integral_mono (μ := μ) ((stepTest c δ).integrable μ)
    ((integrable_const δ).indicator measurableSet_Iio) (fun y ↦ stepTest_le_indicator c hδ y)
  rwa [integral_indicator_const δ measurableSet_Iio, smul_eq_mul, mul_comm] at h

theorem div_bound_upper {δ A B I J d : ℝ} (hδ : 0 < δ) (h1 : δ*A ≤ I) (h2 : |I-J| ≤ d)
    (h3 : J ≤ δ*B) : A ≤ B+d/δ := by
  have h : δ*A ≤ δ*(B+d/δ) := by
    rw [mul_add, mul_div_cancel₀ _ hδ.ne']
    linarith [(abs_le.mp h2).2]
  exact le_of_mul_le_mul_left h hδ

theorem div_bound_lower {δ A B I J d : ℝ} (hδ : 0 < δ) (h1 : δ*B ≤ J) (h2 : |I-J| ≤ d)
    (h3 : I ≤ δ*A) : B-d/δ ≤ A := by
  have h : δ*(B-d/δ) ≤ δ*A := by
    rw [mul_sub, mul_div_cancel₀ _ hδ.ne']
    linarith [(abs_le.mp h2).1]
  exact le_of_mul_le_mul_left h hδ

/-- **Proposition `prop:pvalues`**, part (C): if the limit law has a continuous
distribution function, then closeness of all unit bounded-Lipschitz
expectations forces uniform closeness of distribution functions, for both the
closed and the open half-lines. -/
theorem cdf_close_of_bl_close (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hc : Continuous (cdfReal ρ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
      (∀ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h → (∀ y, |h y| ≤ 1) →
        |(∫ x, h x ∂μ)-(∫ x, h x ∂ρ)| ≤ d) →
      ∀ x, |μ.real (Set.Iic x)-cdfReal ρ x| ≤ ε ∧ |μ.real (Set.Iio x)-cdfReal ρ x| ≤ ε := by
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := cdf_uniformly_continuous ρ hc (half_pos hε)
  refine ⟨ε*δ/2, by positivity, ?_⟩
  intro μ hμ hBL x
  have hd : ε*δ/2/δ = ε/2 := by field_simp
  have hA'A : μ.real (Set.Iio x) ≤ μ.real (Set.Iic x) :=
    measureReal_mono Set.Iio_subset_Iic_self
  -- upper bound via the step at `x`
  have hup : μ.real (Set.Iic x) ≤ cdfReal ρ x+ε := by
    have h1 := stepTest_integral_ge μ x hδ0.le
    have h2 := hBL (stepTest x δ) (stepTest_lipschitz x δ) (stepTest_abs_le x hδ0.le hδ1)
    have h3 := (stepTest_integral_le ρ x hδ0.le).trans
      (mul_le_mul_of_nonneg_left (measureReal_mono (μ := ρ) Set.Iio_subset_Iic_self) hδ0.le)
    have h4 := div_bound_upper hδ0 h1 h2 h3
    have h5 := (abs_le.mp (hδ (x+δ) x (by rw [show x+δ-x = δ by ring, abs_of_pos hδ0]))).2
    change μ.real (Set.Iic x) ≤ cdfReal ρ (x+δ)+ε*δ/2/δ at h4
    rw [hd] at h4
    linarith
  -- lower bound via the step at `x - δ`
  have hlow : cdfReal ρ x-ε ≤ μ.real (Set.Iio x) := by
    have h1 := stepTest_integral_ge ρ (x-δ) hδ0.le
    have h2 := hBL (stepTest (x-δ) δ) (stepTest_lipschitz _ δ) (stepTest_abs_le _ hδ0.le hδ1)
    have h3 := stepTest_integral_le μ (x-δ) hδ0.le
    rw [show x-δ+δ = x by ring] at h3
    have h4 := div_bound_lower hδ0 h1 h2 h3
    have h5 := (abs_le.mp (hδ (x-δ) x (by rw [show x-δ-x = -δ by ring, abs_neg, abs_of_pos hδ0]))).1
    change cdfReal ρ (x-δ)-ε*δ/2/δ ≤ μ.real (Set.Iio x) at h4
    rw [hd] at h4
    linarith
  constructor
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith

/-! ### p-value expansion -/

/-- **Proposition `prop:pvalues`**, part (D), deterministic form: a p-value
computed from a law that is bounded-Lipschitz close to a limit law with
continuous distribution function is close to the oracle tail probability.
The closeness threshold `d` depends only on `ρ` and `ε`, not on the
multiplier space. -/
theorem pvalue_expansion (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hc : Continuous (cdfReal ρ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ (Ξ : Type*) [MeasurableSpace Ξ] (μ : Measure Ξ),
      IsProbabilityMeasure μ → ∀ S : Ξ → ℝ, Measurable S →
      (∀ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h → (∀ y, |h y| ≤ 1) →
        |(∫ ξ, h (S ξ) ∂μ)-(∫ x, h x ∂ρ)| ≤ d) →
      ∀ T : ℝ, |μ.real {ξ | T ≤ S ξ}-(1-cdfReal ρ T)| ≤ ε := by
  obtain ⟨d, hd, hC⟩ := cdf_close_of_bl_close ρ hc hε
  refine ⟨d, hd, ?_⟩
  intro Ξ _ μ hμ S hS hBL T
  have hBL' : ∀ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h → (∀ y, |h y| ≤ 1) →
      |(∫ x, h x ∂(μ.map S))-(∫ x, h x ∂ρ)| ≤ d := by
    intro h hl hb
    rw [integral_map hS.aemeasurable h.continuous.measurable.aestronglyMeasurable]
    exact hBL h hl hb
  have h2 := (hC (μ.map S) inferInstance hBL' T).2
  rw [measureReal_def, Measure.map_apply hS measurableSet_Iio, ← measureReal_def] at h2
  have hcompl : {ξ | T ≤ S ξ} = (S ⁻¹' Set.Iio T)ᶜ := by
    ext ξ
    simp
  have hu : μ.real Set.univ = 1 := by simp
  rw [hcompl, measureReal_compl (hS measurableSet_Iio), hu,
    show (1:ℝ)-μ.real (S ⁻¹' Set.Iio T)-(1-cdfReal ρ T) =
      -(μ.real (S ⁻¹' Set.Iio T)-cdfReal ρ T) by ring, abs_neg]
  exact h2

/-- **Proposition `prop:pvalues`**, part (D), in probability: along the
sequence, the p-value is within `ε` of the oracle tail probability outside an
event of vanishing probability, given the conditional bounded-Lipschitz limit
of the secondary statistic with a fixed limit law. -/
theorem pvalue_expansion_in_probability {Ω : Type*} [MeasurableSpace Ω]
    {Ξ : ℕ → Type*} [∀ m, MeasurableSpace (Ξ m)]
    (P : Measure Ω) (ν : (m : ℕ) → Measure (Ξ m)) [∀ m, IsProbabilityMeasure (ν m)]
    (Sm : (m : ℕ) → Ω → Ξ m → ℝ) (hSm : ∀ m ω, Measurable (Sm m ω)) (Tm : ℕ → Ω → ℝ)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hc : Continuous (cdfReal ρ))
    (hconv : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (Sm m ω ξ) ∂ν m)-(∫ x, h x ∂ρ)|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |(ν m).real {ξ | Tm m ω ≤ Sm m ω ξ}-(1-cdfReal ρ (Tm m ω))|}) atTop (𝓝 0) := by
  intro ε hε
  obtain ⟨d, hd, hD⟩ := pvalue_expansion ρ hc hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconv d hd)
    (fun _ ↦ bot_le) (fun m ↦ measure_mono ?_)
  intro ω hω
  by_contra hcon
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hcon
  have := hD (Ξ m) (ν m) inferInstance (Sm m ω) (hSm m ω) hcon (Tm m ω)
  exact absurd hω (not_lt.mpr this)

/-! ### Probability integral transform -/

/-- A continuous distribution function has no atoms: open and closed
half-lines carry the same mass. -/
theorem cdfReal_Iio (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hc : Continuous (cdfReal ρ))
    (s : ℝ) : ρ.real (Set.Iio s) = cdfReal ρ s := by
  apply le_antisymm (measureReal_mono Set.Iio_subset_Iic_self)
  have hlim : Tendsto (fun n : ℕ ↦ cdfReal ρ (s-1/((n:ℝ)+1))) atTop (𝓝 (cdfReal ρ s)) := by
    have h0 : Tendsto (fun n : ℕ ↦ s-1/((n:ℝ)+1)) atTop (𝓝 s) := by
      simpa using (tendsto_const_nhds (x := s)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact (hc.tendsto s).comp h0
  refine le_of_tendsto' hlim (fun n ↦ measureReal_mono ?_)
  intro y hy
  simp only [Set.mem_Iic] at hy
  simp only [Set.mem_Iio]
  have : 0 < 1/((n:ℝ)+1) := by positivity
  linarith

/-- Lower sets pinched between `{Φ < u}` and `{Φ ≤ u}` have `ρ`-probability
exactly `u`, when the distribution function `Φ` of `ρ` is continuous. -/
theorem real_lower_set_eq (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hc : Continuous (cdfReal ρ))
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (L : Set ℝ)
    (hL : ∀ x ∈ L, ∀ y, y ≤ x → y ∈ L)
    (hBL : ∀ x, cdfReal ρ x < u → x ∈ L) (hLA : ∀ x ∈ L, cdfReal ρ x ≤ u) :
    ρ.real L = u := by
  by_cases hne : L.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, measureReal_empty]
    have hall : ∀ x, u ≤ cdfReal ρ x := fun x ↦ le_of_not_gt (fun h ↦ by
      have := hBL x h
      rw [hne] at this
      exact this)
    have : u ≤ 0 := ge_of_tendsto' (tendsto_cdfReal_atBot ρ) hall
    linarith
  by_cases hbdd : BddAbove L
  swap
  · have huniv : L = Set.univ := by
      ext y
      simp only [Set.mem_univ, iff_true]
      obtain ⟨z, hz, hyz⟩ := not_bddAbove_iff.mp hbdd y
      exact hL z hz y hyz.le
    have hall : ∀ x, cdfReal ρ x ≤ u := fun x ↦ hLA x (huniv ▸ Set.mem_univ x)
    have : 1 ≤ u := le_of_tendsto' (tendsto_cdfReal_atTop ρ) hall
    rw [huniv]
    simp only [probReal_univ]
    linarith
  have hsub1 : Set.Iio (sSup L) ⊆ L := fun y hy ↦ by
    obtain ⟨z, hz, hyz⟩ := exists_lt_of_lt_csSup hne hy
    exact hL z hz y hyz.le
  have hsub2 : L ⊆ Set.Iic (sSup L) := fun y hy ↦ le_csSup hbdd hy
  have hmeas : ρ.real L = cdfReal ρ (sSup L) := by
    apply le_antisymm (measureReal_mono hsub2)
    exact (cdfReal_Iio ρ hc (sSup L)).symm.trans_le (measureReal_mono hsub1)
  rw [hmeas]
  apply le_antisymm
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp
      (hc.continuousAt.eventually (lt_mem_nhds hlt))
    have hy : sSup L-η/2 ∈ L := hsub1 (by
      simp only [Set.mem_Iio]
      linarith)
    have h1 := hLA _ hy
    have h2 := hball (y := sSup L-η/2) (by
      rw [Real.dist_eq, show sSup L-η/2-sSup L = -(η/2) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith)
    linarith
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp
      (hc.continuousAt.eventually (gt_mem_nhds hlt))
    have h2 := hball (y := sSup L+η/2) (by
      rw [Real.dist_eq, show sSup L+η/2-sSup L = η/2 by ring, abs_of_pos (by linarith)]
      linarith)
    have := le_csSup hbdd (hBL _ h2)
    linarith

/-- **Proposition `prop:pvalues`**, part (E): the probability integral
transform. For a continuous distribution function `Φ` of `ρ`, both
`{Φ ≤ u}` and `{Φ < u}` have `ρ`-probability `u` for every `u ∈ [0,1]`. -/
theorem probability_integral_transform (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hc : Continuous (cdfReal ρ)) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ρ.real {x | cdfReal ρ x ≤ u} = u ∧ ρ.real {x | cdfReal ρ x < u} = u := by
  constructor
  · exact real_lower_set_eq ρ hc hu.1 hu.2 _
      (fun x hx y hxy ↦ (cdfReal_mono ρ hxy).trans hx) (fun x hx ↦ hx.le) (fun x hx ↦ hx)
  · exact real_lower_set_eq ρ hc hu.1 hu.2 _
      (fun x hx y hxy ↦ lt_of_le_of_lt (cdfReal_mono ρ hxy) hx) (fun x hx ↦ hx)
      (fun x hx ↦ le_of_lt hx)

/-- **Proposition `prop:pvalues`**, part (E), tail form: the oracle p-value
`1 - Φ(T)` is uniformly distributed under the limit law. -/
theorem tail_probability_transform (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hc : Continuous (cdfReal ρ)) {α : ℝ} (hα : α ∈ Set.Icc (0:ℝ) 1) :
    ρ.real {x | 1-cdfReal ρ x ≤ α} = α ∧ ρ.real {x | 1-cdfReal ρ x < α} = α := by
  have hu : 1-α ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  obtain ⟨h1, h2⟩ := probability_integral_transform ρ hc hu
  constructor
  · have hset : {x | 1-cdfReal ρ x ≤ α} = {x | cdfReal ρ x < 1-α}ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
      constructor <;> intro h <;> linarith
    rw [hset, measureReal_compl (measurableSet_lt hc.measurable measurable_const), probReal_univ, h2]
    ring
  · have hset : {x | 1-cdfReal ρ x < α} = {x | cdfReal ρ x ≤ 1-α}ᶜ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
      constructor <;> intro h <;> linarith
    rw [hset, measureReal_compl (measurableSet_le hc.measurable measurable_const), probReal_univ, h1]
    ring

/-! ### Asymptotically uniform p-values -/

/-- Linear ramp from `0` on `(-∞, a]` to `1` on `[b, ∞)`. -/
noncomputable def ramp (a b y : ℝ) : ℝ := max 0 (min 1 ((y-a)/(b-a)))

theorem ramp_nonneg (a b y : ℝ) : 0 ≤ ramp a b y := le_max_left _ _

theorem ramp_le_one (a b y : ℝ) : ramp a b y ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem ramp_continuous (a b : ℝ) : Continuous (ramp a b) :=
  continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const _))

theorem ramp_of_le {a b : ℝ} (hab : a < b) {y : ℝ} (hy : y ≤ a) : ramp a b y = 0 := by
  unfold ramp
  rw [max_eq_left]
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem ramp_of_ge {a b : ℝ} (hab : a < b) {y : ℝ} (hy : b ≤ y) : ramp a b y = 1 := by
  unfold ramp
  rw [min_eq_left, max_eq_right zero_le_one]
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The ramp applied to the distribution function of `ρ`, as a bounded
continuous test on the line. -/
noncomputable def rampCDF (ρ : Measure ℝ) (hc : Continuous (cdfReal ρ)) (a b : ℝ) :
    BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ ramp a b (cdfReal ρ x))
    ((ramp_continuous a b).comp hc) 1 (fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (ramp_nonneg _ _ _)]
      exact ramp_le_one _ _ _)

theorem rampCDF_apply (ρ : Measure ℝ) (hc : Continuous (cdfReal ρ)) (a b x : ℝ) :
    rampCDF ρ hc a b x = ramp a b (cdfReal ρ x) := rfl

theorem integral_rampCDF_le (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hc : Continuous (cdfReal ρ)) {a b : ℝ} (hab : a < b) :
    ∫ x, rampCDF ρ hc a b x ∂ρ ≤ ρ.real {x | a < cdfReal ρ x} := by
  have hm : MeasurableSet {x | a < cdfReal ρ x} := measurableSet_lt measurable_const hc.measurable
  have h := integral_mono (μ := ρ) ((rampCDF ρ hc a b).integrable ρ)
    ((integrable_const (1:ℝ)).indicator hm) (fun x ↦ ?_)
  · rwa [integral_indicator_const (1:ℝ) hm, smul_eq_mul, mul_one] at h
  · by_cases hx : x ∈ {x | a < cdfReal ρ x}
    · rw [Set.indicator_of_mem hx]
      exact ramp_le_one _ _ _
    · rw [Set.indicator_of_notMem hx, rampCDF_apply, ramp_of_le hab (not_lt.mp hx)]

theorem integral_rampCDF_ge (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hc : Continuous (cdfReal ρ)) {a b : ℝ} (hab : a < b) :
    ρ.real {x | b ≤ cdfReal ρ x} ≤ ∫ x, rampCDF ρ hc a b x ∂ρ := by
  have hm : MeasurableSet {x | b ≤ cdfReal ρ x} := measurableSet_le measurable_const hc.measurable
  have h := integral_mono (μ := ρ) ((integrable_const (1:ℝ)).indicator hm)
    ((rampCDF ρ hc a b).integrable ρ) (fun x ↦ ?_)
  · rwa [integral_indicator_const (1:ℝ) hm, smul_eq_mul, mul_one] at h
  · by_cases hx : x ∈ {x | b ≤ cdfReal ρ x}
    · rw [Set.indicator_of_mem hx, rampCDF_apply, ramp_of_ge hab hx]
    · rw [Set.indicator_of_notMem hx]
      exact ramp_nonneg _ _ _

theorem integral_one_sub (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (g : BoundedContinuousFunction ℝ ℝ) :
    ∫ x, (1-g x) ∂ρ = 1-∫ x, g x ∂ρ := by
  rw [integral_sub (integrable_const 1) (g.integrable ρ)]
  simp

/-- Nonnegative bounded continuous tests: the outer expectation limit of the
statistic, written without the shift. -/
theorem upper_mean_test_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Tm : ℕ → Ω → ℝ) (ρ : Measure ℝ)
    (hT : ∀ h : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun m ↦ boundedUpperMean P (Tm m) h) atTop (𝓝 (∫ x, h x ∂ρ)))
    (g : BoundedContinuousFunction ℝ ℝ) (hg0 : ∀ x, 0 ≤ g x) :
    Tendsto (fun m ↦ upperMean P (fun ω ↦ g (Tm m ω))) atTop (𝓝 (∫ x, g x ∂ρ)) := by
  have heq (m : ℕ) : upperMean P (fun ω ↦ g (Tm m ω)) = boundedUpperMean P (Tm m) g := by
    rw [bounded_upper_mean_valid_shift P (Tm m) g (M := 0) (fun ω ↦ by
      simpa using hg0 (Tm m ω))]
    simp
  simp_rw [heq]
  exact hT g

theorem indicator_one_nonneg {Ω : Type*} (s : Set Ω) (ω : Ω) :
    0 ≤ s.indicator (fun _ ↦ (1:ℝ)) ω := by
  by_cases h : ω ∈ s
  · rw [Set.indicator_of_mem h]
    exact zero_le_one
  · rw [Set.indicator_of_notMem h]

theorem indicator_one_le_one {Ω : Type*} (s : Set Ω) (ω : Ω) :
    s.indicator (fun _ ↦ (1:ℝ)) ω ≤ 1 := by
  by_cases h : ω ∈ s
  · rw [Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem h]
    exact zero_le_one

theorem tendsto_of_eventually_close (I : ℕ → ℝ) (a : ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hI : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ᶠ m in atTop, |I m-a| < 4*ε) :
    Tendsto I atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  have hpos : 0 < min ε₀ (η/5) := lt_min hε₀ (by positivity)
  filter_upwards [hI (min ε₀ (η/5)) hpos (min_le_left _ _)] with m hm
  rw [Real.dist_eq]
  have := min_le_right ε₀ (η/5)
  linarith

/-- **Proposition `prop:pvalues`**, part (F): asymptotically uniform p-values,
in the outer sense. If the statistic has the outer weak limit `ρ` with
continuous distribution function and the p-value is asymptotically equal in
probability to the oracle tail probability `1 - Φ(T)`, then the outer
probabilities of `{p ≤ α}` and `{α < p}` converge to `α` and `1 - α`. -/
theorem pvalue_uniform {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Tm pm : ℕ → Ω → ℝ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hc : Continuous (cdfReal ρ))
    (hT : ∀ h : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun m ↦ boundedUpperMean P (Tm m) h) atTop (𝓝 (∫ x, h x ∂ρ)))
    (hp : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ P {ω | ε < |pm m ω-(1-cdfReal ρ (Tm m ω))|}) atTop (𝓝 0))
    {α : ℝ} (hα : α ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun m ↦ upperMean P (Set.indicator {ω | pm m ω ≤ α} (fun _ ↦ (1:ℝ)))) atTop
      (𝓝 α) ∧
    Tendsto (fun m ↦ upperMean P (Set.indicator {ω | α < pm m ω} (fun _ ↦ (1:ℝ)))) atTop
      (𝓝 (1-α)) := by
  have hε₀ : 0 < min (α/2) ((1-α)/2) := lt_min (by linarith [hα.1]) (by linarith [hα.2])
  -- the common estimates for a fixed small `ε`
  have main : ∀ ε : ℝ, 0 < ε → ε ≤ min (α/2) ((1-α)/2) → ∀ᶠ m in atTop,
      |upperMean P (Set.indicator {ω | pm m ω ≤ α} (fun _ ↦ (1:ℝ)))-α| < 4*ε ∧
      |upperMean P (Set.indicator {ω | α < pm m ω} (fun _ ↦ (1:ℝ)))-(1-α)| < 4*ε := by
    intro ε hε hεle
    have hεα : 2*ε ≤ α := by linarith [min_le_left (α/2) ((1-α)/2)]
    have hεα' : 2*ε ≤ 1-α := by linarith [min_le_right (α/2) ((1-α)/2)]
    -- the bad event
    have hB : Tendsto (fun m ↦ P.real {ω | ε < |pm m ω-(1-cdfReal ρ (Tm m ω))|}) atTop (𝓝 0) := by
      have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hp ε hε)
      simpa [measureReal_def, Function.comp_def] using h
    -- the ramps
    have hab1 : 1-α-2*ε < 1-α-ε := by linarith
    have hab2 : 1-α+ε < 1-α+2*ε := by linarith
    set h1 := rampCDF ρ hc (1-α-2*ε) (1-α-ε) with hh1
    set k1 := rampCDF ρ hc (1-α+ε) (1-α+2*ε) with hk1
    have h1_0 (x : ℝ) : 0 ≤ h1 x := ramp_nonneg _ _ _
    have h1_1 (x : ℝ) : h1 x ≤ 1 := ramp_le_one _ _ _
    have k1_0 (x : ℝ) : 0 ≤ k1 x := ramp_nonneg _ _ _
    have k1_1 (x : ℝ) : k1 x ≤ 1 := ramp_le_one _ _ _
    have h1_one {x : ℝ} (hx : 1-cdfReal ρ x ≤ α+ε) : h1 x = 1 :=
      ramp_of_ge hab1 (by linarith)
    have k1_zero {x : ℝ} (hx : α-ε ≤ 1-cdfReal ρ x) : k1 x = 0 :=
      ramp_of_le hab2 (by linarith)
    -- integrals of the ramps against the limit law
    have hint1 : ∫ x, h1 x ∂ρ ≤ α+2*ε := by
      refine (integral_rampCDF_le ρ hc hab1).trans ?_
      have hset : {x | 1-α-2*ε < cdfReal ρ x} = {x | 1-cdfReal ρ x < α+2*ε} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        constructor <;> intro h <;> linarith
      rw [hset, (tail_probability_transform ρ hc ⟨by linarith, by linarith⟩).2]
    have hint2 : α-2*ε ≤ ∫ x, k1 x ∂ρ := by
      refine le_trans ?_ (integral_rampCDF_ge ρ hc hab2)
      have hset : {x | 1-α+2*ε ≤ cdfReal ρ x} = {x | 1-cdfReal ρ x ≤ α-2*ε} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        constructor <;> intro h <;> linarith
      rw [hset, (tail_probability_transform ρ hc ⟨by linarith, by linarith⟩).1]
    -- limits of the outer expectations of the ramps
    have hU := upper_mean_test_tendsto P Tm ρ hT h1 h1_0
    have hK := upper_mean_test_tendsto P Tm ρ hT k1 k1_0
    have hU' := upper_mean_test_tendsto P Tm ρ hT (BoundedContinuousFunction.const ℝ 1-k1)
      (fun x ↦ by simp [k1_1 x])
    have hK' := upper_mean_test_tendsto P Tm ρ hT (BoundedContinuousFunction.const ℝ 1-h1)
      (fun x ↦ by simp [h1_1 x])
    simp only [BoundedContinuousFunction.sub_apply, BoundedContinuousFunction.const_apply,
      integral_one_sub] at hU' hK'
    -- comparison inequalities off the bad event
    have hI1 (m : ℕ) : upperMean P (Set.indicator {ω | pm m ω ≤ α} (fun _ ↦ (1:ℝ))) ≤
        upperMean P (fun ω ↦ h1 (Tm m ω))+0+
          P.real {ω | ε < |pm m ω-(1-cdfReal ρ (Tm m ω))|} := by
      apply upper_mean_perturbation P _ _ (indicator_one_le_one _) (fun ω ↦ h1_0 _)
        (fun ω ↦ h1_1 _) le_rfl
      intro ω hω
      rw [Set.mem_ofPred_eq, not_lt, abs_le] at hω
      rw [add_zero]
      by_cases hpm : pm m ω ≤ α
      · rw [Set.indicator_of_mem (show ω ∈ {ω | pm m ω ≤ α} from hpm), h1_one (by linarith [hω.1])]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | pm m ω ≤ α} from hpm)]
        exact h1_0 _
    have hI2 (m : ℕ) : upperMean P (fun ω ↦ k1 (Tm m ω)) ≤
        upperMean P (Set.indicator {ω | pm m ω ≤ α} (fun _ ↦ (1:ℝ)))+0+
          P.real {ω | ε < |pm m ω-(1-cdfReal ρ (Tm m ω))|} := by
      apply upper_mean_perturbation P _ _ (fun ω ↦ k1_1 _) (indicator_one_nonneg _)
        (indicator_one_le_one _) le_rfl
      intro ω hω
      rw [Set.mem_ofPred_eq, not_lt, abs_le] at hω
      rw [add_zero]
      by_cases hpm : pm m ω ≤ α
      · rw [Set.indicator_of_mem (show ω ∈ {ω | pm m ω ≤ α} from hpm)]
        exact k1_1 _
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | pm m ω ≤ α} from hpm),
          k1_zero (by rw [not_le] at hpm; linarith [hω.2])]
    have hI3 (m : ℕ) : upperMean P (Set.indicator {ω | α < pm m ω} (fun _ ↦ (1:ℝ))) ≤
        upperMean P (fun ω ↦ 1-k1 (Tm m ω))+0+
          P.real {ω | ε < |pm m ω-(1-cdfReal ρ (Tm m ω))|} := by
      apply upper_mean_perturbation P _ _ (indicator_one_le_one _)
        (fun ω ↦ by linarith [k1_1 (Tm m ω)]) (fun ω ↦ by linarith [k1_0 (Tm m ω)]) le_rfl
      intro ω hω
      rw [Set.mem_ofPred_eq, not_lt, abs_le] at hω
      rw [add_zero]
      by_cases hpm : α < pm m ω
      · rw [Set.indicator_of_mem (show ω ∈ {ω | α < pm m ω} from hpm),
          k1_zero (by linarith [hω.2])]
        norm_num
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | α < pm m ω} from hpm)]
        linarith [k1_1 (Tm m ω)]
    have hI4 (m : ℕ) : upperMean P (fun ω ↦ 1-h1 (Tm m ω)) ≤
        upperMean P (Set.indicator {ω | α < pm m ω} (fun _ ↦ (1:ℝ)))+0+
          P.real {ω | ε < |pm m ω-(1-cdfReal ρ (Tm m ω))|} := by
      apply upper_mean_perturbation P _ _ (fun ω ↦ by linarith [h1_0 (Tm m ω)])
        (indicator_one_nonneg _) (indicator_one_le_one _) le_rfl
      intro ω hω
      rw [Set.mem_ofPred_eq, not_lt, abs_le] at hω
      rw [add_zero]
      by_cases hpm : α < pm m ω
      · rw [Set.indicator_of_mem (show ω ∈ {ω | α < pm m ω} from hpm)]
        linarith [h1_0 (Tm m ω)]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | α < pm m ω} from hpm),
          h1_one (by rw [not_lt] at hpm; linarith [hω.1])]
        norm_num
    -- combine
    filter_upwards [Metric.tendsto_nhds.mp hU ε hε, Metric.tendsto_nhds.mp hK ε hε,
      Metric.tendsto_nhds.mp hU' ε hε, Metric.tendsto_nhds.mp hK' ε hε,
      Metric.tendsto_nhds.mp hB ε hε] with m hmU hmK hmU' hmK' hmB
    simp only [Real.dist_eq, abs_lt, sub_zero] at hmU hmK hmU' hmK' hmB
    have := hI1 m
    have := hI2 m
    have := hI3 m
    have := hI4 m
    constructor <;> (rw [abs_lt]; constructor <;> linarith)
  constructor
  · exact tendsto_of_eventually_close _ _ hε₀ (fun ε hε hεle ↦ (main ε hε hεle).mono fun m h ↦ h.1)
  · exact tendsto_of_eventually_close _ _ hε₀ (fun ε hε hεle ↦ (main ε hε hεle).mono fun m h ↦ h.2)

end PValues
end ResidualProcesses
