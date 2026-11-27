import ResidualProcesses.PValues
import ResidualProcesses.SmoothWeights
import ResidualProcesses.SecondaryTransfer

/-! KS on the fitted ordering grid. The justified target is a specified
support, not automatically the whole real line. Both directions of coverage
are required in the same semimetric as process equicontinuity. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace ResidualProcesses
namespace SampledKolmogorovSmirnov

open BoundedProcesses OuterExpectation OuterWeakConvergence

/-- The finite-grid maximum; the infinity norm includes zero for an empty grid. -/
noncomputable def gridStatistic {I T : Type*} (grid : I → T)
    (X : BoundedPath T) : ℝ := ‖precompose grid X‖

/-- The sampled maximum is bounded by the global supremum norm. -/
theorem grid_statistic_le_global {I T : Type*} (a : I → T) (X : BoundedPath T) :
    gridStatistic a X ≤ ‖X‖ := precompose_norm_le a X

/-- Any observed grid point supplies a lower bound for the sampled KS. -/
theorem abs_eval_le_grid_statistic {I T : Type*} (a : I → T)
    (X : BoundedPath T) (i : I) : |X (a i)| ≤ gridStatistic a X :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero (precompose a X) i

/-- Consistency needs a signal on the sampled grid. A continuum signal
outside that grid does not supply this lower bound. -/
theorem grid_signal_lower_bound {I T : Type*} (a : I → T)
    (signal error : BoundedPath T) (i : I) :
    |signal (a i)|-‖error‖ ≤ gridStatistic a (signal+error) := by
  have hs := abs_eval_le_grid_statistic a (signal+error) i
  have he := lp.norm_apply_le_norm ENNReal.top_ne_zero error (a i)
  have ht : |signal (a i)| ≤ |signal (a i)+error (a i)|+|error (a i)| := by
    calc
      _ = |(signal (a i)+error (a i))-error (a i)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  change |signal (a i)+error (a i)| ≤ _ at hs
  rw [Real.norm_eq_abs] at he
  linarith

/-- Geometric one-sided coverage. -/
def Covers {I S T : Type*} (d : T → T → ℝ) (a : I → T) (b : S → T)
    (δ : ℝ) : Prop := ∀ i, ∃ s, d (a i) (b s) ≤ δ

theorem grid_statistic_le_of_pointwise {I S T : Type*}
    (a : I → T) (b : S → T) (X : BoundedPath T) {ε : ℝ} (hε : 0 ≤ ε)
    (hclose : ∀ i, ∃ s, |X (a i)-X (b s)| ≤ ε) :
    gridStatistic a X ≤ gridStatistic b X+ε := by
  apply lp.norm_le_of_forall_le (add_nonneg (norm_nonneg _) hε)
  intro i
  obtain ⟨s,hs⟩ := hclose i
  have hb : |X (b s)| ≤ gridStatistic b X :=
    lp.norm_apply_le_norm ENNReal.top_ne_zero (precompose b X) s
  change |X (a i)| ≤ _
  calc
    _ = |X (a i)-X (b s)+X (b s)| := by congr 1; ring
    _ ≤ |X (a i)-X (b s)|+|X (b s)| := abs_add_le _ _
    _ ≤ gridStatistic b X+ε := by linarith

/-- The deterministic bound permits random grids and repeated values. -/
theorem grid_statistic_abs_sub_le {I S T : Type*}
    (a : I → T) (b : S → T) (X : BoundedPath T)
    (d : T → T → ℝ) {δ ε : ℝ} (hε : 0 ≤ ε)
    (hab : Covers d a b δ) (hba : Covers d b a δ)
    (hmod : ∀ s t, d s t ≤ δ → |X s-X t| ≤ ε) :
    |gridStatistic a X-gridStatistic b X| ≤ ε := by
  have h1 := grid_statistic_le_of_pointwise a b X hε (fun i ↦ by
    obtain ⟨s,hs⟩ := hab i
    exact ⟨s,hmod _ _ hs⟩)
  have h2 := grid_statistic_le_of_pointwise b a X hε (fun s ↦ by
    obtain ⟨i,hi⟩ := hba s
    exact ⟨i,hmod _ _ hi⟩)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- This inclusion uses outer events and requires no measurability. -/
theorem grid_statistic_event_inclusion {Ω I S T : Type*}
    (X : Ω → BoundedPath T) (a : Ω → I → T) (b : S → T)
    (d : T → T → ℝ) (δ ε : ℝ) (hε : 0 ≤ ε) :
    {ω | ε < |gridStatistic (a ω) (X ω)-gridStatistic b (X ω)|} ⊆
      {ω | ¬(Covers d (a ω) b δ ∧ Covers d b (a ω) δ)} ∪
      {ω | ∃ s t, d s t ≤ δ ∧ ε < |X ω s-X ω t|} := by
  intro ω hω
  by_cases hc : Covers d (a ω) b δ ∧ Covers d b (a ω) δ
  · right
    by_contra hm
    change ¬∃ s t, d s t ≤ δ ∧ ε < |X ω s-X ω t| at hm
    push Not at hm
    have hb := grid_statistic_abs_sub_le (a ω) b (X ω) d hε hc.1 hc.2 hm
    exact not_lt_of_ge hb hω
  · exact Or.inl hc

/-- Two-sided coverage and asymptotic equicontinuity imply approximation
of the support supremum. The grid may depend on the process marks. -/
theorem grid_statistic_approximation
    {Ω S T : Type*} {I : ℕ → Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) (X : ℕ → Ω → BoundedPath T)
    (a : (n : ℕ) → Ω → I n → T) (b : S → T) (d : T → T → ℝ)
    (hcover : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ μ n
      {ω | ¬(Covers d (a n ω) b δ ∧ Covers d b (a n ω) δ)}) atTop (𝓝 0))
    (hmod : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, μ n {ω | ∃ s t, d s t ≤ δ ∧ ε < |X n ω s-X n ω t|} <
        ENNReal.ofReal η)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ μ n
      {ω | ε < |gridStatistic (a n ω) (X n ω)-gridStatistic b (X n ω)|})
      atTop (𝓝 0) := by
  have hsmall (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop,
      μ n {ω | ε < |gridStatistic (a n ω) (X n ω)-gridStatistic b (X n ω)|} <
        ENNReal.ofReal η := by
    obtain ⟨δ,hδ,hm⟩ := hmod ε (η/2) hε (by positivity)
    have hc := (hcover δ hδ).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr (show 0 < η/2 by positivity)))
    filter_upwards [hc,hm] with n hn hm
    calc
      _ ≤ _ := (measure_mono (grid_statistic_event_inclusion
        (X n) (a n) b d δ ε hε.le)).trans (measure_union_le _ _)
      _ < ENNReal.ofReal (η/2)+ENNReal.ofReal (η/2) := ENNReal.add_lt_add hn hm
      _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  by_cases ht : η = ∞
  · simp [ht]
  · have hr := ENNReal.toReal_pos hη.ne' ht
    filter_upwards [hsmall η.toReal hr] with n hn
    simpa only [ENNReal.ofReal_toReal ht] using hn.le

/-- Uniform raw empirical-CDF accuracy forces an observed ordering value
inside every interval with more than twice that error in limiting mass. -/
theorem raw_cdf_interval_contains_grid_point {n : ℕ}
    (u : Fin n → ℝ) (J : ℝ → ℝ) {l r e : ℝ} (hlr : l ≤ r)
    (hl : |GaussianLinear.indicatorCdf u l-J l| ≤ e)
    (hr : |GaussianLinear.indicatorCdf u r-J r| ≤ e)
    (hmass : 2*e < J r-J l) :
    ∃ i, l < u i ∧ u i ≤ r := by
  by_contra hnone
  push Not at hnone
  have heq : GaussianLinear.indicatorCdf u l = GaussianLinear.indicatorCdf u r := by
    unfold GaussianLinear.indicatorCdf
    congr 1
    apply sum_congr rfl
    intro i _
    by_cases hli : u i ≤ l
    · simp [threshold,hli,hli.trans hlr]
    · have hri : ¬u i ≤ r := not_le.mpr (hnone i (not_le.mp hli))
      simp [threshold,hli,hri]
  have h1 := abs_le.mp hl
  have h2 := abs_le.mp hr
  rw [← heq] at h2
  linarith

/-- A checkable raw-CDF certificate for support-to-grid coverage in the
ordinary real metric.  The limiting CDF must put uniformly positive mass
in every radius-δ neighborhood of the target support. -/
theorem support_covered_of_raw_cdf {n : ℕ} {S : Type*}
    (u : Fin n → ℝ) (b : S → ℝ) (J : ℝ → ℝ) {δ e : ℝ} (hδ : 0 ≤ δ)
    (hcdf : ∀ t, |GaussianLinear.indicatorCdf u t-J t| ≤ e)
    (hmass : ∀ s, 2*e < J (b s+δ)-J (b s-δ)) :
    Covers (fun s t ↦ |s-t|) b u δ := by
  intro s
  obtain ⟨i,hil,hir⟩ := raw_cdf_interval_contains_grid_point u J
    (show b s-δ ≤ b s+δ by linarith) (hcdf _) (hcdf _) (hmass s)
  exact ⟨i,abs_le.mpr ⟨by linarith,by linarith⟩⟩

/-- Uniform raw-CDF convergence and a support neighborhood-mass condition
supply coverage. The separate outward condition prevents rare fitted-grid
outliers from silently enlarging the KS target beyond the specified support. -/
theorem coverage_of_raw_cdf_convergence
    {Ω S : Type*} [MeasurableSpace Ω] (N : ℕ → ℕ)
    (P : Measure Ω) (u : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (b : S → ℝ) (J : ℝ → ℝ)
    (hcdf : ∀ e : ℝ, 0 < e → Tendsto (fun n ↦ P
      {ω | ∃ t, e < |GaussianLinear.indicatorCdf (u n ω) t-J t|}) atTop (𝓝 0))
    (hmass : ∀ δ : ℝ, 0 < δ → ∃ e : ℝ, 0 < e ∧ ∀ s, 2*e < J (b s+δ)-J (b s-δ))
    (hout : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P
      {ω | ¬Covers (fun s t ↦ |s-t|) (u n ω) b δ}) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ P {ω | ¬(Covers (fun s t ↦ |s-t|) (u n ω) b δ ∧
      Covers (fun s t ↦ |s-t|) b (u n ω) δ)}) atTop (𝓝 0) := by
  obtain ⟨e,he,hm⟩ := hmass δ hδ
  have ht : Tendsto (fun n ↦ P {ω | ¬Covers (fun s t ↦ |s-t|) (u n ω) b δ} +
      P {ω | ∃ t, e < |GaussianLinear.indicatorCdf (u n ω) t-J t|}) atTop (𝓝 0) := by
    simpa only [zero_add] using (hout δ hδ).add (hcdf e he)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ bot_le) (fun n ↦ ?_)
  apply (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  by_cases ho : Covers (fun s t ↦ |s-t|) (u n ω) b δ
  · right
    by_contra herr
    change ¬∃ t, e < |GaussianLinear.indicatorCdf (u n ω) t-J t| at herr
    push Not at herr
    exact hω ⟨ho,support_covered_of_raw_cdf (u n ω) b J hδ.le herr hm⟩
  · exact Or.inl ho

/-- Primary weak convergence of the actual sampled statistic. -/
theorem sampled_primary_limit
    {Ω Ω' S T : Type*} {I : ℕ → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace (BoundedPath S)] [BorelSpace (BoundedPath S)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure Ω') [IsProbabilityMeasure Q]
    (X : ℕ → Ω → BoundedPath T) (Y : Ω' → BoundedPath S) (hY : Measurable Y)
    (a : (n : ℕ) → Ω → I n → T) (b : S → T) (d : T → T → ℝ)
    (hcover : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P
      {ω | ¬(Covers d (a n ω) b δ ∧ Covers d b (a n ω) δ)}) atTop (𝓝 0))
    (hmod : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, P {ω | ∃ s t, d s t ≤ δ ∧ ε < |X n ω s-X n ω t|} <
        ENNReal.ofReal η)
    (hconv : ∀ f : BoundedContinuousFunction (BoundedPath S) ℝ,
      Tendsto (fun n ↦ boundedUpperMean P (fun ω ↦ precompose b (X n ω)) f)
        atTop (𝓝 (∫ ω, f (Y ω) ∂Q)))
    (h : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n ↦ boundedUpperMean P (fun ω ↦ gridStatistic (a n ω) (X n ω)) h)
      atTop (𝓝 (∫ ω, h ‖Y ω‖ ∂Q)) := by
  apply bounded_continuous_limit_transfer (fun _ ↦ P) Q
    (fun n ω ↦ gridStatistic (a n ω) (X n ω))
    (fun n ω ↦ gridStatistic b (X n ω)) (fun ω ↦ ‖Y ω‖)
    (fun g hg ↦ hg.measurable.comp hY.norm) ?_ ?_ h
  · intro ε hε
    simpa only [Real.dist_eq] using
      grid_statistic_approximation (fun _ ↦ P) X a b d hcover hmod hε
  · exact fun f ↦ PValues.ks_primary P Q
      (fun n ω ↦ precompose b (X n ω)) Y hconv f

/-- Conditional approximation follows from the same geometric coverage
and a conditional stochastic modulus. No independence of the grid and data
is assumed; the Gaussian simulation variables are integrated conditionally. -/
theorem grid_statistic_conditional_approximation
    {Ω S T : Type*} {I Ξ : ℕ → Type*} [MeasurableSpace Ω]
    [∀ n, MeasurableSpace (Ξ n)]
    (P : Measure Ω) (ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (X : (n : ℕ) → Ω → Ξ n → BoundedPath T)
    (a : (n : ℕ) → Ω → I n → T) (b : S → T) (d : T → T → ℝ)
    (hcover : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P
      {ω | ¬(Covers d (a n ω) b δ ∧ Covers d b (a n ω) δ)}) atTop (𝓝 0))
    (hmod : ∀ ε η γ : ℝ, 0 < ε → 0 < η → 0 < γ → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, P {ω | η < (ν n).real
        {ξ | ∃ s t, d s t ≤ δ ∧ ε < |X n ω ξ s-X n ω ξ t|}} < ENNReal.ofReal γ)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    Tendsto (fun n ↦ P {ω | η < (ν n).real
      {ξ | ε < |gridStatistic (a n ω) (X n ω ξ)-gridStatistic b (X n ω ξ)|}})
      atTop (𝓝 0) := by
  have hsmall (γ : ℝ) (hγ : 0 < γ) : ∀ᶠ n in atTop,
      P {ω | η < (ν n).real
        {ξ | ε < |gridStatistic (a n ω) (X n ω ξ)-gridStatistic b (X n ω ξ)|}} <
        ENNReal.ofReal γ := by
    obtain ⟨δ,hδ,hm⟩ := hmod ε η (γ/2) hε hη (by positivity)
    have hc := (hcover δ hδ).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr (show 0 < γ/2 by positivity)))
    filter_upwards [hc,hm] with n hn hm
    have hsub : {ω | η < (ν n).real
        {ξ | ε < |gridStatistic (a n ω) (X n ω ξ)-gridStatistic b (X n ω ξ)|}} ⊆
        {ω | ¬(Covers d (a n ω) b δ ∧ Covers d b (a n ω) δ)} ∪
        {ω | η < (ν n).real {ξ | ∃ s t, d s t ≤ δ ∧ ε < |X n ω ξ s-X n ω ξ t|}} := by
      intro ω hω
      by_cases hcov : Covers d (a n ω) b δ ∧ Covers d b (a n ω) δ
      · right
        simp only [Set.mem_ofPred_eq] at hω ⊢
        apply lt_of_lt_of_le hω
        apply measureReal_mono ?_ (measure_ne_top _ _)
        intro ξ hξ
        have hh := grid_statistic_event_inclusion (X n ω) (fun _ ↦ a n ω) b d δ ε hε.le hξ
        exact hh.resolve_left (fun hn ↦ hn hcov)
      · exact Or.inl hcov
    calc
      _ ≤ _ := (measure_mono hsub).trans (measure_union_le _ _)
      _ < ENNReal.ofReal (γ/2)+ENNReal.ofReal (γ/2) := ENNReal.add_lt_add hn hm
      _ = ENNReal.ofReal γ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  apply ENNReal.tendsto_nhds_zero.mpr
  intro γ hγ
  by_cases ht : γ = ∞
  · simp [ht]
  · filter_upwards [hsmall γ.toReal (ENNReal.toReal_pos hγ.ne' ht)] with n hn
    simpa only [ENNReal.ofReal_toReal ht] using hn.le

/-- Scalar BL transfer, with the approximation premise stated as a
conditional error-tail probability and the conclusion uniform over tests. -/
theorem conditional_scalar_limit_transfer
    {Ω Ω' : Type*} {Ξ : ℕ → Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [∀ n, MeasurableSpace (Ξ n)]
    (P : Measure Ω) (ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (U V : (n : ℕ) → Ω → Ξ n → ℝ)
    (hU : ∀ n ω, Measurable (U n ω)) (hV : ∀ n ω, Measurable (V n ω))
    (κ : Ω → Measure Ω') (Z : Ω → Ω' → ℝ)
    (herr : ∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun n ↦ P
      {ω | η < (ν n).real {ξ | ε < |U n ω ξ-V n ω ξ|}}) atTop (𝓝 0))
    (hconv : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (V n ω ξ) ∂ν n)-(∫ x, h (Z ω x) ∂κ ω)|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (U n ω ξ) ∂ν n)-(∫ x, h (Z ω x) ∂κ ω)|}) atTop (𝓝 0) := by
  intro ε hε
  have he := herr (ε/4) (ε/8) (by positivity) (by positivity)
  have hc := hconv (ε/2) (by positivity)
  have ht : Tendsto (fun n ↦
      P {ω | ε/8 < (ν n).real {ξ | ε/4 < |U n ω ξ-V n ω ξ|}} +
      P {ω | ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε/2 < |(∫ ξ, h (V n ω ξ) ∂ν n)-(∫ x, h (Z ω x) ∂κ ω)|}) atTop (𝓝 0) := by
    simpa only [zero_add] using he.add hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ bot_le) (fun n ↦ ?_)
  apply (measure_mono ?_).trans (measure_union_le _ _)
  rintro ω ⟨h,hl,hb,hgap⟩
  by_cases hevent : ε/8 < (ν n).real {ξ | ε/4 < |U n ω ξ-V n ω ξ|}
  · exact Or.inl hevent
  · right
    refine ⟨h,hl,hb,?_⟩
    have hdmeas : Measurable (fun ξ ↦ dist (U n ω ξ) (V n ω ξ)) := (hU n ω).dist (hV n ω)
    have hint := SecondaryTransfer.integrable_min_two (ν n)
      (fun ξ ↦ dist (U n ω ξ) (V n ω ξ)) hdmeas (fun _ ↦ dist_nonneg)
    have hdiff := SecondaryTransfer.bl_integral_sub_le (ν n) h hl hb
      (U n ω) (V n ω) (hU n ω) (hV n ω)
      (fun ξ ↦ min 2 (dist (U n ω ξ) (V n ω ξ))) hint (fun _ ↦ le_rfl)
    have htail := SecondaryTransfer.integral_min_two_le (ν n)
      (fun ξ ↦ dist (U n ω ξ) (V n ω ξ)) hdmeas 1 (ε/4)
      (by norm_num) (by positivity) (fun _ ↦ dist_nonneg)
    simp only [one_mul,Real.dist_eq] at htail hdiff
    have htriangle := abs_sub_le (∫ ξ, h (U n ω ξ) ∂ν n)
      (∫ ξ, h (V n ω ξ) ∂ν n) (∫ x, h (Z ω x) ∂κ ω)
    linarith [not_lt.mp hevent]

/-- Conditional weak convergence of the sampled KS statistic, from the
conditional support-process theorem and explicit coverage/modulus conditions. -/
theorem sampled_conditional_limit
    {Ω Ω' S T : Type*} {I Ξ : ℕ → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ n, MeasurableSpace (Ξ n)]
    [MeasurableSpace (BoundedPath T)] [BorelSpace (BoundedPath T)]
    (P : Measure Ω) (ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (X : (n : ℕ) → Ω → Ξ n → BoundedPath T) (hX : ∀ n ω, Measurable (X n ω))
    (κ : Ω → Measure Ω') (Y : Ω → Ω' → BoundedPath S)
    (a : (n : ℕ) → Ω → I n → T) (b : S → T) (d : T → T → ℝ)
    (hcover : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P
      {ω | ¬(Covers d (a n ω) b δ ∧ Covers d b (a n ω) δ)}) atTop (𝓝 0))
    (hmod : ∀ ε η γ : ℝ, 0 < ε → 0 < η → 0 < γ → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, P {ω | η < (ν n).real
        {ξ | ∃ s t, d s t ≤ δ ∧ ε < |X n ω ξ s-X n ω ξ t|}} < ENNReal.ofReal γ)
    (hconv : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ h : BoundedContinuousFunction (BoundedPath S) ℝ,
        LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (precompose b (X n ω ξ)) ∂ν n)-(∫ x, h (Y ω x) ∂κ ω)|})
        atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (gridStatistic (a n ω) (X n ω ξ)) ∂ν n)-
          (∫ x, h ‖Y ω x‖ ∂κ ω)|}) atTop (𝓝 0) := by
  apply conditional_scalar_limit_transfer P ν
    (fun n ω ξ ↦ gridStatistic (a n ω) (X n ω ξ))
    (fun n ω ξ ↦ gridStatistic b (X n ω ξ))
    (fun n ω ↦ ((precomposeCLM (a n ω)).continuous.norm.measurable).comp (hX n ω))
    (fun n ω ↦ ((precomposeCLM b).continuous.norm.measurable).comp (hX n ω))
    κ (fun ω x ↦ ‖Y ω x‖)
  · exact fun ε η hε hη ↦
      grid_statistic_conditional_approximation P ν X a b d hcover hmod hε hη
  · exact PValues.ks_conditional P ν (fun n ω ξ ↦ precompose b (X n ω ξ)) κ Y hconv

/-- End-to-end ideal p-value validity for the actual sampled maxima.
The law is that of the support norm, not necessarily the full-line norm.
Continuity of this scalar law remains an explicit nondegeneracy condition. -/
theorem sampled_pvalue_uniform
    {Ω Ω' S T : Type*} {I Ξ : ℕ → Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [∀ n, MeasurableSpace (Ξ n)]
    [MeasurableSpace (BoundedPath T)] [BorelSpace (BoundedPath T)]
    [MeasurableSpace (BoundedPath S)] [BorelSpace (BoundedPath S)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure Ω') [IsProbabilityMeasure Q]
    (ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (X : ℕ → Ω → BoundedPath T)
    (W : (n : ℕ) → Ω → Ξ n → BoundedPath T) (hW : ∀ n ω, Measurable (W n ω))
    (Y : Ω' → BoundedPath S) (hY : Measurable Y)
    (a : (n : ℕ) → Ω → I n → T) (b : S → T) (d : T → T → ℝ)
    (hcover : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P
      {ω | ¬(Covers d (a n ω) b δ ∧ Covers d b (a n ω) δ)}) atTop (𝓝 0))
    (hmod : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, P {ω | ∃ s t, d s t ≤ δ ∧ ε < |X n ω s-X n ω t|} <
        ENNReal.ofReal η)
    (hmodsec : ∀ ε η γ : ℝ, 0 < ε → 0 < η → 0 < γ → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, P {ω | η < (ν n).real
        {ξ | ∃ s t, d s t ≤ δ ∧ ε < |W n ω ξ s-W n ω ξ t|}} < ENNReal.ofReal γ)
    (hprimary : ∀ f : BoundedContinuousFunction (BoundedPath S) ℝ,
      Tendsto (fun n ↦ boundedUpperMean P (fun ω ↦ precompose b (X n ω)) f)
        atTop (𝓝 (∫ ω, f (Y ω) ∂Q)))
    (hsecondary : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ h : BoundedContinuousFunction (BoundedPath S) ℝ,
        LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (precompose b (W n ω ξ)) ∂ν n)-(∫ x, h (Y x) ∂Q)|})
        atTop (𝓝 0))
    (hc : Continuous (PValues.cdfReal (Q.map (fun ω ↦ ‖Y ω‖))))
    {α : ℝ} (hα : α ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun n ↦ upperMean P (Set.indicator
      {ω | (ν n).real {ξ | gridStatistic (a n ω) (X n ω) ≤
        gridStatistic (a n ω) (W n ω ξ)} ≤ α} (fun _ ↦ (1:ℝ)))) atTop (𝓝 α) ∧
    Tendsto (fun n ↦ upperMean P (Set.indicator
      {ω | α < (ν n).real {ξ | gridStatistic (a n ω) (X n ω) ≤
        gridStatistic (a n ω) (W n ω ξ)}} (fun _ ↦ (1:ℝ)))) atTop (𝓝 (1-α)) := by
  let ρ := Q.map (fun ω ↦ ‖Y ω‖)
  have : IsProbabilityMeasure ρ := inferInstance
  let Tm := fun n ω ↦ gridStatistic (a n ω) (X n ω)
  let Sm := fun n ω ξ ↦ gridStatistic (a n ω) (W n ω ξ)
  have hSm (n : ℕ) (ω : Ω) : Measurable (Sm n ω) :=
    ((precomposeCLM (a n ω)).continuous.norm.measurable).comp (hW n ω)
  have hint (h : BoundedContinuousFunction ℝ ℝ) :
      (∫ x, h x ∂ρ) = ∫ ω, h ‖Y ω‖ ∂Q :=
    integral_map hY.norm.aemeasurable h.continuous.measurable.aestronglyMeasurable
  have hp : ∀ h : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n ↦ boundedUpperMean P (Tm n) h) atTop (𝓝 (∫ x, h x ∂ρ)) := by
    intro h
    rw [hint]
    exact sampled_primary_limit P Q X Y hY a b d hcover hmod hprimary h
  have hs := sampled_conditional_limit P ν W hW (fun _ ↦ Q) (fun _ ↦ Y)
    a b d hcover hmodsec hsecondary
  have hslaw : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (Sm n ω ξ) ∂ν n)-(∫ x, h x ∂ρ)|}) atTop (𝓝 0) := by
    simp_rw [hint]
    exact hs
  exact PValues.pvalue_uniform P Tm
    (fun n ω ↦ (ν n).real {ξ | Tm n ω ≤ Sm n ω ξ}) ρ hc hp
    (PValues.pvalue_expansion_in_probability P ν Sm hSm Tm ρ hc hslaw) hα

/-- A deterministic bound for the actual finite smooth sum. -/
theorem smooth_process_abs_le {n : ℕ} (w : SmoothWeights.Weight)
    (u z : Fin n → ℝ) (t : ℝ) :
    |SmoothWeights.process w u z t| ≤ (Real.sqrt (n:ℝ))⁻¹ * ∑ i, |z i| := by
  rw [SmoothWeights.process,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (n:ℝ))⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (w.bounds _).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (w.bounds _).2

noncomputable def smoothPath {n : ℕ} (w : SmoothWeights.Weight)
    (u z : Fin n → ℝ) : BoundedPath ℝ :=
  ⟨SmoothWeights.process w u z,memℓp_infty ⟨(Real.sqrt (n:ℝ))⁻¹ * ∑ i, |z i|,by
    rintro _ ⟨t,rfl⟩
    exact smooth_process_abs_le w u z t⟩⟩

/-- Evaluate the normalized residual sum at each fitted ordering value. -/
noncomputable def smoothGridStatistic {n : ℕ} (w : SmoothWeights.Weight)
    (u z : Fin n → ℝ) : ℝ := gridStatistic u (smoothPath w u z)

@[simp] theorem smooth_grid_value {n : ℕ} (w : SmoothWeights.Weight)
    (u z : Fin n → ℝ) (i : Fin n) :
    precompose u (smoothPath w u z) i =
      (Real.sqrt (n:ℝ))⁻¹ * ∑ j, w (u j-u i)*z j := rfl

/-- Exact numerical maximum specification, also for tied orderings. -/
theorem smooth_grid_statistic_le_iff {n : ℕ} (w : SmoothWeights.Weight)
    (u z : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    smoothGridStatistic w u z ≤ c ↔
      ∀ i, |(Real.sqrt (n:ℝ))⁻¹ * ∑ j, w (u j-u i)*z j| ≤ c := by
  constructor
  · intro h i
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (precompose u (smoothPath w u z)) i).trans h
  · intro h
    exact lp.norm_le_of_forall_le hc h

/-- Concrete specialization to the smooth finite-sum process and its fitted
ordering grid. This is the stochastic bridge for the implemented statistic. -/
theorem smooth_grid_approximation
    {Ω S : Type*} [MeasurableSpace Ω] (N : ℕ → ℕ)
    (P : Measure Ω) (w : SmoothWeights.Weight)
    (u z : (n : ℕ) → Ω → Fin (N n) → ℝ) (b : S → ℝ) (d : ℝ → ℝ → ℝ)
    (hcover : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P
      {ω | ¬(Covers d (u n ω) b δ ∧ Covers d b (u n ω) δ)}) atTop (𝓝 0))
    (hmod : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, P {ω | ∃ s t, d s t ≤ δ ∧
        ε < |SmoothWeights.process w (u n ω) (z n ω) s-
          SmoothWeights.process w (u n ω) (z n ω) t|} < ENNReal.ofReal η)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P {ω | ε < |smoothGridStatistic w (u n ω) (z n ω)-
      gridStatistic b (smoothPath w (u n ω) (z n ω))|}) atTop (𝓝 0) :=
  grid_statistic_approximation (fun _ ↦ P) (fun n ω ↦ smoothPath w (u n ω) (z n ω))
    u b d hcover hmod hε

end SampledKolmogorovSmirnov
end ResidualProcesses
