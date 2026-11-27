import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic

/-! Upper expectations for possibly nonmeasurable process functionals.
The definition uses measurable majorants, as in van der Vaart and Wellner,
Section 1.2. In particular this is not the lower Lebesgue integral of an
arbitrary nonmeasurable function. -/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace OuterExpectation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Nonnegative upper expectation, defined by measurable majorants. -/
noncomputable def upperIntegral (μ : Measure Ω) (f : Ω → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (g : Ω → ℝ≥0∞) (_ : Measurable g) (_ : ∀ ω, f ω ≤ g ω), ∫⁻ ω, g ω ∂μ

theorem upper_integral_le {μ : Measure Ω} {f g : Ω → ℝ≥0∞}
    (hg : Measurable g) (hfg : ∀ ω, f ω ≤ g ω) :
    upperIntegral μ f ≤ ∫⁻ ω, g ω ∂μ := by
  exact iInf_le_of_le g (iInf_le_of_le hg (iInf_le _ hfg))

theorem upper_integral_mono {μ : Measure Ω} {f g : Ω → ℝ≥0∞}
    (hfg : ∀ ω, f ω ≤ g ω) : upperIntegral μ f ≤ upperIntegral μ g := by
  apply le_iInf
  intro h
  apply le_iInf
  intro hh
  apply le_iInf
  intro hgh
  exact upper_integral_le hh (fun ω ↦ (hfg ω).trans (hgh ω))

/-- Upper expectation agrees with the ordinary integral on measurable
functions. This fixes its meaning independently of any convergence claim. -/
theorem upper_integral_eq {μ : Measure Ω} {f : Ω → ℝ≥0∞}
    (hf : Measurable f) : upperIntegral μ f = ∫⁻ ω, f ω ∂μ := by
  apply le_antisymm (upper_integral_le hf (fun _ ↦ le_rfl))
  apply le_iInf
  intro g
  apply le_iInf
  intro _
  apply le_iInf
  intro hfg
  exact lintegral_mono hfg

theorem upper_integral_const (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ≥0∞) :
    upperIntegral μ (fun _ ↦ c) = c := by
  rw [upper_integral_eq measurable_const]
  simp

/-- Upper expectation of an arbitrary indicator is exactly outer
probability, including nonmeasurable events. -/
theorem upper_integral_indicator (μ : Measure Ω) (s : Set Ω) :
    upperIntegral μ (s.indicator (fun _ ↦ (1:ℝ≥0∞))) = μ s := by
  classical
  apply le_antisymm
  · have hmaj : ∀ ω, s.indicator (fun _ ↦ (1:ℝ≥0∞)) ω ≤
        (toMeasurable μ s).indicator (fun _ ↦ (1:ℝ≥0∞)) ω := by
      intro ω
      by_cases hω : ω ∈ s
      · simp only [Set.indicator_of_mem hω,
          Set.indicator_of_mem (subset_toMeasurable μ s hω)]
        exact le_rfl
      · simp only [Set.indicator_of_notMem hω]
        exact zero_le
    have h := upper_integral_le (μ := μ)
      (measurable_const.indicator (measurableSet_toMeasurable μ s)) hmaj
    simpa [lintegral_indicator (measurableSet_toMeasurable μ s)] using h
  · apply le_iInf
    intro g
    apply le_iInf
    intro hg
    apply le_iInf
    intro hfg
    apply meas_le_lintegral₀ hg.aemeasurable
    intro ω hω
    simpa only [Set.indicator_of_mem hω] using hfg ω

/-- A bounded error outside a small exceptional event controls upper
expectations, without measurability of either function or of the event. -/
theorem upper_integral_perturbation
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f g : Ω → ℝ≥0∞) (M ε : ℝ≥0∞) (s : Set Ω)
    (hfM : ∀ ω, f ω ≤ M) (hclose : ∀ ω, ω ∉ s → f ω ≤ g ω+ε) :
    upperIntegral μ f ≤ upperIntegral μ g+ε+M*μ s := by
  classical
  change upperIntegral μ f ≤
    (⨅ (h : Ω → ℝ≥0∞) (_ : Measurable h) (_ : ∀ ω, g ω ≤ h ω), ∫⁻ ω, h ω ∂μ)+ε+M*μ s
  simp_rw [ENNReal.iInf_add]
  apply le_iInf
  intro h
  apply le_iInf
  intro hm
  apply le_iInf
  intro hgh
  let A := toMeasurable μ s
  have hA : MeasurableSet A := measurableSet_toMeasurable μ s
  have hmaj : ∀ ω, f ω ≤ h ω+ε+A.indicator (fun _ ↦ M) ω := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      exact (hfM ω).trans (le_add_left le_rfl)
    · rw [Set.indicator_of_notMem hω,add_zero]
      have hnot : ω ∉ s := fun hs ↦ hω (subset_toMeasurable μ s hs)
      exact (hclose ω hnot).trans (add_le_add (hgh ω) le_rfl)
  have hmj : Measurable (fun ω ↦ h ω+ε+A.indicator (fun _ ↦ M) ω) :=
    (hm.add measurable_const).add (measurable_const.indicator hA)
  calc
    upperIntegral μ f ≤ ∫⁻ ω, h ω+ε+A.indicator (fun _ ↦ M) ω ∂μ :=
      upper_integral_le hmj hmaj
    _ = (∫⁻ ω, h ω ∂μ)+ε+M*μ s := by
      rw [lintegral_add_left (f := fun ω ↦ h ω+ε) (hm.add_const ε),lintegral_add_left hm,
        lintegral_indicator hA]
      simp [A]

/-- Real-valued upper expectation for nonnegative bounded functions.
Subsequent theorems state those bounds explicitly. -/
noncomputable def upperMean (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  (upperIntegral μ (fun ω ↦ ENNReal.ofReal (f ω))).toReal

/-- For measurable nonnegative functions this construction is the usual
expectation, so ordinary finite-dimensional distribution limits can be
used inside the outer-expectation argument. -/
theorem upper_mean_eq_integral (μ : Measure Ω) (f : Ω → ℝ)
    (hf : Measurable f) (hf0 : ∀ ω, 0 ≤ f ω) :
    upperMean μ f = ∫ ω, f ω ∂μ := by
  unfold upperMean
  change (upperIntegral μ (ENNReal.ofReal ∘ f)).toReal = _
  rw [upper_integral_eq (ENNReal.continuous_ofReal.measurable.comp hf)]
  exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf0) hf.aestronglyMeasurable).symm

theorem upper_integral_le_one (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : ∀ ω, f ω ≤ 1) :
    upperIntegral μ (fun ω ↦ ENNReal.ofReal (f ω)) ≤ 1 := by
  have h := upper_integral_mono (μ := μ) (f := fun ω ↦ ENNReal.ofReal (f ω))
    (g := fun _ ↦ 1) (fun ω ↦ ENNReal.ofReal_le_one.mpr (hf ω))
  simpa only [upper_integral_const] using h

/-- The upper-expectation error for `[0,1]`-valued functionals is at most
the uniform error off an exceptional event plus its outer probability. -/
theorem upper_mean_perturbation (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f g : Ω → ℝ) (hf1 : ∀ ω, f ω ≤ 1)
    (hg0 : ∀ ω, 0 ≤ g ω) (hg1 : ∀ ω, g ω ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (s : Set Ω)
    (hclose : ∀ ω, ω ∉ s → f ω ≤ g ω+ε) :
    upperMean μ f ≤ upperMean μ g+ε+μ.real s := by
  have hb := upper_integral_perturbation μ
    (fun ω ↦ ENNReal.ofReal (f ω)) (fun ω ↦ ENNReal.ofReal (g ω))
    1 (ENNReal.ofReal ε) s (fun ω ↦ ENNReal.ofReal_le_one.mpr (hf1 ω)) (fun ω hω ↦ ?_)
  · have hgn : upperIntegral μ (fun ω ↦ ENNReal.ofReal (g ω)) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (upper_integral_le_one μ g hg1)
    have hrn : upperIntegral μ (fun ω ↦ ENNReal.ofReal (g ω))+ENNReal.ofReal ε+1*μ s ≠ ∞ := by
      finiteness
    have h := ENNReal.toReal_mono hrn hb
    rw [one_mul,ENNReal.toReal_add (by finiteness) (measure_ne_top μ s),
      ENNReal.toReal_add hgn ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hε] at h
    exact h
  · rw [← ENNReal.ofReal_add (hg0 ω) hε]
    exact ENNReal.ofReal_le_ofReal (hclose ω hω)

theorem upper_mean_abs_sub_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f g : Ω → ℝ) (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∀ ω, f ω ≤ 1)
    (hg0 : ∀ ω, 0 ≤ g ω) (hg1 : ∀ ω, g ω ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (s : Set Ω)
    (hclose : ∀ ω, ω ∉ s → |f ω-g ω| ≤ ε) :
    |upperMean μ f-upperMean μ g| ≤ ε+μ.real s := by
  have hfg := upper_mean_perturbation μ f g hf1 hg0 hg1 hε s (fun ω hω ↦ by
    have h := (abs_le.mp (hclose ω hω)).2
    linarith)
  have hgf := upper_mean_perturbation μ g f hg1 hf0 hf1 hε s (fun ω hω ↦ by
    have h := (abs_le.mp (hclose ω hω)).1
    linarith)
  rw [abs_le]
  constructor <;> linarith

/-- A bounded Lipschitz test functional is stable under approximation in
outer probability. Neither random map is assumed Borel measurable. -/
theorem upper_mean_lipschitz_error
    {S : Type*} [PseudoMetricSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → S)
    (f : S → ℝ) (hf : LipschitzWith 1 f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    |upperMean μ (fun ω ↦ f (X ω))-upperMean μ (fun ω ↦ f (Y ω))| ≤
      ε+μ.real {ω | ε < dist (X ω) (Y ω)} := by
  apply upper_mean_abs_sub_le μ _ _ (fun ω ↦ hf0 _) (fun ω ↦ hf1 _)
    (fun ω ↦ hf0 _) (fun ω ↦ hf1 _) hε _
  intro ω hω
  have hd : dist (X ω) (Y ω) ≤ ε := le_of_not_gt hω
  have h := hf.dist_le_mul (X ω) (Y ω)
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using h.trans (by simpa using hd)

/-- Outer-probability asymptotic equivalence implies asymptotic equality
of all bounded Lipschitz upper expectations, the first step in the
Hoffmann--Jørgensen approximation argument. -/
theorem upper_mean_lipschitz_asymptotic_equivalence
    {S : Type*} [PseudoMetricSpace S]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (X Y : ℕ → Ω → S)
    (hXY : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ μ n {ω | δ < dist (X n ω) (Y n ω)}) atTop (𝓝 0))
    (f : S → ℝ) (hf : LipschitzWith 1 f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    Tendsto (fun n ↦ upperMean (μ n) (fun ω ↦ f (X n ω))-
      upperMean (μ n) (fun ω ↦ f (Y n ω))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hhalf : 0 < ε/2 := by positivity
  have hp : Tendsto (fun n ↦ (μ n).real {ω | ε/2 < dist (X n ω) (Y n ω)})
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.toReal_zero,measureReal_def] using
      (ENNReal.continuousAt_toReal (by simp : (0:ℝ≥0∞) ≠ ∞)).tendsto.comp (hXY (ε/2) hhalf)
  filter_upwards [hp.eventually (gt_mem_nhds hhalf)] with n hn
  have hb := upper_mean_lipschitz_error (μ n) (X n) (Y n) f hf hf0 hf1 hhalf.le
  simp only [Real.dist_eq,sub_zero]
  linarith

/-- Transfer of the bounded-Lipschitz upper-expectation limit through an
outer-probability approximation. This is a proved implication, not an
axiom of weak convergence. -/
theorem upper_mean_limit_transfer
    {S : Type*} [PseudoMetricSpace S]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (X Y : ℕ → Ω → S)
    (hXY : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ μ n {ω | δ < dist (X n ω) (Y n ω)}) atTop (𝓝 0))
    (f : S → ℝ) (hf : LipschitzWith 1 f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    {a : ℝ} (hY : Tendsto (fun n ↦ upperMean (μ n) (fun ω ↦ f (Y n ω))) atTop (𝓝 a)) :
    Tendsto (fun n ↦ upperMean (μ n) (fun ω ↦ f (X n ω))) atTop (𝓝 a) := by
  have h := (upper_mean_lipschitz_asymptotic_equivalence μ X Y hXY f hf hf0 hf1).add hY
  simpa only [sub_add_cancel,zero_add] using h

/-- The elementary convergence-together argument used after finite
approximation. All three limits are explicit; none is replaced by an axiom. -/
theorem convergence_together (a : ℕ → ℝ) (ak : ℕ → ℕ → ℝ) (bk : ℕ → ℝ) (b : ℝ)
    (hfinite : ∀ k, Tendsto (ak k) atTop (𝓝 (bk k)))
    (hb : Tendsto bk atTop (𝓝 b))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K,
      ∀ᶠ n in atTop, |a n-ak k n| < ε) : Tendsto a atTop (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hthird : 0 < ε/3 := by positivity
  obtain ⟨K,hK⟩ := happrox (ε/3) hthird
  have hbk := (Metric.tendsto_nhds.mp hb) (ε/3) hthird
  obtain ⟨k,hk,hkb⟩ := ((eventually_ge_atTop K).and hbk).exists
  have hnk := (Metric.tendsto_nhds.mp (hfinite k)) (ε/3) hthird
  filter_upwards [hK k hk,hnk] with n hn hnk
  have htri1 := abs_sub_le (a n) (ak k n) b
  have htri2 := abs_sub_le (ak k n) (bk k) b
  simp only [Real.dist_eq] at hkb hnk ⊢
  linarith

/-- Finite approximations with ordinary finite-dimensional limits imply
convergence of bounded Lipschitz upper expectations to a given process.
This proves the approximation step while retaining the two approximation
obligations and the finite-dimensional limit as separate inputs. -/
theorem upper_mean_limit_via_approximations
    {Ω' S : Type*} [MeasurableSpace Ω'] [PseudoMetricSpace S]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ω') [IsProbabilityMeasure ν]
    (X : ℕ → Ω → S) (Xk : ℕ → ℕ → Ω → S)
    (Y : Ω' → S) (Yk : ℕ → Ω' → S)
    (happrox : ∀ δ η : ℝ, 0 < δ → 0 < η → ∃ K : ℕ, ∀ k ≥ K,
      ∀ᶠ n in atTop, μ n {ω | δ < dist (X n ω) (Xk k n ω)} < ENNReal.ofReal η)
    (hYapprox : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun k ↦ ν {ω | δ < dist (Yk k ω) (Y ω)}) atTop (𝓝 0))
    (f : S → ℝ) (hf : LipschitzWith 1 f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hfinite : ∀ k, Tendsto (fun n ↦ upperMean (μ n) (fun ω ↦ f (Xk k n ω)))
      atTop (𝓝 (upperMean ν (fun ω ↦ f (Yk k ω))))) :
    Tendsto (fun n ↦ upperMean (μ n) (fun ω ↦ f (X n ω)))
      atTop (𝓝 (upperMean ν (fun ω ↦ f (Y ω)))) := by
  apply convergence_together _ _ _ _ hfinite
  · exact upper_mean_limit_transfer (fun _ ↦ ν) Yk (fun _ ↦ Y)
      hYapprox f hf hf0 hf1 tendsto_const_nhds
  · intro ε hε
    have hhalf : 0 < ε/2 := by positivity
    obtain ⟨K,hK⟩ := happrox (ε/2) (ε/2) hhalf hhalf
    refine ⟨K,?_⟩
    intro k hk
    filter_upwards [hK k hk] with n hn
    have hr := (ENNReal.toReal_lt_toReal (measure_ne_top (μ n) _)
      ENNReal.ofReal_ne_top).mpr hn
    rw [ENNReal.toReal_ofReal hhalf.le] at hr
    have hbound := upper_mean_lipschitz_error (μ n) (X n) (Xk k n) f hf hf0 hf1 hhalf.le
    change (μ n).real {ω | ε/2 < dist (X n ω) (Xk k n ω)} < ε/2 at hr
    linarith

end OuterExpectation
end ResidualProcesses
