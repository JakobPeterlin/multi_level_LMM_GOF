import ResidualProcesses.OuterExpectation
import ResidualProcesses.LipschitzApproximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Bounded-Lipschitz convergence implies bounded-continuous convergence
for upper expectations of arbitrary random maps into a metric space.
Only the limit random map is assumed measurable. -/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace ResidualProcesses
namespace OuterWeakConvergence

open OuterExpectation LipschitzApproximation

variable {Ω : Type*} [MeasurableSpace Ω]

theorem upper_integral_mul_le (μ : Measure Ω) (f : Ω → ℝ≥0∞)
    (c : ℝ≥0∞) (hc0 : c ≠ 0) (hctop : c ≠ ∞) :
    upperIntegral μ (fun ω ↦ c*f ω) ≤ c*upperIntegral μ f := by
  change _ ≤ c*(⨅ (g : Ω → ℝ≥0∞) (_ : Measurable g) (_ : ∀ ω, f ω ≤ g ω),
    ∫⁻ ω, g ω ∂μ)
  simp_rw [ENNReal.mul_iInf_of_ne hc0 hctop]
  apply le_iInf
  intro g
  apply le_iInf
  intro hg
  apply le_iInf
  intro hfg
  calc
    _ ≤ ∫⁻ ω, c*g ω ∂μ := upper_integral_le (measurable_const.mul hg)
      (fun ω ↦ by gcongr; exact hfg ω)
    _ = c*∫⁻ ω, g ω ∂μ := lintegral_const_mul c hg

/-- Positive homogeneity follows from the measurable-majorant definition,
including for nonmeasurable random variables. -/
theorem upper_integral_mul (μ : Measure Ω) (f : Ω → ℝ≥0∞)
    (c : ℝ≥0∞) (hc0 : c ≠ 0) (hctop : c ≠ ∞) :
    upperIntegral μ (fun ω ↦ c*f ω) = c*upperIntegral μ f := by
  apply le_antisymm (upper_integral_mul_le μ f c hc0 hctop)
  have h := upper_integral_mul_le μ (fun ω ↦ c*f ω) c⁻¹
    (ENNReal.inv_ne_zero.mpr hctop) (ENNReal.inv_ne_top.mpr hc0)
  have heq (ω : Ω) : c⁻¹*(c*f ω) = f ω := by
    rw [← mul_assoc,ENNReal.inv_mul_cancel hc0 hctop,one_mul]
  simp_rw [heq] at h
  have h' : c*upperIntegral μ f ≤ c*(c⁻¹*upperIntegral μ (fun ω ↦ c*f ω)) := by
    gcongr
  simpa only [← mul_assoc,ENNReal.mul_inv_cancel hc0 hctop,one_mul] using h'

theorem upper_mean_mul (μ : Measure Ω) (f : Ω → ℝ) {c : ℝ} (hc : 0 < c) :
    upperMean μ (fun ω ↦ c*f ω) = c*upperMean μ f := by
  unfold upperMean
  simp_rw [ENNReal.ofReal_mul hc.le]
  rw [upper_integral_mul μ _ (ENNReal.ofReal c)
    (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le]

theorem upper_integral_add_const (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ≥0∞) (c : ℝ≥0∞) (hc : c ≠ ∞) :
    upperIntegral μ (fun ω ↦ f ω+c) = upperIntegral μ f+c := by
  apply le_antisymm
  · have h := upper_integral_perturbation μ (fun ω ↦ f ω+c) f ∞ c ∅
      (fun _ ↦ le_top) (fun _ _ ↦ le_rfl)
    simpa only [measure_empty,mul_zero,add_zero] using h
  · unfold upperIntegral
    apply le_iInf
    intro g
    apply le_iInf
    intro hg
    apply le_iInf
    intro hfg
    have hcg (ω : Ω) : c ≤ g ω := (le_add_left le_rfl).trans (hfg ω)
    have h := upper_integral_le (μ := μ) (hg.sub measurable_const)
      (fun ω ↦ ENNReal.le_sub_of_add_le_right hc (hfg ω))
    change upperIntegral μ f+c ≤ ∫⁻ ω, g ω ∂μ
    calc
      _ ≤ (∫⁻ ω, g ω-c ∂μ)+c := add_le_add h le_rfl
      _ = ∫⁻ ω, (g ω-c)+c ∂μ := by
        rw [lintegral_add_right _ measurable_const]
        simp
      _ = ∫⁻ ω, g ω ∂μ := by
        congr 1
        ext ω
        exact tsub_add_cancel_of_le (hcg ω)

theorem upper_mean_add_const (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf0 : ∀ ω, 0 ≤ f ω) {M : ℝ} (hfM : ∀ ω, f ω ≤ M)
    {c : ℝ} (hc : 0 ≤ c) : upperMean μ (fun ω ↦ f ω+c) = upperMean μ f+c := by
  have hfinite : upperIntegral μ (fun ω ↦ ENNReal.ofReal (f ω)) ≠ ∞ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    have h := upper_integral_mono (μ := μ) (fun ω ↦ ENNReal.ofReal_le_ofReal (hfM ω))
    simpa only [upper_integral_const] using h
  unfold upperMean
  simp_rw [ENNReal.ofReal_add (hf0 _) hc]
  rw [upper_integral_add_const μ _ _ ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hfinite ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hc]

/-- Upper expectation of a bounded real test, using a fixed finite shift
to make it nonnegative. The following theorem checks that any larger
valid shift gives the same value. -/
noncomputable def boundedUpperMean {S : Type*} [TopologicalSpace S]
    (μ : Measure Ω) (X : Ω → S) (f : BoundedContinuousFunction S ℝ) : ℝ :=
  upperMean μ (fun ω ↦ f (X ω)+‖f‖)-‖f‖

theorem bounded_upper_mean_shift {S : Type*} [TopologicalSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → S)
    (f : BoundedContinuousFunction S ℝ) {M : ℝ} (hM : ‖f‖ ≤ M) :
    boundedUpperMean μ X f = upperMean μ (fun ω ↦ f (X ω)+M)-M := by
  have h0 (ω : Ω) : 0 ≤ f (X ω)+‖f‖ := by linarith [f.neg_norm_le_apply (X ω)]
  have hB (ω : Ω) : f (X ω)+‖f‖ ≤ 2*‖f‖ := by linarith [f.apply_le_norm (X ω)]
  have h := upper_mean_add_const μ (fun ω ↦ f (X ω)+‖f‖) h0 hB (sub_nonneg.mpr hM)
  have heq (ω : Ω) : f (X ω)+‖f‖+(M-‖f‖) = f (X ω)+M := by ring
  simp_rw [heq] at h
  unfold boundedUpperMean
  linarith

/-- The signed upper expectation is independent of every valid finite
shift, including shifts smaller than the test's supremum norm. -/
theorem bounded_upper_mean_valid_shift {S : Type*} [TopologicalSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → S)
    (f : BoundedContinuousFunction S ℝ) {M : ℝ} (hM : ∀ ω, 0 ≤ f (X ω)+M) :
    boundedUpperMean μ X f = upperMean μ (fun ω ↦ f (X ω)+M)-M := by
  let C : ℝ := max ‖f‖ M
  have hC : ‖f‖ ≤ C := le_max_left _ _
  have hMC : M ≤ C := le_max_right _ _
  have hB (ω : Ω) : f (X ω)+M ≤ ‖f‖+M := add_le_add (f.apply_le_norm _) le_rfl
  have h := upper_mean_add_const μ (fun ω ↦ f (X ω)+M) hM hB (sub_nonneg.mpr hMC)
  have heq (ω : Ω) : f (X ω)+M+(C-M) = f (X ω)+C := by ring
  simp_rw [heq] at h
  rw [bounded_upper_mean_shift μ X f hC]
  linarith

theorem bounded_upper_mean_eq_integral {S : Type*} [TopologicalSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → S)
    (f : BoundedContinuousFunction S ℝ) (hm : Measurable (fun ω ↦ f (X ω))) :
    boundedUpperMean μ X f = ∫ ω, f (X ω) ∂μ := by
  have hi : Integrable (fun ω ↦ f (X ω)) μ :=
    Integrable.of_bound hm.aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun ω ↦ f.norm_coe_le_norm (X ω))
  have h0 (ω : Ω) : 0 ≤ f (X ω)+‖f‖ := by linarith [f.neg_norm_le_apply (X ω)]
  unfold boundedUpperMean
  rw [upper_mean_eq_integral μ _ (hm.add_const _) h0,
    integral_add hi (integrable_const _)]
  simp

theorem upper_mean_mono (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f g : Ω → ℝ) (hg1 : ∀ ω, g ω ≤ 1) (hfg : ∀ ω, f ω ≤ g ω) :
    upperMean μ f ≤ upperMean μ g :=
  ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.one_ne_top (upper_integral_le_one μ g hg1))
    (upper_integral_mono (fun ω ↦ ENNReal.ofReal_le_ofReal (hfg ω)))

/-- Normalization extends the unit-Lipschitz premise to every finite
Lipschitz constant while retaining the unit range. -/
theorem lipschitz_limit_of_unit_lipschitz
    {Ω' S : Type*} [MeasurableSpace Ω'] [PseudoMetricSpace S]
    (μ : ℕ → Measure Ω) (ν : Measure Ω') (X : ℕ → Ω → S) (Y : Ω' → S)
    (hBL : ∀ f : S → ℝ, LipschitzWith 1 f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
      Tendsto (fun n ↦ upperMean (μ n) (fun ω ↦ f (X n ω))) atTop
        (𝓝 (upperMean ν (fun ω ↦ f (Y ω)))))
    (f : S → ℝ) {L : ℝ≥0} (hf : LipschitzWith L f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    Tendsto (fun n ↦ upperMean (μ n) (fun ω ↦ f (X n ω))) atTop
      (𝓝 (upperMean ν (fun ω ↦ f (Y ω)))) := by
  let c : ℝ := (L:ℝ)+1
  have hc : 0 < c := by dsimp [c]; positivity
  let g : S → ℝ := fun x ↦ c⁻¹*f x
  have hg : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    change |c⁻¹*f x-c⁻¹*f y| ≤ 1*dist x y
    rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hc),one_mul]
    have h := mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) (inv_nonneg.mpr hc.le)
    rw [Real.dist_eq] at h
    have hL : c⁻¹*(L:ℝ) ≤ 1 := by
      rw [inv_mul_eq_div,div_le_one hc]
      dsimp [c]
      linarith
    calc
      _ ≤ c⁻¹*((L:ℝ)*dist x y) := h
      _ ≤ dist x y := by nlinarith [dist_nonneg (x := x) (y := y)]
  have hg0 (x : S) : 0 ≤ g x := mul_nonneg (inv_nonneg.mpr hc.le) (hf0 x)
  have hg1 (x : S) : g x ≤ 1 := by
    change c⁻¹*f x ≤ 1
    rw [inv_mul_eq_div,div_le_one hc]
    exact (hf1 x).trans (by dsimp [c]; linarith [NNReal.coe_nonneg L])
  have ht := (hBL g hg hg0 hg1).const_mul c
  have heq (P : Measure Ω) (V : Ω → S) : c*upperMean P (fun ω ↦ g (V ω)) =
      upperMean P (fun ω ↦ f (V ω)) := by
    rw [← upper_mean_mul P _ hc]
    congr 1
    ext ω
    change c*(c⁻¹*f (V ω)) = f (V ω)
    rw [← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]
  have heq' : c*upperMean ν (fun ω ↦ g (Y ω)) = upperMean ν (fun ω ↦ f (Y ω)) := by
    rw [← upper_mean_mul ν _ hc]
    congr 1
    ext ω
    change c*(c⁻¹*f (Y ω)) = f (Y ω)
    rw [← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]
  simpa only [heq,heq'] using ht

/-- Dominated convergence for the Lipschitz envelopes of a continuous
unit-range test. Both limiting expectations are derived from ordinary
integration of the measurable limit process. -/
theorem envelope_mean_limits
    {Ω' S : Type*} [MeasurableSpace Ω'] [PseudoMetricSpace S]
    (ν : Measure Ω') [IsProbabilityMeasure ν] (Y : Ω' → S)
    (hY : ∀ g : S → ℝ, Continuous g → Measurable (fun ω ↦ g (Y ω)))
    (f : S → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    Tendsto (fun k ↦ upperMean ν (fun ω ↦ lowerEnvelope f k (Y ω))) atTop
      (𝓝 (upperMean ν (fun ω ↦ f (Y ω)))) ∧
    Tendsto (fun k ↦ upperMean ν (fun ω ↦ upperEnvelope f k (Y ω))) atTop
      (𝓝 (upperMean ν (fun ω ↦ f (Y ω)))) := by
  have hb (k : ℕ) (x : S) := envelope_bounds f hf0 hf1 k x
  have hlm (k : ℕ) := hY _ (lower_envelope_lipschitz f hf0 k).continuous
  have hum (k : ℕ) := hY _ (upper_envelope_lipschitz f hf1 k).continuous
  have hlo0 (k : ℕ) (x : S) : 0 ≤ lowerEnvelope f k x := (hb k x).1
  have hup0 (k : ℕ) (x : S) : 0 ≤ upperEnvelope f k x := (hf0 x).trans (hb k x).2.2.1
  have hlo1 (k : ℕ) (x : S) : lowerEnvelope f k x ≤ 1 := (hb k x).2.1.trans (hf1 x)
  have hup1 (k : ℕ) (x : S) : upperEnvelope f k x ≤ 1 := (hb k x).2.2.2
  have hleq (k : ℕ) := upper_mean_eq_integral ν _ (hlm k) (fun ω ↦ hlo0 k (Y ω))
  have hueq (k : ℕ) := upper_mean_eq_integral ν _ (hum k) (fun ω ↦ hup0 k (Y ω))
  rw [upper_mean_eq_integral ν _ (hY f hf) (fun ω ↦ hf0 (Y ω))]
  simp_rw [hleq,hueq]
  constructor
  · exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1:ℝ))
      (fun k ↦ (hlm k).aestronglyMeasurable) (integrable_const 1)
      (fun k ↦ Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs,abs_of_nonneg (hlo0 k (Y ω))] using hlo1 k (Y ω))
      (Eventually.of_forall fun ω ↦ lower_envelope_tendsto f hf hf0 hf1 (Y ω))
  · exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1:ℝ))
      (fun k ↦ (hum k).aestronglyMeasurable) (integrable_const 1)
      (fun k ↦ Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs,abs_of_nonneg (hup0 k (Y ω))] using hup1 k (Y ω))
      (Eventually.of_forall fun ω ↦ upper_envelope_tendsto f hf hf0 hf1 (Y ω))

/-- The bounded-Lipschitz criterion for outer weak convergence, proved
for all continuous tests with values in `[0,1]`. Source random maps need
not be measurable, and the index or process space need not be separable. -/
theorem continuous_limit_of_lipschitz
    {Ω' S : Type*} [MeasurableSpace Ω'] [PseudoMetricSpace S]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ω') [IsProbabilityMeasure ν] (X : ℕ → Ω → S) (Y : Ω' → S)
    (hY : ∀ g : S → ℝ, Continuous g → Measurable (fun ω ↦ g (Y ω)))
    (hBL : ∀ f : S → ℝ, LipschitzWith 1 f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
      Tendsto (fun n ↦ upperMean (μ n) (fun ω ↦ f (X n ω))) atTop
        (𝓝 (upperMean ν (fun ω ↦ f (Y ω)))))
    (f : S → ℝ) (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    Tendsto (fun n ↦ upperMean (μ n) (fun ω ↦ f (X n ω))) atTop
      (𝓝 (upperMean ν (fun ω ↦ f (Y ω)))) := by
  have hb (k : ℕ) (x : S) := envelope_bounds f hf0 hf1 k x
  have hl := envelope_mean_limits ν Y hY f hf hf0 hf1
  have hlow (k : ℕ) := lipschitz_limit_of_unit_lipschitz μ ν X Y hBL
    (lowerEnvelope f k) (lower_envelope_lipschitz f hf0 k)
    (fun x ↦ (hb k x).1) (fun x ↦ (hb k x).2.1.trans (hf1 x))
  have hupp (k : ℕ) := lipschitz_limit_of_unit_lipschitz μ ν X Y hBL
    (upperEnvelope f k) (upper_envelope_lipschitz f hf1 k)
    (fun x ↦ (hf0 x).trans (hb k x).2.2.1) (fun x ↦ (hb k x).2.2.2)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨k,hklo,hkhi⟩ := ((Metric.tendsto_nhds.mp hl.1 (ε/3) he).and
    (Metric.tendsto_nhds.mp hl.2 (ε/3) he)).exists
  filter_upwards [Metric.tendsto_nhds.mp (hlow k) (ε/3) he,
    Metric.tendsto_nhds.mp (hupp k) (ε/3) he] with n hnlo hnhi
  have hbelow := upper_mean_mono (μ n) (fun ω ↦ lowerEnvelope f k (X n ω))
    (fun ω ↦ f (X n ω)) (fun ω ↦ hf1 _) (fun ω ↦ (hb k _).2.1)
  have habove := upper_mean_mono (μ n) (fun ω ↦ f (X n ω))
    (fun ω ↦ upperEnvelope f k (X n ω)) (fun ω ↦ (hb k _).2.2.2)
    (fun ω ↦ (hb k _).2.2.1)
  simp only [Real.dist_eq,abs_lt] at hklo hkhi hnlo hnhi ⊢
  constructor <;> linarith

/-- Full bounded-continuous upper-expectation criterion. This is the
test-function conclusion in Hoffmann--Jørgensen weak convergence; the
limit is evaluated by its ordinary expectation. -/
theorem bounded_continuous_limit_of_lipschitz
    {Ω' S : Type*} [MeasurableSpace Ω'] [PseudoMetricSpace S]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ω') [IsProbabilityMeasure ν] (X : ℕ → Ω → S) (Y : Ω' → S)
    (hY : ∀ g : S → ℝ, Continuous g → Measurable (fun ω ↦ g (Y ω)))
    (hBL : ∀ f : S → ℝ, LipschitzWith 1 f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
      Tendsto (fun n ↦ upperMean (μ n) (fun ω ↦ f (X n ω))) atTop
        (𝓝 (upperMean ν (fun ω ↦ f (Y ω)))))
    (f : BoundedContinuousFunction S ℝ) :
    Tendsto (fun n ↦ boundedUpperMean (μ n) (X n) f) atTop
      (𝓝 (∫ ω, f (Y ω) ∂ν)) := by
  let c : ℝ := 2*‖f‖+1
  have hc : 0 < c := by dsimp [c]; positivity
  let g : S → ℝ := fun x ↦ c⁻¹*(f x+‖f‖)
  have hg : Continuous g := continuous_const.mul (f.continuous.add continuous_const)
  have hg0 (x : S) : 0 ≤ g x := by
    apply mul_nonneg (inv_nonneg.mpr hc.le)
    linarith [f.neg_norm_le_apply x]
  have hg1 (x : S) : g x ≤ 1 := by
    change c⁻¹*(f x+‖f‖) ≤ 1
    rw [inv_mul_eq_div,div_le_one hc]
    dsimp [c]
    linarith [f.apply_le_norm x]
  have ht := continuous_limit_of_lipschitz μ ν X Y hY hBL g hg hg0 hg1
  have hx (n : ℕ) := upper_mean_mul (μ n) (fun ω ↦ f (X n ω)+‖f‖) (inv_pos.mpr hc)
  have hy := upper_mean_mul ν (fun ω ↦ f (Y ω)+‖f‖) (inv_pos.mpr hc)
  change Tendsto (fun n ↦ upperMean (μ n) (fun ω ↦ c⁻¹*(f (X n ω)+‖f‖))) atTop
    (𝓝 (upperMean ν (fun ω ↦ c⁻¹*(f (Y ω)+‖f‖)))) at ht
  simp_rw [hx,hy] at ht
  have ht' := (ht.const_mul c).sub_const ‖f‖
  rw [← bounded_upper_mean_eq_integral ν Y f (hY f f.continuous)]
  simpa only [boundedUpperMean,← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul] using ht'

/-- Convergence of all bounded continuous upper expectations also gives
asymptotic measurability: the gap between upper and lower expectations
tends to zero for each such test. Here the lower expectation of `f` is
written as minus the upper expectation of `-f`. -/
theorem test_asymptotic_measurability
    {Ω' S : Type*} [MeasurableSpace Ω'] [PseudoMetricSpace S]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ω') [IsProbabilityMeasure ν] (X : ℕ → Ω → S) (Y : Ω' → S)
    (hY : ∀ g : S → ℝ, Continuous g → Measurable (fun ω ↦ g (Y ω)))
    (hBL : ∀ f : S → ℝ, LipschitzWith 1 f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) →
      Tendsto (fun n ↦ upperMean (μ n) (fun ω ↦ f (X n ω))) atTop
        (𝓝 (upperMean ν (fun ω ↦ f (Y ω)))))
    (f : BoundedContinuousFunction S ℝ) :
    Tendsto (fun n ↦ boundedUpperMean (μ n) (X n) f+
      boundedUpperMean (μ n) (X n) (-f)) atTop (𝓝 0) := by
  have h := (bounded_continuous_limit_of_lipschitz μ ν X Y hY hBL f).add
    (bounded_continuous_limit_of_lipschitz μ ν X Y hY hBL (-f))
  simpa only [BoundedContinuousFunction.neg_apply,integral_neg,add_neg_cancel] using h

/-- Full outer weak convergence is preserved under a perturbation
vanishing in outer probability in the ambient metric. -/
theorem bounded_continuous_limit_transfer
    {Ω' S : Type*} [MeasurableSpace Ω'] [PseudoMetricSpace S]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ω') [IsProbabilityMeasure ν]
    (X Y : ℕ → Ω → S) (Z : Ω' → S)
    (hZ : ∀ g : S → ℝ, Continuous g → Measurable (fun ω ↦ g (Z ω)))
    (herr : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n ↦ μ n {ω | δ < dist (X n ω) (Y n ω)}) atTop (𝓝 0))
    (hY : ∀ f : BoundedContinuousFunction S ℝ,
      Tendsto (fun n ↦ boundedUpperMean (μ n) (Y n) f) atTop (𝓝 (∫ ω, f (Z ω) ∂ν)))
    (f : BoundedContinuousFunction S ℝ) :
    Tendsto (fun n ↦ boundedUpperMean (μ n) (X n) f) atTop (𝓝 (∫ ω, f (Z ω) ∂ν)) := by
  apply bounded_continuous_limit_of_lipschitz μ ν X Z hZ ?_ f
  intro g hg hg0 hg1
  let b : BoundedContinuousFunction S ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup g hg.continuous 1 (fun x ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (hg0 x)]
      exact hg1 x)
  have hb (x : S) : b x = g x := rfl
  have heq (n : ℕ) : boundedUpperMean (μ n) (Y n) b =
      upperMean (μ n) (fun ω ↦ g (Y n ω)) := by
    simpa only [hb,add_zero,sub_zero] using
      bounded_upper_mean_valid_shift (μ n) (Y n) b (M := 0) (fun ω ↦ by
        change 0 ≤ g (Y n ω)+0
        simpa only [add_zero] using hg0 (Y n ω))
  have ht := hY b
  simp_rw [heq,hb] at ht
  have hz := upper_mean_eq_integral ν (fun ω ↦ g (Z ω))
    (hZ g hg.continuous) (fun ω ↦ hg0 (Z ω))
  rw [← hz] at ht
  exact upper_mean_limit_transfer μ X Y herr g hg hg0 hg1 ht

end OuterWeakConvergence
end ResidualProcesses
