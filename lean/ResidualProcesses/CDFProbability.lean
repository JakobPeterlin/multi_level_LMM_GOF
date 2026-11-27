import ResidualProcesses.GaussianCDF
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Instances.Rat
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! Measurability of uniform cdf errors and convergence in probability.
The uncountable error event is reduced to rational thresholds using
monotonicity and continuity of the population cdf. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal BigOperators

namespace ResidualProcesses
namespace CDFProbability

/-- Bounds at rational thresholds control all real thresholds. Only the
population cdf is required to be continuous; the empirical cdf may jump. -/
theorem uniform_bound_of_rational (F G : ℝ → ℝ) (hF : Monotone F) (hG : Continuous G)
    (δ : ℝ) (hq : ∀ q : ℚ, |F q-G q| ≤ δ) (t : ℝ) : |F t-G t| ≤ δ := by
  have hrat : Monotone (fun q : ℚ ↦ (q:ℝ)) := by
    intro a b hab
    change (a:ℝ) ≤ (b:ℝ)
    exact_mod_cast hab
  obtain ⟨l,hl,hlt,hlconv⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto hrat t
  obtain ⟨r,hr,hrt,hrconv⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto hrat t
  have hlo : G t-δ ≤ F t := by
    apply le_of_tendsto (((hG.tendsto t).comp hlconv).sub_const δ)
    exact Eventually.of_forall (fun n ↦ by
      have hb := (abs_le.mp (hq (l n))).1
      have hf := hF (le_of_lt (hlt n))
      dsimp [Function.comp_def] at *
      linarith)
  have hhi : F t ≤ G t+δ := by
    apply ge_of_tendsto (((hG.tendsto t).comp hrconv).add_const δ)
    exact Eventually.of_forall (fun n ↦ by
      have hb := (abs_le.mp (hq (r n))).2
      have hf := hF (le_of_lt (hrt n))
      dsimp [Function.comp_def] at *
      linarith)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- A strict uniform error exceedance has a rational witness. -/
theorem exists_error_iff_rational (F G : ℝ → ℝ) (hF : Monotone F) (hG : Continuous G)
    (δ : ℝ) : (∃ t : ℝ, δ < |F t-G t|) ↔ ∃ q : ℚ, δ < |F q-G q| := by
  constructor
  · rintro ⟨t,ht⟩
    by_contra h
    push Not at h
    exact (not_lt_of_ge (uniform_bound_of_rational F G hF hG δ h t)) ht
  · rintro ⟨q,hq⟩
    exact ⟨q,hq⟩

theorem ecdf_coordinate_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n)) (n : ℕ) (t : ℝ) :
    Measurable (fun ω ↦ EmpiricalCDF.ecdf X n ω t) := by
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro j hj
  exact Measurable.ite (measurableSet_le (hX j) measurable_const) measurable_const measurable_const

/-- The actual supremum event, rather than an assumed measurable
surrogate, is measurable. -/
theorem uniform_cdf_error_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n))
    (G : ℝ → ℝ) (hG : Continuous G) (n : ℕ) (δ : ℝ) :
    MeasurableSet {ω | ∃ t : ℝ, δ < |EmpiricalCDF.ecdf X n ω t-G t|} := by
  simp_rw [exists_error_iff_rational _ G (EmpiricalCDF.ecdf_monotone X n _) hG δ]
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro q
  exact measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((ecdf_coordinate_measurable X hX n q).sub_const (G q)))

/-- For measurable events, almost-sure eventual exclusion implies
vanishing probabilities. -/
theorem measure_events_tendsto_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (E : ℕ → Set Ω)
    (hE : ∀ n, MeasurableSet (E n))
    (hae : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E n) :
    Tendsto (fun n ↦ P (E n)) atTop (𝓝 0) := by
  have hc := tendsto_lintegral_of_dominated_convergence (μ := P)
    (F := fun n ↦ (E n).indicator (fun _ ↦ (1:ℝ≥0∞))) (f := fun _ ↦ 0)
    (fun _ ↦ 1) (fun n ↦ measurable_const.indicator (hE n))
    (fun n ↦ Eventually.of_forall (fun ω ↦ Set.indicator_le_self' (by simp) _))
    (by simp) (by
      filter_upwards [hae] with ω hω
      apply tendsto_const_nhds.congr'
      filter_upwards [hω] with n hn
      simp [hn])
  simpa [lintegral_indicator (hE _)] using hc

/-- The uniform empirical-cdf error converges in probability under iid
normal sampling, with measurability derived above. -/
theorem gaussian_uniform_cdf_in_probability
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n))
    (hi : Pairwise (fun i j ↦ IndepFun (X i) (X j) P))
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P)
    (μ : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (hLaw : HasLaw (X 0) (gaussianReal μ v) P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P {ω | ∃ t : ℝ,
      ε < |EmpiricalCDF.ecdf X n ω t-cdf (gaussianReal μ v) t|}) atTop (𝓝 0) := by
  apply measure_events_tendsto_zero P _ (fun n ↦
    uniform_cdf_error_measurable X hX _ (GaussianCDF.continuous_gaussian_cdf μ v hv) n ε)
  filter_upwards [GaussianCDF.gaussian_uniform_empirical_cdf X hi hd μ v hv hLaw] with ω hω
  filter_upwards [hω ε hε] with n hn
  exact fun ⟨t,ht⟩ ↦ (not_lt_of_ge (hn t).le) ht

/-- The uniform error is an actual real random variable, not a formal
supremum whose measurability is assumed. -/
noncomputable def uniformError {Ω : Type*} (X : ℕ → Ω → ℝ)
    (G : ℝ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ⨆ t : ℝ, |EmpiricalCDF.ecdf X n ω t-G t|

theorem error_range_bounded {Ω : Type*} (X : ℕ → Ω → ℝ)
    (G : ℝ → ℝ) (hG0 : ∀ t, 0 ≤ G t) (hG1 : ∀ t, G t ≤ 1) (n : ℕ) (ω : Ω) :
    BddAbove (Set.range fun t ↦ |EmpiricalCDF.ecdf X n ω t-G t|) := by
  refine ⟨1,?_⟩
  rintro _ ⟨t,rfl⟩
  exact abs_le.mpr ⟨by linarith [EmpiricalCDF.ecdf_nonneg X n ω t,hG1 t],
    by linarith [EmpiricalCDF.ecdf_le_one X n ω t,hG0 t]⟩

theorem error_le_uniform_error {Ω : Type*} (X : ℕ → Ω → ℝ)
    (G : ℝ → ℝ) (hG0 : ∀ t, 0 ≤ G t) (hG1 : ∀ t, G t ≤ 1) (n : ℕ) (ω : Ω) (t : ℝ) :
    |EmpiricalCDF.ecdf X n ω t-G t| ≤ uniformError X G n ω :=
  le_ciSup (error_range_bounded X G hG0 hG1 n ω) t

theorem uniform_error_nonneg {Ω : Type*} (X : ℕ → Ω → ℝ)
    (G : ℝ → ℝ) (hG0 : ∀ t, 0 ≤ G t) (hG1 : ∀ t, G t ≤ 1) (n : ℕ) (ω : Ω) :
    0 ≤ uniformError X G n ω :=
  (abs_nonneg _).trans (error_le_uniform_error X G hG0 hG1 n ω 0)

theorem uniform_error_gt_iff {Ω : Type*} (X : ℕ → Ω → ℝ)
    (G : ℝ → ℝ) (hG0 : ∀ t, 0 ≤ G t) (hG1 : ∀ t, G t ≤ 1)
    (n : ℕ) (ω : Ω) (δ : ℝ) :
    δ < uniformError X G n ω ↔ ∃ t, δ < |EmpiricalCDF.ecdf X n ω t-G t| :=
  lt_ciSup_iff (error_range_bounded X G hG0 hG1 n ω)

theorem uniform_error_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (hX : ∀ n, Measurable (X n))
    (G : ℝ → ℝ) (hG : Continuous G) (hG0 : ∀ t, 0 ≤ G t) (hG1 : ∀ t, G t ≤ 1)
    (n : ℕ) : Measurable (uniformError X G n) := by
  apply measurable_of_Ioi
  intro δ
  change MeasurableSet {ω | δ < uniformError X G n ω}
  simp_rw [uniform_error_gt_iff X G hG0 hG1]
  exact uniform_cdf_error_measurable X hX G hG n δ

/-- Uniform cdf convergence controls every empirical increment at once. -/
theorem empirical_increment_comparison {Ω : Type*} (X : ℕ → Ω → ℝ)
    (G : ℝ → ℝ) (hG0 : ∀ t, 0 ≤ G t) (hG1 : ∀ t, G t ≤ 1)
    (n : ℕ) (ω : Ω) (s t : ℝ) :
    |EmpiricalCDF.ecdf X n ω s-EmpiricalCDF.ecdf X n ω t| ≤
      |G s-G t|+2*uniformError X G n ω := by
  have hs := abs_le.mp (error_le_uniform_error X G hG0 hG1 n ω s)
  have ht := abs_le.mp (error_le_uniform_error X G hG0 hG1 n ω t)
  have hg := abs_le.mp (le_refl |G s-G t|)
  apply abs_le.mpr
  constructor <;> linarith

end CDFProbability
end ResidualProcesses
