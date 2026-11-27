import ResidualProcesses.MeasureCramerVonMises

/-! A bounded continuous test for outer probabilities of leaving a
neighbourhood of a compact set. The primary path need not be measurable
as a random element of the bounded-path space. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction
namespace P0.NearCompact
open ResidualProcesses OuterWeakConvergence OuterExpectation CramerVonMises
variable {A E : Type*} [MeasurableSpace A] [MetricSpace E]
noncomputable def cutoff (K : Set E) {d : ℝ} (hd : 0<d) (h1 : d≤1) : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun w ↦ min d (Metric.infDist w K))
    (continuous_const.min (Metric.continuous_infDist_pt K)) 1 (fun _ ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min hd.le Metric.infDist_nonneg)]; exact (min_le_left _ _).trans h1)
variable (K : Set E) {d : ℝ} (hd : 0<d) (h1 : d≤1)
theorem bounds (w : E) : 0≤cutoff K hd h1 w ∧ cutoff K hd h1 w≤d := ⟨le_min hd.le Metric.infDist_nonneg,min_le_left _ _⟩
theorem lip : LipschitzWith 1 (cutoff K hd h1) := (Metric.lipschitz_infDist_pt K).const_min d

theorem far (P : Measure A) [IsProbabilityMeasure P] (X : A → E) :
    d*P.real {x | d≤Metric.infDist (X x) K} ≤ boundedUpperMean P X (cutoff K hd h1) := by
  rw [← upper_mean_eq_bounded P X _ (fun w ↦ (bounds K hd h1 w).1),← upper_mean_indicator,← upper_mean_mul P _ hd]
  apply upper_mean_mono P _ _ (fun x ↦ (bounds K hd h1 _).2.trans h1)
  intro x
  by_cases h : x ∈ {z | d≤Metric.infDist (X z) K}
  · rw [Set.indicator_of_mem h,mul_one]; exact le_min le_rfl h
  · rw [Set.indicator_of_notMem h,mul_zero]; exact (bounds K hd h1 _).1

theorem outside [MeasurableSpace E] [BorelSpace E] (P : Measure A) [IsProbabilityMeasure P]
    (X : A → E) (mx : Measurable X) (closed : IsClosed K) :
    (∫ x, cutoff K hd h1 (X x) ∂P) ≤ d*P.real {x | X x ∉ K} := by
  let bad := {x | X x ∉ K}
  have mb : MeasurableSet bad := mx closed.measurableSet.compl
  have le (x : A) : cutoff K hd h1 (X x) ≤ bad.indicator (fun _ ↦ d) x := by
    by_cases hx : X x ∈ K
    · rw [indicator_of_notMem (show x ∉ bad from fun h ↦ h hx)]
      change min d (Metric.infDist (X x) K)≤0; rw [Metric.infDist_zero_of_mem hx]; exact min_le_right _ _
    · rw [indicator_of_mem (show x ∈ bad from hx)]; exact (bounds K hd h1 _).2
  have int := ((cutoff K hd h1).integrable (P.map X)).comp_measurable mx
  exact (integral_mono int ((integrable_const d).indicator mb) le).trans_eq (by rw [integral_indicator_const d mb,smul_eq_mul,mul_comm])

theorem far_integral [MeasurableSpace E] [BorelSpace E] (P : Measure A) [IsProbabilityMeasure P] (X : A → E) (mx : Measurable X) :
    d*P.real {x | d≤Metric.infDist (X x) K} ≤ ∫ x, cutoff K hd h1 (X x) ∂P := by
  have h := far K hd h1 P X
  rw [← upper_mean_eq_bounded P X _ (fun w ↦ (bounds K hd h1 w).1),
    upper_mean_eq_integral P (fun x ↦ cutoff K hd h1 (X x)) ((cutoff K hd h1).continuous.measurable.comp mx) (fun x ↦ (bounds K hd h1 _).1)] at h
  exact h

end P0.NearCompact
