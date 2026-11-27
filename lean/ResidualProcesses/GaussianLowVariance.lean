import ResidualProcesses.GaussianMatrixLaws
import ResidualProcesses.GaussianLinear

/-! Uniform removal of small-variance coordinates under the paper's
one-dimensional monotone-weight entropy bound. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped BigOperators ENNReal NNReal

namespace ResidualProcesses
namespace GaussianLowVariance

open GaussianLinear GaussianChaining

/-- The exact mean and variance of a Gaussian coefficient process. -/
theorem linear_moments {Ω ι T : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ι → Ω → ℝ) (hi : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (a : T → EuclideanSpace ℝ ι) (t : T) :
    MemLp (linearProcess a Z t) 2 P ∧
    (∫ ω, linearProcess a Z t ω ∂P)=0 ∧
    Var[linearProcess a Z t;P]=‖a t‖^2 := by
  have hG := EmpiricalBridge.weighted_normal_gaussian Z hi hZ (a t)
  refine ⟨hG.memLp_two,?_,?_⟩
  · unfold linearProcess
    rw [integral_finsetSum _ (fun i _ ↦ (hZ i).hasGaussianLaw.integrable.const_mul _)]
    have hm i : (∫ ω, Z i ω ∂P)=0 := by rw [(hZ i).integral_eq]; simp
    simp [integral_const_mul,hm]
  · have h := EmpiricalBridge.weighted_normal_covariance Z hi hZ (a t) (a t)
    rw [covariance_self hG.aemeasurable] at h
    change Var[fun ω ↦ ∑ i, a t i*Z i ω;P]=‖a t‖^2
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [pow_two] using h

set_option maxHeartbeats 1000000 in
/-- Uniform small-variance supremum control, derived from the existing
Gaussian chaining proof and a single exact Gaussian variance calculation.
The selected coefficient norm bound is independent of all dimensions. -/
theorem uniform_small_coefficients {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ {Ω ι T : Type*} [MeasurableSpace Ω] [Fintype ι]
      [Fintype T] [Nonempty T] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : ι → Ω → ℝ), iIndepFun Z P →
      (∀ i, HasLaw (Z i) (gaussianReal 0 1) P) →
      ∀ (a : T → EuclideanSpace ℝ ι) (F : T → ℝ),
      (∀ t, 0 ≤ F t) → (∀ t, F t ≤ 1) →
      (∀ s t, (dist (a s) (a t))^2 ≤ |F s-F t|) →
      (∀ t, ‖a t‖ ≤ r) →
      P {ω | ∃ t, ε < |linearProcess a Z t ω|}<ENNReal.ofReal η := by
  obtain ⟨δ,hδ,hmod⟩ := uniform_finite_gaussian_equicontinuity
    (by positivity : 0 < ε/2) (by positivity : 0 < η/2)
  let r := min (δ/2) (ε*Real.sqrt η/4)
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r,hr,?_⟩
  intro Ω ι T _ _ _ _ P _ Z hi hZ a F h0 h1 hdom ha
  let t₀ : T := Classical.choice inferInstance
  have hdiam s t : dist (a s) (a t) ≤ δ := by
    have hb : dist (a s) (a t) ≤ ‖a s‖+‖a t‖ := by
      simpa using dist_triangle (a s) 0 (a t)
    have hle : r ≤ δ/2 := min_le_left _ _
    linarith [ha s,ha t]
  have hmod' := hmod P F h0 h1 (fun s t ↦ dist (a s) (a t))
    (fun s t ↦ dist_nonneg) (fun s t ↦ dist_comm _ _)
    (fun s t u ↦ dist_triangle _ _ _) hdom (linearProcess a Z)
    (linear_increment_subgaussian Z hi hZ a)
  let A := {ω | ∃ s t, dist (a s) (a t) ≤ δ ∧ ε/2 < |linearProcess a Z s ω-linearProcess a Z t ω|}
  let B := {ω | ε/2 ≤ |linearProcess a Z t₀ ω|}
  have hA : P A<ENNReal.ofReal (η/2) := hmod'
  have hB : P B<ENNReal.ofReal (η/2) := by
    obtain ⟨hlp,hm,hv⟩ := linear_moments P Z hi hZ a t₀
    have hb := meas_ge_le_variance_div_sq hlp (by positivity : 0 < ε/2)
    rw [hm,hv] at hb
    simp only [sub_zero] at hb
    have hn : ‖a t₀‖^2 ≤ r^2 := pow_le_pow_left₀ (norm_nonneg _) (ha t₀) 2
    have hrle : r ≤ ε*Real.sqrt η/4 := min_le_right _ _
    have hr2 : r^2 ≤ ε^2*η/16 := by
      have hh := pow_le_pow_left₀ hr.le hrle 2
      rw [div_pow,mul_pow,Real.sq_sqrt hη.le] at hh
      norm_num at hh
      exact hh
    have hsmall : ‖a t₀‖^2/(ε/2)^2 < η/2 := by
      apply (div_lt_iff₀ (sq_pos_of_pos (by positivity : 0 < ε/2))).mpr
      have heq : (η/2)*(ε/2)^2=ε^2*η/8 := by ring
      rw [heq]
      have hp : 0 < ε^2*η := mul_pos (sq_pos_of_pos hε) hη
      nlinarith
    exact hb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < η/2)).mpr hsmall)
  have hsub : {ω | ∃ t, ε < |linearProcess a Z t ω|} ⊆ A ∪ B := by
    rintro ω ⟨t,ht⟩
    by_cases hb : ω ∈ B
    · exact Or.inr hb
    · apply Or.inl
      have hb' : |linearProcess a Z t₀ ω| < ε/2 := lt_of_not_ge hb
      have htri := abs_sub_le (linearProcess a Z t ω) (linearProcess a Z t₀ ω) 0
      simp only [sub_zero] at htri
      exact ⟨t,t₀,hdiam t t₀,by linarith⟩
  calc
    _ ≤ P (A ∪ B) := measure_mono hsub
    _ ≤ P A+P B := measure_union_le _ _
    _ < ENNReal.ofReal (η/2)+ENNReal.ofReal (η/2) := ENNReal.add_lt_add hA hB
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- The preceding uniform bound applies directly to the subset of all
small-variance coordinates; the subset may be empty and may change with
sample size. No bound on the remaining coordinate variances is needed. -/
theorem uniform_low_variance_coordinates {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ {Ω ι T : Type*} [MeasurableSpace Ω] [Fintype ι]
      [Fintype T] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : ι → Ω → ℝ), iIndepFun Z P →
      (∀ i, HasLaw (Z i) (gaussianReal 0 1) P) →
      ∀ (a : T → EuclideanSpace ℝ ι) (F : T → ℝ),
      (∀ t, 0 ≤ F t) → (∀ t, F t ≤ 1) →
      (∀ s t, (dist (a s) (a t))^2 ≤ |F s-F t|) →
      P {ω | ∃ t, ‖a t‖ ≤ r ∧ ε < |linearProcess a Z t ω|}<ENNReal.ofReal η := by
  classical
  obtain ⟨r,hr,hbound⟩ := uniform_small_coefficients hε hη
  refine ⟨r,hr,?_⟩
  intro Ω ι T _ _ _ P _ Z hi hZ a F h0 h1 hdom
  by_cases he : ∃ t, ‖a t‖ ≤ r
  · let S := {t : T // ‖a t‖ ≤ r}
    letI : Nonempty S := ⟨⟨he.choose,he.choose_spec⟩⟩
    have hh := hbound P Z hi hZ (fun t : S ↦ a t.val) (fun t : S ↦ F t.val)
      (fun t ↦ h0 t.val) (fun t ↦ h1 t.val) (fun s t ↦ hdom s.val t.val) (fun t ↦ t.property)
    apply lt_of_le_of_lt (measure_mono ?_) hh
    rintro ω ⟨t,ht,hx⟩
    exact ⟨⟨t,ht⟩,hx⟩
  · have hz : {ω | ∃ t, ‖a t‖ ≤ r ∧ ε < |linearProcess a Z t ω|}=∅ := by
      ext ω
      simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false,not_exists,not_and]
      intro t ht
      exact (he ⟨t,ht⟩).elim
    rw [hz,measure_empty]
    exact ENNReal.ofReal_pos.mpr hη


/-- Uniform tightness of the complete coefficient process follows by
rescaling the small-coefficient result. -/
theorem uniform_supremum_tight {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ {Ω ι T : Type*} [MeasurableSpace Ω] [Fintype ι]
      [Fintype T] [Nonempty T] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : ι → Ω → ℝ), iIndepFun Z P →
      (∀ i, HasLaw (Z i) (gaussianReal 0 1) P) →
      ∀ (a : T → EuclideanSpace ℝ ι) (F : T → ℝ),
      (∀ t, 0 ≤ F t) → (∀ t, F t ≤ 1) →
      (∀ s t, (dist (a s) (a t))^2 ≤ |F s-F t|) →
      (∀ t, ‖a t‖ ≤ 1) →
      P {ω | ∃ t, M < |linearProcess a Z t ω|}<ENNReal.ofReal η := by
  obtain ⟨r,hr,hbound⟩ := uniform_small_coefficients (by norm_num : (0 : ℝ) < 1) hη
  let r' := min r 1
  have hr' : 0 < r' := lt_min hr (by norm_num)
  have hr1 : r' ≤ 1 := min_le_right _ _
  refine ⟨1/r',by positivity,?_⟩
  intro Ω ι T _ _ _ _ P _ Z hi hZ a F h0 h1 hdom ha
  let b := fun t ↦ r' • a t
  have hnorm t : ‖b t‖ ≤ r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr']
    exact (mul_le_of_le_one_right hr'.le (ha t)).trans (min_le_left _ _)
  have hdist s t : dist (b s) (b t)=r'*dist (a s) (a t) := by
    simp only [b,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hr']
  have hbdom s t : (dist (b s) (b t))^2 ≤ |F s-F t| := by
    rw [hdist,mul_pow]
    have hsq : r'^2 ≤ 1 := by nlinarith
    calc
      _ ≤ 1*(dist (a s) (a t))^2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ ≤ _ := by simpa using hdom s t
  have hb := hbound P Z hi hZ b F h0 h1 hbdom hnorm
  have heq t ω : linearProcess b Z t ω=r'*linearProcess a Z t ω := by
    simp only [linearProcess,b,PiLp.smul_apply,smul_eq_mul,mul_assoc,mul_sum]
  apply lt_of_le_of_lt (measure_mono ?_) hb
  rintro ω ⟨t,ht⟩
  refine ⟨t,?_⟩
  rw [heq,abs_mul,abs_of_pos hr']
  have hh := (div_lt_iff₀ hr').mp ht
  nlinarith

end GaussianLowVariance
end ResidualProcesses
