import ResidualProcesses.GaussianEnergyIntervals

/-! Uniform root-CvM anti-concentration, including growing dimensions,
arbitrary finite probability weights, and singular Gaussian covariance. -/

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace ResidualProcesses
namespace GaussianUniformCvM

open GaussianEnergyIntervals GaussianMaxSections GaussianLinear

variable {Ω ι T : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype T]

/-- Positive weights make the quadratic statistic a squared seminorm. -/
theorem energy_nonneg (p : T → ℝ) (hp : ∀ t, 0 ≤ p t)
    (a : T → EuclideanSpace ℝ ι) (z : ι → ℝ) : 0 ≤ energy p a z :=
  sum_nonneg (fun t _ ↦ mul_nonneg (hp t) (sq_nonneg _))

/-- The root-energy statistic is bounded by the largest process coordinate. -/
theorem root_energy_le_norm (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (hsum : ∑ t, p t=1)
    (a : T → EuclideanSpace ℝ ι) (Z : ι → Ω → ℝ) (ω : Ω) :
    Real.sqrt (energy p a (fun i ↦ Z i ω)) ≤ ‖(fun t ↦ linearProcess a Z t ω)‖ := by
  let X := fun t ↦ linearProcess a Z t ω
  have he : energy p a (fun i ↦ Z i ω) ≤ ‖X‖^2 := by
    calc
      _ ≤ ∑ t, p t*‖X‖^2 := by
        apply sum_le_sum
        intro t ht
        apply mul_le_mul_of_nonneg_left _ (hp t)
        have hh : |X t| ≤ ‖X‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm X t
        change (X t)^2 ≤ ‖X‖^2
        nlinarith [abs_le.mp hh]
      _ = _ := by rw [← Finset.sum_mul,hsum,one_mul]
  have hh := Real.sqrt_le_sqrt he
  simpa only [Real.sqrt_sq (norm_nonneg X)] using hh

/-- A short interval for a nonnegative square root lies in a short
quadratic interval when its centre is in a fixed compact set. -/
theorem root_band_subset (E : Ω → ℝ) (hE : ∀ ω, 0 ≤ E ω)
    (M x e : ℝ) (hx : |x| ≤ M) (he : 0 ≤ e) (he1 : e ≤ 1) :
    {ω | |Real.sqrt (E ω)-x| ≤ e} ⊆
      {ω | x^2-(2*M+1)*e ≤ E ω ∧ E ω ≤ (x^2-(2*M+1)*e)+2*(2*M+1)*e} := by
  intro ω hω
  change |Real.sqrt (E ω)-x| ≤ e at hω
  have hroot := Real.sq_sqrt (hE ω)
  have hsum : |Real.sqrt (E ω)+x| ≤ 2*M+1 := by
    have hh := abs_add_le (Real.sqrt (E ω)-x) (2*x)
    have heq : Real.sqrt (E ω)-x+2*x=Real.sqrt (E ω)+x := by ring
    rw [heq,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
    linarith
  have habs : |E ω-x^2| ≤ (2*M+1)*e := by
    have heq : E ω-x^2=(Real.sqrt (E ω)-x)*(Real.sqrt (E ω)+x) := by nlinarith
    rw [heq,abs_mul]
    have hh := mul_le_mul hω hsum (abs_nonneg _) he
    simpa only [mul_comm] using hh
  have hh := abs_le.mp habs
  constructor <;> linarith [hh.1,hh.2]

set_option maxHeartbeats 1000000 in
/-- Complete dimension-uniform root-CvM anti-concentration from the actual
Gaussian sampling assumptions and the integrated projection geometry. -/
theorem uniform_cvm_anticoncentration (v η : ℝ) (hv : 0 < v) (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ ∀ {Ω ι T : Type*} [MeasurableSpace Ω] [Fintype ι]
      [Fintype T] [Nonempty T] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : ι → Ω → ℝ), (∀ i, Measurable (Z i)) → iIndepFun Z P →
      (∀ i, HasLaw (Z i) (gaussianReal 0 1) P) →
      ∀ (p : T → ℝ), (∀ t, 0 ≤ p t) → (∑ t, p t=1) →
      ∀ (a : T → EuclideanSpace ℝ ι) (F : T → ℝ),
      (∀ t, 0 ≤ F t) → (∀ t, F t ≤ 1) →
      (∀ s t, (dist (a s) (a t))^2 ≤ |F s-F t|) →
      (∀ t, ‖a t‖ ≤ 1) → (v^2 ≤ ∑ t, p t*‖a t‖^2) →
      ∀ x : ℝ, P.real {ω | |Real.sqrt (energy p a (fun i ↦ Z i ω))-x| ≤ e}<η := by
  obtain ⟨M,hM,hTail⟩ := GaussianLowVariance.uniform_supremum_tight (by positivity : 0 < η/2)
  let q := v^4/(32*(GaussianEnergyDirection.bins v : ℝ))
  have hbin : (0 : ℝ) < GaussianEnergyDirection.bins v := by exact_mod_cast GaussianEnergyDirection.bins_pos v
  have hq : 0 < q := by dsimp [q]; positivity
  let A := 2*(M+1)+1
  have hA : 0 < A := by dsimp [A]; linarith
  let c := η/(4*upperDensity)
  have hc : 0 < c := div_pos hη (mul_pos (by norm_num) upper_density_pos)
  let e := min 1 (q*c^2/(2*A))
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e ≤ 1 := min_le_left _ _
  have hec : e ≤ q*c^2/(2*A) := min_le_right _ _
  have hsq : 2*A*e/q ≤ c^2 := by
    apply (div_le_iff₀ hq).mpr
    have hh := (le_div_iff₀ (by positivity : 0 < 2*A)).mp hec
    nlinarith only [hh]
  have hconst : 2*Real.sqrt ((2*A*e)/q)*upperDensity ≤ η/2 := by
    have hs := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hc.le] at hs
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2)) upper_density_pos.le
    have heq : 2*c*upperDensity=η/2 := by dsimp [c]; field_simp [upper_density_pos.ne']; ring
    rw [heq] at hh
    exact hh
  refine ⟨e,he,?_⟩
  intro Ω ι T _ _ _ _ P _ Z hmZ hi hZ p hp hsum a F h0 h1 hdom ha hvar x
  let E := fun ω ↦ energy p a (fun i ↦ Z i ω)
  let X := fun ω t ↦ linearProcess a Z t ω
  have hE : ∀ ω, 0 ≤ E ω := fun ω ↦ energy_nonneg p hp a _
  have hroot ω : Real.sqrt (E ω) ≤ ‖X ω‖ := root_energy_le_norm p hp hsum a Z ω
  have hTailR : P.real {ω | ∃ t, M < |X ω t|}<η/2 := by
    have hh := (ENNReal.toReal_lt_toReal (by finiteness) ENNReal.ofReal_ne_top).mpr
      (hTail P Z hi hZ a F h0 h1 hdom ha)
    simpa only [Measure.real,ENNReal.toReal_ofReal (by positivity : 0 ≤ η/2)] using hh
  by_cases hxlo : x < -(M+1)
  · have hsub : {ω | |Real.sqrt (E ω)-x| ≤ e} ⊆ ∅ := by
      intro ω hω
      change |Real.sqrt (E ω)-x| ≤ e at hω
      have hh := (abs_le.mp hω).2
      have hn := Real.sqrt_nonneg (E ω)
      exfalso
      linarith
    have hh := measureReal_mono (μ := P) hsub (measure_ne_top P _)
    simp only [measureReal_empty] at hh
    change P.real {ω | |Real.sqrt (E ω)-x| ≤ e}<η
    exact hh.trans_lt hη
  · by_cases hxhi : M+1 < x
    · have hsub : {ω | |Real.sqrt (E ω)-x| ≤ e} ⊆ {ω | ∃ t, M < |X ω t|} := by
        intro ω hω
        change |Real.sqrt (E ω)-x| ≤ e at hω
        by_contra hnot
        have hh : ‖X ω‖ ≤ M := by
          apply (pi_norm_le_iff_of_nonneg hM.le).mpr
          intro t
          have ht : |X ω t| ≤ M := le_of_not_gt (fun h ↦ hnot ⟨t,h⟩)
          simpa only [Real.norm_eq_abs] using ht
        have hb := (abs_le.mp hω).1
        have hr := hroot ω
        linarith
      have hh := (measureReal_mono (μ := P) hsub (measure_ne_top P _)).trans_lt hTailR
      change P.real {ω | |Real.sqrt (E ω)-x| ≤ e}<η
      linarith
    · have hx : |x| ≤ M+1 := abs_le.mpr ⟨le_of_not_gt hxlo,le_of_not_gt hxhi⟩
      have hsub := root_band_subset E hE (M+1) x e hx he.le he1
      have hb := geometric_energy_interval P Z hmZ hi hZ p hp hsum a ha F h0 h1 hdom
        v hv hvar (x^2-A*e) (2*A*e) (by positivity)
      have hh := (measureReal_mono (μ := P) hsub (measure_ne_top P _)).trans (hb.trans hconst)
      change P.real {ω | |Real.sqrt (E ω)-x| ≤ e}<η
      linarith

end GaussianUniformCvM
end ResidualProcesses
