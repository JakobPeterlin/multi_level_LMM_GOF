import ResidualProcesses.GaussianAbsoluteMaximum
import ResidualProcesses.GaussianLowVariance

/-! Uniform anti-concentration of finite Gaussian KS statistics from the
actual coefficient geometry, including coordinates with zero variance. -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped BigOperators ENNReal NNReal

namespace ResidualProcesses
namespace GaussianUniformKS

open GaussianLinear GaussianLowVariance GaussianMaxSections GaussianAbsoluteMaximum

variable {Ω ι T : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype T]

/-- The complete Gaussian vector law of the coefficient process. -/
theorem linear_vector_gaussian (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ι → Ω → ℝ) (hi : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (a : T → EuclideanSpace ℝ ι) :
    HasGaussianLaw (fun ω t ↦ linearProcess a Z t ω) P := by
  let A : Matrix T ι ℝ := fun t i ↦ a t i
  have hG := iIndepFun.hasGaussianLaw (fun i ↦ (hZ i).hasGaussianLaw) hi
  exact hG.map A.mulVecLin.toContinuousLinearMap

theorem linear_vector_measurable (Z : ι → Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (a : T → EuclideanSpace ℝ ι) : Measurable (fun ω t ↦ linearProcess a Z t ω) := by
  apply Measurable.of_eval
  intro t
  exact Finset.measurable_sum _ (fun i _ ↦ (hZ i).const_mul (a t i))

/-- If the full norm exceeds the low-coordinate bound, restriction to
its complement preserves the norm exactly. -/
theorem norm_restrict_eq [DecidableEq T] (x : T → ℝ) (Q : T → Prop) [DecidablePred Q]
    (b : ℝ) (hb : 0 ≤ b) (hfull : b < ‖x‖) (hlow : ∀ t, ¬Q t → |x t| ≤ b) :
    ‖(fun t : {t // Q t} ↦ x t.val)‖=‖x‖ := by
  let y := fun t : {t // Q t} ↦ x t.val
  have hy : b < ‖y‖ := by
    by_contra hnot
    have hle : ‖y‖ ≤ b := le_of_not_gt hnot
    have hall : ‖x‖ ≤ b := by
      apply (pi_norm_le_iff_of_nonneg hb).mpr
      intro t
      by_cases ht : Q t
      · exact (norm_le_pi_norm y ⟨t,ht⟩).trans hle
      · simpa only [Real.norm_eq_abs] using hlow t ht
    exact (not_le_of_gt hfull) hall
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro t
    exact norm_le_pi_norm x t.val
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr
    intro t
    by_cases ht : Q t
    · exact norm_le_pi_norm y ⟨t,ht⟩
    · exact (show ‖x t‖ ≤ b by simpa only [Real.norm_eq_abs] using hlow t ht).trans hy.le

/-- Near zero, one actual nondegenerate Gaussian coordinate controls the
entire KS statistic, irrespective of all other variances. -/
theorem small_norm_bound [Nonempty T] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ι → Ω → ℝ) (hi : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (a : T → EuclideanSpace ℝ ι) (v : ℝ) (hv : 0 < v)
    (t₀ : T) (hvar : v ≤ ‖a t₀‖) (b : ℝ) (hb : 0 ≤ b) :
    P.real {ω | ‖(fun t ↦ linearProcess a Z t ω)‖ ≤ b} ≤
      2*b/Real.sqrt (2*Real.pi*v^2) := by
  have hG := EmpiricalBridge.weighted_normal_gaussian Z hi hZ (a t₀)
  obtain ⟨hlp,hm,hvariance⟩ := linear_moments P Z hi hZ a t₀
  let w : ℝ≥0 := ⟨‖a t₀‖^2,sq_nonneg _⟩
  have hLaw : HasLaw (linearProcess a Z t₀) (gaussianReal 0 w) P := by
    refine ⟨hG.aemeasurable,?_⟩
    have he := hG.map_eq_gaussianReal
    change P.map (linearProcess a Z t₀)=gaussianReal (∫ ω, linearProcess a Z t₀ ω ∂P)
      (Var[linearProcess a Z t₀;P]).toNNReal at he
    rw [hm,hvariance] at he
    have hw : (‖a t₀‖^2).toNNReal=w := by
      apply NNReal.coe_injective
      simp only [Real.coe_toNNReal _ (sq_nonneg _)]
      rfl
    rw [hw] at he
    exact he
  have hbound := GaussianSmallBalls.variance_lower_bound 0 w (v^2) b (sq_pos_of_pos hv)
    (pow_le_pow_left₀ hv.le hvar 2) hb
  have he := hLaw.measureReal_eq (p := fun x : ℝ ↦ |x| ≤ b)
    (measurableSet_le continuous_abs.measurable measurable_const)
  apply (measureReal_mono ?_).trans (he.trans_le hbound)
  intro ω hω
  exact (show |linearProcess a Z t₀ ω| ≤ ‖(fun t ↦ linearProcess a Z t ω)‖ by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun t ↦ linearProcess a Z t ω) t₀).trans hω


set_option maxHeartbeats 2000000 in
/-- Uniform KS anti-concentration over all finite Gaussian coefficient
processes with unit norm bound, the monotone-weight entropy geometry and
one coordinate norm bounded below. Dimensions and zero-variance coordinates
may vary freely. The small-variance and tail reductions are derived. -/
theorem uniform_ks_anticoncentration (v η : ℝ) (hv : 0 < v) (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ ∀ {Ω ι T : Type*} [MeasurableSpace Ω] [Fintype ι]
      [Fintype T] [Nonempty T] (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : ι → Ω → ℝ), (∀ i, Measurable (Z i)) → iIndepFun Z P →
      (∀ i, HasLaw (Z i) (gaussianReal 0 1) P) →
      ∀ (a : T → EuclideanSpace ℝ ι) (F : T → ℝ),
      (∀ t, 0 ≤ F t) → (∀ t, F t ≤ 1) →
      (∀ s t, (dist (a s) (a t))^2 ≤ |F s-F t|) →
      (∀ t, ‖a t‖ ≤ 1) → (∃ t, v ≤ ‖a t‖) → ∀ x : ℝ,
      P.real {ω | |‖(fun t ↦ linearProcess a Z t ω)‖-x| ≤ e}<η := by
  let D := Real.sqrt (2*Real.pi*v^2)
  have hD : 0 < D := by dsimp [D]; positivity
  let b := η*D/32
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨M,hM,hTail⟩ := uniform_supremum_tight (by positivity : 0 < η/4)
  obtain ⟨r₀,hr₀,hLow⟩ := uniform_low_variance_coordinates
    (by positivity : 0 < b/2) (by positivity : 0 < η/4)
  let r := min r₀ (v/2)
  have hr : 0 < r := by dsimp [r]; positivity
  have hrr₀ : r ≤ r₀ := min_le_left _ _
  have hrv : r ≤ v/2 := min_le_right _ _
  let C := lowerDensity ((M+1)/r)
  have hC : 0 < C := lower_density_pos _
  let e := min 1 (min (b/2) (min r (η*r*C/(16*upperDensity))))
  have he : 0 < e := by
    dsimp [e]
    exact lt_min (by norm_num) (lt_min (by positivity)
      (lt_min hr (div_pos (by positivity) (mul_pos (by norm_num) upper_density_pos))))
  have he1 : e ≤ 1 := min_le_left _ _
  have heb : e ≤ b/2 := (min_le_right _ _).trans (min_le_left _ _)
  have her : e ≤ r := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hec : e ≤ η*r*C/(16*upperDensity) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hconst : 2*(e/r)*upperDensity/C ≤ η/4 := by
    have hh := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) upper_density_pos)).mp hec
    have heq : 2*(e/r)*upperDensity/C=2*e*upperDensity/(r*C) := by field_simp
    rw [heq]
    apply (div_le_iff₀ (mul_pos hr hC)).mpr
    have hp : 0 ≤ η*r*C := by positivity
    nlinarith only [hh,hp]
  refine ⟨e,he,?_⟩
  intro Ω ι T _ _ _ _ P _ Z hmZ hi hZ a F h0 h1 hdom ha hnondeg x
  classical
  obtain ⟨t₀,ht₀⟩ := hnondeg
  let X := fun ω t ↦ linearProcess a Z t ω
  have real_lt_of_lt (E : Set Ω) (h : P E<ENNReal.ofReal (η/4)) : P.real E<η/4 := by
    have hh := (ENNReal.toReal_lt_toReal (by finiteness) ENNReal.ofReal_ne_top).mpr h
    simpa only [Measure.real,ENNReal.toReal_ofReal (by positivity : 0 ≤ η/4)] using hh
  have hTailR : P.real {ω | ∃ t, M < |X ω t|}<η/4 :=
    real_lt_of_lt _ (hTail P Z hi hZ a F h0 h1 hdom ha)
  by_cases hx0 : x ≤ b
  · have hsub : {ω | |‖X ω‖-x| ≤ e} ⊆ {ω | ‖X ω‖ ≤ 2*b} := by
      intro ω hω
      change |‖X ω‖-x| ≤ e at hω
      have hh := (abs_le.mp hω).2
      change ‖X ω‖ ≤ 2*b
      linarith
    have hsmall := small_norm_bound P Z hi hZ a v hv t₀ ht₀ (2*b) (by positivity)
    have hh := (measureReal_mono (μ := P) hsub (measure_ne_top P _)).trans hsmall
    have hval : 2*(2*b)/D=η/8 := by dsimp [b]; field_simp [hD.ne']; ring
    change P.real {ω | |‖X ω‖-x| ≤ e}<η
    change P.real {ω | |‖X ω‖-x| ≤ e} ≤ 2*(2*b)/D at hh
    rw [hval] at hh
    linarith
  · by_cases hx1 : M+1 < x
    · have hsub : {ω | |‖X ω‖-x| ≤ e} ⊆ {ω | ∃ t, M < |X ω t|} := by
        intro ω hω
        change |‖X ω‖-x| ≤ e at hω
        by_contra hnot
        have hh : ‖X ω‖ ≤ M := by
          apply (pi_norm_le_iff_of_nonneg hM.le).mpr
          intro t
          have ht : |X ω t| ≤ M := le_of_not_gt (fun h ↦ hnot ⟨t,h⟩)
          simpa only [Real.norm_eq_abs] using ht
        have hbnd := (abs_le.mp hω).1
        linarith
      have hh := (measureReal_mono (μ := P) hsub (measure_ne_top P _)).trans_lt hTailR
      linarith
    · have hx : |x| ≤ M+1 := by rw [abs_of_pos (hb.trans (lt_of_not_ge hx0))]; exact le_of_not_gt hx1
      let S := {t : T // r < ‖a t‖}
      letI : Nonempty S := ⟨⟨t₀,by linarith⟩⟩
      let Y := fun ω (t : S) ↦ X ω t.val
      let Bad := {ω | ∃ t, ‖a t‖ ≤ r ∧ b/2 < |X ω t|}
      have hbad : P.real Bad<η/4 := by
        apply real_lt_of_lt
        apply lt_of_le_of_lt (measure_mono ?_) (hLow P Z hi hZ a F h0 h1 hdom)
        rintro ω ⟨t,ht,hx⟩
        exact ⟨t,ht.trans hrr₀,hx⟩
      have hYm : Measurable Y := linear_vector_measurable Z hmZ (fun t : S ↦ a t.val)
      have hYG : HasGaussianLaw Y P := linear_vector_gaussian P Z hi hZ (fun t : S ↦ a t.val)
      have hmean (t : S) : (∫ ω, Y ω t ∂P)=0 := (linear_moments P Z hi hZ a t.val).2.1
      have hvar (t : S) : Var[fun ω ↦ Y ω t;P]=‖a t.val‖^2 := (linear_moments P Z hi hZ a t.val).2.2
      have hhigh : P.real {ω | |‖Y ω‖-x| ≤ e} ≤ η/4 :=
        (positive_variance_absolute_bound P Y hYm hYG hmean (fun t : S ↦ ‖a t.val‖) hvar
          r hr (fun t ↦ t.property.le) (M+1) x e hx he.le her).trans hconst
      have hsub : {ω | |‖X ω‖-x| ≤ e} ⊆ {ω | |‖Y ω‖-x| ≤ e} ∪ Bad := by
        intro ω hω
        change |‖X ω‖-x| ≤ e at hω
        by_cases hbad : ω ∈ Bad
        · exact Or.inr hbad
        · apply Or.inl
          have hfull : b/2 < ‖X ω‖ := by
            have hh := (abs_le.mp hω).1
            have hxb : b < x := lt_of_not_ge hx0
            linarith
          have hlow t (ht : ¬r < ‖a t‖) : |X ω t| ≤ b/2 := by
            exact le_of_not_gt (fun h ↦ hbad ⟨t,le_of_not_gt ht,h⟩)
          have heq := norm_restrict_eq (X ω) (fun t ↦ r < ‖a t‖) (b/2) (by positivity) hfull hlow
          change |‖Y ω‖-x| ≤ e
          rw [show ‖Y ω‖=‖X ω‖ from heq]
          exact hω
      have hh := (measureReal_mono (μ := P) hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
      have htotal := add_le_add hhigh hbad.le
      change P.real {ω | |‖X ω‖-x| ≤ e}<η
      linarith

end GaussianUniformKS
end ResidualProcesses
