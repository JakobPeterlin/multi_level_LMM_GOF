import ResidualProcesses.MarkedEquicontinuity

/-! A dimension-uniform supremum tail bound for the actual indicator
process. Rescaling the coefficient vectors puts the entire process inside
one dyadic modulus ball; the empty indicator pattern supplies its zero
anchor. No process-level tightness assumption is used. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal BigOperators

namespace ResidualProcesses
namespace GaussianSupremum

open GaussianLinear

theorem projected_indicator_sup_tail
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (u : Fin n → ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hidem : ∀ x, Q (Q x) = Q x)
    (hsymm : ∀ x y, inner ℝ (Q x) y = inner ℝ x (Q y))
    (Z : Fin n → Ω → ℝ) (hi : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (K : ℕ) :
    P {ω | ∃ t : ℝ, 96*(K:ℝ)+160 <
      |linearProcess (projectedCoefficient u Q) Z t ω|} ≤ ENNReal.ofReal (60/(2:ℝ)^K) := by
  let r : ℝ := 1/(2:ℝ)^K
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by
    dsimp [r]
    exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  let a := projectedCoefficient u Q
  let b (t : ℝ) := r • a t
  have hdist (s t : ℝ) : dist (b s) (b t) = r*dist (a s) (a t) := by
    simp only [b,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  have hbound (s t : ℝ) : |indicatorCdf u s-indicatorCdf u t| ≤ 1 := by
    apply abs_le.mpr
    have hs := indicator_cdf_bounds u s
    have ht := indicator_cdf_bounds u t
    constructor <;> linarith
  have hdom (s t : ℝ) : (dist (b s) (b t))^2 ≤ |indicatorCdf u s-indicatorCdf u t| := by
    rw [hdist,mul_pow]
    have hd := projected_indicator_domination u Q hidem hsymm s t
    have hr2 : r^2 ≤ 1 := by nlinarith
    calc
      _ ≤ r^2*|indicatorCdf u s-indicatorCdf u t| := mul_le_mul_of_nonneg_left hd (sq_nonneg r)
      _ ≤ _ := by nlinarith [abs_nonneg (indicatorCdf u s-indicatorCdf u t)]
  have hdiam (s t : ℝ) : dist (b s) (b t) ≤ r := by
    rw [hdist]
    have hd := (projected_indicator_domination u Q hidem hsymm s t).trans (hbound s t)
    have hle : dist (a s) (a t) ≤ 1 := by nlinarith [dist_nonneg (x := a s) (y := a t)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hle hr.le
  let t₀ := patternRepresentative u none
  have hvec : indicatorVector u t₀ = 0 := by
    ext i
    change threshold (u i) t₀ = 0
    simp only [threshold,t₀,not_le.mpr (empty_representative_lt u i),↓reduceIte]
  have hzero (ω : Ω) : linearProcess a Z t₀ ω = 0 := by
    simp [linearProcess,a,projectedCoefficient,hvec]
  have hlin (t : ℝ) (ω : Ω) : linearProcess b Z t ω = r*linearProcess a Z t ω := by
    change (∑ i, r*a t i*Z i ω) = r*∑ i, a t i*Z i ω
    simp only [mul_assoc,mul_sum]
  have hmod := linear_process_modulus Z hi hZ b (fun t i ↦ decide (u i ≤ t))
    (fun s t h ↦ by dsimp [b,a]; rw [projected_indicator_pattern u Q s t h])
    (indicatorCdf u) (fun t ↦ (indicator_cdf_bounds u t).1)
    (fun t ↦ (indicator_cdf_bounds u t).2) hdom K
  rw [GaussianChaining.modulus_budget_eq,GaussianChaining.modulus_failure_eq] at hmod
  apply (measure_mono ?_).trans hmod
  rintro ω ⟨t,ht⟩
  refine ⟨t,t₀,hdiam t t₀,?_⟩
  rw [hlin,hlin,hzero,mul_zero,sub_zero,abs_mul,abs_of_pos hr]
  dsimp [r]
  simpa only [one_div,mul_comm,div_eq_mul_inv,one_mul,a] using
    div_lt_div_of_pos_right ht (by positivity : 0 < (2:ℝ)^K)

theorem indicator_sup_measurable
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {n : ℕ} (u : E → Fin n → ℝ) (hu : ∀ i, Measurable (fun e ↦ u e i))
    (Q : E → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (hQ : Measurable Q)
    (Z : Fin n → E × Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) (B : ℝ) :
    MeasurableSet {p | ∃ t : ℝ, B < |linearProcess (projectedCoefficient (u p.1) (Q p.1)) Z t p|} := by
  let a (i : Option (Fin n)) (e : E) :=
    projectedCoefficient (u e) (Q e) (patternRepresentative (u e) i)
  have ha (i : Option (Fin n)) : Measurable (a i) :=
    ConditionalIndicators.random_projected_coefficient_measurable u hu Q hQ _
      (ConditionalIndicators.pattern_representative_measurable u hu i)
  have heq : {p | ∃ t : ℝ, B < |linearProcess (projectedCoefficient (u p.1) (Q p.1)) Z t p|} =
      {p : E × Ω | ∃ i : Option (Fin n), B < |∑ j, a i p.1 j*Z j p|} := by
    ext p
    constructor
    · rintro ⟨t,ht⟩
      obtain ⟨i,hi⟩ := indicator_representative_exists (u p.1) t
      refine ⟨i,?_⟩
      simpa only [a,projectedCoefficient,hi,linearProcess] using ht
    · rintro ⟨i,hi⟩
      exact ⟨patternRepresentative (u p.1) i,hi⟩
  rw [heq]
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion (fun i ↦ measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (ConditionalIndicators.random_linear_process_measurable
      (a i) (ha i) Z hZ)))

/-- Integrating the conditional Gaussian bound gives a uniform-in-size
supremum tail for iid Gaussian marks and arbitrary independent orderings. -/
theorem marked_cdf_sup_tail
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) (P : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (C : ℕ → E → ℝ) (η : ℕ → Ω → ℝ)
    (hC : ∀ i, Measurable (C i)) (hη : ∀ i, Measurable (η i))
    (hiη : iIndepFun η P) (hηLaw : ∀ i, HasLaw (η i) (gaussianReal 0 1) P) (n K : ℕ) :
    ν.prod P {ω | ∃ t, 96*(K:ℝ)+160 < |MarkedEquicontinuity.markedCDF C η n ω t|} ≤
      ENNReal.ofReal (60/(2:ℝ)^K) := by
  let u (e : E) (i : Fin n) := C i e
  let Q (_ : E) := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  let Z (i : Fin n) (p : E × Ω) := η i p.2
  have hm := indicator_sup_measurable u (fun i ↦ hC i) Q measurable_const Z
    (fun i ↦ (hη i).comp measurable_snd) (96*(K:ℝ)+160)
  have hb : (ν ⊗ₘ Kernel.const E P) {p | ∃ t,
      96*(K:ℝ)+160 < |linearProcess (projectedCoefficient (u p.1) (Q p.1)) Z t p|} ≤
      ENNReal.ofReal (60/(2:ℝ)^K) := by
    rw [Measure.compProd_apply hm]
    calc
      _ ≤ ∫⁻ _e, ENNReal.ofReal (60/(2:ℝ)^K) ∂ν := by
        apply lintegral_mono
        intro e
        exact projected_indicator_sup_tail (u e) (Q e) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
          (fun i ω ↦ η i ω) (hiη.precomp Fin.val_injective) (fun i ↦ hηLaw i) K
      _ = _ := by simp
  simpa only [Measure.compProd_const,MarkedEquicontinuity.identity_projection_process,u,Q,Z] using hb

end GaussianSupremum
end ResidualProcesses
