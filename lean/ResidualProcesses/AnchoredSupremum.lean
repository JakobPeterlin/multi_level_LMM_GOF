import ResidualProcesses.SecondarySmooth

/-! **Lemma `lem:anchored-supremum`.** Rescaling the coefficient vectors of a
Gaussian linear process by `2^{-K}` puts every pair of indices inside one
dyadic modulus ball, so the chaining bound of `lem:dyadic-modulus` controls
the diameter `sup_{s,t} |X(s) − X(t)|` of the whole path, with probability
at least `1 − 60·2^{-K}`. If the path vanishes at some index, or tends to
zero along a sequence of indices, the same bound controls `sup_t |X(t)|`.
The lemma is then specialized to the leading secondary processes of the
paper (indicator and smooth weights, `O_S` and `F`), whose conditional laws
given the data are Gaussian linear processes with the universal modulus:
this is the conditional tightness of the secondary Kolmogorov–Smirnov
statistic used in Theorem `thm:power`, and it holds whether or not the
null hypothesis is true. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Finset
open scoped ENNReal NNReal BigOperators MatrixOrder

namespace ResidualProcesses
namespace AnchoredSupremum

open GaussianLinear GaussianChaining

section General

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

omit [MeasurableSpace Ω] in
/-- The rescaled linear process is `r` times the original one. -/
theorem linear_process_smul {ι T : Type*} [Fintype ι]
    (a : T → EuclideanSpace ℝ ι) (Z : ι → Ω → ℝ) (r : ℝ) (t : T) (ω : Ω) :
    linearProcess (fun t ↦ r • a t) Z t ω = r*linearProcess a Z t ω := by
  simp only [linearProcess, PiLp.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

omit [MeasurableSpace Ω] in
/-- Every coefficient distance is at most one under the cdf domination. -/
theorem dist_le_one_of_domination {ι T : Type*} [Fintype ι]
    (a : T → EuclideanSpace ℝ ι) (F : T → ℝ) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1)
    (hdom : ∀ s t, (dist (a s) (a t))^2 ≤ |F s-F t|) (s t : T) :
    dist (a s) (a t) ≤ 1 := by
  have hF : |F s-F t| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [h0 s, h1 s, h0 t, h1 t]
  have h := (hdom s t).trans hF
  nlinarith [dist_nonneg (x := a s) (y := a t)]

/-- The common rescaling step: after multiplication by `2^{-K}`, every pair
of coefficient vectors lies within the dyadic radius, and the modulus bound
becomes a diameter bound. -/
theorem diameter_of_modulus [IsProbabilityMeasure P]
    {ι T : Type*} [Fintype ι]
    (Z : ι → Ω → ℝ) (a : T → EuclideanSpace ℝ ι)
    (F : T → ℝ) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1)
    (hdom : ∀ s t, (dist (a s) (a t))^2 ≤ |F s-F t|) (K : ℕ)
    (hmod : P {ω | ∃ s t, dist ((1/(2:ℝ)^K) • a s) ((1/(2:ℝ)^K) • a t) ≤ dyadicRadius K ∧
      2*chainBudget K+2*dyadicBudget K <
        |linearProcess (fun t ↦ (1/(2:ℝ)^K) • a t) Z s ω-
          linearProcess (fun t ↦ (1/(2:ℝ)^K) • a t) Z t ω|} ≤
      chainFailure K+ENNReal.ofReal (20*(1/2:ℝ)^K)) :
    P {ω | ∃ s t, 96*(K:ℝ)+160 < |linearProcess a Z s ω-linearProcess a Z t ω|} ≤
      ENNReal.ofReal (60/(2:ℝ)^K) := by
  set r : ℝ := 1/(2:ℝ)^K with hrdef
  have hr : 0 < r := by rw [hrdef]; positivity
  have hdist (s t : T) : dist (r • a s) (r • a t) = r*dist (a s) (a t) := by
    simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hdiam (s t : T) : dist (r • a s) (r • a t) ≤ dyadicRadius K := by
    rw [hdist]
    have hle := dist_le_one_of_domination a F h0 h1 hdom s t
    have : r*dist (a s) (a t) ≤ r*1 := mul_le_mul_of_nonneg_left hle hr.le
    simpa only [mul_one, dyadicRadius, hrdef] using this
  rw [modulus_budget_eq, modulus_failure_eq] at hmod
  apply (measure_mono ?_).trans hmod
  rintro ω ⟨s, t, hst⟩
  refine ⟨s, t, hdiam s t, ?_⟩
  rw [linear_process_smul, linear_process_smul, ← mul_sub, abs_mul, abs_of_pos hr, hrdef,
    one_div, div_eq_mul_inv, mul_comm]
  exact mul_lt_mul_of_pos_left hst (by positivity)

/-- The rescaled coefficients keep the cdf domination. -/
theorem scaled_domination {ι T : Type*} [Fintype ι]
    (a : T → EuclideanSpace ℝ ι) (F : T → ℝ)
    (hdom : ∀ s t, (dist (a s) (a t))^2 ≤ |F s-F t|) (K : ℕ) (s t : T) :
    (dist ((1/(2:ℝ)^K) • a s) ((1/(2:ℝ)^K) • a t))^2 ≤ |F s-F t| := by
  set r : ℝ := 1/(2:ℝ)^K with hrdef
  have hr : 0 < r := by rw [hrdef]; positivity
  have hr1 : r ≤ 1 := by
    rw [hrdef]
    exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have hdist : dist (r • a s) (r • a t) = r*dist (a s) (a t) := by
    simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  rw [hdist, mul_pow]
  have hr2 : r^2 ≤ 1 := by nlinarith
  calc
    _ ≤ 1*(dist (a s) (a t))^2 := mul_le_mul_of_nonneg_right hr2 (sq_nonneg _)
    _ = _ := one_mul _
    _ ≤ _ := hdom s t

/-- **Diameter bound on a countable index set.** -/
theorem linear_diameter_tail_countable [IsProbabilityMeasure P]
    {ι T : Type*} [Fintype ι] [Countable T]
    (Z : ι → Ω → ℝ) (hi : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (a : T → EuclideanSpace ℝ ι)
    (F : T → ℝ) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1)
    (hdom : ∀ s t, (dist (a s) (a t))^2 ≤ |F s-F t|) (K : ℕ) :
    P {ω | ∃ s t, 96*(K:ℝ)+160 < |linearProcess a Z s ω-linearProcess a Z t ω|} ≤
      ENNReal.ofReal (60/(2:ℝ)^K) := by
  apply diameter_of_modulus Z a F h0 h1 hdom K
  exact GaussianRegularity.countable_gaussian_modulus (P := P)
    F h0 h1 (fun s t ↦ dist ((1/(2:ℝ)^K) • a s) ((1/(2:ℝ)^K) • a t)) (fun _ _ ↦ dist_nonneg)
    (fun _ _ ↦ dist_comm _ _) (fun _ _ _ ↦ dist_triangle _ _ _) (scaled_domination a F hdom K)
    (linearProcess (fun t ↦ (1/(2:ℝ)^K) • a t) Z)
    (linear_increment_subgaussian Z hi hZ (fun t ↦ (1/(2:ℝ)^K) • a t)) K

/-- **Diameter bound on an index set with finitely many patterns.** -/
theorem linear_diameter_tail_patterns [IsProbabilityMeasure P]
    {ι T L : Type*} [Fintype ι] [Nonempty T] [Finite L]
    (Z : ι → Ω → ℝ) (hi : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (a : T → EuclideanSpace ℝ ι) (label : T → L)
    (hlabel : ∀ s t, label s = label t → a s = a t)
    (F : T → ℝ) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1)
    (hdom : ∀ s t, (dist (a s) (a t))^2 ≤ |F s-F t|) (K : ℕ) :
    P {ω | ∃ s t, 96*(K:ℝ)+160 < |linearProcess a Z s ω-linearProcess a Z t ω|} ≤
      ENNReal.ofReal (60/(2:ℝ)^K) := by
  apply diameter_of_modulus Z a F h0 h1 hdom K
  exact linear_process_modulus Z hi hZ (fun t ↦ (1/(2:ℝ)^K) • a t) label
    (fun s t h ↦ by simp only [hlabel s t h]) F h0 h1 (scaled_domination a F hdom K) K

/-- **Diameter bound on the real thresholds for continuous coefficients**,
by reduction to rational thresholds. -/
theorem linear_diameter_tail_continuous [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι]
    (Z : ι → Ω → ℝ) (hi : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (a : ℝ → EuclideanSpace ℝ ι) (ha : Continuous a)
    (F : ℝ → ℝ) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1)
    (hdom : ∀ s t, (dist (a s) (a t))^2 ≤ |F s-F t|) (K : ℕ) :
    P {ω | ∃ s t : ℝ, 96*(K:ℝ)+160 < |linearProcess a Z s ω-linearProcess a Z t ω|} ≤
      ENNReal.ofReal (60/(2:ℝ)^K) := by
  have hQ := linear_diameter_tail_countable Z hi hZ (fun q : ℚ ↦ a q)
    (fun q : ℚ ↦ F q) (fun q ↦ h0 q) (fun q ↦ h1 q) (fun s t ↦ hdom s t) K
  apply (measure_mono ?_).trans hQ
  rintro ω ⟨s, t, hst⟩
  have hc : Continuous (fun x : ℝ ↦ linearProcess a Z x ω) := by
    unfold linearProcess
    exact continuous_finsetSum _ (fun i _ ↦
      ((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).continuous.comp ha).mul
        continuous_const)
  have ho : IsOpen {p : ℝ × ℝ | 96*(K:ℝ)+160 <
      |linearProcess a Z p.1 ω-linearProcess a Z p.2 ω|} :=
    isOpen_lt continuous_const (((hc.comp continuous_fst).sub (hc.comp continuous_snd)).abs)
  have hd : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.prodMap Rat.denseRange_cast
  obtain ⟨q, hq⟩ := hd.exists_mem_open ho ⟨(s, t), hst⟩
  exact ⟨q.1, q.2, hq⟩

omit [MeasurableSpace Ω] in
/-- **The anchored supremum bound**: a path vanishing at some index is
bounded by its diameter. -/
theorem sup_tail_of_diameter_tail {T : Type*} (X : T → Ω → ℝ) (t₀ : T)
    (h₀ : ∀ ω, X t₀ ω = 0) (B : ℝ) :
    {ω | ∃ t, B < |X t ω|} ⊆ {ω | ∃ s t, B < |X s ω-X t ω|} := by
  rintro ω ⟨t, ht⟩
  exact ⟨t, t₀, by simpa only [h₀ ω, sub_zero] using ht⟩

omit [MeasurableSpace Ω] in
/-- A path tending to zero along some filter of indices is bounded by its
diameter as well. -/
theorem sup_tail_of_diameter_tail_limit {T : Type*} (X : T → Ω → ℝ)
    (ω : Ω) (l : Filter T) [l.NeBot] (hlim : Tendsto (fun t ↦ X t ω) l (𝓝 0)) (B : ℝ)
    (hB : ∃ t, B < |X t ω|) : ∃ s t, B < |X s ω-X t ω| := by
  obtain ⟨t, ht⟩ := hB
  have hε : 0 < |X t ω|-B := sub_pos.mpr ht
  have hev : ∀ᶠ s in l, |X s ω| < |X t ω|-B :=
    (hlim.eventually (Metric.ball_mem_nhds 0 hε)).mono (fun s hs ↦ by
      simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hs)
  obtain ⟨s, hs⟩ := hev.exists
  refine ⟨t, s, ?_⟩
  have := abs_sub_abs_le_abs_sub (X t ω) (X s ω)
  linarith

end General

section Indicator

variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {I : Type*}

open LMMOracle GeneralProjection LMMWhitening LMMIndicatorOracle LMMGlobalOracle
open SecondaryProcesses RandomLMMKernels

/-- The indicator process depends on the threshold only through the
indicator vector. -/
theorem indicator_process_of_vector_eq (u z : Fin n → ℝ) {s t : ℝ}
    (h : indicatorVector u s = indicatorVector u t) :
    indicatorProcess u z s = indicatorProcess u z t := by
  have hv : (fun i ↦ threshold (u i) s) = fun i ↦ threshold (u i) t := by
    have := congrArg WithLp.ofLp h
    simpa only [indicatorVector, WithLp.ofLp_toLp] using this
  unfold indicatorProcess
  congr 1
  exact Finset.sum_congr rfl (fun i _ ↦ by rw [show threshold (u i) s = threshold (u i) t from
    congrFun hv i])

/-- The supremum event of an indicator process reduces to the `n + 1`
pattern representatives, hence is measurable in the marks. -/
theorem indicator_process_sup_measurable (u : Fin n → ℝ) (B : ℝ) :
    MeasurableSet {z : Fin n → ℝ | ∃ t : ℝ, B < |indicatorProcess u z t|} := by
  have heq : {z : Fin n → ℝ | ∃ t : ℝ, B < |indicatorProcess u z t|} =
      ⋃ j : Option (Fin n), {z : Fin n → ℝ |
        B < |indicatorProcess u z (patternRepresentative u j)|} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨j, hj⟩ := indicator_representative_exists u t
      exact ⟨j, by rwa [indicator_process_of_vector_eq u z hj]⟩
    · rintro ⟨j, hj⟩
      exact ⟨patternRepresentative u j, hj⟩
  rw [heq]
  refine MeasurableSet.iUnion (fun j ↦ measurableSet_lt measurable_const ?_)
  apply continuous_abs.measurable.comp
  unfold indicatorProcess
  exact (Finset.measurable_sum _ (fun i _ ↦ (measurable_pi_apply i).const_mul _)).const_mul _

/-- **Supremum tail of a projected indicator process** under standard normal
marks: the empty indicator pattern is the zero anchor. -/
theorem projected_indicator_sup_tail (u : Fin n → ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hidem : ∀ x, Q (Q x) = Q x)
    (hsymm : ∀ x y, inner ℝ (Q x) y = inner ℝ x (Q y)) (K : ℕ) :
    standardNormalLaw (Fin n) {z | ∃ t : ℝ, 96*(K:ℝ)+160 <
      |linearProcess (projectedCoefficient u Q) (fun i z ↦ z i) t z|} ≤
      ENNReal.ofReal (60/(2:ℝ)^K) := by
  have hdiam := linear_diameter_tail_patterns (P := standardNormalLaw (Fin n))
    (fun i (z : Fin n → ℝ) ↦ z i) (standard_normal_independent (Fin n))
    standard_normal_coordinate_law (projectedCoefficient u Q)
    (fun t i ↦ decide (u i ≤ t)) (projected_indicator_pattern u Q)
    (indicatorCdf u) (fun t ↦ (indicator_cdf_bounds u t).1)
    (fun t ↦ (indicator_cdf_bounds u t).2)
    (projected_indicator_domination u Q hidem hsymm) K
  refine (measure_mono ?_).trans hdiam
  apply sup_tail_of_diameter_tail _ (patternRepresentative u none)
  intro z
  have hvec : indicatorVector u (patternRepresentative u none) = 0 := by
    ext i
    change threshold (u i) (patternRepresentative u none) = 0
    simp only [threshold, not_le.mpr (empty_representative_lt u i), ↓reduceIte]
  simp [linearProcess, projectedCoefficient, hvec]

/-- **Conditional supremum tail of the leading `O_S` secondary process**
(indicator weights): for every fitted ordering and every feasible fitted
covariance, `P_#{sup_t |W#(t)| > 96K + 160} ≤ 60·2^{-K}`. -/
theorem leading_projected_sup_tail (t : I → ℝ) (G : Matrix (Fin n) κ ℝ) (Λ : Matrix κ κ ℝ)
    (hΛ : Λ.PosSemidef) (u : Fin n → ℝ) (K : ℕ) :
    standardNormalLaw (Fin n) {ξ | ∃ s : I, 96*(K:ℝ)+160 <
      |oraclePath t u (leadingMarks (residualMatrix G) (relativeCovariance G Λ) ξ) s|} ≤
      ENNReal.ofReal (60/(2:ℝ)^K) := by
  set V := relativeCovariance G Λ with hV
  set Q := residualMatrix G with hQ
  set M := Q*CFC.sqrt V with hM
  have hVpsd : V.PosSemidef := (relative_covariance_posDef G Λ hΛ).posSemidef
  have hGram : M*M.transpose = Q*Q.transpose := by
    have hs := GaussianMatrixLaws.sqrt_gram V hVpsd
    have hQV : Q*V*Q.transpose = Q := by
      simpa only [hV, hQ, relativeCovariance, contribution] using residual_relative_covariance G Λ
    rw [hM, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt V), hs,
      ← Matrix.mul_assoc, hQV, hQ, residual_matrix_symmetric, residual_matrix_idempotent]
  have hid := GaussianMatrixLaws.gram_identDistrib (P := standardNormalLaw (Fin n))
    (P' := standardNormalLaw (Fin n)) M Q (fun i z ↦ z i) (fun i z ↦ z i)
    (fun i ↦ measurable_pi_apply i) (fun i ↦ measurable_pi_apply i)
    (standard_normal_independent (Fin n)) (standard_normal_independent (Fin n))
    standard_normal_coordinate_law standard_normal_coordinate_law hGram
  let Sset : Set (Fin n → ℝ) := {z | ∃ s : ℝ, 96*(K:ℝ)+160 < |indicatorProcess u z s|}
  have hS : MeasurableSet Sset := indicator_process_sup_measurable u _
  calc
    _ ≤ standardNormalLaw (Fin n) {ξ | M *ᵥ ξ ∈ Sset} := by
      apply measure_mono
      rintro ξ ⟨s, hgt⟩
      exact ⟨t s, by simpa only [oracle_path_apply, leadingMarks, hM, hQ, hV] using hgt⟩
    _ = standardNormalLaw (Fin n) {ξ | Q *ᵥ ξ ∈ Sset} := by
      have h := hid.measure_mem_eq hS
      simpa only [Set.preimage, Set.mem_ofPred_eq] using h
    _ ≤ _ := by
      have h := projected_indicator_sup_tail u (residualProjection G)
        (residual_projection_idempotent G) (residual_projection_symmetric G) K
      refine le_trans (measure_mono ?_) h
      rintro ξ ⟨s, hgt⟩
      refine ⟨s, ?_⟩
      have hs := projected_indicator_identity G u ξ s
      simp only [linearProcess]
      rw [← hs]
      exact hgt

omit [DecidableEq κ] in
/-- **Conditional supremum tail of the leading `F` secondary process**
(indicator weights): its marks `V̂^{-1/2} V̂^{1/2} ξ = ξ` are standard normal. -/
theorem leading_whitened_sup_tail (t : I → ℝ) (G : Matrix (Fin n) κ ℝ) (Λ : Matrix κ κ ℝ)
    (hΛ : Λ.PosSemidef) (u : Fin n → ℝ) (K : ℕ) :
    standardNormalLaw (Fin n) {ξ | ∃ s : I, 96*(K:ℝ)+160 <
      |oraclePath t u (leadingMarks (whitening G Λ) (relativeCovariance G Λ) ξ) s|} ≤
      ENNReal.ofReal (60/(2:ℝ)^K) := by
  have hmarks (ξ : Fin n → ℝ) :
      leadingMarks (whitening G Λ) (relativeCovariance G Λ) ξ = ξ := by
    rw [leadingMarks, sqrt_covariance_inverse G Λ hΛ, Matrix.one_mulVec]
  have h := projected_indicator_sup_tail u (ContinuousLinearMap.id ℝ _)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) K
  refine le_trans (measure_mono ?_) h
  rintro ξ ⟨s, hgt⟩
  refine ⟨t s, ?_⟩
  rw [LMMWhitenedIndicators.identity_indicator_process]
  simpa only [hmarks, oracle_path_apply] using hgt

end Indicator

section Smooth

variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {I : Type*}

open LMMOracle GeneralProjection LMMWhitening SecondaryProcesses RandomLMMKernels SmoothWeights

/-- A smooth-weight path tends to zero as the threshold tends to `−∞`. -/
theorem smooth_process_tendsto_atBot (w : Weight) (u z : Fin n → ℝ) :
    Tendsto (fun t ↦ process w u z t) atBot (𝓝 0) := by
  have hterm (i : Fin n) : Tendsto (fun t ↦ w (u i-t)*z i) atBot (𝓝 (0*z i)) := by
    apply Tendsto.mul_const
    have h1 : Tendsto (fun t : ℝ ↦ u i-t) atBot atTop := by
      have := tendsto_atTop_add_const_left atBot (u i) (tendsto_neg_atBot_atTop (G := ℝ))
      simpa only [sub_eq_add_neg] using this
    exact w.limit_top.comp h1
  have hsum := tendsto_finsetSum (univ : Finset (Fin n)) (fun i _ ↦ hterm i)
  simp only [zero_mul, sum_const_zero] at hsum
  unfold process
  simpa only [mul_zero] using hsum.const_mul (Real.sqrt (n:ℝ))⁻¹

/-- The supremum event of a smooth-weight process reduces to rational
thresholds, hence is measurable in the marks. -/
theorem smooth_process_sup_measurable (w : Weight) (u : Fin n → ℝ) (B : ℝ) :
    MeasurableSet {z : Fin n → ℝ | ∃ s : ℝ, B < |process w u z s|} := by
  have heq : {z : Fin n → ℝ | ∃ s : ℝ, B < |process w u z s|} =
      ⋃ q : ℚ, {z : Fin n → ℝ | B < |process w u z q|} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨s, hs⟩
      have ho : IsOpen {x : ℝ | B < |process w u z x|} :=
        isOpen_lt continuous_const (process_continuous w u z).abs
      obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨s, hs⟩
      exact ⟨q, hq⟩
    · rintro ⟨q, hq⟩
      exact ⟨q, hq⟩
  rw [heq]
  exact MeasurableSet.iUnion (fun q ↦ measurableSet_lt measurable_const
    (continuous_abs.measurable.comp
      (process_measurable w (fun _ ↦ u) id measurable_const measurable_id (q : ℝ))))

/-- **Supremum tail of the projected smooth-weight process** under standard
normal marks. -/
theorem projected_smooth_sup_tail (w : Weight) (G : Matrix (Fin n) κ ℝ) (u : Fin n → ℝ) (K : ℕ) :
    standardNormalLaw (Fin n) {x | ∃ s : ℝ, 96*(K:ℝ)+160 <
      |process w u (residualMatrix G *ᵥ x) s|} ≤ ENNReal.ofReal (60/(2:ℝ)^K) := by
  have hdiam := linear_diameter_tail_continuous (P := standardNormalLaw (Fin n))
    (fun i (z : Fin n → ℝ) ↦ z i) (standard_normal_independent (Fin n))
    standard_normal_coordinate_law (coefficient w u (residualProjection G))
    (coefficient_continuous w u (residualProjection G)) (mean w u)
    (fun t ↦ (mean_bounds w u t).1) (fun t ↦ (mean_bounds w u t).2)
    (fun s t ↦ universal_smooth_modulus w u (residualProjection G)
      (residual_projection_idempotent G) (residual_projection_symmetric G) s t) K
  refine (measure_mono ?_).trans hdiam
  intro x hx
  have hlin (s : ℝ) : linearProcess (coefficient w u (residualProjection G))
      (fun i (z : Fin n → ℝ) ↦ z i) s x = process w u (residualMatrix G *ᵥ x) s := by
    rw [SmoothMatrices.projected_process]
    rfl
  simp only [Set.mem_ofPred_eq, hlin] at hx ⊢
  exact sup_tail_of_diameter_tail_limit
    (fun s (x : Fin n → ℝ) ↦ process w u (residualMatrix G *ᵥ x) s)
    x atBot (smooth_process_tendsto_atBot w u _) _ hx

/-- **Conditional supremum tail of the leading `O_S` secondary process**
(smooth weights). -/
theorem leading_smooth_projected_sup_tail (w : Weight) (t : I → ℝ) (G : Matrix (Fin n) κ ℝ)
    (Λ : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (u : Fin n → ℝ) (K : ℕ) :
    standardNormalLaw (Fin n) {ξ | ∃ s : I, 96*(K:ℝ)+160 <
      |SmoothMatrices.path w t u (leadingMarks (residualMatrix G) (relativeCovariance G Λ) ξ) s|} ≤
      ENNReal.ofReal (60/(2:ℝ)^K) := by
  set V := relativeCovariance G Λ with hV
  set Q := residualMatrix G with hQ
  set M := Q*CFC.sqrt V with hM
  have hVpsd : V.PosSemidef := (relative_covariance_posDef G Λ hΛ).posSemidef
  have hGram : M*M.transpose = Q*Q.transpose := by
    have hs := GaussianMatrixLaws.sqrt_gram V hVpsd
    have hQV : Q*V*Q.transpose = Q := by
      simpa only [hV, hQ, relativeCovariance, contribution] using residual_relative_covariance G Λ
    rw [hM, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt V), hs,
      ← Matrix.mul_assoc, hQV, hQ, residual_matrix_symmetric, residual_matrix_idempotent]
  have hid := GaussianMatrixLaws.gram_identDistrib (P := standardNormalLaw (Fin n))
    (P' := standardNormalLaw (Fin n)) M Q (fun i z ↦ z i) (fun i z ↦ z i)
    (fun i ↦ measurable_pi_apply i) (fun i ↦ measurable_pi_apply i)
    (standard_normal_independent (Fin n)) (standard_normal_independent (Fin n))
    standard_normal_coordinate_law standard_normal_coordinate_law hGram
  let Sset : Set (Fin n → ℝ) := {z | ∃ s : ℝ, 96*(K:ℝ)+160 < |process w u z s|}
  have hS : MeasurableSet Sset := smooth_process_sup_measurable w u _
  calc
    _ ≤ standardNormalLaw (Fin n) {ξ | M *ᵥ ξ ∈ Sset} := by
      apply measure_mono
      rintro ξ ⟨s, hgt⟩
      exact ⟨t s, by simpa only [SmoothMatrices.path_apply, leadingMarks, hM, hQ, hV] using hgt⟩
    _ = standardNormalLaw (Fin n) {ξ | Q *ᵥ ξ ∈ Sset} := by
      have h := hid.measure_mem_eq hS
      simpa only [Set.preimage, Set.mem_ofPred_eq] using h
    _ ≤ _ := projected_smooth_sup_tail w G u K

omit [DecidableEq κ] in
/-- **Conditional supremum tail of the leading `F` secondary process**
(smooth weights). -/
theorem leading_smooth_whitened_sup_tail (w : Weight) (t : I → ℝ) (G : Matrix (Fin n) κ ℝ)
    (Λ : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (u : Fin n → ℝ) (K : ℕ) :
    standardNormalLaw (Fin n) {ξ | ∃ s : I, 96*(K:ℝ)+160 <
      |SmoothMatrices.path w t u (leadingMarks (whitening G Λ) (relativeCovariance G Λ) ξ) s|} ≤
      ENNReal.ofReal (60/(2:ℝ)^K) := by
  have hmarks (ξ : Fin n → ℝ) :
      leadingMarks (whitening G Λ) (relativeCovariance G Λ) ξ = ξ := by
    rw [leadingMarks, sqrt_covariance_inverse G Λ hΛ, Matrix.one_mulVec]
  have hdiam := linear_diameter_tail_continuous (P := standardNormalLaw (Fin n))
    (fun i (z : Fin n → ℝ) ↦ z i) (standard_normal_independent (Fin n))
    standard_normal_coordinate_law (coefficient w u (ContinuousLinearMap.id ℝ _))
    (coefficient_continuous w u _) (mean w u)
    (fun t ↦ (mean_bounds w u t).1) (fun t ↦ (mean_bounds w u t).2)
    (fun s t ↦ universal_smooth_modulus w u (ContinuousLinearMap.id ℝ _)
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) s t) K
  refine (measure_mono ?_).trans hdiam
  rintro ξ ⟨s, hs⟩
  have hlin (r : ℝ) : linearProcess (coefficient w u (ContinuousLinearMap.id ℝ _))
      (fun i (z : Fin n → ℝ) ↦ z i) r ξ = process w u ξ r := by
    simp only [linearProcess, coefficient, process, ContinuousLinearMap.id_apply,
      PiLp.smul_apply, smul_eq_mul, mul_assoc, mul_sum]
    rfl
  have hx : ∃ r : ℝ, 96*(K:ℝ)+160 < |process w u ξ r| :=
    ⟨t s, by simpa only [hmarks, SmoothMatrices.path_apply] using hs⟩
  obtain ⟨r₁, r₂, h⟩ := sup_tail_of_diameter_tail_limit
    (fun r (z : Fin n → ℝ) ↦ process w u z r) ξ atBot (smooth_process_tendsto_atBot w u ξ) _ hx
  exact ⟨r₁, r₂, by simpa only [hlin] using h⟩

end Smooth

end AnchoredSupremum
end ResidualProcesses
