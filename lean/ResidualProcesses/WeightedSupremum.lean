import ResidualProcesses.AnchoredSupremum
import ResidualProcesses.SecondarySufficient

/-! **Supremum tail bounds for Gaussian linear processes driven by
contracted marks.** The marks are `Γ ξ` with `ξ ~ N(0, I_n)` and `Γ` a
contraction (`Γ Γᵀ ≤ I`, stated as `‖Γᵀ x‖² ≤ ‖x‖²` for every `x`), so the
marks have covariance at most the identity. Every process below is written
as a Gaussian linear process in `ξ` with coefficient vector `(√n)⁻¹ Γᵀ c_t`,
and the dyadic chaining bound of `AnchoredSupremum` controls its supremum
over all real thresholds, uniformly in the contraction and in the
multiplier vector `v`. The coordinate maximum and the weighted absolute sum
of the marks are controlled by sub-Gaussian tails and Markov's inequality.
All bounds are nonasymptotic. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Finset
open scoped ENNReal NNReal BigOperators

namespace ResidualProcesses
namespace WeightedSupremum

open GaussianLinear GaussianChaining AnchoredSupremum RandomLMMKernels SmoothWeights
open LMMIndicatorOracle

variable {n : ℕ}

/-- A weighted sum of the marks `Γ ξ` is a weighted sum of `ξ` with the
transposed weights `Γᵀ c`. -/
theorem dot_mulVec_eq (Γ : Matrix (Fin n) (Fin n) ℝ) (c ξ : Fin n → ℝ) :
    ∑ i, c i * (Γ *ᵥ ξ) i = ∑ j, (Γ.transpose *ᵥ c) j * ξ j := by
  change c ⬝ᵥ (Γ *ᵥ ξ) = (Γ.transpose *ᵥ c) ⬝ᵥ ξ
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- A Gaussian linear process with coefficients `r • Γᵀ c_t` in the standard
normal coordinates is the scaled weighted sum of the marks `Γ ξ`. -/
theorem linear_process_contraction {T : Type*} (Γ : Matrix (Fin n) (Fin n) ℝ)
    (c : T → Fin n → ℝ) (r : ℝ) (t : T) (ξ : Fin n → ℝ) :
    linearProcess (fun t ↦ r • (WithLp.toLp 2 (Γ.transpose *ᵥ c t) : EuclideanSpace ℝ (Fin n)))
      (fun i (ξ : Fin n → ℝ) ↦ ξ i) t ξ = r * ∑ i, c t i * (Γ *ᵥ ξ) i := by
  simp only [linearProcess, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]
  congr 1
  rw [dot_mulVec_eq]

section Contraction

variable (Γ : Matrix (Fin n) (Fin n) ℝ)
  (hΓ : ∀ x : Fin n → ℝ, (Γ.transpose *ᵥ x) ⬝ᵥ (Γ.transpose *ᵥ x) ≤ x ⬝ᵥ x)

include hΓ

/-- The contraction bounds the squared Euclidean norm of `Γᵀ c` by that of `c`. -/
theorem contraction_norm_sq_le (c : Fin n → ℝ) :
    ‖(WithLp.toLp 2 (Γ.transpose *ᵥ c) : EuclideanSpace ℝ (Fin n))‖^2 ≤ ∑ i, (c i)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have h := hΓ c
  simp only [dotProduct, ← sq] at h
  exact h

/-- The squared distance of two scaled contracted coefficient vectors is
bounded by the scaled squared distance of the original vectors. -/
theorem contraction_dist_sq_le (r : ℝ) (c d : Fin n → ℝ) :
    (dist (r • (WithLp.toLp 2 (Γ.transpose *ᵥ c) : EuclideanSpace ℝ (Fin n)))
      (r • (WithLp.toLp 2 (Γ.transpose *ᵥ d) : EuclideanSpace ℝ (Fin n))))^2 ≤
      r^2 * ∑ i, (c i - d i)^2 := by
  rw [dist_eq_norm, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg r)
  have hsub : (WithLp.toLp 2 (Γ.transpose *ᵥ c) : EuclideanSpace ℝ (Fin n)) -
      WithLp.toLp 2 (Γ.transpose *ᵥ d) = WithLp.toLp 2 (Γ.transpose *ᵥ (c - d)) := by
    rw [Matrix.mulVec_sub]
    rfl
  rw [hsub]
  simpa only [Pi.sub_apply] using contraction_norm_sq_le Γ hΓ (c - d)

/-- Each row of a contraction has squared Euclidean norm at most one. -/
theorem row_sq_sum_le_one (i : Fin n) : ∑ j, (Γ i j)^2 ≤ 1 := by
  have h := hΓ (Pi.single i 1)
  have hl : Γ.transpose *ᵥ Pi.single i 1 = fun j ↦ Γ i j := by
    ext j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hr : (Pi.single i (1:ℝ) : Fin n → ℝ) ⬝ᵥ Pi.single i 1 = 1 := by simp
  rw [hl, hr] at h
  simpa only [dotProduct, ← sq] using h

/-- The diagonal of the Gram matrix `Γ Γᵀ` is at most one. -/
theorem gram_diag_le_one (i : Fin n) : (Γ * Γ.transpose) i i ≤ 1 := by
  have h := row_sq_sum_le_one Γ hΓ i
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, ← sq] using h

/-- Each coordinate of the contracted marks `Γ ξ` is sub-Gaussian with
variance parameter one. -/
theorem coordinate_subgaussian (i : Fin n) :
    HasSubgaussianMGF (fun ξ : Fin n → ℝ ↦ (Γ *ᵥ ξ) i) 1 (standardNormalLaw (Fin n)) := by
  have h := weighted_sum_subgaussian (P := standardNormalLaw (Fin n))
    (fun j (ξ : Fin n → ℝ) ↦ ξ j) (standard_normal_independent (Fin n))
    standard_normal_coordinate_law (fun j ↦ Γ i j)
  refine subgaussian_mono h ?_
  calc Real.toNNReal (∑ j, (Γ i j)^2) ≤ Real.toNNReal 1 :=
        Real.toNNReal_le_toNNReal (row_sq_sum_le_one Γ hΓ i)
    _ = 1 := Real.toNNReal_one

/-- **(B3) Maximal coordinate tail of the contracted marks**: a union bound
over `n` sub-Gaussian coordinates. -/
theorem contraction_coordinate_max_tail {x : ℝ} (hx : 0 ≤ x) :
    standardNormalLaw (Fin n) {ξ | ∃ i, x ≤ |(Γ *ᵥ ξ) i|} ≤
      ENNReal.ofReal (2 * n * Real.exp (-x^2/2)) := by
  have hset : {ξ : Fin n → ℝ | ∃ i, x ≤ |(Γ *ᵥ ξ) i|} = ⋃ i, {ξ | x ≤ |(Γ *ᵥ ξ) i|} := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  have hi (i : Fin n) : standardNormalLaw (Fin n) {ξ | x ≤ |(Γ *ᵥ ξ) i|} ≤
      ENNReal.ofReal (2 * Real.exp (-x^2/2)) := by
    have h := subgaussian_abs_tail (coordinate_subgaussian Γ hΓ i) hx
    simpa only [NNReal.coe_one, mul_one] using h
  calc
    _ ≤ ∑ i : Fin n, standardNormalLaw (Fin n) {ξ | x ≤ |(Γ *ᵥ ξ) i|} := by
      rw [hset]
      exact measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin n, ENNReal.ofReal (2 * Real.exp (-x^2/2)) := sum_le_sum (fun i _ ↦ hi i)
    _ = ENNReal.ofReal (2 * n * Real.exp (-x^2/2)) := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        show (2:ℝ) * n * Real.exp (-x^2/2) = (n:ℝ) * (2 * Real.exp (-x^2/2)) by ring,
        ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]

/-- The first absolute moment of a coordinate of the contracted marks is at
most one: `|y| ≤ (1 + y²)/2` and `E (Γ ξ)_i² = (Γ Γᵀ)_{ii} ≤ 1`. -/
theorem coordinate_abs_integral_le_one (i : Fin n) :
    ∫ ξ, |(Γ *ᵥ ξ) i| ∂standardNormalLaw (Fin n) ≤ 1 := by
  have hsq := SecondarySufficient.coordinate_sq_integrable Γ i
  have hg : Integrable (fun ξ ↦ (1 + ((Γ *ᵥ ξ) i)^2)/2) (standardNormalLaw (Fin n)) :=
    ((integrable_const 1).add hsq).div_const 2
  have hpt (y : ℝ) : |y| ≤ (1 + y^2)/2 := by
    nlinarith [sq_nonneg (|y| - 1), sq_abs y, abs_nonneg y]
  have habs : Integrable (fun ξ ↦ |(Γ *ᵥ ξ) i|) (standardNormalLaw (Fin n)) :=
    ((SecondarySufficient.coordinate_gaussian Γ i).memLp_two.integrable one_le_two).abs
  calc
    _ ≤ ∫ ξ, (1 + ((Γ *ᵥ ξ) i)^2)/2 ∂standardNormalLaw (Fin n) :=
      integral_mono habs hg (fun ξ ↦ hpt _)
    _ = (1 + (Γ * Γ.transpose) i i)/2 := by
      rw [integral_div, integral_add (integrable_const 1) hsq, integral_const,
        SecondarySufficient.coordinate_second_moment]
      simp
    _ ≤ 1 := by linarith [gram_diag_le_one Γ hΓ i]

/-- **(B4) Markov bound for the weighted absolute sum of the marks**:
`P{∑ |v_i| |(Γ ξ)_i| > s} ≤ (∑ |v_i|)/s`. -/
theorem weighted_abs_sum_tail (v : Fin n → ℝ) {s : ℝ} (hs : 0 < s) :
    standardNormalLaw (Fin n) {ξ | s < ∑ i, |v i| * |(Γ *ᵥ ξ) i|} ≤
      ENNReal.ofReal ((∑ i, |v i|)/s) := by
  set P := standardNormalLaw (Fin n) with hP
  have hint (i : Fin n) : Integrable (fun ξ ↦ |v i| * |(Γ *ᵥ ξ) i|) P :=
    ((SecondarySufficient.coordinate_gaussian Γ i).memLp_two.integrable one_le_two).abs.const_mul _
  have hf : Integrable (fun ξ ↦ ∑ i, |v i| * |(Γ *ᵥ ξ) i|) P :=
    integrable_finsetSum _ (fun i _ ↦ hint i)
  have hnn : 0 ≤ᵐ[P] (fun ξ ↦ ∑ i, |v i| * |(Γ *ᵥ ξ) i|) :=
    Eventually.of_forall (fun ξ ↦ sum_nonneg (fun i _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hnn hf s
  have hintegral : ∫ ξ, ∑ i, |v i| * |(Γ *ᵥ ξ) i| ∂P ≤ ∑ i, |v i| := by
    calc ∫ ξ, ∑ i, |v i| * |(Γ *ᵥ ξ) i| ∂P = ∑ i, |v i| * ∫ ξ, |(Γ *ᵥ ξ) i| ∂P := by
          rw [integral_finsetSum _ (fun i _ ↦ hint i)]
          simp only [integral_const_mul]
      _ ≤ ∑ i, |v i| * 1 := sum_le_sum (fun i _ ↦
          mul_le_mul_of_nonneg_left (coordinate_abs_integral_le_one Γ hΓ i) (abs_nonneg _))
      _ = ∑ i, |v i| := by simp only [mul_one]
  have hreal : P.real {ξ | s < ∑ i, |v i| * |(Γ *ᵥ ξ) i|} ≤ (∑ i, |v i|)/s := by
    rw [le_div_iff₀ hs]
    calc P.real {ξ | s < ∑ i, |v i| * |(Γ *ᵥ ξ) i|} * s
        = s * P.real {ξ | s < ∑ i, |v i| * |(Γ *ᵥ ξ) i|} := mul_comm _ _
      _ ≤ s * P.real {ξ | s ≤ ∑ i, |v i| * |(Γ *ᵥ ξ) i|} := by
          apply mul_le_mul_of_nonneg_left _ hs.le
          exact measureReal_mono (Set.ofPred_subset_ofPred.mpr (fun ξ hξ ↦ le_of_lt hξ))
      _ ≤ ∫ ξ, ∑ i, |v i| * |(Γ *ᵥ ξ) i| ∂P := hmarkov
      _ ≤ ∑ i, |v i| := hintegral
  calc P {ξ | s < ∑ i, |v i| * |(Γ *ᵥ ξ) i|}
      = ENNReal.ofReal (P.real {ξ | s < ∑ i, |v i| * |(Γ *ᵥ ξ) i|}) :=
        (ofReal_measureReal (by finiteness)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

end Contraction

section Indicator

variable (Γ : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ)

/-- The coefficient vector `(√n)⁻¹ Γᵀ 1{u ≤ t}` of the indicator process
of the contracted marks. -/
noncomputable def indicatorCoefficient (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (Real.sqrt (n:ℝ))⁻¹ • WithLp.toLp 2 (Γ.transpose *ᵥ (fun i ↦ threshold (u i) t))

/-- The indicator process of the marks `Γ ξ` is the Gaussian linear process
with these coefficients. -/
theorem indicator_coefficient_process (t : ℝ) (ξ : Fin n → ℝ) :
    linearProcess (indicatorCoefficient Γ u) (fun i (ξ : Fin n → ℝ) ↦ ξ i) t ξ =
      indicatorProcess u (Γ *ᵥ ξ) t := by
  rw [show indicatorCoefficient Γ u = fun t ↦ (Real.sqrt (n:ℝ))⁻¹ •
      (WithLp.toLp 2 (Γ.transpose *ᵥ (fun i ↦ threshold (u i) t)) : EuclideanSpace ℝ (Fin n))
      from rfl, linear_process_contraction]
  rfl

/-- Equal indicator patterns give equal coefficients. -/
theorem indicator_coefficient_pattern (s t : ℝ)
    (h : (fun i ↦ decide (u i ≤ s)) = (fun i ↦ decide (u i ≤ t))) :
    indicatorCoefficient Γ u s = indicatorCoefficient Γ u t := by
  have hv : (fun i ↦ threshold (u i) s) = fun i ↦ threshold (u i) t := by
    funext i
    have hi := congrFun h i
    unfold threshold
    by_cases hs : u i ≤ s <;> by_cases ht : u i ≤ t
    all_goals simp [hs, ht] at hi ⊢
  simp only [indicatorCoefficient, hv]

/-- The indicator coefficients satisfy the cdf domination with the
empirical ordering map `indicatorCdf u`. -/
theorem indicator_coefficient_domination
    (hΓ : ∀ x : Fin n → ℝ, (Γ.transpose *ᵥ x) ⬝ᵥ (Γ.transpose *ᵥ x) ≤ x ⬝ᵥ x) (s t : ℝ) :
    (dist (indicatorCoefficient Γ u s) (indicatorCoefficient Γ u t))^2 ≤
      |indicatorCdf u s - indicatorCdf u t| := by
  have hordered (s t : ℝ) (hst : s ≤ t) :
      (dist (indicatorCoefficient Γ u t) (indicatorCoefficient Γ u s))^2 ≤
        indicatorCdf u t - indicatorCdf u s := by
    have h := contraction_dist_sq_le Γ hΓ (Real.sqrt (n:ℝ))⁻¹
      (fun i ↦ threshold (u i) t) (fun i ↦ threshold (u i) s)
    simp only [indicator_increment_sum n u s t hst, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h
    unfold indicatorCoefficient
    refine h.trans (le_of_eq ?_)
    unfold indicatorCdf
    ring
  rcases le_total s t with hst | hts
  · rw [dist_comm]
    exact (hordered s t hst).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · exact (hordered t s hts).trans (le_abs_self _)

/-- Below every observation, the indicator process vanishes. -/
theorem indicator_coefficient_anchor (ξ : Fin n → ℝ) :
    linearProcess (indicatorCoefficient Γ u) (fun i (ξ : Fin n → ℝ) ↦ ξ i)
      (patternRepresentative u none) ξ = 0 := by
  rw [indicator_coefficient_process]
  unfold indicatorProcess
  have h (i : Fin n) : threshold (u i) (patternRepresentative u none) = 0 := by
    simp only [threshold, not_le.mpr (empty_representative_lt u i), ↓reduceIte]
  simp only [h, zero_mul, sum_const_zero, mul_zero]

/-- **(B2) Supremum tail of the indicator process of contracted marks**:
`P{sup_s |n^{-1/2} ∑ 1{u_i ≤ s} (Γ ξ)_i| > 96K + 160} ≤ 60·2^{-K}`. -/
theorem contraction_indicator_sup_tail
    (hΓ : ∀ x : Fin n → ℝ, (Γ.transpose *ᵥ x) ⬝ᵥ (Γ.transpose *ᵥ x) ≤ x ⬝ᵥ x) (K : ℕ) :
    standardNormalLaw (Fin n) {ξ | ∃ s : ℝ, 96*(K:ℝ)+160 < |indicatorProcess u (Γ *ᵥ ξ) s|} ≤
      ENNReal.ofReal (60/(2:ℝ)^K) := by
  have hdiam := linear_diameter_tail_patterns (P := standardNormalLaw (Fin n))
    (fun i (z : Fin n → ℝ) ↦ z i) (standard_normal_independent (Fin n))
    standard_normal_coordinate_law (indicatorCoefficient Γ u)
    (fun t i ↦ decide (u i ≤ t)) (indicator_coefficient_pattern Γ u)
    (indicatorCdf u) (fun t ↦ (indicator_cdf_bounds u t).1)
    (fun t ↦ (indicator_cdf_bounds u t).2)
    (indicator_coefficient_domination Γ u hΓ) K
  refine (measure_mono ?_).trans hdiam
  rintro ξ ⟨s, hs⟩
  rw [← indicator_coefficient_process] at hs
  exact sup_tail_of_diameter_tail _ (patternRepresentative u none)
    (indicator_coefficient_anchor Γ u) _ ⟨s, hs⟩

end Indicator

section Smooth

variable (w : Weight) (Γ : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ)

/-- The weighted smooth-threshold vector `(w(u_i − t) v_i)_i`. -/
noncomputable def weightedVector (t : ℝ) : Fin n → ℝ := fun i ↦ w (u i - t) * v i

/-- The `v²`-weighted smooth empirical cdf `∑ v_i² w(u_i − t) / ∑ v_i²`. -/
noncomputable def weightedCdf (t : ℝ) : ℝ :=
  (∑ i, (v i)^2 * w (u i - t)) / (∑ i, (v i)^2)

/-- The coefficient vector `(√n)⁻¹ (√U)⁻¹ Γᵀ (w(u_i − t) v_i)_i` of the
standardized weighted smooth process, with `U = ∑ v_i²/n`. -/
noncomputable def weightedCoefficient (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  ((Real.sqrt (n:ℝ))⁻¹ * (Real.sqrt ((∑ i, (v i)^2)/(n:ℝ)))⁻¹) •
    WithLp.toLp 2 (Γ.transpose *ᵥ weightedVector w u v t)

theorem weighted_cdf_nonneg (t : ℝ) : 0 ≤ weightedCdf w u v t := by
  apply div_nonneg
  · exact sum_nonneg (fun i _ ↦ mul_nonneg (sq_nonneg _) (w.bounds _).1)
  · exact sum_nonneg (fun i _ ↦ sq_nonneg _)

theorem weighted_cdf_le_one (t : ℝ) : weightedCdf w u v t ≤ 1 := by
  unfold weightedCdf
  apply div_le_one_of_le₀
  · apply sum_le_sum
    intro i _
    exact mul_le_of_le_one_right (sq_nonneg _) (w.bounds _).2
  · exact sum_nonneg (fun i _ ↦ sq_nonneg _)

theorem weighted_cdf_increment (s t : ℝ) :
    weightedCdf w u v t - weightedCdf w u v s =
      (∑ i, (v i)^2 * (w (u i - t) - w (u i - s))) / (∑ i, (v i)^2) := by
  unfold weightedCdf
  rw [← sub_div, ← sum_sub_distrib]
  congr 1
  exact sum_congr rfl (fun i _ ↦ by ring)

theorem weighted_vector_continuous : Continuous (weightedVector w u v) := by
  unfold weightedVector
  exact continuous_pi (fun i ↦
    (w.continuous.comp (continuous_const.sub continuous_id)).mul continuous_const)

theorem weighted_coefficient_continuous : Continuous (weightedCoefficient w Γ u v) := by
  have h1 : Continuous (fun t ↦ Γ.transpose *ᵥ weightedVector w u v t) :=
    Continuous.matrix_mulVec continuous_const (weighted_vector_continuous w u v)
  have h2 : Continuous (fun t ↦
      (WithLp.toLp 2 (Γ.transpose *ᵥ weightedVector w u v t) : EuclideanSpace ℝ (Fin n))) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp h1
  unfold weightedCoefficient
  exact h2.const_smul ((Real.sqrt (n:ℝ))⁻¹ * (Real.sqrt ((∑ i, (v i)^2)/(n:ℝ)))⁻¹ : ℝ)

/-- The standardized weighted smooth process of the marks `Γ ξ` is the
Gaussian linear process with the weighted coefficients. -/
theorem weighted_coefficient_process (t : ℝ) (ξ : Fin n → ℝ) :
    linearProcess (weightedCoefficient w Γ u v) (fun i (ξ : Fin n → ℝ) ↦ ξ i) t ξ =
      (Real.sqrt ((∑ i, (v i)^2)/(n:ℝ)))⁻¹ * process w u (fun i ↦ v i * (Γ *ᵥ ξ) i) t := by
  rw [show weightedCoefficient w Γ u v = fun t ↦
      ((Real.sqrt (n:ℝ))⁻¹ * (Real.sqrt ((∑ i, (v i)^2)/(n:ℝ)))⁻¹) •
      (WithLp.toLp 2 (Γ.transpose *ᵥ weightedVector w u v t) : EuclideanSpace ℝ (Fin n))
      from rfl, linear_process_contraction]
  simp only [weightedVector, process, mul_assoc]
  ring

/-- The weighted smooth process in the paper's form. -/
theorem weighted_process_eq (s : ℝ) (ξ : Fin n → ℝ) :
    (Real.sqrt (n:ℝ))⁻¹ * ∑ i, w (u i - s) * v i * (Γ *ᵥ ξ) i =
      process w u (fun i ↦ v i * (Γ *ᵥ ξ) i) s := by
  simp only [process, mul_assoc]

/-- The weighted coefficients satisfy the cdf domination with the weighted
smooth cdf, as long as the multipliers are not all zero. -/
theorem weighted_coefficient_domination
    (hΓ : ∀ x : Fin n → ℝ, (Γ.transpose *ᵥ x) ⬝ᵥ (Γ.transpose *ᵥ x) ≤ x ⬝ᵥ x)
    (hS : 0 < ∑ i, (v i)^2) (s t : ℝ) :
    (dist (weightedCoefficient w Γ u v s) (weightedCoefficient w Γ u v t))^2 ≤
      |weightedCdf w u v s - weightedCdf w u v t| := by
  have hn : 0 < (n:ℝ) := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp at hS
    · exact_mod_cast hpos
  set r : ℝ := (Real.sqrt (n:ℝ))⁻¹ * (Real.sqrt ((∑ i, (v i)^2)/(n:ℝ)))⁻¹ with hrdef
  have hr2 : r^2 = (∑ i, (v i)^2)⁻¹ := by
    have hn' : (n:ℝ) ≠ 0 := hn.ne'
    have hS' : (∑ i, (v i)^2) ≠ 0 := hS.ne'
    rw [hrdef, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hn.le,
      Real.sq_sqrt (div_nonneg hS.le hn.le)]
    field_simp
  have hordered (s t : ℝ) (hst : s ≤ t) :
      (dist (weightedCoefficient w Γ u v t) (weightedCoefficient w Γ u v s))^2 ≤
        weightedCdf w u v t - weightedCdf w u v s := by
    have h : (dist (weightedCoefficient w Γ u v t) (weightedCoefficient w Γ u v s))^2 ≤
        r^2 * ∑ i, (weightedVector w u v t i - weightedVector w u v s i)^2 :=
      contraction_dist_sq_le Γ hΓ r _ _
    have hsum : ∑ i, (weightedVector w u v t i - weightedVector w u v s i)^2 ≤
        ∑ i, (v i)^2 * (w (u i - t) - w (u i - s)) := by
      apply sum_le_sum
      intro i _
      simp only [weightedVector]
      have hd0 : 0 ≤ w (u i - t) - w (u i - s) := sub_nonneg.mpr (weight_monotone w (u i) hst)
      have hd1 : w (u i - t) - w (u i - s) ≤ 1 := by
        linarith [(w.bounds (u i - t)).2, (w.bounds (u i - s)).1]
      calc (w (u i - t) * v i - w (u i - s) * v i)^2
          = (v i)^2 * (w (u i - t) - w (u i - s))^2 := by ring
        _ ≤ (v i)^2 * (w (u i - t) - w (u i - s)) :=
          mul_le_mul_of_nonneg_left (smooth_increment_sq hd0 hd1) (sq_nonneg _)
    rw [weighted_cdf_increment, div_eq_mul_inv, ← hr2, mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg r))
  rcases le_total s t with hst | hts
  · rw [dist_comm]
    exact (hordered s t hst).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · exact (hordered t s hts).trans (le_abs_self _)

/-- **(B1) Supremum tail of the weighted smooth process of contracted marks**:
`P{sup_s |n^{-1/2} ∑ w(u_i − s) v_i (Γ ξ)_i| > (96K + 160) √(∑ v_i²/n)} ≤ 60·2^{-K}`,
for every contraction `Γ`, every multiplier vector `v`, and every `K`. -/
theorem weighted_smooth_sup_tail
    (hΓ : ∀ x : Fin n → ℝ, (Γ.transpose *ᵥ x) ⬝ᵥ (Γ.transpose *ᵥ x) ≤ x ⬝ᵥ x) (K : ℕ) :
    standardNormalLaw (Fin n) {ξ | ∃ s : ℝ,
      (96*(K:ℝ)+160) * Real.sqrt ((∑ i, (v i)^2)/(n:ℝ)) <
        |(Real.sqrt (n:ℝ))⁻¹ * ∑ i, w (u i - s) * v i * (Γ *ᵥ ξ) i|} ≤
      ENNReal.ofReal (60/(2:ℝ)^K) := by
  have hS0 : 0 ≤ ∑ i, (v i)^2 := sum_nonneg (fun i _ ↦ sq_nonneg _)
  rcases hS0.eq_or_lt with hS | hS
  · have hv (i : Fin n) : v i = 0 := by
      have := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (v i))).mp hS.symm i (mem_univ i)
      exact (pow_eq_zero_iff two_ne_zero).mp this
    have hempty : {ξ : Fin n → ℝ | ∃ s : ℝ,
        (96*(K:ℝ)+160) * Real.sqrt ((∑ i, (v i)^2)/(n:ℝ)) <
          |(Real.sqrt (n:ℝ))⁻¹ * ∑ i, w (u i - s) * v i * (Γ *ᵥ ξ) i|} = ∅ := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
      intro s
      simp only [hv, mul_zero, zero_mul, sum_const_zero, abs_zero]
      positivity
    rw [hempty, measure_empty]
    exact zero_le
  · have hsqrtU : 0 < Real.sqrt ((∑ i, (v i)^2)/(n:ℝ)) := by
      apply Real.sqrt_pos.mpr
      apply div_pos hS
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        simp at hS
      · exact_mod_cast hpos
    have hdiam := linear_diameter_tail_continuous (P := standardNormalLaw (Fin n))
      (fun i (z : Fin n → ℝ) ↦ z i) (standard_normal_independent (Fin n))
      standard_normal_coordinate_law (weightedCoefficient w Γ u v)
      (weighted_coefficient_continuous w Γ u v) (weightedCdf w u v)
      (weighted_cdf_nonneg w u v) (weighted_cdf_le_one w u v)
      (weighted_coefficient_domination w Γ u v hΓ hS) K
    refine (measure_mono ?_).trans hdiam
    rintro ξ ⟨s, hs⟩
    have hx : ∃ s : ℝ, 96*(K:ℝ)+160 <
        |linearProcess (weightedCoefficient w Γ u v) (fun i (z : Fin n → ℝ) ↦ z i) s ξ| := by
      refine ⟨s, ?_⟩
      rw [weighted_coefficient_process, abs_mul, abs_of_pos (inv_pos.mpr hsqrtU),
        ← weighted_process_eq, ← div_eq_inv_mul, lt_div_iff₀ hsqrtU]
      exact hs
    have hlim : Tendsto (fun s ↦ linearProcess (weightedCoefficient w Γ u v)
        (fun i (z : Fin n → ℝ) ↦ z i) s ξ) atBot (𝓝 0) := by
      simp only [weighted_coefficient_process]
      simpa only [mul_zero] using
        (smooth_process_tendsto_atBot w u (fun i ↦ v i * (Γ *ᵥ ξ) i)).const_mul
          (Real.sqrt ((∑ i, (v i)^2)/(n:ℝ)))⁻¹
    exact sup_tail_of_diameter_tail_limit _ ξ atBot hlim _ hx

end Smooth

end WeightedSupremum
end ResidualProcesses
