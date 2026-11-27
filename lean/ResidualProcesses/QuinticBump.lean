import ResidualProcesses.QuinticSmoothing

/-! Elementary facts about the paper's quintic smoothing weight: a bound on
the second derivative of the base function, the Lipschitz constant of its
first derivative, a second-order Taylor remainder bound for `σ_λ`, and the
decomposition of the derivative `σ_λ'` as a difference of two further
monotone smoothing weights (the two halves of the bump `-p'`). -/

open Filter Topology

namespace ResidualProcesses
namespace QuinticBump

open QuinticSmoothing SmoothSplice

/-! ### The second derivative is bounded -/

/-- `|p''(z)| ≤ 360` on `[0,1]` (the crude bound `60 + 180 + 120`). -/
theorem abs_second_le (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) : |second y| ≤ 360 := by
  have hy2 : y^2 ≤ 1 := pow_le_one₀ h0 h1
  have hy3 : y^3 ≤ 1 := pow_le_one₀ h0 h1
  have hy2' : 0 ≤ y^2 := by positivity
  have hy3' : 0 ≤ y^3 := by positivity
  unfold second
  rw [abs_le]
  constructor <;> linarith

/-- The second derivative of the base function is bounded by `360` everywhere. -/
theorem abs_baseSecond_le (x : ℝ) : |baseSecond x| ≤ 360 := by
  unfold baseSecond splice
  split_ifs with h0 h1
  · norm_num
  · exact abs_second_le x (le_of_not_ge h0) h1
  · norm_num

theorem baseFirst_differentiable : Differentiable ℝ baseFirst :=
  fun x ↦ (base_first_hasDerivAt x).differentiableAt

/-- The derivative of the base function is `360`-Lipschitz. -/
theorem baseFirst_lipschitzWith : LipschitzWith 360 baseFirst := by
  apply lipschitzWith_of_nnnorm_deriv_le baseFirst_differentiable
  intro x
  rw [(base_first_hasDerivAt x).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
  exact_mod_cast abs_baseSecond_le x

/-- Pointwise form of the Lipschitz bound: `|p'(x) − p'(y)| ≤ 360 |x − y|`. -/
theorem abs_baseFirst_sub_le (x y : ℝ) : |baseFirst x - baseFirst y| ≤ 360 * |x - y| := by
  have h := baseFirst_lipschitzWith.dist_le_mul x y
  rwa [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat] at h

/-! ### Second-order Taylor bound for `σ_λ` -/

/-- The derivative of `σ_λ` is `λ p'(λ x)`. -/
theorem hasDerivAt_sigma (lam x : ℝ) :
    HasDerivAt (sigma lam) (lam * baseFirst (lam * x)) x := by
  have h := (base_hasDerivAt (lam * x)).comp x ((hasDerivAt_id x).const_mul lam)
  simp only [mul_one] at h
  exact h.congr_deriv (by ring)

/-- Second-order Taylor bound: the remainder of the linear approximation of `σ_λ` at `a`
is at most `360 λ² h²`. -/
theorem sigma_taylor (lam a h : ℝ) :
    |sigma lam (a + h) - sigma lam a - lam * baseFirst (lam * a) * h| ≤ 360 * lam^2 * h^2 := by
  have hderiv : ∀ x, HasDerivAt (fun x ↦ sigma lam x - lam * baseFirst (lam * a) * x)
      (lam * baseFirst (lam * x) - lam * baseFirst (lam * a)) x := by
    intro x
    have h2 : HasDerivAt (fun x ↦ lam * baseFirst (lam * a) * x)
        (lam * baseFirst (lam * a)) x := by
      simpa using (hasDerivAt_id x).const_mul (lam * baseFirst (lam * a))
    exact (hasDerivAt_sigma lam x).sub h2
  have hbound : ∀ x ∈ Set.uIcc a (a + h),
      ‖lam * baseFirst (lam * x) - lam * baseFirst (lam * a)‖ ≤ 360 * lam^2 * |h| := by
    intro x hx
    have hxa : |x - a| ≤ |h| := by
      have := Set.abs_sub_left_of_mem_uIcc hx
      rwa [add_sub_cancel_left] at this
    have hll : |lam| * |lam| = lam^2 := by rw [← sq, sq_abs]
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    calc |lam| * |baseFirst (lam * x) - baseFirst (lam * a)|
        ≤ |lam| * (360 * |lam * x - lam * a|) :=
          mul_le_mul_of_nonneg_left (abs_baseFirst_sub_le _ _) (abs_nonneg _)
      _ = |lam| * (360 * (|lam| * |x - a|)) := by rw [← mul_sub, abs_mul]
      _ ≤ |lam| * (360 * (|lam| * |h|)) := by gcongr
      _ = 360 * lam^2 * |h| := by linear_combination (360 * |h|) * hll
  have hmvt := (convex_uIcc a (a + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (hderiv x).hasDerivWithinAt) hbound Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, add_sub_cancel_left] at hmvt
  calc |sigma lam (a + h) - sigma lam a - lam * baseFirst (lam * a) * h|
      = |(sigma lam (a + h) - lam * baseFirst (lam * a) * (a + h))
          - (sigma lam a - lam * baseFirst (lam * a) * a)| := by congr 1; ring
    _ ≤ 360 * lam^2 * |h| * |h| := hmvt
    _ = 360 * lam^2 * h^2 := by rw [← sq_abs h]; ring

/-! ### The bump decomposition of the derivative -/

theorem baseFirst_of_nonpos {z : ℝ} (hz : z ≤ 0) : baseFirst z = 0 := by
  simp [baseFirst, splice, hz]

theorem baseFirst_of_one_le {z : ℝ} (hz : 1 ≤ z) : baseFirst z = 0 := by
  have h0 : ¬ z ≤ 0 := by linarith
  by_cases h1 : z ≤ 1
  · have heq : z = 1 := le_antisymm h1 hz
    subst heq
    norm_num [baseFirst, splice, first]
  · simp [baseFirst, splice, h0, h1]

/-- `p'(1/2) = −15/8`, the minimum of `p'`. -/
theorem baseFirst_half : baseFirst (1/2) = -(15/8) := by
  norm_num [baseFirst, splice, first]

/-- `p''(1/2) = 0`. -/
theorem baseSecond_half : baseSecond (1/2) = 0 := by
  norm_num [baseSecond, splice, second]

/-- `-p''(z) = 60 z (1−z)(1−2z) ≥ 0` on `[0, 1/2]`. -/
theorem neg_second_nonneg (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1/2) : 0 ≤ -second z := by
  have heq : -second z = 60 * z * (1 - z) * (1 - 2*z) := by unfold second; ring
  rw [heq]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h0) (by linarith)) (by linarith)

/-- `p''(z) = 60 z (1−z)(2z−1) ≥ 0` on `[1/2, 1]`. -/
theorem second_nonneg (z : ℝ) (h0 : 1/2 ≤ z) (h1 : z ≤ 1) : 0 ≤ second z := by
  have heq : second z = 60 * z * (1 - z) * (2*z - 1) := by unfold second; ring
  rw [heq]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith))
    (by linarith)

theorem baseSecond_nonpos_of_le_half {z : ℝ} (hz : z ≤ 1/2) : baseSecond z ≤ 0 := by
  simp only [baseSecond, splice]
  split_ifs with h0 h1
  · exact le_rfl
  · linarith [neg_second_nonneg z (le_of_not_ge h0) hz]
  · exact le_rfl

theorem baseSecond_nonneg_of_half_le {z : ℝ} (hz : 1/2 ≤ z) : 0 ≤ baseSecond z := by
  simp only [baseSecond, splice]
  split_ifs with h0 h1
  · exact le_rfl
  · exact second_nonneg z hz h1
  · exact le_rfl

/-- The rising half of the bump `-p'`: it equals `-p'` on `(-∞, 1/2]` and is frozen at the
peak value `15/8` afterwards. -/
noncomputable def bumpLow (z : ℝ) : ℝ := -baseFirst (min z (1/2))

/-- The falling half of the bump, reflected: `bumpHigh = bumpLow + p'`, so that
`bumpLow − bumpHigh = -p'`. -/
noncomputable def bumpHigh (z : ℝ) : ℝ := bumpLow z + baseFirst z

/-- The derivative of `bumpLow`. -/
noncomputable def bumpLowDeriv : ℝ → ℝ := splice (1/2) (fun z ↦ -baseSecond z) (fun _ ↦ 0)

theorem bumpLow_sub_bumpHigh (z : ℝ) : bumpLow z - bumpHigh z = -baseFirst z := by
  unfold bumpHigh; ring

theorem bumpLow_eq_splice : bumpLow = splice (1/2) (fun z ↦ -baseFirst z) (fun _ ↦ 15/8) := by
  funext z
  simp only [bumpLow, splice]
  split_ifs with hz
  · rw [min_eq_left hz]
  · rw [min_eq_right (le_of_not_ge hz), baseFirst_half]; norm_num

theorem bumpLow_hasDerivAt (z : ℝ) : HasDerivAt bumpLow (bumpLowDeriv z) z := by
  rw [bumpLow_eq_splice]
  unfold bumpLowDeriv
  exact splice_hasDerivAt (1/2) _ _ _ _ (fun x ↦ (base_first_hasDerivAt x).neg)
    (fun x ↦ hasDerivAt_const x (15/8 : ℝ)) (by norm_num [baseFirst, splice, first])
    (by norm_num [baseSecond, splice, second]) z

theorem bumpLow_differentiable : Differentiable ℝ bumpLow :=
  fun z ↦ (bumpLow_hasDerivAt z).differentiableAt

theorem bumpLow_continuous : Continuous bumpLow := bumpLow_differentiable.continuous

theorem bumpLowDeriv_nonneg (z : ℝ) : 0 ≤ bumpLowDeriv z := by
  simp only [bumpLowDeriv, splice]
  split_ifs with h
  · linarith [baseSecond_nonpos_of_le_half h]
  · exact le_rfl

theorem bumpLow_monotone : Monotone bumpLow := by
  apply monotone_of_deriv_nonneg bumpLow_differentiable
  intro z
  rw [(bumpLow_hasDerivAt z).deriv]
  exact bumpLowDeriv_nonneg z

theorem bumpHigh_hasDerivAt (z : ℝ) :
    HasDerivAt bumpHigh (bumpLowDeriv z + baseSecond z) z :=
  (bumpLow_hasDerivAt z).add (base_first_hasDerivAt z)

theorem bumpHigh_differentiable : Differentiable ℝ bumpHigh :=
  fun z ↦ (bumpHigh_hasDerivAt z).differentiableAt

theorem bumpHigh_continuous : Continuous bumpHigh := bumpHigh_differentiable.continuous

theorem bumpHighDeriv_nonneg (z : ℝ) : 0 ≤ bumpLowDeriv z + baseSecond z := by
  simp only [bumpLowDeriv, splice]
  split_ifs with h
  · simp
  · simpa using baseSecond_nonneg_of_half_le (le_of_not_ge h)

theorem bumpHigh_monotone : Monotone bumpHigh := by
  apply monotone_of_deriv_nonneg bumpHigh_differentiable
  intro z
  rw [(bumpHigh_hasDerivAt z).deriv]
  exact bumpHighDeriv_nonneg z

theorem bumpLow_of_nonpos {z : ℝ} (hz : z ≤ 0) : bumpLow z = 0 := by
  rw [bumpLow, min_eq_left (by linarith : z ≤ 1/2), baseFirst_of_nonpos hz, neg_zero]

theorem bumpLow_of_half_le {z : ℝ} (hz : 1/2 ≤ z) : bumpLow z = 15/8 := by
  rw [bumpLow, min_eq_right hz, baseFirst_half, neg_neg]

theorem bumpHigh_of_le_half {z : ℝ} (hz : z ≤ 1/2) : bumpHigh z = 0 := by
  rw [bumpHigh, bumpLow, min_eq_left hz, neg_add_cancel]

theorem bumpHigh_of_one_le {z : ℝ} (hz : 1 ≤ z) : bumpHigh z = 15/8 := by
  rw [bumpHigh, bumpLow_of_half_le (by linarith), baseFirst_of_one_le hz, add_zero]

theorem bumpLow_bounds (z : ℝ) : 0 ≤ bumpLow z ∧ bumpLow z ≤ 15/8 := by
  constructor
  · calc (0:ℝ) = bumpLow (min z 0) := (bumpLow_of_nonpos (min_le_right z 0)).symm
      _ ≤ bumpLow z := bumpLow_monotone (min_le_left z 0)
  · calc bumpLow z ≤ bumpLow (max z (1/2)) := bumpLow_monotone (le_max_left z (1/2))
      _ = 15/8 := bumpLow_of_half_le (le_max_right z (1/2))

theorem bumpHigh_bounds (z : ℝ) : 0 ≤ bumpHigh z ∧ bumpHigh z ≤ 15/8 := by
  constructor
  · calc (0:ℝ) = bumpHigh (min z (1/2)) := (bumpHigh_of_le_half (min_le_right z (1/2))).symm
      _ ≤ bumpHigh z := bumpHigh_monotone (min_le_left z (1/2))
  · calc bumpHigh z ≤ bumpHigh (max z 1) := bumpHigh_monotone (le_max_left z 1)
      _ = 15/8 := bumpHigh_of_one_le (le_max_right z 1)

/-! ### The two auxiliary weights -/

/-- The weight `x ↦ 1 − (8/15) bumpLow(λ x)`. -/
noncomputable def lowWeight (lam : ℝ) (hlam : 0 < lam) : SmoothWeights.Weight where
  toFun x := 1 - (8/15) * bumpLow (lam * x)
  continuous := continuous_const.sub (continuous_const.mul
    (bumpLow_continuous.comp (continuous_const.mul continuous_id)))
  antitone := by
    intro x y hxy
    have h := bumpLow_monotone (mul_le_mul_of_nonneg_left hxy hlam.le)
    show 1 - (8/15) * bumpLow (lam * y) ≤ 1 - (8/15) * bumpLow (lam * x)
    linarith
  bounds x := by
    have h := bumpLow_bounds (lam * x)
    show 0 ≤ 1 - (8/15) * bumpLow (lam * x) ∧ 1 - (8/15) * bumpLow (lam * x) ≤ 1
    constructor <;> linarith [h.1, h.2]
  limit_bot := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
    show (1:ℝ) = 1 - (8/15) * bumpLow (lam * x)
    rw [bumpLow_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hlam.le hx)]
    ring
  limit_top := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1/(2*lam))] with x hx
    show (0:ℝ) = 1 - (8/15) * bumpLow (lam * x)
    have h2 : 1/2 ≤ lam * x := by
      rw [div_le_iff₀ (by positivity)] at hx
      linarith
    rw [bumpLow_of_half_le h2]
    ring

/-- The weight `x ↦ 1 − (8/15) bumpHigh(λ x)`. -/
noncomputable def highWeight (lam : ℝ) (hlam : 0 < lam) : SmoothWeights.Weight where
  toFun x := 1 - (8/15) * bumpHigh (lam * x)
  continuous := continuous_const.sub (continuous_const.mul
    (bumpHigh_continuous.comp (continuous_const.mul continuous_id)))
  antitone := by
    intro x y hxy
    have h := bumpHigh_monotone (mul_le_mul_of_nonneg_left hxy hlam.le)
    show 1 - (8/15) * bumpHigh (lam * y) ≤ 1 - (8/15) * bumpHigh (lam * x)
    linarith
  bounds x := by
    have h := bumpHigh_bounds (lam * x)
    show 0 ≤ 1 - (8/15) * bumpHigh (lam * x) ∧ 1 - (8/15) * bumpHigh (lam * x) ≤ 1
    constructor <;> linarith [h.1, h.2]
  limit_bot := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
    show (1:ℝ) = 1 - (8/15) * bumpHigh (lam * x)
    have h2 : lam * x ≤ 1/2 := by
      have := mul_nonpos_of_nonneg_of_nonpos hlam.le hx
      linarith
    rw [bumpHigh_of_le_half h2]
    ring
  limit_top := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1/lam)] with x hx
    show (0:ℝ) = 1 - (8/15) * bumpHigh (lam * x)
    have h2 : 1 ≤ lam * x := by
      rw [div_le_iff₀ hlam] at hx
      linarith
    rw [bumpHigh_of_one_le h2]
    ring

theorem lowWeight_apply (lam : ℝ) (hlam : 0 < lam) (x : ℝ) :
    (lowWeight lam hlam) x = 1 - (8/15) * bumpLow (lam * x) := rfl

theorem highWeight_apply (lam : ℝ) (hlam : 0 < lam) (x : ℝ) :
    (highWeight lam hlam) x = 1 - (8/15) * bumpHigh (lam * x) := rfl

/-- The derivative of `σ_λ` is `(15/8) λ` times the difference of the two auxiliary weights. -/
theorem derivative_decomposition (lam : ℝ) (hlam : 0 < lam) (x : ℝ) :
    lam * baseFirst (lam * x) =
      (15/8) * lam * ((lowWeight lam hlam) x - (highWeight lam hlam) x) := by
  rw [lowWeight_apply, highWeight_apply, bumpHigh]
  ring

end QuinticBump
end ResidualProcesses
