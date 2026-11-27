import ResidualProcesses.QuinticBump

/-! Elementary facts about the quintic smoothing weight as a function of its
scale `λ`, used for the data-driven scale of the Biometrika draft (paper1_A,
supplement Section S7, Lemma S-scale): the scale derivative
`∂_λ σ_λ(x) = x·p̃'(λx) = λ⁻¹ g(λx)` with the bump `g(z) = z p̃'(z)`; the
bounds `|p̃'| ≤ 15/8` and `|g| ≤ 15/8`; the Lipschitz property of `g`; the
Lipschitz dependence of `σ_λ(x)` on `λ`; and the decomposition
`g = g_* (w_low − w_high)` of the bump into two monotone smoothing weights,
with `g_* = -g(3/5)`, exactly as `σ_λ'` is decomposed in `QuinticBump`. -/

open Filter Topology

namespace ResidualProcesses
namespace DataDrivenWeight

open QuinticSmoothing QuinticBump SmoothSplice

/-! ### The scale derivative -/

/-- `σ_λ(x) = p̃(λx)`, so the derivative in the scale is `x · p̃'(λx)`. -/
theorem hasDerivAt_sigma_scale (lam x : ℝ) :
    HasDerivAt (fun l : ℝ ↦ sigma l x) (x * baseFirst (lam*x)) lam := by
  have h := (base_hasDerivAt (lam*x)).comp lam ((hasDerivAt_id lam).mul_const x)
  have heq : (base ∘ fun l : ℝ ↦ id l * x) = fun l ↦ sigma l x := by
    funext l; simp [sigma, Function.comp]
  rw [heq] at h
  simpa [mul_comm] using h

/-! ### The derivative of the base weight is bounded by `15/8` -/

theorem baseFirst_nonpos (z : ℝ) : baseFirst z ≤ 0 := by
  unfold baseFirst splice
  split_ifs
  · exact le_rfl
  · exact first_nonpos z
  · exact le_rfl

/-- `p'(z) = -30 z²(1-z)² ≥ -15/8` on `[0,1]`, since `z(1-z) ≤ 1/4`. -/
theorem first_ge (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) : -(15/8) ≤ first z := by
  have ha : 0 ≤ z*(1-z) := mul_nonneg h0 (by linarith)
  have hb : z*(1-z) ≤ 1/4 := by nlinarith [sq_nonneg (z-1/2)]
  have hsq : (z*(1-z))^2 ≤ 1/16 := by nlinarith
  have heq : first z = -30*(z*(1-z))^2 := by unfold first; ring
  rw [heq]
  linarith

theorem abs_baseFirst_le (z : ℝ) : |baseFirst z| ≤ 15/8 := by
  rw [abs_le]
  refine ⟨?_, (baseFirst_nonpos z).trans (by norm_num)⟩
  unfold baseFirst splice
  split_ifs with h0 h1
  · norm_num
  · exact first_ge z (le_of_not_ge h0) h1
  · norm_num

/-- The base weight is `15/8`-Lipschitz. -/
theorem base_lipschitzWith : LipschitzWith (15/8) base := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x ↦ (base_hasDerivAt x).differentiableAt)
  intro x
  rw [(base_hasDerivAt x).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
  exact_mod_cast abs_baseFirst_le x

theorem abs_base_sub_le (x y : ℝ) : |base x - base y| ≤ 15/8 * |x - y| := by
  have h := base_lipschitzWith.dist_le_mul x y
  simpa [Real.dist_eq] using h

/-- `σ_λ` depends Lipschitz-continuously on its scale: for `λ, λ' > 0` and every `x`,
`|σ_{λ'}(x) − σ_λ(x)| ≤ (15/8) |λ' − λ| / min(λ, λ')`. -/
theorem abs_sigma_scale_sub_le (lam lam' x : ℝ) (hl : 0 < lam) (hl' : 0 < lam') :
    |sigma lam' x - sigma lam x| ≤ 15/8 * |lam' - lam| / min lam lam' := by
  have hmin : 0 < min lam lam' := lt_min hl hl'
  by_cases hx0 : x ≤ 0
  · have h1 : sigma lam' x = 1 := base_eq_one (mul_nonpos_of_nonneg_of_nonpos hl'.le hx0)
    have h2 : sigma lam x = 1 := base_eq_one (mul_nonpos_of_nonneg_of_nonpos hl.le hx0)
    rw [h1, h2, sub_self, abs_zero]
    positivity
  · have hxpos : 0 < x := lt_of_not_ge hx0
    by_cases hx1 : 1 / min lam lam' ≤ x
    · have hl1 : 1 ≤ lam * x := by
        have := (div_le_iff₀ hmin).mp hx1
        nlinarith [min_le_left lam lam', min_le_right lam lam']
      have hl2 : 1 ≤ lam' * x := by
        have := (div_le_iff₀ hmin).mp hx1
        nlinarith [min_le_left lam lam', min_le_right lam lam']
      have h1 : sigma lam' x = 0 := base_eq_zero hl2
      have h2 : sigma lam x = 0 := base_eq_zero hl1
      rw [h1, h2, sub_self, abs_zero]
      positivity
    · have hxlt : x < 1 / min lam lam' := lt_of_not_ge hx1
      have hxmin : x * min lam lam' < 1 := (lt_div_iff₀ hmin).mp hxlt
      calc |sigma lam' x - sigma lam x| = |base (lam'*x) - base (lam*x)| := rfl
        _ ≤ 15/8 * |lam'*x - lam*x| := abs_base_sub_le _ _
        _ = 15/8 * |lam' - lam| * x := by
            rw [← sub_mul, abs_mul, abs_of_pos hxpos]; ring
        _ ≤ 15/8 * |lam' - lam| * (1 / min lam lam') := by
            apply mul_le_mul_of_nonneg_left hxlt.le; positivity
        _ = 15/8 * |lam' - lam| / min lam lam' := by ring

/-! ### The bump `g(z) = z p̃'(z)` -/

/-- The bump `g(z) = z·p̃'(z)`; `∂_λ σ_λ(x) = λ⁻¹ g(λx)`. -/
noncomputable def g (z : ℝ) : ℝ := z * baseFirst z

theorem scale_derivative_eq (lam x : ℝ) (hl : 0 < lam) :
    x * baseFirst (lam*x) = lam⁻¹ * g (lam*x) := by
  unfold g; field_simp

theorem g_of_nonpos {z : ℝ} (hz : z ≤ 0) : g z = 0 := by
  simp [g, baseFirst_of_nonpos hz]

theorem g_of_one_le {z : ℝ} (hz : 1 ≤ z) : g z = 0 := by
  simp [g, baseFirst_of_one_le hz]

theorem g_nonpos (z : ℝ) : g z ≤ 0 := by
  by_cases hz : z ≤ 0
  · rw [g_of_nonpos hz]
  · exact mul_nonpos_of_nonneg_of_nonpos (le_of_not_ge hz) (baseFirst_nonpos z)

theorem abs_g_le (z : ℝ) : |g z| ≤ 15/8 := by
  by_cases hz0 : z ≤ 0
  · rw [g_of_nonpos hz0, abs_zero]; norm_num
  by_cases hz1 : 1 ≤ z
  · rw [g_of_one_le hz1, abs_zero]; norm_num
  have hz : 0 < z := lt_of_not_ge hz0
  have hz' : z < 1 := lt_of_not_ge hz1
  calc |g z| = |z| * |baseFirst z| := by rw [g, abs_mul]
    _ ≤ 1 * (15/8) := by
        apply mul_le_mul _ (abs_baseFirst_le z) (abs_nonneg _) zero_le_one
        rw [abs_of_pos hz]; exact hz'.le
    _ = 15/8 := by ring

/-- On `[0,1]`, `g(z) = -30 z³(1-z)²`. -/
theorem g_eq_poly (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) : g z = -30*z^3*(1-z)^2 := by
  unfold g baseFirst splice
  by_cases hz0 : z ≤ 0
  · have : z = 0 := le_antisymm hz0 h0
    subst this; simp
  · rw [if_neg hz0, if_pos h1]
    unfold first; ring

/-- The derivative of `g`: `g'(z) = p̃'(z) + z p̃''(z)`. -/
noncomputable def gDeriv (z : ℝ) : ℝ := baseFirst z + z * baseSecond z

theorem g_hasDerivAt (z : ℝ) : HasDerivAt g (gDeriv z) z := by
  have h : HasDerivAt (fun y : ℝ ↦ y * baseFirst y) (1 * baseFirst z + z * baseSecond z) z :=
    (hasDerivAt_id' (x := z)).mul (base_first_hasDerivAt z)
  have hfun : g = fun y : ℝ ↦ y * baseFirst y := rfl
  rw [hfun]
  convert h using 1
  simp [gDeriv]

theorem g_differentiable : Differentiable ℝ g := fun z ↦ (g_hasDerivAt z).differentiableAt

theorem g_continuous : Continuous g := g_differentiable.continuous

theorem baseSecond_of_nonpos {z : ℝ} (hz : z ≤ 0) : baseSecond z = 0 := by
  simp [baseSecond, splice, hz]

theorem baseSecond_of_one_le {z : ℝ} (hz : 1 ≤ z) : baseSecond z = 0 := by
  have h0 : ¬z ≤ 0 := by linarith
  by_cases h1 : z ≤ 1
  · have heq : z = 1 := le_antisymm h1 hz
    simp only [heq, baseSecond, splice, second]
    norm_num
  · simp [baseSecond, splice, h0, h1]

theorem abs_mul_baseSecond_le (z : ℝ) : |z * baseSecond z| ≤ 360 := by
  by_cases hz0 : z ≤ 0
  · rw [baseSecond_of_nonpos hz0, mul_zero, abs_zero]; norm_num
  by_cases hz1 : 1 ≤ z
  · rw [baseSecond_of_one_le hz1, mul_zero, abs_zero]; norm_num
  have hz : 0 < z := lt_of_not_ge hz0
  have hz' : z < 1 := lt_of_not_ge hz1
  calc |z * baseSecond z| = |z| * |baseSecond z| := abs_mul _ _
    _ ≤ 1 * 360 := by
        apply mul_le_mul _ (abs_baseSecond_le z) (abs_nonneg _) zero_le_one
        rw [abs_of_pos hz]; exact hz'.le
    _ = 360 := by ring

theorem abs_gDeriv_le (z : ℝ) : |gDeriv z| ≤ 362 := by
  unfold gDeriv
  calc |baseFirst z + z * baseSecond z| ≤ |baseFirst z| + |z * baseSecond z| := abs_add_le _ _
    _ ≤ 15/8 + 360 := add_le_add (abs_baseFirst_le z) (abs_mul_baseSecond_le z)
    _ ≤ 362 := by norm_num

/-- `g` is `362`-Lipschitz (a crude constant). -/
theorem g_lipschitzWith : LipschitzWith 362 g := by
  apply lipschitzWith_of_nnnorm_deriv_le g_differentiable
  intro z
  rw [(g_hasDerivAt z).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]
  exact_mod_cast abs_gDeriv_le z

theorem abs_g_sub_le (x y : ℝ) : |g x - g y| ≤ 362 * |x - y| := by
  have h := g_lipschitzWith.dist_le_mul x y
  simpa [Real.dist_eq] using h

/-- The scaled bump is Lipschitz in the scale, with the window `1/min(λ,λ')`:
`|g(λ'x) − g(λx)| ≤ 362 |λ' − λ| / min(λ,λ')`. -/
theorem abs_g_scale_sub_le (lam lam' x : ℝ) (hl : 0 < lam) (hl' : 0 < lam') :
    |g (lam'*x) - g (lam*x)| ≤ 362 * |lam' - lam| / min lam lam' := by
  have hmin : 0 < min lam lam' := lt_min hl hl'
  by_cases hx0 : x ≤ 0
  · rw [g_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hl'.le hx0),
      g_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hl.le hx0), sub_self, abs_zero]
    positivity
  · have hxpos : 0 < x := lt_of_not_ge hx0
    by_cases hx1 : 1 / min lam lam' ≤ x
    · have hd := (div_le_iff₀ hmin).mp hx1
      have hl1 : 1 ≤ lam * x := by nlinarith [min_le_left lam lam', min_le_right lam lam']
      have hl2 : 1 ≤ lam' * x := by nlinarith [min_le_left lam lam', min_le_right lam lam']
      rw [g_of_one_le hl2, g_of_one_le hl1, sub_self, abs_zero]
      positivity
    · have hxlt : x < 1 / min lam lam' := lt_of_not_ge hx1
      calc |g (lam'*x) - g (lam*x)| ≤ 362 * |lam'*x - lam*x| := abs_g_sub_le _ _
        _ = 362 * |lam' - lam| * x := by
            rw [← sub_mul, abs_mul, abs_of_pos hxpos]; ring
        _ ≤ 362 * |lam' - lam| * (1 / min lam lam') := by
            apply mul_le_mul_of_nonneg_left hxlt.le; positivity
        _ = 362 * |lam' - lam| / min lam lam' := by ring

/-! ### The sign of `g'` and the monotone decomposition -/

/-- On `[0,1]`, `g'(z) = -30 z²(1-z)(3-5z)`. -/
theorem gDeriv_eq_poly (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    gDeriv z = -30*z^2*(1-z)*(3-5*z) := by
  unfold gDeriv baseFirst baseSecond splice
  by_cases hz0 : z ≤ 0
  · have : z = 0 := le_antisymm hz0 h0
    subst this; simp
  · rw [if_neg hz0, if_pos h1, if_neg hz0, if_pos h1]
    unfold first second; ring

theorem gDeriv_nonpos_of_le {z : ℝ} (hz : z ≤ 3/5) : gDeriv z ≤ 0 := by
  by_cases hz0 : z ≤ 0
  · simp [gDeriv, baseFirst_of_nonpos hz0, baseSecond_of_nonpos hz0]
  · have h0 : 0 ≤ z := le_of_lt (lt_of_not_ge hz0)
    rw [gDeriv_eq_poly z h0 (by linarith)]
    have ha : 0 ≤ z^2 := sq_nonneg z
    have hb : 0 ≤ 1 - z := by linarith
    have hc : 0 ≤ 3 - 5*z := by linarith
    have : 0 ≤ 30*z^2*(1-z)*(3-5*z) := by positivity
    linarith

theorem gDeriv_nonneg_of_ge {z : ℝ} (hz : 3/5 ≤ z) : 0 ≤ gDeriv z := by
  by_cases hz1 : 1 ≤ z
  · simp [gDeriv, baseFirst_of_one_le hz1, baseSecond_of_one_le hz1]
  · have h1 : z ≤ 1 := le_of_lt (lt_of_not_ge hz1)
    rw [gDeriv_eq_poly z (by linarith) h1]
    have ha : 0 ≤ z^2 := sq_nonneg z
    have hb : 0 ≤ 1 - z := by linarith
    have hc : 0 ≤ 5*z - 3 := by linarith
    have : 0 ≤ 30*z^2*(1-z)*(5*z-3) := by positivity
    nlinarith

/-- `-g` is nondecreasing on `(-∞, 3/5]`. -/
theorem g_antitoneOn : AntitoneOn g (Set.Iic (3/5 : ℝ)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Iic _)
  · exact g_continuous.continuousOn
  · exact g_differentiable.differentiableOn
  · intro z hz
    rw [interior_Iic] at hz
    rw [(g_hasDerivAt z).deriv]
    exact gDeriv_nonpos_of_le hz.out.le

/-- `-g` is nondecreasing on `(-∞, 3/5]`. -/
theorem neg_g_monotoneOn : MonotoneOn (fun z ↦ -g z) (Set.Iic (3/5 : ℝ)) := by
  intro x hx y hy hxy
  simp only
  linarith [g_antitoneOn hx hy hxy]

/-- `g` is nondecreasing on `[3/5, ∞)`. -/
theorem g_monotoneOn : MonotoneOn g (Set.Ici (3/5 : ℝ)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · exact g_continuous.continuousOn
  · exact g_differentiable.differentiableOn
  · intro z hz
    rw [interior_Ici] at hz
    rw [(g_hasDerivAt z).deriv]
    exact gDeriv_nonneg_of_ge hz.out.le

/-- The peak value `g_* = -g(3/5) = 30 (3/5)³ (2/5)² = 648/625`. -/
noncomputable def gStar : ℝ := -g (3/5)

theorem gStar_eq : gStar = 648/625 := by
  unfold gStar
  rw [g_eq_poly (3/5) (by norm_num) (by norm_num)]
  norm_num

theorem gStar_pos : 0 < gStar := by rw [gStar_eq]; norm_num

/-- The rising half of the bump `-g`: `gLow(z) = -g(min(z, 3/5))`. -/
noncomputable def gLow (z : ℝ) : ℝ := -g (min z (3/5))

/-- The falling half, so that `gLow − gHigh = -g`. -/
noncomputable def gHigh (z : ℝ) : ℝ := gLow z + g z

theorem gLow_sub_gHigh (z : ℝ) : gLow z - gHigh z = -g z := by unfold gHigh; ring

theorem gLow_monotone : Monotone gLow := by
  intro x y hxy
  unfold gLow
  exact neg_g_monotoneOn (Set.mem_Iic.mpr (min_le_right _ _)) (Set.mem_Iic.mpr (min_le_right _ _))
    (min_le_min_right _ hxy)

theorem gLow_continuous : Continuous gLow :=
  g_continuous.neg.comp (continuous_id.min continuous_const)

theorem gLow_of_nonpos {z : ℝ} (hz : z ≤ 0) : gLow z = 0 := by
  unfold gLow
  rw [g_of_nonpos (min_le_of_left_le hz), neg_zero]

theorem gLow_of_ge {z : ℝ} (hz : 3/5 ≤ z) : gLow z = gStar := by
  unfold gLow gStar
  rw [min_eq_right hz]

theorem gLow_bounds (z : ℝ) : 0 ≤ gLow z ∧ gLow z ≤ gStar := by
  constructor
  · unfold gLow; linarith [g_nonpos (min z (3/5))]
  · unfold gLow gStar
    exact neg_g_monotoneOn (Set.mem_Iic.mpr (min_le_right _ _)) (Set.mem_Iic.mpr (le_refl (3/5 : ℝ)))
      (min_le_right _ _)

theorem gHigh_of_le {z : ℝ} (hz : z ≤ 3/5) : gHigh z = 0 := by
  unfold gHigh gLow
  rw [min_eq_left hz]; ring

theorem gHigh_of_ge {z : ℝ} (hz : 3/5 ≤ z) : gHigh z = g z - g (3/5) := by
  unfold gHigh gLow
  rw [min_eq_right hz]; ring

theorem gHigh_monotone : Monotone gHigh := by
  intro x y hxy
  by_cases hx : x ≤ 3/5
  · rw [gHigh_of_le hx]
    by_cases hy : y ≤ 3/5
    · rw [gHigh_of_le hy]
    · have hy' : 3/5 ≤ y := le_of_lt (lt_of_not_ge hy)
      rw [gHigh_of_ge hy']
      linarith [g_monotoneOn (Set.mem_Ici.mpr (le_refl (3/5 : ℝ))) (Set.mem_Ici.mpr hy') hy']
  · have hx' : 3/5 ≤ x := le_of_lt (lt_of_not_ge hx)
    have hy' : 3/5 ≤ y := hx'.trans hxy
    rw [gHigh_of_ge hx', gHigh_of_ge hy']
    linarith [g_monotoneOn (Set.mem_Ici.mpr hx') (Set.mem_Ici.mpr hy') hxy]

theorem gHigh_continuous : Continuous gHigh := gLow_continuous.add g_continuous

theorem gHigh_of_one_le {z : ℝ} (hz : 1 ≤ z) : gHigh z = gStar := by
  rw [gHigh_of_ge (by linarith), g_of_one_le hz]; unfold gStar; ring

theorem gHigh_bounds (z : ℝ) : 0 ≤ gHigh z ∧ gHigh z ≤ gStar := by
  by_cases hz : z ≤ 3/5
  · rw [gHigh_of_le hz]; exact ⟨le_rfl, gStar_pos.le⟩
  · have hz' : 3/5 ≤ z := le_of_lt (lt_of_not_ge hz)
    rw [gHigh_of_ge hz']
    constructor
    · linarith [g_monotoneOn (Set.mem_Ici.mpr (le_refl (3/5 : ℝ))) (Set.mem_Ici.mpr hz') hz']
    · unfold gStar; linarith [g_nonpos z]

/-- The rising half as a smoothing weight at scale `λ`: `x ↦ 1 − gLow(λx)/g_*`. -/
noncomputable def lowWeight (lam : ℝ) (hlam : 0 < lam) : SmoothWeights.Weight where
  toFun := fun x ↦ 1 - gLow (lam*x) / gStar
  continuous := by
    have : Continuous (fun x : ℝ ↦ gLow (lam*x)) := gLow_continuous.comp (continuous_const.mul continuous_id)
    exact continuous_const.sub (this.div_const _)
  antitone := by
    intro x y hxy
    have h := gLow_monotone (mul_le_mul_of_nonneg_left hxy hlam.le)
    have := div_le_div_of_nonneg_right h gStar_pos.le
    linarith
  bounds := by
    intro x
    have hb := gLow_bounds (lam*x)
    have h1 : 0 ≤ gLow (lam*x) / gStar := div_nonneg hb.1 gStar_pos.le
    have h2 : gLow (lam*x) / gStar ≤ 1 := (div_le_one gStar_pos).mpr hb.2
    constructor <;> linarith
  limit_bot := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
    rw [gLow_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hlam.le hx), zero_div, sub_zero]
  limit_top := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ((3/5)/lam)] with x hx
    have h : 3/5 ≤ lam*x := by
      have := (div_le_iff₀ hlam).mp hx
      linarith
    rw [gLow_of_ge h, div_self gStar_pos.ne', sub_self]

/-- The falling half as a smoothing weight at scale `λ`: `x ↦ 1 − gHigh(λx)/g_*`. -/
noncomputable def highWeight (lam : ℝ) (hlam : 0 < lam) : SmoothWeights.Weight where
  toFun := fun x ↦ 1 - gHigh (lam*x) / gStar
  continuous := by
    have : Continuous (fun x : ℝ ↦ gHigh (lam*x)) := gHigh_continuous.comp (continuous_const.mul continuous_id)
    exact continuous_const.sub (this.div_const _)
  antitone := by
    intro x y hxy
    have h := gHigh_monotone (mul_le_mul_of_nonneg_left hxy hlam.le)
    have := div_le_div_of_nonneg_right h gStar_pos.le
    linarith
  bounds := by
    intro x
    have hb := gHigh_bounds (lam*x)
    have h1 : 0 ≤ gHigh (lam*x) / gStar := div_nonneg hb.1 gStar_pos.le
    have h2 : gHigh (lam*x) / gStar ≤ 1 := (div_le_one gStar_pos).mpr hb.2
    constructor <;> linarith
  limit_bot := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
    rw [gHigh_of_le (by linarith [mul_nonpos_of_nonneg_of_nonpos hlam.le hx]), zero_div, sub_zero]
  limit_top := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1/lam)] with x hx
    have h : 1 ≤ lam*x := by
      have := (div_le_iff₀ hlam).mp hx
      linarith
    rw [gHigh_of_one_le h, div_self gStar_pos.ne', sub_self]

theorem lowWeight_apply (lam : ℝ) (hlam : 0 < lam) (x : ℝ) :
    lowWeight lam hlam x = 1 - gLow (lam*x) / gStar := rfl

theorem highWeight_apply (lam : ℝ) (hlam : 0 < lam) (x : ℝ) :
    highWeight lam hlam x = 1 - gHigh (lam*x) / gStar := rfl

/-- `g(λx) = g_* (w_low(x) − w_high(x))` with the two monotone weights above. -/
theorem g_scale_eq (lam : ℝ) (hlam : 0 < lam) (x : ℝ) :
    g (lam*x) = gStar * (lowWeight lam hlam x - highWeight lam hlam x) := by
  rw [lowWeight_apply, highWeight_apply]
  have hne := gStar_pos.ne'
  have h := gLow_sub_gHigh (lam*x)
  field_simp
  linarith

/-- **The scale-derivative decomposition**: `∂_λ σ_λ(x) = λ⁻¹ g(λx)` and
`g(λx) = g_* (w_low(x) − w_high(x))` with the two monotone weights above. -/
theorem scale_derivative_decomposition (lam : ℝ) (hlam : 0 < lam) (x : ℝ) :
    x * baseFirst (lam*x) = lam⁻¹ * (gStar * (lowWeight lam hlam x - highWeight lam hlam x)) := by
  rw [scale_derivative_eq lam x hlam, lowWeight_apply, highWeight_apply]
  congr 1
  have hne := gStar_pos.ne'
  have h := gLow_sub_gHigh (lam*x)
  field_simp
  linarith

end DataDrivenWeight
end ResidualProcesses
