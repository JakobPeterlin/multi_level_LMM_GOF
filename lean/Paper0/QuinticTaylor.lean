import ResidualProcesses.QuinticBump

/-! Scalar Taylor estimates for the quintic ordering weight. The calculus proof
is shared with the Kronecker design development. -/
namespace P0.QuinticTaylor
open ResidualProcesses QuinticSmoothing SmoothSplice
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

/-- Mean value inequality from zero: a derivative of order |t|^p gives a
function of order |t|^{p+1}. -/
theorem abs_le_of_deriv_bound (u u' : ℝ → ℝ) (hu : ∀ t, HasDerivAt u (u' t) t)
    (hu0 : u 0=0) (c : ℝ) (p : ℕ) (hc : 0 ≤ c) (hb : ∀ t, |u' t| ≤ c*|t|^p) (t : ℝ) :
    |u t| ≤ c*|t|^(p+1) := by
  have hmem : ∀ s ∈ Set.uIcc (0:ℝ) t, |s| ≤ |t| := by
    intro s hs
    rcases Set.mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]
      exact h2
    · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]
      linarith
  have hconv : Convex ℝ (Set.uIcc (0:ℝ) t) := convex_uIcc 0 t
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := u) (f' := u')
    (C := c*|t|^p) (fun s _ ↦ (hu s).hasDerivWithinAt)
    (fun s hs ↦ by
      rw [Real.norm_eq_abs]
      exact (hb s).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (hmem s hs) p) hc))
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [hu0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  rw [pow_succ, ← mul_assoc]
  exact h

/-- A function whose second derivative is Lipschitz with constant L has a
cubic Taylor remainder: |f(x+h)-f(x)-f'(x)h-f''(x)h²/2| ≤ L|h|³. -/
theorem cubic_taylor_bound (f f' f'' : ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hlip : ∀ x y, |f'' x-f'' y| ≤ L*|x-y|) (x h : ℝ) :
    |f (x+h)-f x-f' x*h-f'' x*h^2/2| ≤ L*|h|^3 := by
  have hg1 : ∀ t, HasDerivAt (fun t ↦ f' (x+t)-f' x-f'' x*t) (f'' (x+t)-f'' x) t := by
    intro t
    have h1 : HasDerivAt (fun t ↦ f' (x+t)) (f'' (x+t)) t := (hf' (x+t)).comp_const_add x t
    have h2 := (h1.sub_const (f' x)).sub ((hasDerivAt_id' t).const_mul (f'' x))
    exact h2.congr_deriv (by ring)
  have hb1 : ∀ t, |f'' (x+t)-f'' x| ≤ L*|t|^1 := by
    intro t
    have hh := hlip (x+t) x
    rwa [add_sub_cancel_left, ← pow_one |t|] at hh
  have hG1 : ∀ t, |f' (x+t)-f' x-f'' x*t| ≤ L*|t|^2 := fun t ↦
    abs_le_of_deriv_bound (fun t ↦ f' (x+t)-f' x-f'' x*t) _ hg1 (by simp) L 1 hL hb1 t
  have hg0 : ∀ t, HasDerivAt (fun t ↦ f (x+t)-f x-f' x*t-f'' x*t^2/2)
      (f' (x+t)-f' x-f'' x*t) t := by
    intro t
    have h1 : HasDerivAt (fun t ↦ f (x+t)) (f' (x+t)) t := (hf (x+t)).comp_const_add x t
    have h2 : HasDerivAt (fun t : ℝ ↦ f'' x*t^2/2) (f'' x*t) t :=
      (((hasDerivAt_pow 2 t).const_mul (f'' x)).div_const 2).congr_deriv
        (by norm_num; ring)
    have h3 := ((h1.sub_const (f x)).sub ((hasDerivAt_id' t).const_mul (f' x))).sub h2
    exact h3.congr_deriv (by ring)
  exact abs_le_of_deriv_bound (fun t ↦ f (x+t)-f x-f' x*t-f'' x*t^2/2) _ hg0 (by simp)
    L 2 hL hG1 h

theorem second_sub_le (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    |second x-second y| ≤ 60*|x-y| := by
  have he : second x-second y=(x-y)*(-60+180*(x+y)-120*(x^2+x*y+y^2)) := by
    unfold second
    ring
  have hq : |(-60+180*(x+y)-120*(x^2+x*y+y^2))| ≤ 60 := by
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1), mul_nonneg hy0 (sub_nonneg.mpr hy1),
        mul_nonneg hx0 (sub_nonneg.mpr hy1), mul_nonneg hy0 (sub_nonneg.mpr hx1)]
    · nlinarith [sq_nonneg (x-y), sq_nonneg (x+y-1)]
  calc
    |second x-second y|=|x-y| * |(-60+180*(x+y)-120*(x^2+x*y+y^2))| := by
      rw [he, abs_mul]
    _ ≤ |x-y| * 60 := mul_le_mul_of_nonneg_left hq (abs_nonneg _)
    _ = _ := mul_comm _ _

theorem baseSecond_eq_clamp (x : ℝ) : baseSecond x=second (max 0 (min x 1)) := by
  simp only [baseSecond, splice]
  split_ifs with h0 h1
  · rw [min_eq_left (h0.trans zero_le_one), max_eq_left h0]
    simp [second]
  · rw [min_eq_left h1, max_eq_right (not_le.mp h0).le]
  · rw [min_eq_right (not_le.mp h1).le, max_eq_right zero_le_one]
    norm_num [second]

/-- The second derivative of the quintic weight of unit span is Lipschitz
with constant 60 (its third derivative lies in [-60, 30] on [0, 1]). -/
theorem baseSecond_lipschitz (x y : ℝ) : |baseSecond x-baseSecond y| ≤ 60*|x-y| := by
  rw [baseSecond_eq_clamp, baseSecond_eq_clamp]
  have hc : |max 0 (min x 1)-max 0 (min y 1)| ≤ |x-y| := by
    calc
      _ ≤ max |(0:ℝ)-0| |min x 1-min y 1| := abs_max_sub_max_le_max _ _ _ _
      _ = |min x 1-min y 1| := by simp
      _ ≤ max |x-y| |(1:ℝ)-1| := abs_min_sub_min_le_max _ _ _ _
      _ = |x-y| := by simp
  have hb : ∀ z : ℝ, 0 ≤ max 0 (min z 1) ∧ max 0 (min z 1) ≤ 1 := fun z ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  exact (second_sub_le _ _ (hb x).1 (hb x).2 (hb y).1 (hb y).2).trans
    (mul_le_mul_of_nonneg_left hc (by norm_num))

/-- Third-order expansion of the quintic weight ς = σ₁ of unit span. -/
theorem base_cubic_taylor (x h : ℝ) :
    |base (x+h)-base x-baseFirst x*h-baseSecond x*h^2/2| ≤ 60*|h|^3 :=
  cubic_taylor_bound base baseFirst baseSecond 60 (by norm_num) base_hasDerivAt
    base_first_hasDerivAt baseSecond_lipschitz x h

end P0.QuinticTaylor
