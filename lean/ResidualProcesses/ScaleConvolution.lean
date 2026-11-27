import ResidualProcesses.DataDrivenWeight

/-! The convolution identity (eq:scale-convolution) of Lemma `lem:relative-scale`
(supplement, Section "Calibration for data-selected smoothing scales").

Conventions (those of `QuinticSmoothing`): `σ_λ(x) = p̃(λx)` with `p̃ = base`
equal to `1` on `(-∞,0]`, to `1 − 10x³ + 15x⁴ − 6x⁵` on `[0,1]` and to `0` on
`[1,∞)`; the smoothed path with ordering values `y_i` and marks (or coefficients)
`c_i` is `W_λ(t) = ∑_i c_i σ_λ(y_i − t)`, and its indicator limit is
`W_∞(t) = ∑_i c_i 1{y_i ≤ t}`.  With `q(z) = 30 z²(1−z)² 1{0 ≤ z ≤ 1}` and
`k_λ(v) = λ q(λv)`:

* `convolution`: `W_λ(t) = ∫_0^∞ k_λ(v) W_∞(t+v) dv` for every `λ > 0`, all
  ordering values and all marks;
* `scale_lipschitz`: `|W_λ(t) − W_μ(t)| ≤ C |log(λ/μ)| M` whenever `|W_∞| ≤ M`,
  i.e. `‖W_λ − W_μ‖_∞ ≤ C |log(λ/μ)| ‖W_∞‖_∞`, with
  `C = ∫_0^1 |q(z) + z q'(z)| dz` (`C_eq`: `C = (6/5)⁴`).

Taking `c_i = n^{-1/2} e_i` gives the process, `c_i` a coordinate of a coefficient
vector gives the coefficient process `A_{n,λ}`, and `c_i = 1/n` gives the smoothed
distribution function `F_{n,λ}` (then `W_∞` is the raw empirical cdf).

The proof of the scale bound avoids a double integral: the scale derivative is
`∂_λ σ_λ(x) = λ⁻¹ g(λx)` (`DataDrivenWeight`), and `g` has its own convolution
representation with kernel `−ℓ g'(ℓ v)`, whose `L¹` norm is `C` for every `ℓ`. -/

open MeasureTheory Filter Topology Set intervalIntegral
open scoped ENNReal

namespace ResidualProcesses
namespace ScaleConvolution

open QuinticSmoothing DataDrivenWeight

/-- `q(z) = 30 z²(1−z)² 1{0 ≤ z ≤ 1}`. -/
noncomputable def q (z : ℝ) : ℝ := (Icc (0 : ℝ) 1).indicator (fun z ↦ 30 * z^2 * (1-z)^2) z

/-- The derivative of `q` (on all of `ℝ`): `60 z(1−z)(1−2z) 1{0 ≤ z ≤ 1}`. -/
noncomputable def q' (z : ℝ) : ℝ := (Icc (0 : ℝ) 1).indicator (fun z ↦ 60 * z * (1-z) * (1-2*z)) z

/-- The scale kernel `k_λ(v) = λ q(λ v)`. -/
noncomputable def kernel (lam v : ℝ) : ℝ := lam * q (lam * v)

/-- The constant `C = ∫_0^1 |q(z) + z q'(z)| dz`. -/
noncomputable def C : ℝ := ∫ z in (0 : ℝ)..1, |q z + z * q' z|

/-- The smoothed path `t ↦ ∑_i c_i σ_λ(y_i − t)`. -/
noncomputable def smoothPath {ι : Type*} [Fintype ι] (c y : ι → ℝ) (lam t : ℝ) : ℝ :=
  ∑ i, c i * sigma lam (y i - t)

/-- The indicator path `t ↦ ∑_i c_i 1{y_i ≤ t}`. -/
noncomputable def indicatorPath {ι : Type*} [Fintype ι] (c y : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, c i * (if y i ≤ t then (1 : ℝ) else 0)

/-! ### `q` and `q'` in terms of the quintic weight -/

theorem q_eq (z : ℝ) : q z = -baseFirst z := by
  unfold q
  by_cases hz0 : z < 0
  · rw [indicator_of_notMem (fun h ↦ (not_le.mpr hz0) h.1), QuinticBump.baseFirst_of_nonpos hz0.le]
    simp
  by_cases hz1 : 1 < z
  · rw [indicator_of_notMem (fun h ↦ (not_le.mpr hz1) h.2),
      QuinticBump.baseFirst_of_one_le hz1.le]
    simp
  push Not at hz0 hz1
  rw [indicator_of_mem (show z ∈ Icc (0 : ℝ) 1 from ⟨hz0, hz1⟩)]
  by_cases h0 : z = 0
  · subst h0
    rw [QuinticBump.baseFirst_of_nonpos le_rfl]
    ring
  · have hpos : ¬ z ≤ 0 := fun h ↦ h0 (le_antisymm h hz0)
    simp only [baseFirst, SmoothSplice.splice, hpos, ite_false, hz1, ite_true, first]
    ring

theorem baseSecond_of_nonpos {z : ℝ} (hz : z ≤ 0) : baseSecond z = 0 := by
  simp [baseSecond, SmoothSplice.splice, hz]

theorem baseSecond_of_one_le {z : ℝ} (hz : 1 ≤ z) : baseSecond z = 0 := by
  have h0 : ¬ z ≤ 0 := by linarith
  by_cases h1 : z ≤ 1
  · have heq : z = 1 := le_antisymm h1 hz
    subst heq
    simp [baseSecond, SmoothSplice.splice, second]
    norm_num
  · simp [baseSecond, SmoothSplice.splice, h0, h1]

theorem q'_eq (z : ℝ) : q' z = -baseSecond z := by
  unfold q'
  by_cases hz0 : z < 0
  · rw [indicator_of_notMem (fun h ↦ (not_le.mpr hz0) h.1), baseSecond_of_nonpos hz0.le]
    simp
  by_cases hz1 : 1 < z
  · rw [indicator_of_notMem (fun h ↦ (not_le.mpr hz1) h.2), baseSecond_of_one_le hz1.le]
    simp
  push Not at hz0 hz1
  rw [indicator_of_mem (show z ∈ Icc (0 : ℝ) 1 from ⟨hz0, hz1⟩)]
  by_cases h0 : z = 0
  · subst h0
    rw [baseSecond_of_nonpos le_rfl]
    ring
  · have hpos : ¬ z ≤ 0 := fun h ↦ h0 (le_antisymm h hz0)
    simp only [baseSecond, SmoothSplice.splice, hpos, ite_false, hz1, ite_true, second]
    ring

theorem q_hasDerivAt (z : ℝ) : HasDerivAt q (q' z) z := by
  have he : q = fun x ↦ -baseFirst x := by funext x; rw [q_eq]
  rw [he, q'_eq]
  exact (base_first_hasDerivAt z).neg

theorem kernel_eq (lam v : ℝ) : kernel lam v = -(lam * baseFirst (lam * v)) := by
  rw [kernel, q_eq]; ring

/-! ### The derivative of the scale bump `g(z) = z p̃'(z)` -/

/-- `g'(z) = p̃'(z) + z p̃''(z)`. -/
noncomputable def gDeriv (z : ℝ) : ℝ := baseFirst z + z * baseSecond z

theorem baseFirst_continuous : Continuous baseFirst :=
  continuous_iff_continuousAt.mpr (fun x ↦ (base_first_hasDerivAt x).continuousAt)

theorem g_hasDerivAt (z : ℝ) : HasDerivAt g (gDeriv z) z := by
  have he : g = fun x ↦ x * baseFirst x := rfl
  rw [he]
  have h := (hasDerivAt_id' z).mul (base_first_hasDerivAt z)
  convert h using 1
  simp [gDeriv]

theorem gDeriv_continuous : Continuous gDeriv :=
  baseFirst_continuous.add (continuous_id.mul base_second_continuous)

/-- `q(z) + z q'(z) = −g'(z)`. -/
theorem q_add_eq (z : ℝ) : q z + z * q' z = -gDeriv z := by
  rw [q_eq, q'_eq, gDeriv]; ring

/-! ### A general step representation -/

/-- A `C¹` function `f`, constant on `(-∞,0]` and zero on `[1,∞)`, is the
integral of its negative derivative over a half-line:
`f(ℓx) = ∫_0^∞ (−ℓ f'(ℓv)) 1{x ≤ v} dv` for every `ℓ > 0` and every real `x`. -/
theorem step_representation (f f' : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hc : Continuous f') (h0 : ∀ z ≤ 0, f z = f 0) (h1 : ∀ z, 1 ≤ z → f z = 0)
    (hs : ∀ z, z ∉ Ioo (0 : ℝ) 1 → f' z = 0) {ℓ : ℝ} (hℓ : 0 < ℓ) (x : ℝ) :
    f (ℓ * x) = ∫ v in Ioi 0, -(ℓ * f' (ℓ * v)) * (if x ≤ v then (1 : ℝ) else 0) := by
  set F : ℝ → ℝ := fun v ↦ f (ℓ * v) with hF
  set F' : ℝ → ℝ := fun v ↦ ℓ * f' (ℓ * v) with hF'
  have hFd : ∀ v, HasDerivAt F (F' v) v := by
    intro v
    have h2 : HasDerivAt (fun w : ℝ ↦ ℓ * w) ℓ v := by
      have := (hasDerivAt_id' v).const_mul ℓ
      rwa [mul_one] at this
    have h3 := (hf (ℓ * v)).comp v h2
    exact h3.congr_deriv (by simp only [hF']; ring)
  have hF'c : Continuous F' := continuous_const.mul (hc.comp (continuous_const.mul continuous_id))
  have hF'supp : HasCompactSupport F' := by
    apply HasCompactSupport.intro (isCompact_Icc (a := 0) (b := 1/ℓ))
    intro v hv
    simp only [mem_Icc, not_and_or, not_le] at hv
    simp only [hF']
    rw [hs]
    · ring
    · intro hmem
      rcases hv with hv | hv
      · have : ℓ * v < 0 := mul_neg_of_pos_of_neg hℓ hv
        exact (not_lt.mpr this.le) hmem.1
      · have : 1 < ℓ * v := by
          have := (div_lt_iff₀ hℓ).mp hv
          linarith
        exact (not_lt.mpr this.le) hmem.2
  have hF'int : Integrable F' := hF'c.integrable_of_hasCompactSupport hF'supp
  have hFtop : Tendsto F atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1/ℓ)] with v hv
    simp only [hF]
    rw [h1]
    have := (div_le_iff₀ hℓ).mp hv
    linarith
  -- the tail integral of the negative derivative
  have htail : ∀ a, (∫ v in Ioi a, -F' v) = F a := by
    intro a
    rw [MeasureTheory.integral_neg, integral_Ioi_of_hasDerivAt_of_tendsto' (fun v _ ↦ hFd v)
      hF'int.integrableOn hFtop]
    ring
  have hind : ∀ v, -(ℓ * f' (ℓ * v)) * (if x ≤ v then (1 : ℝ) else 0) =
      (Ici x).indicator (fun v ↦ -F' v) v := by
    intro v
    by_cases hv : x ≤ v
    · rw [indicator_of_mem (show v ∈ Ici x from hv)]; simp [hF', hv]
    · rw [indicator_of_notMem (show v ∉ Ici x from hv)]; simp [hv]
  simp_rw [hind]
  rw [setIntegral_indicator measurableSet_Ici]
  by_cases hx : x ≤ 0
  · have hset : Ioi (0 : ℝ) ∩ Ici x = Ioi 0 := by
      ext v; simp only [mem_inter_iff, mem_Ioi, mem_Ici]
      constructor
      · exact fun h ↦ h.1
      · intro h; exact ⟨h, hx.trans h.le⟩
    rw [hset, htail 0]
    simp only [hF, mul_zero]
    exact h0 _ (mul_nonpos_of_nonneg_of_nonpos hℓ.le hx)
  · push Not at hx
    have hset : Ioi (0 : ℝ) ∩ Ici x = Ici x := by
      ext v; simp only [mem_inter_iff, mem_Ioi, mem_Ici]
      constructor
      · exact fun h ↦ h.2
      · intro h; exact ⟨hx.trans_le h, h⟩
    rw [hset, integral_Ici_eq_integral_Ioi, htail x]

/-- Finite sums of such functions are integrals against the indicator path. -/
theorem sum_representation {ι : Type*} [Fintype ι] (f f' : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') (h0 : ∀ z ≤ 0, f z = f 0)
    (h1 : ∀ z, 1 ≤ z → f z = 0) (hs : ∀ z, z ∉ Ioo (0 : ℝ) 1 → f' z = 0)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (c y : ι → ℝ) (t : ℝ) :
    ∑ i, c i * f (ℓ * (y i - t)) =
      ∫ v in Ioi 0, -(ℓ * f' (ℓ * v)) * indicatorPath c y (t + v) := by
  have hk : Continuous (fun v ↦ -(ℓ * f' (ℓ * v))) :=
    (continuous_const.mul (hc.comp (continuous_const.mul continuous_id))).neg
  have hint : ∀ i, IntegrableOn (fun v ↦ c i * (-(ℓ * f' (ℓ * v)) *
      (if y i - t ≤ v then (1 : ℝ) else 0))) (Ioi 0) := by
    intro i
    have hb : IntegrableOn (fun v ↦ -(ℓ * f' (ℓ * v))) (Ioi 0) := by
      apply Integrable.integrableOn
      apply hk.integrable_of_hasCompactSupport
      apply HasCompactSupport.intro (isCompact_Icc (a := 0) (b := 1/ℓ))
      intro v hv
      simp only [mem_Icc, not_and_or, not_le] at hv
      rw [hs]
      · ring
      · intro hmem
        rcases hv with hv | hv
        · exact (not_lt.mpr (mul_neg_of_pos_of_neg hℓ hv).le) hmem.1
        · have : 1 < ℓ * v := by
            have := (div_lt_iff₀ hℓ).mp hv
            linarith
          exact (not_lt.mpr this.le) hmem.2
    have hind : (fun v ↦ c i * (-(ℓ * f' (ℓ * v)) * (if y i - t ≤ v then (1 : ℝ) else 0))) =
        fun v ↦ c i * (Ici (y i - t)).indicator (fun v ↦ -(ℓ * f' (ℓ * v))) v := by
      funext v
      by_cases hv : y i - t ≤ v
      · rw [indicator_of_mem (show v ∈ Ici (y i - t) from hv)]; simp [hv]
      · rw [indicator_of_notMem (show v ∉ Ici (y i - t) from hv)]; simp [hv]
    rw [hind]
    exact (hb.indicator measurableSet_Ici).const_mul (c i)
  have hrep : ∀ i, c i * f (ℓ * (y i - t)) =
      ∫ v in Ioi 0, c i * (-(ℓ * f' (ℓ * v)) * (if y i - t ≤ v then (1 : ℝ) else 0)) := by
    intro i
    rw [MeasureTheory.integral_const_mul, step_representation f f' hf hc h0 h1 hs hℓ (y i - t)]
  simp_rw [hrep]
  rw [← integral_finsetSum _ (fun i _ ↦ hint i)]
  congr 1
  funext v
  unfold indicatorPath
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hiff : (y i - t ≤ v) ↔ (y i ≤ t + v) := by constructor <;> intro h <;> linarith
  by_cases h : y i ≤ t + v
  · have h' : y i - t ≤ v := hiff.mpr h
    simp only [h, h', ↓reduceIte]; ring
  · have h' : ¬ (y i - t ≤ v) := fun h' ↦ h (hiff.mp h')
    simp only [h, h', ↓reduceIte]; ring

/-! ### The convolution identity -/

theorem baseFirst_support (z : ℝ) (hz : z ∉ Ioo (0 : ℝ) 1) : baseFirst z = 0 := by
  simp only [mem_Ioo, not_and_or, not_lt] at hz
  rcases hz with hz | hz
  · exact QuinticBump.baseFirst_of_nonpos hz
  · exact QuinticBump.baseFirst_of_one_le hz

/-- **The convolution identity** (first part of eq:scale-convolution): for every
`λ > 0`, all ordering values `y` and all marks or coefficients `c`,
`W_λ(t) = ∫_0^∞ k_λ(v) W_∞(t+v) dv`. -/
theorem convolution {ι : Type*} [Fintype ι] (c y : ι → ℝ) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    smoothPath c y lam t = ∫ v in Ioi 0, kernel lam v * indicatorPath c y (t + v) := by
  have h := sum_representation base baseFirst base_hasDerivAt baseFirst_continuous
    (fun z hz ↦ by rw [base_eq_one hz, base_eq_one le_rfl]) (fun z hz ↦ base_eq_zero hz)
    baseFirst_support hlam c y t
  unfold smoothPath
  simp only [sigma] at h ⊢
  rw [h]
  congr 1
  funext v
  rw [kernel_eq]

/-! ### The scale bound -/

theorem gDeriv_support (z : ℝ) (hz : z ∉ Ioo (0 : ℝ) 1) : gDeriv z = 0 := by
  simp only [mem_Ioo, not_and_or, not_lt] at hz
  unfold gDeriv
  rcases hz with hz | hz
  · rw [QuinticBump.baseFirst_of_nonpos hz, baseSecond_of_nonpos hz]; ring
  · rw [QuinticBump.baseFirst_of_one_le hz, baseSecond_of_one_le hz]; ring

/-- `C` is the `L¹` norm of `g'` on the half-line. -/
theorem C_eq_Ioi : C = ∫ z in Ioi 0, |gDeriv z| := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hcont : Continuous (fun z ↦ |gDeriv z|) := gDeriv_continuous.abs
  have hint1 : IntegrableOn (fun z ↦ |gDeriv z|) (Ioc 0 1) :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hzero : ∀ z ∈ Ioi (1 : ℝ), |gDeriv z| = 0 := fun z hz ↦ by
    rw [gDeriv_support z (fun h ↦ (not_lt.mpr (le_of_lt hz)) h.2), abs_zero]
  have hint2 : IntegrableOn (fun z ↦ |gDeriv z|) (Ioi 1) :=
    (integrableOn_zero).congr_fun (fun z hz ↦ (hzero z hz).symm) measurableSet_Ioi
  rw [hsplit, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint1 hint2,
    setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero, add_zero, C,
    intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro z _
  simp only
  rw [q_add_eq, abs_neg]

/-- For every scale `ℓ > 0`, `|∑_i c_i g(ℓ(y_i − t))| ≤ C M` when `|W_∞| ≤ M`. -/
theorem bump_bound {ι : Type*} [Fintype ι] (c y : ι → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) {M : ℝ}
    (hM : ∀ s, |indicatorPath c y s| ≤ M) (t : ℝ) :
    |∑ i, c i * g (ℓ * (y i - t))| ≤ C * M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rw [sum_representation g gDeriv g_hasDerivAt gDeriv_continuous
    (fun z hz ↦ by rw [g_of_nonpos hz, g_of_nonpos le_rfl]) (fun z hz ↦ g_of_one_le hz)
    gDeriv_support hℓ c y t]
  have hk : Continuous (fun v ↦ -(ℓ * gDeriv (ℓ * v))) :=
    (continuous_const.mul (gDeriv_continuous.comp (continuous_const.mul continuous_id))).neg
  have hsupp : HasCompactSupport (fun v : ℝ ↦ |ℓ * gDeriv (ℓ * v)|) := by
    apply HasCompactSupport.intro (isCompact_Icc (a := 0) (b := 1/ℓ))
    intro v hv
    simp only [mem_Icc, not_and_or, not_le] at hv
    show |ℓ * gDeriv (ℓ * v)| = 0
    rw [gDeriv_support]
    · simp
    · intro hmem
      rcases hv with hv | hv
      · exact (not_lt.mpr (mul_neg_of_pos_of_neg hℓ hv).le) hmem.1
      · have : 1 < ℓ * v := by
          have := (div_lt_iff₀ hℓ).mp hv
          linarith
        exact (not_lt.mpr this.le) hmem.2
  have hcontabs : Continuous (fun v : ℝ ↦ |ℓ * gDeriv (ℓ * v)|) :=
    (continuous_const.mul (gDeriv_continuous.comp (continuous_const.mul continuous_id))).abs
  have hkabs : IntegrableOn (fun v ↦ |ℓ * gDeriv (ℓ * v)|) (Ioi 0) :=
    (hcontabs.integrable_of_hasCompactSupport hsupp).integrableOn
  calc |∫ v in Ioi 0, -(ℓ * gDeriv (ℓ * v)) * indicatorPath c y (t + v)|
      ≤ ∫ v in Ioi 0, |-(ℓ * gDeriv (ℓ * v)) * indicatorPath c y (t + v)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ v in Ioi 0, |ℓ * gDeriv (ℓ * v)| * M := by
        apply setIntegral_mono_on _ (hkabs.mul_const M) measurableSet_Ioi
        · intro v _
          rw [abs_mul, abs_neg]
          exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
        · -- integrability of the left side
          have hmeas : AEStronglyMeasurable
              (fun v ↦ |-(ℓ * gDeriv (ℓ * v)) * indicatorPath c y (t + v)|)
              (volume.restrict (Ioi 0)) := by
            apply Measurable.aestronglyMeasurable
            apply continuous_abs.measurable.comp
            apply hk.measurable.mul
            unfold indicatorPath
            apply Finset.measurable_sum
            intro i _
            apply measurable_const.mul
            apply Measurable.ite _ measurable_const measurable_const
            exact measurableSet_le measurable_const (measurable_const.add measurable_id)
          refine Integrable.mono' (hkabs.mul_const M) hmeas ?_
          apply Eventually.of_forall
          intro v
          rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_neg]
          exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
    _ = (∫ v in Ioi 0, |ℓ * gDeriv (ℓ * v)|) * M := integral_mul_const _ _
    _ = C * M := by
        congr 1
        have he : (fun v ↦ |ℓ * gDeriv (ℓ * v)|) = fun v ↦ ℓ * |gDeriv (ℓ * v)| := by
          funext v; rw [abs_mul, abs_of_pos hℓ]
        rw [he, MeasureTheory.integral_const_mul, integral_comp_mul_left_Ioi (fun z ↦ |gDeriv z|) 0 hℓ,
          mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul, C_eq_Ioi]

/-- The scale-derivative representation of the path increment:
`W_λ(t) − W_μ(t) = ∫_μ^λ ℓ⁻¹ ∑_i c_i g(ℓ(y_i − t)) dℓ`. -/
theorem increment_eq {ι : Type*} [Fintype ι] (c y : ι → ℝ) {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (t : ℝ) :
    smoothPath c y lam t - smoothPath c y mu t =
      ∫ ℓ in mu..lam, ℓ⁻¹ * ∑ i, c i * g (ℓ * (y i - t)) := by
  have hderiv : ∀ i, ∀ ℓ ∈ uIcc mu lam, HasDerivAt (fun l ↦ c i * sigma l (y i - t))
      (c i * ((y i - t) * baseFirst (ℓ * (y i - t)))) ℓ :=
    fun i ℓ _ ↦ (hasDerivAt_sigma_scale ℓ (y i - t)).const_mul (c i)
  have hcont : ∀ i, Continuous (fun ℓ ↦ c i * ((y i - t) * baseFirst (ℓ * (y i - t)))) :=
    fun i ↦ continuous_const.mul (continuous_const.mul
      (baseFirst_continuous.comp (continuous_id.mul continuous_const)))
  have hfun : ∀ i, c i * sigma lam (y i - t) - c i * sigma mu (y i - t) =
      ∫ ℓ in mu..lam, c i * ((y i - t) * baseFirst (ℓ * (y i - t))) := by
    intro i
    rw [integral_eq_sub_of_hasDerivAt (hderiv i) ((hcont i).intervalIntegrable _ _)]
  unfold smoothPath
  rw [← Finset.sum_sub_distrib]
  simp_rw [hfun]
  rw [← intervalIntegral.integral_finsetSum (fun i _ ↦ (hcont i).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro ℓ hℓ
  have hpos : 0 < ℓ := by
    rcases le_total mu lam with h | h
    · rw [uIcc_of_le h] at hℓ; exact hmu.trans_le hℓ.1
    · rw [uIcc_of_ge h] at hℓ; exact hlam.trans_le hℓ.1
  simp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [scale_derivative_eq ℓ (y i - t) hpos]
  ring

/-- **The scale bound** (second part of eq:scale-convolution):
`|W_λ(t) − W_μ(t)| ≤ C |log(λ/μ)| M` for all `t`, whenever `|W_∞| ≤ M`. -/
theorem scale_lipschitz {ι : Type*} [Fintype ι] (c y : ι → ℝ) {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) {M : ℝ} (hM : ∀ s, |indicatorPath c y s| ≤ M) (t : ℝ) :
    |smoothPath c y lam t - smoothPath c y mu t| ≤ C * |Real.log (lam / mu)| * M := by
  wlog hle : mu ≤ lam generalizing lam mu
  · have h := this hmu hlam (le_of_not_ge hle)
    have hlog : |Real.log (mu / lam)| = |Real.log (lam / mu)| := by
      rw [Real.log_div hmu.ne' hlam.ne', Real.log_div hlam.ne' hmu.ne', ← neg_sub, abs_neg]
    rw [abs_sub_comm, ← hlog]
    exact h
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hC0 : 0 ≤ C := by
    rw [C]; exact intervalIntegral.integral_nonneg zero_le_one (fun _ _ ↦ abs_nonneg _)
  rw [increment_eq c y hlam hmu t]
  set G : ℝ → ℝ := fun ℓ ↦ ∑ i, c i * g (ℓ * (y i - t)) with hG
  have hgc : Continuous g := continuous_id.mul baseFirst_continuous
  have hGc : Continuous G := continuous_finsetSum _
    (fun i _ ↦ continuous_const.mul (hgc.comp (continuous_id.mul continuous_const)))
  have hsub : uIcc mu lam ⊆ {0}ᶜ := by
    intro ℓ hℓ
    rw [uIcc_of_le hle] at hℓ
    exact (hmu.trans_le hℓ.1).ne'
  have hinvc : ContinuousOn (fun ℓ : ℝ ↦ ℓ⁻¹) (uIcc mu lam) := continuousOn_inv₀.mono hsub
  have hint1 : IntervalIntegrable (fun ℓ ↦ |ℓ⁻¹ * G ℓ|) volume mu lam :=
    ((hinvc.mul hGc.continuousOn).abs).intervalIntegrable
  have hint2 : IntervalIntegrable (fun ℓ ↦ C * M * ℓ⁻¹) volume mu lam :=
    (continuousOn_const.mul hinvc).intervalIntegrable
  calc |∫ ℓ in mu..lam, ℓ⁻¹ * G ℓ| ≤ ∫ ℓ in mu..lam, |ℓ⁻¹ * G ℓ| :=
        abs_integral_le_integral_abs hle
    _ ≤ ∫ ℓ in mu..lam, C * M * ℓ⁻¹ := by
        apply integral_mono_on hle hint1 hint2
        intro ℓ hℓ
        have hpos : 0 < ℓ := hmu.trans_le hℓ.1
        rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
        have hb := bump_bound c y hpos hM t
        calc ℓ⁻¹ * |G ℓ| ≤ ℓ⁻¹ * (C * M) := mul_le_mul_of_nonneg_left hb (inv_pos.mpr hpos).le
          _ = C * M * ℓ⁻¹ := by ring
    _ = C * M * Real.log (lam / mu) := by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hmu hlam]
    _ = C * |Real.log (lam / mu)| * M := by
        rw [abs_of_nonneg (Real.log_nonneg ((one_le_div hmu).mpr hle))]
        ring

/-! ### The value of the constant -/

theorem gDeriv_eq_poly (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    gDeriv z = -30 * z^2 * (1 - z) * (3 - 5*z) := by
  unfold gDeriv
  by_cases hz : z = 0
  · subst hz
    rw [QuinticBump.baseFirst_of_nonpos le_rfl, baseSecond_of_nonpos le_rfl]
    ring
  · have hpos : ¬ z ≤ 0 := fun h ↦ hz (le_antisymm h h0)
    simp only [baseFirst, baseSecond, SmoothSplice.splice, hpos, ite_false, h1, ite_true,
      first, second]
    ring

theorem gDeriv_continuousOn_abs : Continuous (fun z ↦ |gDeriv z|) := gDeriv_continuous.abs

/-- `C = 2 |g(3/5)| = (6/5)⁴`. -/
theorem C_eq : C = (6/5 : ℝ)^4 := by
  have hC : C = ∫ z in (0 : ℝ)..1, |gDeriv z| := by
    unfold C
    apply intervalIntegral.integral_congr
    intro z _
    simp only
    rw [q_add_eq, abs_neg]
  have hii : ∀ a b : ℝ, IntervalIntegrable (fun z ↦ |gDeriv z|) volume a b :=
    fun a b ↦ gDeriv_continuousOn_abs.intervalIntegrable a b
  have hgi : ∀ a b : ℝ, IntervalIntegrable gDeriv volume a b :=
    fun a b ↦ gDeriv_continuous.intervalIntegrable a b
  rw [hC, ← intervalIntegral.integral_add_adjacent_intervals (hii 0 (3/5)) (hii (3/5) 1)]
  have h1 : (∫ z in (0 : ℝ)..(3/5), |gDeriv z|) = ∫ z in (0 : ℝ)..(3/5), -gDeriv z := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le (by norm_num)] at hz
    simp only
    have hnp : gDeriv z ≤ 0 := by
      rw [gDeriv_eq_poly z hz.1 (by linarith [hz.2])]
      have : 0 ≤ z^2 * (1 - z) * (3 - 5*z) :=
        mul_nonneg (mul_nonneg (sq_nonneg z) (by linarith [hz.2])) (by linarith [hz.2])
      nlinarith
    exact abs_of_nonpos hnp
  have h2 : (∫ z in (3/5 : ℝ)..1, |gDeriv z|) = ∫ z in (3/5 : ℝ)..1, gDeriv z := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le (by norm_num)] at hz
    simp only
    have hnn : 0 ≤ gDeriv z := by
      rw [gDeriv_eq_poly z (by linarith [hz.1]) hz.2]
      have : 0 ≤ z^2 * (1 - z) * (5*z - 3) :=
        mul_nonneg (mul_nonneg (sq_nonneg z) (by linarith [hz.2])) (by linarith [hz.1])
      nlinarith
    exact abs_of_nonneg hnn
  rw [h1, h2, intervalIntegral.integral_neg,
    integral_eq_sub_of_hasDerivAt (fun z _ ↦ g_hasDerivAt z) (hgi 0 (3/5)),
    integral_eq_sub_of_hasDerivAt (fun z _ ↦ g_hasDerivAt z) (hgi (3/5) 1),
    g_eq_poly (3/5) (by norm_num) (by norm_num), g_of_nonpos le_rfl, g_of_one_le le_rfl]
  norm_num

end ScaleConvolution
end ResidualProcesses
