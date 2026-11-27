import Mathlib
import ResidualProcesses.NonGaussianCLT

/-! Independent triangular arrays with heterogeneous error laws. The uniform
third-moment bound gives a quantitative characteristic-function comparison.
The two paper bundles share this module and preserve the public theorem names. -/
open MeasureTheory ProbabilityTheory Filter Topology Complex Finset
open scoped Matrix

namespace PN
namespace Lyapunov

theorem cexp_taylor3 (x : ℝ) :
    ‖cexp ((x : ℂ) * I) - (1 + (x : ℂ) * I - (x : ℂ) ^ 2 / 2)‖ ≤ 4 * |x| ^ 3 := by
  have hnx : ‖(x : ℂ) * I‖ = |x| := by simp
  rcases le_or_gt |x| 1 with hx | hx
  · have h := Complex.norm_exp_sub_sum_le_norm_mul_exp ((x : ℂ) * I) 3
    have e : ∑ m ∈ range 3, ((x : ℂ) * I) ^ m / (m.factorial : ℂ) =
        1 + (x : ℂ) * I - (x : ℂ) ^ 2 / 2 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      ring_nf
      simp [Complex.I_sq]
      ring
    rw [e, hnx] at h
    have hexp : Real.exp |x| ≤ 3 := by
      have := Real.exp_le_exp.2 hx
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith
    calc _ ≤ |x| ^ 3 * Real.exp |x| := h
      _ ≤ |x| ^ 3 * 3 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ 4 * |x| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg x) 3]
  · have h1 : ‖cexp ((x : ℂ) * I)‖ = 1 := by
      rw [Complex.norm_exp_ofReal_mul_I]
    have h2 : ‖(1 : ℂ) + (x : ℂ) * I - (x : ℂ) ^ 2 / 2‖ ≤ 1 + |x| + |x| ^ 2 / 2 := by
      refine (norm_sub_le _ _).trans ?_
      refine add_le_add ((norm_add_le _ _).trans (by simp)) ?_
      simp [norm_pow]
    have h3 := norm_sub_le (cexp ((x : ℂ) * I)) (1 + (x : ℂ) * I - (x : ℂ) ^ 2 / 2)
    have hx3 : |x| ≤ |x| ^ 3 := by nlinarith [abs_nonneg x]
    have hx2 : |x| ^ 2 ≤ |x| ^ 3 := by nlinarith [abs_nonneg x]
    have hx1 : 1 ≤ |x| ^ 3 := by nlinarith [abs_nonneg x]
    rw [h1] at h3
    linarith

/-- **The third-order expansion of a characteristic function.** -/
theorem charFun_taylor3 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h1 : Integrable (fun x : ℝ ↦ x) μ) (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ)
    (h3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) (h0 : ∫ x, x ∂μ = 0) {σ2 : ℝ}
    (hv : ∫ x, x ^ 2 ∂μ = σ2) (s : ℝ) :
    ‖charFun μ s - (1 - (s : ℂ) ^ 2 * σ2 / 2)‖ ≤ 4 * |s| ^ 3 * ∫ x, |x| ^ 3 ∂μ := by
  rw [charFun_apply_real]
  have hc1 : Integrable (fun x : ℝ ↦ ((x : ℂ))) μ := h1.ofReal
  have hc2 : Integrable (fun x : ℝ ↦ ((x : ℂ)) ^ 2) μ := by
    have := h2.ofReal (𝕜 := ℂ); simpa using this
  have hpoly : Integrable (fun x : ℝ ↦ 1 + (s * x : ℂ) * I - (s * x : ℂ) ^ 2 / 2) μ := by
    have a1 : Integrable (fun x : ℝ ↦ (s * x : ℂ) * I) μ := by
      have := (hc1.const_mul ((s : ℂ) * I)); refine this.congr (ae_of_all _ fun x ↦ ?_)
      simp only; ring
    have a2 : Integrable (fun x : ℝ ↦ (s * x : ℂ) ^ 2 / 2) μ := by
      have := (hc2.const_mul ((s : ℂ) ^ 2 / 2)); refine this.congr (ae_of_all _ fun x ↦ ?_)
      simp only; ring
    exact ((integrable_const 1).add a1).sub a2
  have hint_poly : ∫ x, (1 + (s * x : ℂ) * I - (s * x : ℂ) ^ 2 / 2) ∂μ =
      1 - (s : ℂ) ^ 2 * σ2 / 2 := by
    have a1 : Integrable (fun x : ℝ ↦ (s * x : ℂ) * I) μ := by
      have := (hc1.const_mul ((s : ℂ) * I)); refine this.congr (ae_of_all _ fun x ↦ ?_)
      simp only; ring
    have a2 : Integrable (fun x : ℝ ↦ (s * x : ℂ) ^ 2 / 2) μ := by
      have := (hc2.const_mul ((s : ℂ) ^ 2 / 2)); refine this.congr (ae_of_all _ fun x ↦ ?_)
      simp only; ring
    have b1 : Integrable (fun x : ℝ ↦ 1 + (s * x : ℂ) * I) μ := (integrable_const 1).add a1
    rw [integral_sub b1 a2, integral_add (integrable_const 1) a1]
    have e1 : ∫ x : ℝ, (s * x : ℂ) * I ∂μ = 0 := by
      have : ∫ x : ℝ, (s * x : ℂ) * I ∂μ = ((s : ℂ) * I) * ∫ x : ℝ, (x : ℂ) ∂μ := by
        rw [← integral_const_mul]; congr 1; funext x; ring
      rw [this, integral_complex_ofReal, h0]; simp
    have e2 : ∫ x : ℝ, (s * x : ℂ) ^ 2 / 2 ∂μ = (s : ℂ) ^ 2 * σ2 / 2 := by
      have : ∫ x : ℝ, (s * x : ℂ) ^ 2 / 2 ∂μ = ((s : ℂ) ^ 2 / 2) * ∫ x : ℝ, ((x ^ 2 : ℝ) : ℂ) ∂μ := by
        rw [← integral_const_mul]; congr 1; funext x; push_cast; ring
      rw [this, integral_complex_ofReal, hv]; ring
    rw [e1, e2]; simp
  have hcexp : Integrable (fun x : ℝ ↦ cexp ((s : ℂ) * x * I)) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ ?_)
    rw [show (s : ℂ) * x * I = ((s * x : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [← hint_poly, ← integral_sub hcexp hpoly]
  have hb : ∀ x : ℝ, ‖cexp ((s : ℂ) * x * I) - (1 + (s * x : ℂ) * I - (s * x : ℂ) ^ 2 / 2)‖ ≤
      4 * |s| ^ 3 * |x| ^ 3 := by
    intro x
    have := cexp_taylor3 (s * x)
    rw [show (s : ℂ) * x * I = ((s * x : ℝ) : ℂ) * I by push_cast; ring]
    push_cast at this ⊢
    calc _ ≤ 4 * |s * x| ^ 3 := this
      _ = 4 * |s| ^ 3 * |x| ^ 3 := by rw [abs_mul, mul_pow]; ring
  calc ‖∫ x, (cexp ((s : ℂ) * x * I) - (1 + (s * x : ℂ) * I - (s * x : ℂ) ^ 2 / 2)) ∂μ‖
      ≤ ∫ x, 4 * |s| ^ 3 * |x| ^ 3 ∂μ :=
        norm_integral_le_of_norm_le (h3.const_mul _) (ae_of_all _ hb)
    _ = 4 * |s| ^ 3 * ∫ x, |x| ^ 3 ∂μ := integral_const_mul _ _

theorem norm_cexp_neg_le_one (x σ2 : ℝ) (hσ : 0 ≤ σ2) :
    ‖cexp (-((x : ℂ) ^ 2 * σ2) / 2)‖ ≤ 1 := by
  have : -((x : ℂ) ^ 2 * σ2) / 2 = ((-(x ^ 2 * σ2) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal]
  exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])

/-- One factor: `‖φ_μ(s) - e^{-s²σ²/2}‖ ≤ 4|s|³ M + (s²σ²/2)²` when `s²σ²/2 ≤ 1`. -/
theorem factor_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h1 : Integrable (fun x : ℝ ↦ x) μ) (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ)
    (h3 : Integrable (fun x : ℝ ↦ |x| ^ 3) μ) (h0 : ∫ x, x ∂μ = 0) {σ2 M : ℝ}
    (hv : ∫ x, x ^ 2 ∂μ = σ2) (hM : ∫ x, |x| ^ 3 ∂μ ≤ M) (hσ : 0 ≤ σ2) (s : ℝ)
    (hs : s ^ 2 * σ2 / 2 ≤ 1) :
    ‖charFun μ s - cexp (-((s : ℂ) ^ 2 * σ2) / 2)‖ ≤ 4 * |s| ^ 3 * M + (s ^ 2 * σ2 / 2) ^ 2 := by
  have hA := charFun_taylor3 μ h1 h2 h3 h0 hv s
  have hz : ‖(-((s : ℂ) ^ 2 * σ2) / 2)‖ ≤ 1 := by
    have : -((s : ℂ) ^ 2 * σ2) / 2 = ((-(s ^ 2 * σ2) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg s]
  have hB := Complex.norm_exp_sub_one_sub_id_le hz
  have hz2 : ‖(-((s : ℂ) ^ 2 * σ2) / 2)‖ = s ^ 2 * σ2 / 2 := by
    have : -((s : ℂ) ^ 2 * σ2) / 2 = ((-(s ^ 2 * σ2) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by nlinarith [sq_nonneg s])]
    ring
  rw [hz2] at hB
  have e : charFun μ s - cexp (-((s : ℂ) ^ 2 * σ2) / 2) =
      (charFun μ s - (1 - (s : ℂ) ^ 2 * σ2 / 2)) -
        (cexp (-((s : ℂ) ^ 2 * σ2) / 2) - 1 - (-((s : ℂ) ^ 2 * σ2) / 2)) := by ring
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add (hA.trans ?_) hB)
  exact mul_le_mul_of_nonneg_left hM (by positivity)

/-- **The weighted central limit theorem for errors with different laws** (Lyapunov form). -/
theorem weighted_clt_lyapunov {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (e : (n : ℕ) → Ω → ι n → ℝ) (a : (n : ℕ) → ι n → ℝ)
    (hmeas : ∀ n i, AEMeasurable (fun ω ↦ e n ω i) (P n))
    (hind : ∀ n, iIndepFun (fun i ω ↦ e n ω i) (P n)) {σ2 M : ℝ} (hσ : 0 ≤ σ2)
    (h1 : ∀ n i, Integrable (fun x : ℝ ↦ x) ((P n).map (fun ω ↦ e n ω i)))
    (h2 : ∀ n i, Integrable (fun x : ℝ ↦ x ^ 2) ((P n).map (fun ω ↦ e n ω i)))
    (h3 : ∀ n i, Integrable (fun x : ℝ ↦ |x| ^ 3) ((P n).map (fun ω ↦ e n ω i)))
    (h0 : ∀ n i, ∫ x, x ∂((P n).map (fun ω ↦ e n ω i)) = 0)
    (hv : ∀ n i, ∫ x, x ^ 2 ∂((P n).map (fun ω ↦ e n ω i)) = σ2)
    (hM : ∀ n i, ∫ x, |x| ^ 3 ∂((P n).map (fun ω ↦ e n ω i)) ≤ M)
    (v : NNReal) (hsq : Tendsto (fun n ↦ ∑ i, (a n i) ^ 2) atTop (𝓝 (v : ℝ)))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, |a n i| ≤ ε)
    (w : NNReal) (hw : (w : ℝ) = σ2 * v) {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 w) P') :
    TendstoInDistribution (fun n ω ↦ ∑ i, a n i * e n ω i) atTop Y P P' := by
  have hmeasS : ∀ n, AEMeasurable (fun ω ↦ ∑ i, a n i * e n ω i) (P n) := fun n ↦
    Finset.aemeasurable_fun_sum _ (fun i _ ↦ (hmeas n i).const_mul _)
  refine TendstoInDistribution.of_tendsto_charFun hmeasS hY.aemeasurable (fun t ↦ ?_)
  rw [hY.map_eq, charFun_gaussianReal]
  have hcf : ∀ n, charFun ((P n).map (fun ω ↦ ∑ i, a n i * e n ω i)) t
      = ∏ i, charFun ((P n).map (fun ω ↦ e n ω i)) (a n i * t) := by
    intro n
    have hind' : iIndepFun (fun i ω ↦ a n i * e n ω i) (P n) :=
      (hind n).comp (fun i x ↦ a n i * x) (fun i ↦ measurable_const.mul measurable_id)
    rw [hind'.charFun_map_fun_sum_eq_prod (fun i ↦ (hmeas n i).const_mul _), Finset.prod_apply]
    refine Finset.prod_congr rfl (fun i _ ↦ ?_)
    rw [charFun_map_mul_comp (hmeas n i)]
  simp_rw [hcf]
  set M' : ℝ := max M 0 with hM'def
  have hM' : ∀ n i, ∫ x, |x| ^ 3 ∂((P n).map (fun ω ↦ e n ω i)) ≤ M' :=
    fun n i ↦ (hM n i).trans (le_max_left _ _)
  have hM'0 : 0 ≤ M' := le_max_right _ _
  -- the Gaussian products
  have hG : Tendsto (fun n ↦ ∏ i, cexp (-(((a n i * t : ℝ) : ℂ) ^ 2 * σ2) / 2)) atTop
      (𝓝 (cexp (-((t : ℂ) ^ 2 * ((σ2 * v : ℝ) : ℂ)) / 2))) := by
    have heq : ∀ n, ∏ i, cexp (-(((a n i * t : ℝ) : ℂ) ^ 2 * σ2) / 2)
        = cexp (-((t : ℂ) ^ 2 * ((σ2 * ∑ i, (a n i) ^ 2 : ℝ) : ℂ)) / 2) := by
      intro n
      rw [← Complex.exp_sum]
      congr 1
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      ring
    simp_rw [heq]
    have hc : Continuous (fun x : ℝ ↦ cexp (-((t : ℂ) ^ 2 * ((σ2 * x : ℝ) : ℂ)) / 2)) := by
      fun_prop
    have := (hc.tendsto (v : ℝ)).comp hsq
    simpa [Function.comp_def] using this
  have hD : Tendsto (fun n ↦ ∏ i, charFun ((P n).map (fun ω ↦ e n ω i)) (a n i * t) -
      ∏ i, cexp (-(((a n i * t : ℝ) : ℂ) ^ 2 * σ2) / 2)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set K : ℝ := 4 * |t| ^ 3 * M' + t ^ 4 * σ2 ^ 2 / 4 + 1 with hK
    have hK0 : 0 < K := by positivity
    set η : ℝ := min 1 (min (ε / (2 * K * ((v : ℝ) + 1))) (1 / (t ^ 2 * σ2 + 1))) with hη
    have hv0 : (0 : ℝ) ≤ v := v.2
    have hη0 : 0 < η := lt_min one_pos (lt_min (by positivity) (by positivity))
    have hη1 : η ≤ 1 := min_le_left _ _
    have hη2 : η ≤ ε / (2 * K * ((v : ℝ) + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    have hη3 : η ≤ 1 / (t ^ 2 * σ2 + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have hsum : ∀ᶠ n in atTop, ∑ i, (a n i) ^ 2 < (v : ℝ) + 1 :=
      hsq.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hmax η hη0, hsum] with n hn hs
    rw [dist_zero_right]
    have hfac : ∀ i, ‖charFun ((P n).map (fun ω ↦ e n ω i)) (a n i * t) -
        cexp (-(((a n i * t : ℝ) : ℂ) ^ 2 * σ2) / 2)‖ ≤ (a n i) ^ 2 * (η * K) := by
      intro i
      have hai := hn i
      have ha2 : (a n i) ^ 2 ≤ η := by
        have : (a n i) ^ 2 = |a n i| ^ 2 := (sq_abs _).symm
        rw [this]; nlinarith [abs_nonneg (a n i)]
      have hts : 0 ≤ t ^ 2 * σ2 := by positivity
      have hsmall : (a n i * t) ^ 2 * σ2 / 2 ≤ 1 := by
        have h1' : (a n i) ^ 2 * (t ^ 2 * σ2 + 1) ≤ 1 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < t ^ 2 * σ2 + 1)).1 (ha2.trans hη3)
          linarith
        nlinarith [sq_nonneg (a n i)]
      have hb := factor_bound ((P n).map (fun ω ↦ e n ω i)) (h1 n i) (h2 n i) (h3 n i) (h0 n i)
        (hv n i) (hM' n i) hσ (a n i * t) hsmall
      refine hb.trans ?_
      have e1 : |a n i * t| ^ 3 = |a n i| ^ 3 * |t| ^ 3 := by rw [abs_mul, mul_pow]
      have e2 : ((a n i * t) ^ 2 * σ2 / 2) ^ 2 = (a n i) ^ 4 * (t ^ 4 * σ2 ^ 2 / 4) := by ring
      rw [e1, e2]
      have ha3 : |a n i| ^ 3 ≤ (a n i) ^ 2 * η := by
        have : |a n i| ^ 3 = (a n i) ^ 2 * |a n i| := by
          rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq_abs]
        rw [this]; exact mul_le_mul_of_nonneg_left hai (sq_nonneg _)
      have ha4 : (a n i) ^ 4 ≤ (a n i) ^ 2 * η := by
        have : (a n i) ^ 4 = (a n i) ^ 2 * (a n i) ^ 2 := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left ha2 (sq_nonneg _)
      have hc1 : 0 ≤ |t| ^ 3 * M' := by positivity
      have hc2 : 0 ≤ t ^ 4 * σ2 ^ 2 / 4 := by positivity
      have q1 : 4 * (|a n i| ^ 3 * |t| ^ 3) * M' ≤ (a n i) ^ 2 * η * (4 * |t| ^ 3 * M') := by
        have := mul_le_mul_of_nonneg_right ha3 hc1
        nlinarith
      have q2 : (a n i) ^ 4 * (t ^ 4 * σ2 ^ 2 / 4) ≤ (a n i) ^ 2 * η * (t ^ 4 * σ2 ^ 2 / 4) :=
        mul_le_mul_of_nonneg_right ha4 hc2
      have q3 : (a n i) ^ 2 * η * (4 * |t| ^ 3 * M') + (a n i) ^ 2 * η * (t ^ 4 * σ2 ^ 2 / 4) ≤
          (a n i) ^ 2 * (η * K) := by
        have : 0 ≤ (a n i) ^ 2 * η := by positivity
        rw [hK]; nlinarith
      linarith
    calc ‖∏ i, charFun ((P n).map (fun ω ↦ e n ω i)) (a n i * t) -
          ∏ i, cexp (-(((a n i * t : ℝ) : ℂ) ^ 2 * σ2) / 2)‖
        ≤ ∑ i, ‖charFun ((P n).map (fun ω ↦ e n ω i)) (a n i * t) -
          cexp (-(((a n i * t : ℝ) : ℂ) ^ 2 * σ2) / 2)‖ :=
          ResidualProcesses.NonGaussianCLT.norm_prod_sub_prod_le _ _ _
            (fun i _ ↦ norm_charFun_le_one _) (fun i _ ↦ norm_cexp_neg_le_one _ σ2 hσ)
      _ ≤ ∑ i, (a n i) ^ 2 * (η * K) := Finset.sum_le_sum fun i _ ↦ hfac i
      _ = (η * K) * ∑ i, (a n i) ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ (η * K) * ((v : ℝ) + 1) := mul_le_mul_of_nonneg_left hs.le (by positivity)
      _ < ε := by
          have h1' : η * K * ((v : ℝ) + 1) ≤ ε / 2 := by
            have := mul_le_mul_of_nonneg_right hη2 (by positivity : (0 : ℝ) ≤ K * ((v : ℝ) + 1))
            have e : ε / (2 * K * ((v : ℝ) + 1)) * (K * ((v : ℝ) + 1)) = ε / 2 := by
              field_simp
            nlinarith
          linarith
  have := hD.add hG
  simp only [sub_add_cancel, zero_add] at this
  convert this using 2
  rw [hw]
  push_cast
  ring_nf

end Lyapunov
end PN
