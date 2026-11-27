import Mathlib.Probability.CentralLimitTheorem
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction

/-! # Weighted central limit theorems for non-Gaussian errors

Generic probability lemmas for triangular arrays of weighted sums of i.i.d. non-Gaussian errors
(the errors need only a centred law with finite variance).

* `tendstoInDistribution_weighted_sum`: independent coordinates with common law `μ`,
  `∫ x dμ = 0`, `∫ x² dμ = 1`, deterministic weights with `∑ a² → 1` and `max |a| → 0`;
  then `∑ a_i e_i ⇝ N(0,1)`.
* `tendstoInDistribution_weighted_sum_gaussianReal`: the same with `∑ a² → v`, limit `N(0,v)`.
* `tendstoInDistribution_weighted_sum_of_variance`, `tendstoInDistribution_weighted_sum_div`:
  errors of variance `σ² ≠ 0` (limit `N(0, σ² v)`, resp. `(∑ a_i e_i)/σ ⇝ N(0,1)`).
* `tendstoInDistribution_weighted_sum_inner` (and `_of_norm`, `_euclidean`): multivariate
  (Cramér–Wold) versions with vector weights in a finite-dimensional inner product space,
  resp. coordinate weight arrays in `EuclideanSpace ℝ K`.

Route: characteristic function of the sum is `∏ charFun μ (a_i t)` (independence);
`|∏ z_i − ∏ w_i| ≤ ∑ |z_i − w_i|` on the unit disc; `charFun μ s = exp(−s²/2) + o(s²)`
(`taylor_charFun_two`); Lévy continuity (`TendstoInDistribution.of_tendsto_charFun`).
The triangular laws `P n` may vary with `n`.
-/

open MeasureTheory ProbabilityTheory Complex Filter
open scoped Real Topology

namespace ResidualProcesses
namespace NonGaussianCLT

/-- Telescoping bound for products of complex numbers in the closed unit disc. -/
theorem norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (z w : ι → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) (hw : ∀ i ∈ s, ‖w i‖ ≤ 1) :
    ‖∏ i ∈ s, z i - ∏ i ∈ s, w i‖ ≤ ∑ i ∈ s, ‖z i - w i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hz' : ∀ i ∈ s, ‖z i‖ ≤ 1 := fun i hi ↦ hz i (Finset.mem_insert_of_mem hi)
    have hw' : ∀ i ∈ s, ‖w i‖ ≤ 1 := fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)
    have hza : ‖z a‖ ≤ 1 := hz a (Finset.mem_insert_self a s)
    have hW : ‖∏ i ∈ s, w i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _) hw'
    have key : z a * ∏ i ∈ s, z i - w a * ∏ i ∈ s, w i
        = z a * (∏ i ∈ s, z i - ∏ i ∈ s, w i) + (z a - w a) * ∏ i ∈ s, w i := by ring
    rw [key]
    have h1 := ih hz' hw'
    calc ‖z a * (∏ i ∈ s, z i - ∏ i ∈ s, w i) + (z a - w a) * ∏ i ∈ s, w i‖
        ≤ ‖z a * (∏ i ∈ s, z i - ∏ i ∈ s, w i)‖ + ‖(z a - w a) * ∏ i ∈ s, w i‖ :=
          norm_add_le _ _
      _ = ‖z a‖ * ‖∏ i ∈ s, z i - ∏ i ∈ s, w i‖ + ‖z a - w a‖ * ‖∏ i ∈ s, w i‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ 1 * (∑ i ∈ s, ‖z i - w i‖) + ‖z a - w a‖ * 1 := by
          gcongr
      _ = ‖z a - w a‖ + ∑ i ∈ s, ‖z i - w i‖ := by ring

theorem norm_cexp_neg_sq_le_one (x : ℝ) : ‖cexp (-(x : ℂ) ^ 2 / 2)‖ ≤ 1 := by
  have : (-(x : ℂ) ^ 2 / 2) = ((-x ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal]
  exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])

/-- Second-order expansion: `charFun μ s − exp(−s²/2) = o(s²)` for a centred law
with unit second moment. -/
theorem charFun_sub_exp_isLittleO {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : ∫ x, x ∂μ = 0) (h1 : ∫ x, x ^ 2 ∂μ = 1) :
    (fun s : ℝ ↦ charFun μ s - cexp (-(s : ℂ) ^ 2 / 2)) =o[𝓝 0] fun s ↦ s ^ 2 := by
  have hT := taylor_charFun_two (P := μ) (X := id) aemeasurable_id (by simpa using h0)
    (by simpa using h1)
  simp only [Measure.map_id] at hT
  have hE : (fun s : ℝ ↦ cexp (-(s : ℂ) ^ 2 / 2) - (1 - (s : ℂ) ^ 2 / 2)) =o[𝓝 0]
      fun s ↦ s ^ 2 := by
    have hO : (fun s : ℝ ↦ cexp (-(s : ℂ) ^ 2 / 2) - (1 - (s : ℂ) ^ 2 / 2)) =O[𝓝 0]
        fun s ↦ s ^ 4 := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      have hball : ∀ᶠ s : ℝ in 𝓝 0, |s| < 1 := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with s hs
        simpa [Real.dist_eq] using hs
      filter_upwards [hball] with s hs
      have hs2 : s ^ 2 ≤ 1 := by nlinarith [abs_nonneg s, sq_abs s]
      have hx : ‖(-(s : ℂ) ^ 2 / 2)‖ ≤ 1 := by
        rw [norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        simp only [Complex.norm_ofNat]
        linarith
      have := Complex.norm_exp_sub_one_sub_id_le hx
      have heq : cexp (-(s : ℂ) ^ 2 / 2) - (1 - (s : ℂ) ^ 2 / 2)
          = cexp (-(s : ℂ) ^ 2 / 2) - 1 - (-(s : ℂ) ^ 2 / 2) := by ring
      rw [heq]
      refine this.trans ?_
      rw [norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp only [Complex.norm_ofNat, one_mul, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ s ^ 4)]
      nlinarith [sq_nonneg (s ^ 2)]
    exact hO.trans_isLittleO (Asymptotics.isLittleO_pow_pow (by norm_num))
  have := hT.sub hE
  refine this.congr_left (fun s ↦ ?_)
  ring

/-- Products of characteristic functions along a uniformly negligible weight array with
`∑ i, (a n i)^2 → q` converge to the characteristic function of `N(0, q)`. -/
theorem tendsto_prod_charFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : ∫ x, x ∂μ = 0) (h1 : ∫ x, x ^ 2 ∂μ = 1)
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (a : (n : ℕ) → ι n → ℝ) (q : ℝ)
    (hsq : Tendsto (fun n ↦ ∑ i, (a n i) ^ 2) atTop (𝓝 q))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, |a n i| ≤ ε) (t : ℝ) :
    Tendsto (fun n ↦ ∏ i, charFun μ (a n i * t)) atTop
      (𝓝 (cexp (-((t : ℂ) ^ 2 * (q : ℂ)) / 2))) := by
  have hG : Tendsto (fun n ↦ ∏ i, cexp (-((a n i * t : ℝ) : ℂ) ^ 2 / 2)) atTop
      (𝓝 (cexp (-((t : ℂ) ^ 2 * (q : ℂ)) / 2))) := by
    have heq : ∀ n, ∏ i, cexp (-((a n i * t : ℝ) : ℂ) ^ 2 / 2)
        = cexp (-((t : ℂ) ^ 2 * ((∑ i, (a n i) ^ 2 : ℝ) : ℂ)) / 2) := by
      intro n
      rw [← Complex.exp_sum]
      congr 1
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      ring
    simp_rw [heq]
    have hc : Continuous (fun x : ℝ ↦ cexp (-((t : ℂ) ^ 2 * (x : ℂ)) / 2)) := by fun_prop
    have := (hc.tendsto q).comp hsq
    simpa [Function.comp_def] using this
  have hD : Tendsto (fun n ↦ ∏ i, charFun μ (a n i * t)
      - ∏ i, cexp (-((a n i * t : ℝ) : ℂ) ^ 2 / 2)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set η : ℝ := ε / (2 * (t ^ 2 + 1) * (|q| + 1)) with hη
    have hηpos : 0 < η := by positivity
    have hev := (charFun_sub_exp_isLittleO h0 h1).def hηpos
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hsmall : ∀ᶠ n in atTop, ∀ i, |a n i * t| < δ := by
      filter_upwards [hmax (δ / (|t| + 1)) (by positivity)] with n hn i
      rw [abs_mul]
      have ht : 0 ≤ |t| := abs_nonneg t
      calc |a n i| * |t| ≤ δ / (|t| + 1) * |t| := by gcongr; exact hn i
        _ < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
    have hsum : ∀ᶠ n in atTop, ∑ i, (a n i) ^ 2 < |q| + 1 :=
      hsq.eventually (gt_mem_nhds (by linarith [le_abs_self q]))
    filter_upwards [hsmall, hsum] with n hn hs
    rw [dist_zero_right]
    calc ‖∏ i, charFun μ (a n i * t) - ∏ i, cexp (-((a n i * t : ℝ) : ℂ) ^ 2 / 2)‖
        ≤ ∑ i, ‖charFun μ (a n i * t) - cexp (-((a n i * t : ℝ) : ℂ) ^ 2 / 2)‖ :=
          norm_prod_sub_prod_le _ _ _ (fun i _ ↦ norm_charFun_le_one _)
            (fun i _ ↦ norm_cexp_neg_sq_le_one _)
      _ ≤ ∑ i, η * ‖(a n i * t) ^ 2‖ := by
          gcongr with i
          exact hball (by simpa [Real.dist_eq] using hn i)
      _ = η * t ^ 2 * ∑ i, (a n i) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          ring
      _ ≤ η * t ^ 2 * (|q| + 1) := by gcongr
      _ < ε := by
          rw [hη, div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          have hA : 0 < ε * (|q| + 1) := by positivity
          nlinarith [mul_pos hA (by positivity : (0 : ℝ) < t ^ 2 + 2)]
  have := hD.add hG
  simpa using this

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}

/-- **Weighted (triangular-array) central limit theorem, general limit variance.**
For each `n` the coordinates of the error vector `e n` are independent under `P n` with common
law `μ` (centred, unit second moment); the deterministic weights satisfy
`∑ i, (a n i)^2 → v` and `max_i |a n i| → 0`. Then `∑ i, a n i * e n ω i ⇝ N(0, v)`. -/
theorem tendstoInDistribution_weighted_sum_gaussianReal
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (e : (n : ℕ) → Ω → ι n → ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : (n : ℕ) → ι n → ℝ) (v : NNReal)
    (hmeas : ∀ n i, AEMeasurable (fun ω ↦ e n ω i) (P n))
    (hind : ∀ n, iIndepFun (fun i ω ↦ e n ω i) (P n))
    (hlaw : ∀ n i, (P n).map (fun ω ↦ e n ω i) = μ)
    (h0 : ∫ x, x ∂μ = 0) (h1 : ∫ x, x ^ 2 ∂μ = 1)
    (hsq : Tendsto (fun n ↦ ∑ i, (a n i) ^ 2) atTop (𝓝 (v : ℝ)))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, |a n i| ≤ ε)
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 v) P') :
    TendstoInDistribution (fun n ω ↦ ∑ i, a n i * e n ω i) atTop Y P P' := by
  have hmeasS : ∀ n, AEMeasurable (fun ω ↦ ∑ i, a n i * e n ω i) (P n) := fun n ↦
    Finset.aemeasurable_fun_sum _ (fun i _ ↦ (hmeas n i).const_mul _)
  refine TendstoInDistribution.of_tendsto_charFun hmeasS hY.aemeasurable (fun t ↦ ?_)
  rw [hY.map_eq, charFun_gaussianReal]
  have hcf : ∀ n, charFun ((P n).map (fun ω ↦ ∑ i, a n i * e n ω i)) t
      = ∏ i, charFun μ (a n i * t) := by
    intro n
    have hind' : iIndepFun (fun i ω ↦ a n i * e n ω i) (P n) :=
      (hind n).comp (fun i x ↦ a n i * x) (fun i ↦ measurable_const.mul measurable_id)
    rw [hind'.charFun_map_fun_sum_eq_prod (fun i ↦ (hmeas n i).const_mul _), Finset.prod_apply]
    refine Finset.prod_congr rfl (fun i _ ↦ ?_)
    rw [charFun_map_mul_comp (hmeas n i), hlaw n i]
  simp_rw [hcf]
  convert tendsto_prod_charFun h0 h1 a (v : ℝ) hsq hmax t using 2
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  ring

/-- **Weighted (triangular-array) central limit theorem for i.i.d. non-Gaussian errors.**
Coordinates of `e n` independent under `P n` with common law `μ`, `∫ x dμ = 0`,
`∫ x² dμ = 1`; weights with `∑ i, (a n i)^2 → 1` and `max_i |a n i| → 0`.
Then `∑ i, a n i * e n ω i ⇝ N(0,1)`. -/
theorem tendstoInDistribution_weighted_sum
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (e : (n : ℕ) → Ω → ι n → ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : (n : ℕ) → ι n → ℝ)
    (hmeas : ∀ n i, AEMeasurable (fun ω ↦ e n ω i) (P n))
    (hind : ∀ n, iIndepFun (fun i ω ↦ e n ω i) (P n))
    (hlaw : ∀ n i, (P n).map (fun ω ↦ e n ω i) = μ)
    (h0 : ∫ x, x ∂μ = 0) (h1 : ∫ x, x ^ 2 ∂μ = 1)
    (hsq : Tendsto (fun n ↦ ∑ i, (a n i) ^ 2) atTop (𝓝 1))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, |a n i| ≤ ε)
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω ↦ ∑ i, a n i * e n ω i) atTop Y P P' :=
  tendstoInDistribution_weighted_sum_gaussianReal P e μ a 1 hmeas hind hlaw h0 h1
    (by simpa using hsq) hmax hY


/-- Rescaling a centred law with second moment `σ²` by `σ` gives a centred law with unit
second moment. -/
theorem integral_map_div_moments {μ : Measure ℝ} [IsProbabilityMeasure μ] {σ : ℝ}
    (hσ : σ ≠ 0) (h0 : ∫ x, x ∂μ = 0) (h2 : ∫ x, x ^ 2 ∂μ = σ ^ 2) :
    (∫ x, x ∂(μ.map (· / σ))) = 0 ∧ (∫ x, x ^ 2 ∂(μ.map (· / σ))) = 1 := by
  have hm : AEMeasurable (fun x : ℝ ↦ x / σ) μ := (measurable_id.div_const σ).aemeasurable
  constructor
  · rw [integral_map hm (by fun_prop), integral_div, h0, zero_div]
  · rw [integral_map hm (by fun_prop)]
    simp_rw [div_pow]
    rw [integral_div, h2, div_self (pow_ne_zero 2 hσ)]

/-- **Weighted CLT for errors of variance `σ² ≠ 0`.** Same setting as
`tendstoInDistribution_weighted_sum_gaussianReal` but with `∫ x² dμ = σ²`; if
`∑ i, (a n i)^2 → v` then `∑ i, a n i * e n ω i ⇝ N(0, w)` with `w = σ² v`. -/
theorem tendstoInDistribution_weighted_sum_of_variance
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (e : (n : ℕ) → Ω → ι n → ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : (n : ℕ) → ι n → ℝ) (σ : ℝ) (hσ : σ ≠ 0) (v w : NNReal)
    (hw : (w : ℝ) = σ ^ 2 * v)
    (hmeas : ∀ n i, AEMeasurable (fun ω ↦ e n ω i) (P n))
    (hind : ∀ n, iIndepFun (fun i ω ↦ e n ω i) (P n))
    (hlaw : ∀ n i, (P n).map (fun ω ↦ e n ω i) = μ)
    (h0 : ∫ x, x ∂μ = 0) (h2 : ∫ x, x ^ 2 ∂μ = σ ^ 2)
    (hsq : Tendsto (fun n ↦ ∑ i, (a n i) ^ 2) atTop (𝓝 (v : ℝ)))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, |a n i| ≤ ε)
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 w) P') :
    TendstoInDistribution (fun n ω ↦ ∑ i, a n i * e n ω i) atTop Y P P' := by
  have hdm : Measurable (fun x : ℝ ↦ x / σ) := measurable_id.div_const σ
  obtain ⟨h0', h1'⟩ := integral_map_div_moments hσ h0 h2
  have hσ' : 0 < |σ| := abs_pos.2 hσ
  have key := tendstoInDistribution_weighted_sum_gaussianReal P (fun n ω i ↦ e n ω i / σ)
    (μ.map (· / σ)) (fun n i ↦ σ * a n i) w
    (fun n i ↦ (hmeas n i).div_const σ)
    (fun n ↦ (hind n).comp (fun i x ↦ x / σ) (fun i ↦ hdm))
    (fun n i ↦ by
      rw [← hlaw n i, AEMeasurable.map_map_of_aemeasurable hdm.aemeasurable (hmeas n i)]
      rfl)
    h0' h1'
    (by
      have heq : (fun n ↦ ∑ i, (σ * a n i) ^ 2) = fun n ↦ σ ^ 2 * ∑ i, (a n i) ^ 2 := by
        funext n
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        ring
      rw [heq, hw]
      exact hsq.const_mul _)
    (by
      intro ε hε
      filter_upwards [hmax (ε / |σ|) (div_pos hε hσ')] with n hn i
      rw [abs_mul]
      calc |σ| * |a n i| ≤ |σ| * (ε / |σ|) := by gcongr; exact hn i
        _ = ε := by field_simp)
    hY
  have hfun : (fun n ω ↦ ∑ i, a n i * e n ω i)
      = fun n ω ↦ ∑ i, (σ * a n i) * (e n ω i / σ) := by
    funext n ω
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    field_simp
  rw [hfun]
  exact key

/-- **Weighted CLT, studentised by the true error scale.** Errors with `∫ x² dμ = σ² ≠ 0`
and weights with `∑ i, (a n i)^2 → 1`, `max_i |a n i| → 0`:
`(∑ i, a n i * e n ω i) / σ ⇝ N(0,1)`. -/
theorem tendstoInDistribution_weighted_sum_div
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (e : (n : ℕ) → Ω → ι n → ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : (n : ℕ) → ι n → ℝ) (σ : ℝ) (hσ : σ ≠ 0)
    (hmeas : ∀ n i, AEMeasurable (fun ω ↦ e n ω i) (P n))
    (hind : ∀ n, iIndepFun (fun i ω ↦ e n ω i) (P n))
    (hlaw : ∀ n i, (P n).map (fun ω ↦ e n ω i) = μ)
    (h0 : ∫ x, x ∂μ = 0) (h2 : ∫ x, x ^ 2 ∂μ = σ ^ 2)
    (hsq : Tendsto (fun n ↦ ∑ i, (a n i) ^ 2) atTop (𝓝 1))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, |a n i| ≤ ε)
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 1) P') :
    TendstoInDistribution (fun n ω ↦ (∑ i, a n i * e n ω i) / σ) atTop Y P P' := by
  have hdm : Measurable (fun x : ℝ ↦ x / σ) := measurable_id.div_const σ
  obtain ⟨h0', h1'⟩ := integral_map_div_moments hσ h0 h2
  have key := tendstoInDistribution_weighted_sum_gaussianReal P (fun n ω i ↦ e n ω i / σ)
    (μ.map (· / σ)) a 1
    (fun n i ↦ (hmeas n i).div_const σ)
    (fun n ↦ (hind n).comp (fun i x ↦ x / σ) (fun i ↦ hdm))
    (fun n i ↦ by
      rw [← hlaw n i, AEMeasurable.map_map_of_aemeasurable hdm.aemeasurable (hmeas n i)]
      rfl)
    h0' h1' (by simpa using hsq) hmax hY
  have hfun : (fun n ω ↦ (∑ i, a n i * e n ω i) / σ)
      = fun n ω ↦ ∑ i, a n i * (e n ω i / σ) := by
    funext n ω
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    ring
  rw [hfun]
  exact key

/-- **Multivariate weighted CLT (Cramér–Wold form).** Vector weights `A n i` in a
finite-dimensional real inner product space `E` such that, for every direction `t`,
`∑ i, ⟪A n i, t⟫² → q t` and `max_i |⟪A n i, t⟫| → 0`. If the limit `Y` has Gaussian
projections `⟪Y, t⟫ ~ N(0, q t)` for all `t` (i.e. `Y ~ N(0, Σ)` with `q t = tᵀ Σ t`), then
`∑ i, e n ω i • A n i ⇝ Y`. -/
theorem tendstoInDistribution_weighted_sum_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (e : (n : ℕ) → Ω → ι n → ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (A : (n : ℕ) → ι n → E) (q : E → ℝ)
    (hmeas : ∀ n i, AEMeasurable (fun ω ↦ e n ω i) (P n))
    (hind : ∀ n, iIndepFun (fun i ω ↦ e n ω i) (P n))
    (hlaw : ∀ n i, (P n).map (fun ω ↦ e n ω i) = μ)
    (h0 : ∫ x, x ∂μ = 0) (h1 : ∫ x, x ^ 2 ∂μ = 1)
    (hcov : ∀ t : E, Tendsto (fun n ↦ ∑ i, (inner ℝ (A n i) t) ^ 2) atTop (𝓝 (q t)))
    (hmax : ∀ t : E, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, |inner ℝ (A n i) t| ≤ ε)
    {Y : Ω' → E} (hYm : AEMeasurable Y P')
    (hY : ∀ t : E, HasLaw (fun ω ↦ inner ℝ (Y ω) t) (gaussianReal 0 (q t).toNNReal) P') :
    TendstoInDistribution (fun n ω ↦ ∑ i, e n ω i • A n i) atTop Y P P' := by
  have hX : ∀ n, AEMeasurable (fun ω ↦ ∑ i, e n ω i • A n i) (P n) := fun n ↦
    Finset.aemeasurable_fun_sum _ (fun i _ ↦ (hmeas n i).smul_const _)
  refine TendstoInDistribution.of_tendsto_charFun hX hYm (fun t ↦ ?_)
  have hq : 0 ≤ q t :=
    ge_of_tendsto' (hcov t) (fun n ↦ Finset.sum_nonneg (fun i _ ↦ sq_nonneg _))
  have hcore := tendstoInDistribution_weighted_sum_gaussianReal P e μ
    (fun n i ↦ inner ℝ (A n i) t) (q t).toNNReal hmeas hind hlaw h0 h1
    (by rw [Real.coe_toNNReal _ hq]; exact hcov t) (hmax t) (hY t)
  have hc := hcore.tendsto_charFun 1
  rw [charFun_map_eq_charFun_map_inner_one hYm]
  refine hc.congr (fun n ↦ ?_)
  rw [charFun_map_eq_charFun_map_inner_one (hX n)]
  congr 2
  funext ω
  rw [sum_inner]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [real_inner_smul_left, mul_comm]

/-- Multivariate weighted CLT with the negligibility condition stated through norms:
`max_i ‖A n i‖ → 0`. -/
theorem tendstoInDistribution_weighted_sum_inner_of_norm
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (e : (n : ℕ) → Ω → ι n → ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (A : (n : ℕ) → ι n → E) (q : E → ℝ)
    (hmeas : ∀ n i, AEMeasurable (fun ω ↦ e n ω i) (P n))
    (hind : ∀ n, iIndepFun (fun i ω ↦ e n ω i) (P n))
    (hlaw : ∀ n i, (P n).map (fun ω ↦ e n ω i) = μ)
    (h0 : ∫ x, x ∂μ = 0) (h1 : ∫ x, x ^ 2 ∂μ = 1)
    (hcov : ∀ t : E, Tendsto (fun n ↦ ∑ i, (inner ℝ (A n i) t) ^ 2) atTop (𝓝 (q t)))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, ‖A n i‖ ≤ ε)
    {Y : Ω' → E} (hYm : AEMeasurable Y P')
    (hY : ∀ t : E, HasLaw (fun ω ↦ inner ℝ (Y ω) t) (gaussianReal 0 (q t).toNNReal) P') :
    TendstoInDistribution (fun n ω ↦ ∑ i, e n ω i • A n i) atTop Y P P' := by
  refine tendstoInDistribution_weighted_sum_inner P e μ A q hmeas hind hlaw h0 h1 hcov
    (fun t ε hε ↦ ?_) hYm hY
  filter_upwards [hmax (ε / (‖t‖ + 1)) (by positivity)] with n hn i
  have ht : 0 ≤ ‖t‖ := norm_nonneg t
  calc |inner ℝ (A n i) t| ≤ ‖A n i‖ * ‖t‖ := abs_real_inner_le_norm _ _
    _ ≤ ε / (‖t‖ + 1) * ‖t‖ := by gcongr; exact hn i
    _ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith

/-- **Multivariate weighted CLT in coordinates.** `K` finite; weight arrays `a n k i` with
empirical cross-products `∑ i, a n k i * a n l i → C k l` and `max_i |a n k i| → 0` for each
`k`. If `Y` has Gaussian projections `⟪Y, t⟫ ~ N(0, ∑ k l, t k C k l t l)`, then the vector
`(∑ i, a n k i * e n ω i)_k ⇝ Y` in `EuclideanSpace ℝ K`. -/
theorem tendstoInDistribution_weighted_sum_euclidean
    {K : Type*} [Fintype K]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (e : (n : ℕ) → Ω → ι n → ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : (n : ℕ) → K → ι n → ℝ) (C : K → K → ℝ)
    (hmeas : ∀ n i, AEMeasurable (fun ω ↦ e n ω i) (P n))
    (hind : ∀ n, iIndepFun (fun i ω ↦ e n ω i) (P n))
    (hlaw : ∀ n i, (P n).map (fun ω ↦ e n ω i) = μ)
    (h0 : ∫ x, x ∂μ = 0) (h1 : ∫ x, x ^ 2 ∂μ = 1)
    (hcov : ∀ k l, Tendsto (fun n ↦ ∑ i, a n k i * a n l i) atTop (𝓝 (C k l)))
    (hmax : ∀ k, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, |a n k i| ≤ ε)
    {Y : Ω' → EuclideanSpace ℝ K} (hYm : AEMeasurable Y P')
    (hY : ∀ t : EuclideanSpace ℝ K, HasLaw (fun ω ↦ inner ℝ (Y ω) t)
      (gaussianReal 0 (∑ k, ∑ l, t k * C k l * t l).toNNReal) P') :
    TendstoInDistribution
      (fun n ω ↦ (WithLp.toLp 2 (fun k ↦ ∑ i, a n k i * e n ω i) : EuclideanSpace ℝ K))
      atTop Y P P' := by
  set A : (n : ℕ) → ι n → EuclideanSpace ℝ K := fun n i ↦ WithLp.toLp 2 (fun k ↦ a n k i)
    with hA
  have hinner : ∀ n i (t : EuclideanSpace ℝ K), inner ℝ (A n i) t = ∑ k, a n k i * t k := by
    intro n i t
    simp [hA, PiLp.inner_apply, mul_comm]
  have hvec : (fun n ω ↦ (WithLp.toLp 2 (fun k ↦ ∑ i, a n k i * e n ω i) :
      EuclideanSpace ℝ K)) = fun n ω ↦ ∑ i, e n ω i • A n i := by
    funext n ω
    ext k
    simp [hA, mul_comm]
  rw [hvec]
  refine tendstoInDistribution_weighted_sum_inner P e μ A
    (fun t ↦ ∑ k, ∑ l, t k * C k l * t l) hmeas hind hlaw h0 h1 (fun t ↦ ?_) (fun t ε hε ↦ ?_)
    hYm hY
  · have hexp : ∀ n, ∑ i, (inner ℝ (A n i) t) ^ 2
        = ∑ k, ∑ l, t k * (∑ i, a n k i * a n l i) * t l := by
      intro n
      simp_rw [hinner, sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun l _ ↦ ?_)
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      ring
    simp_rw [hexp]
    exact tendsto_finsetSum _ (fun k _ ↦ tendsto_finsetSum _
      (fun l _ ↦ ((hcov k l).const_mul (t k)).mul_const (t l)))
  · set T : ℝ := ∑ k, |t k| with hT
    have hT0 : 0 ≤ T := Finset.sum_nonneg (fun k _ ↦ abs_nonneg _)
    have hall : ∀ᶠ n in atTop, ∀ k, ∀ i, |a n k i| ≤ ε / (T + 1) :=
      Filter.eventually_all.2 (fun k ↦ hmax k (ε / (T + 1)) (by positivity))
    filter_upwards [hall] with n hn i
    rw [hinner]
    calc |∑ k, a n k i * t k| ≤ ∑ k, |a n k i * t k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, |a n k i| * |t k| := by simp_rw [abs_mul]
      _ ≤ ∑ k, ε / (T + 1) * |t k| := by
          gcongr with k
          exact hn k i
      _ = ε / (T + 1) * T := by rw [hT, Finset.mul_sum]
      _ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith

end NonGaussianCLT
end ResidualProcesses
