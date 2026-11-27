import ResidualProcesses.NonGaussianCLT

/-! # Weighted CLT with finitely many non-Gaussian error laws

Extension of `NonGaussianCLT` to independent errors whose laws are drawn from a finite family
(e.g. random effects with law `ν` and observation noise with law `μ` in a linear mixed model):
coordinate `i` of `e n` has law `μ (lab n i)`, `lab n i ∈ G` with `G` finite. -/

open MeasureTheory ProbabilityTheory Complex Filter
open scoped Real Topology

namespace ResidualProcesses
namespace NonGaussianCLT

/-- Products of characteristic functions of finitely many centred unit-variance laws along a
uniformly negligible weight array with `∑ i, (a n i)^2 → q` converge to the characteristic
function of `N(0, q)`. -/
theorem tendsto_prod_charFun_finite_laws {G : Type*} [Finite G] {μ : G → Measure ℝ}
    [∀ g, IsProbabilityMeasure (μ g)]
    (h0 : ∀ g, ∫ x, x ∂(μ g) = 0) (h1 : ∀ g, ∫ x, x ^ 2 ∂(μ g) = 1)
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (lab : (n : ℕ) → ι n → G)
    (a : (n : ℕ) → ι n → ℝ) (q : ℝ)
    (hsq : Tendsto (fun n ↦ ∑ i, (a n i) ^ 2) atTop (𝓝 q))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, |a n i| ≤ ε) (t : ℝ) :
    Tendsto (fun n ↦ ∏ i, charFun (μ (lab n i)) (a n i * t)) atTop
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
  have hD : Tendsto (fun n ↦ ∏ i, charFun (μ (lab n i)) (a n i * t)
      - ∏ i, cexp (-((a n i * t : ℝ) : ℂ) ^ 2 / 2)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set η : ℝ := ε / (2 * (t ^ 2 + 1) * (|q| + 1)) with hη
    have hηpos : 0 < η := by positivity
    have hev : ∀ᶠ s : ℝ in 𝓝 0, ∀ g, ‖charFun (μ g) s - cexp (-(s : ℂ) ^ 2 / 2)‖
        ≤ η * ‖s ^ 2‖ :=
      Filter.eventually_all.2 (fun g ↦ (charFun_sub_exp_isLittleO (h0 g) (h1 g)).def hηpos)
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
    calc ‖∏ i, charFun (μ (lab n i)) (a n i * t)
          - ∏ i, cexp (-((a n i * t : ℝ) : ℂ) ^ 2 / 2)‖
        ≤ ∑ i, ‖charFun (μ (lab n i)) (a n i * t)
            - cexp (-((a n i * t : ℝ) : ℂ) ^ 2 / 2)‖ :=
          norm_prod_sub_prod_le _ _ _ (fun i _ ↦ norm_charFun_le_one _)
            (fun i _ ↦ norm_cexp_neg_sq_le_one _)
      _ ≤ ∑ i, η * ‖(a n i * t) ^ 2‖ := by
          gcongr with i
          exact hball (by simpa [Real.dist_eq] using hn i) (lab n i)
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

/-- **Weighted CLT with finitely many centred unit-variance error laws.** Coordinates of
`e n` independent under `P n`, coordinate `i` with law `μ (lab n i)` (`G` finite, every
`μ g` centred with unit second moment); weights with `∑ a² → v`, `max |a| → 0`. Then
`∑ i, a n i * e n ω i ⇝ N(0, v)`. -/
theorem tendstoInDistribution_weighted_sum_finite_laws
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (e : (n : ℕ) → Ω → ι n → ℝ)
    {G : Type*} [Finite G] (μ : G → Measure ℝ) [∀ g, IsProbabilityMeasure (μ g)]
    (lab : (n : ℕ) → ι n → G) (a : (n : ℕ) → ι n → ℝ) (v : NNReal)
    (hmeas : ∀ n i, AEMeasurable (fun ω ↦ e n ω i) (P n))
    (hind : ∀ n, iIndepFun (fun i ω ↦ e n ω i) (P n))
    (hlaw : ∀ n i, (P n).map (fun ω ↦ e n ω i) = μ (lab n i))
    (h0 : ∀ g, ∫ x, x ∂(μ g) = 0) (h1 : ∀ g, ∫ x, x ^ 2 ∂(μ g) = 1)
    (hsq : Tendsto (fun n ↦ ∑ i, (a n i) ^ 2) atTop (𝓝 (v : ℝ)))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, |a n i| ≤ ε)
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 v) P') :
    TendstoInDistribution (fun n ω ↦ ∑ i, a n i * e n ω i) atTop Y P P' := by
  have hmeasS : ∀ n, AEMeasurable (fun ω ↦ ∑ i, a n i * e n ω i) (P n) := fun n ↦
    Finset.aemeasurable_fun_sum _ (fun i _ ↦ (hmeas n i).const_mul _)
  refine TendstoInDistribution.of_tendsto_charFun hmeasS hY.aemeasurable (fun t ↦ ?_)
  rw [hY.map_eq, charFun_gaussianReal]
  have hcf : ∀ n, charFun ((P n).map (fun ω ↦ ∑ i, a n i * e n ω i)) t
      = ∏ i, charFun (μ (lab n i)) (a n i * t) := by
    intro n
    have hind' : iIndepFun (fun i ω ↦ a n i * e n ω i) (P n) :=
      (hind n).comp (fun i x ↦ a n i * x) (fun i ↦ measurable_const.mul measurable_id)
    rw [hind'.charFun_map_fun_sum_eq_prod (fun i ↦ (hmeas n i).const_mul _), Finset.prod_apply]
    refine Finset.prod_congr rfl (fun i _ ↦ ?_)
    rw [charFun_map_mul_comp (hmeas n i), hlaw n i]
  simp_rw [hcf]
  convert tendsto_prod_charFun_finite_laws h0 h1 lab a (v : ℝ) hsq hmax t using 2
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  ring

/-- **Weighted CLT with finitely many error laws of different variances.** As
`tendstoInDistribution_weighted_sum_finite_laws`, but law `μ g` has mean `0` and second moment
`σ g ^ 2` with `σ g ≠ 0`; if `∑ i, (a n i)^2 * σ (lab n i)^2 → v` and `max |a| → 0`, then
`∑ i, a n i * e n ω i ⇝ N(0, v)`. (Linear mixed models: random effects with law `ν`,
variance `τ²`, and noise with law `μ`, variance `σ²`.) -/
theorem tendstoInDistribution_weighted_sum_finite_laws_of_variance
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (e : (n : ℕ) → Ω → ι n → ℝ)
    {G : Type*} [Finite G] (μ : G → Measure ℝ) [∀ g, IsProbabilityMeasure (μ g)]
    (σ : G → ℝ) (hσ : ∀ g, σ g ≠ 0)
    (lab : (n : ℕ) → ι n → G) (a : (n : ℕ) → ι n → ℝ) (v : NNReal)
    (hmeas : ∀ n i, AEMeasurable (fun ω ↦ e n ω i) (P n))
    (hind : ∀ n, iIndepFun (fun i ω ↦ e n ω i) (P n))
    (hlaw : ∀ n i, (P n).map (fun ω ↦ e n ω i) = μ (lab n i))
    (h0 : ∀ g, ∫ x, x ∂(μ g) = 0) (h2 : ∀ g, ∫ x, x ^ 2 ∂(μ g) = σ g ^ 2)
    (hsq : Tendsto (fun n ↦ ∑ i, (a n i) ^ 2 * σ (lab n i) ^ 2) atTop (𝓝 (v : ℝ)))
    (hmax : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, |a n i| ≤ ε)
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 v) P') :
    TendstoInDistribution (fun n ω ↦ ∑ i, a n i * e n ω i) atTop Y P P' := by
  cases nonempty_fintype G
  have hdm : ∀ g, Measurable (fun x : ℝ ↦ x / σ g) := fun g ↦ measurable_id.div_const (σ g)
  have hmom : ∀ g, (∫ x, x ∂((μ g).map (· / σ g))) = 0 ∧
      (∫ x, x ^ 2 ∂((μ g).map (· / σ g))) = 1 :=
    fun g ↦ integral_map_div_moments (hσ g) (h0 g) (h2 g)
  -- a uniform bound for the scales
  set M : ℝ := ∑ g, |σ g| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun g _ ↦ abs_nonneg _)
  have hσM : ∀ g, |σ g| ≤ M := fun g ↦
    Finset.single_le_sum (f := fun g ↦ |σ g|) (fun g _ ↦ abs_nonneg _) (Finset.mem_univ g)
  have key := tendstoInDistribution_weighted_sum_finite_laws P
    (fun n ω i ↦ e n ω i / σ (lab n i)) (fun g ↦ (μ g).map (· / σ g)) lab
    (fun n i ↦ σ (lab n i) * a n i) v
    (fun n i ↦ (hmeas n i).div_const _)
    (fun n ↦ (hind n).comp (fun i x ↦ x / σ (lab n i)) (fun i ↦ hdm _))
    (fun n i ↦ by
      rw [← hlaw n i, AEMeasurable.map_map_of_aemeasurable (hdm _).aemeasurable (hmeas n i)]
      rfl)
    (fun g ↦ (hmom g).1) (fun g ↦ (hmom g).2)
    (by
      have heq : (fun n ↦ ∑ i, (σ (lab n i) * a n i) ^ 2)
          = fun n ↦ ∑ i, (a n i) ^ 2 * σ (lab n i) ^ 2 := by
        funext n
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        ring
      rw [heq]
      exact hsq)
    (by
      intro ε hε
      filter_upwards [hmax (ε / (M + 1)) (by positivity)] with n hn i
      rw [abs_mul]
      calc |σ (lab n i)| * |a n i| ≤ (M + 1) * (ε / (M + 1)) := by
            gcongr
            · linarith [hσM (lab n i)]
            · exact hn i
        _ = ε := by field_simp)
    hY
  have hfun : (fun n ω ↦ ∑ i, a n i * e n ω i)
      = fun n ω ↦ ∑ i, (σ (lab n i) * a n i) * (e n ω i / σ (lab n i)) := by
    funext n ω
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    have := hσ (lab n i)
    field_simp
  rw [hfun]
  exact key

end NonGaussianCLT
end ResidualProcesses
