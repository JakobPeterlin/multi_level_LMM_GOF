import ResidualProcesses.Algebra
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.Variance

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped BigOperators ENNReal

namespace ResidualProcesses
namespace Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def sampleMean (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ range n, X i ω) / n

noncomputable def mlVariance (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ range n, (X i ω)^2) / n - (sampleMean X n ω)^2

noncomputable def remlVariance (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ) / (n - 1) * mlVariance X n ω

omit [MeasurableSpace Ω] in
/-- The moment formula is the actual ML sum of centered squares. -/
theorem mlVariance_eq_centered (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    mlVariance X n ω = (∑ i ∈ range n, (X i ω - sampleMean X n ω)^2) / n := by
  by_cases hn : n = 0
  · simp [hn, mlVariance, sampleMean]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold mlVariance sampleMean
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum,
    sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

/-- Strong consistency follows from iid Gaussian sampling, not an estimator assumption. -/
theorem gaussian_ml_consistency [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hGaussian : HasGaussianLaw (X 0) μ)
    (hIndependent : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hIdentical : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ sampleMean X n ω) atTop (𝓝 (∫ x, X 0 x ∂μ)) ∧
      Tendsto (fun n ↦ mlVariance X n ω) atTop (𝓝 (Var[X 0; μ])) := by
  have hMean := strong_law_ae_real X hGaussian.integrable hIndependent hIdentical
  have hSqIndep : Pairwise (fun i j ↦ IndepFun (fun ω ↦ (X i ω)^2) (fun ω ↦ (X j ω)^2) μ) := by
    intro i j hij
    exact (hIndependent hij).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hSqIdent : ∀ i, IdentDistrib (fun ω ↦ (X i ω)^2) (fun ω ↦ (X 0 ω)^2) μ μ :=
    fun i ↦ (hIdentical i).comp (measurable_id.pow_const 2)
  have hSq := strong_law_ae_real (fun i ω ↦ (X i ω)^2)
    hGaussian.memLp_two.integrable_sq hSqIndep hSqIdent
  filter_upwards [hMean, hSq] with ω hm hs
  constructor
  · exact hm
  · have hlim := hs.sub (hm.pow 2)
    simpa only [mlVariance, sampleMean, variance_eq_sub hGaussian.memLp_two,
      Pi.pow_apply] using hlim

/-- REML has the same almost-sure variance limit with its own denominator. -/
theorem gaussian_reml_consistency [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hGaussian : HasGaussianLaw (X 0) μ)
    (hIndependent : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hIdentical : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ remlVariance X n ω) atTop (𝓝 (Var[X 0; μ])) := by
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n - 1)) atTop (𝓝 1) := by
    simpa only [sub_eq_add_neg] using tendsto_natCast_div_add_atTop (-1 : ℝ)
  filter_upwards [gaussian_ml_consistency X hGaussian hIndependent hIdentical] with ω hω
  simpa only [remlVariance, one_mul] using hratio.mul hω.2

/-- Consistent unconstrained estimates are eventually interior when the true
variances are strictly ordered; this justifies using the unconstrained ML/REML formulas. -/
theorem eventually_interior (vm wm : ℕ → ℝ) (v w : ℝ)
    (hv : Tendsto vm atTop (𝓝 v)) (hw : Tendsto wm atTop (𝓝 w))
    (hpos : 0 < w) (hgap : w < v) :
    ∀ᶠ n in atTop, 0 < wm n ∧ wm n < vm n := by
  have hp := (tendsto_order.1 hw).1 0 hpos
  have hg := (tendsto_order.1 (hv.sub hw)).1 0 (sub_pos.mpr hgap)
  filter_upwards [hp, hg] with n hn hgn
  exact ⟨hn, by linarith⟩

/-- The constrained ML/REML covariance map, including the boundary. -/
noncomputable def constrain (v w : ℝ) : ℝ × ℝ :=
  if w ≤ v then (v, w) else ((v+w)/2, (v+w)/2)

/-- The actual constrained estimator is consistent once its unconstrained moment
estimates have been derived from the strong law. -/
theorem constrained_consistency (vm wm : ℕ → ℝ) (v w : ℝ)
    (hv : Tendsto vm atTop (𝓝 v)) (hw : Tendsto wm atTop (𝓝 w))
    (hpos : 0 < w) (hgap : w < v) :
    Tendsto (fun n ↦ constrain (vm n) (wm n)) atTop (𝓝 (v,w)) := by
  apply (hv.prodMk_nhds hw).congr'
  filter_upwards [eventually_interior vm wm v w hv hw hpos hgap] with n hn
  simp [constrain, le_of_lt hn.2]

/-- Joint strong consistency of the constrained variance estimates under the
primitive Gaussian sampling assumptions. This is not a conditional-on-consistency theorem. -/
theorem paired_ml_covariance_consistency [IsProbabilityMeasure μ]
    (M D : ℕ → Ω → ℝ)
    (hM : HasGaussianLaw (M 0) μ) (hD : HasGaussianLaw (D 0) μ)
    (hiM : Pairwise (fun i j ↦ IndepFun (M i) (M j) μ))
    (hiD : Pairwise (fun i j ↦ IndepFun (D i) (D j) μ))
    (hdM : ∀ i, IdentDistrib (M i) (M 0) μ μ)
    (hdD : ∀ i, IdentDistrib (D i) (D 0) μ μ)
    (hpos : 0 < Var[D 0; μ]) (hgap : Var[D 0; μ] < Var[M 0; μ]) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ constrain (mlVariance M n ω) (mlVariance D n ω))
      atTop (𝓝 (Var[M 0; μ], Var[D 0; μ])) := by
  filter_upwards [gaussian_ml_consistency M hM hiM hdM,
    gaussian_ml_consistency D hD hiD hdD] with ω hm hd
  exact constrained_consistency _ _ _ _ hm.2 hd.2 hpos hgap

/-- The same result for REML, without changing its denominator to that of ML. -/
theorem paired_reml_covariance_consistency [IsProbabilityMeasure μ]
    (M D : ℕ → Ω → ℝ)
    (hM : HasGaussianLaw (M 0) μ) (hD : HasGaussianLaw (D 0) μ)
    (hiM : Pairwise (fun i j ↦ IndepFun (M i) (M j) μ))
    (hiD : Pairwise (fun i j ↦ IndepFun (D i) (D j) μ))
    (hdM : ∀ i, IdentDistrib (M i) (M 0) μ μ)
    (hdD : ∀ i, IdentDistrib (D i) (D 0) μ μ)
    (hpos : 0 < Var[D 0; μ]) (hgap : Var[D 0; μ] < Var[M 0; μ]) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ constrain (remlVariance M n ω) (remlVariance D n ω))
      atTop (𝓝 (Var[M 0; μ], Var[D 0; μ])) := by
  filter_upwards [gaussian_reml_consistency M hM hiM hdM,
    gaussian_reml_consistency D hD hiD hdD] with ω hm hd
  exact constrained_consistency _ _ _ _ hm hd hpos hgap

/-- A real probabilistic bound underlying the root-n mean-estimation rate. -/
theorem iid_mean_chebyshev [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hLp : MemLp (X 0) 2 μ)
    (hi : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (n : ℕ) (hn : n ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    μ {ω | ε ≤ |sampleMean X n ω - ∫ x, X 0 x ∂μ|} ≤
      ENNReal.ofReal (Var[X 0; μ] / ((n : ℝ) * ε^2)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hlp : ∀ i, MemLp (X i) 2 μ := fun i ↦ (hd i).memLp_iff.2 hLp
  have hsum : MemLp (∑ i ∈ range n, X i) 2 μ := memLp_finsetSum' _ (fun i _ ↦ hlp i)
  have hm : MemLp (sampleMean X n) 2 μ := by
    unfold sampleMean
    simpa only [ div_eq_mul_inv, Pi.mul_apply, Finset.sum_apply] using hsum.mul_const ((n:ℝ)⁻¹)
  have he : (∫ ω, sampleMean X n ω ∂μ) = ∫ ω, X 0 ω ∂μ := by
    unfold sampleMean
    rw [integral_div, integral_finsetSum]
    · simp only [fun i ↦ (hd i).integral_eq, sum_const, card_range, nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ hn'
    · exact fun i _ ↦ (hlp i).integrable (by norm_num)
  have hvsum : Var[∑ i ∈ range n, X i; μ] = n * Var[X 0; μ] := by
    rw [IndepFun.variance_sum (fun i _ ↦ hlp i) (fun i _ j _ hij ↦ hi hij)]
    simp only [fun i ↦ (hd i).variance_eq, sum_const, card_range, nsmul_eq_mul]
  have hv : Var[sampleMean X n; μ] = Var[X 0; μ] / n := by
    have heq : sampleMean X n = (n:ℝ)⁻¹ • (∑ i ∈ range n, X i) := by
      ext ω
      simp [sampleMean, div_eq_mul_inv, mul_comm]
    rw [heq, variance_smul, hvsum]
    field_simp
  have hc := meas_ge_le_variance_div_sq hm hε
  rw [he, hv] at hc
  simpa only [div_div] using hc

/-- Chebyshev's bound at the exact root-`n` scale, uniform in positive
sample sizes. -/
theorem iid_root_n_mean_chebyshev [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hLp : MemLp (X 0) 2 μ)
    (hi : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (n : ℕ) (hn : n ≠ 0) (A : ℝ) (hA : 0 < A) :
    μ {ω | A ≤ √(n:ℝ) * |sampleMean X n ω - ∫ x, X 0 x ∂μ|} ≤
      ENNReal.ofReal (Var[X 0; μ] / A^2) := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsqrt : 0 < √(n:ℝ) := Real.sqrt_pos.2 hnpos
  have hevent : {ω | A ≤ √(n:ℝ) * |sampleMean X n ω - ∫ x, X 0 x ∂μ|} =
      {ω | A / √(n:ℝ) ≤ |sampleMean X n ω - ∫ x, X 0 x ∂μ|} := by
    ext ω
    change (A ≤ √(n:ℝ) * |sampleMean X n ω - ∫ x, X 0 x ∂μ|) ↔
      (A / √(n:ℝ) ≤ |sampleMean X n ω - ∫ x, X 0 x ∂μ|)
    constructor
    · intro h
      apply (div_le_iff₀ hsqrt).2
      simpa only [mul_comm] using h
    · intro h
      have hh := (div_le_iff₀ hsqrt).1 h
      simpa only [mul_comm] using hh
  have hden : (n:ℝ) * (A / √(n:ℝ))^2 = A^2 := by
    rw [div_pow, Real.sq_sqrt hnpos.le]
    field_simp [hnpos.ne']
  rw [hevent]
  simpa only [hden] using
    iid_mean_chebyshev X hLp hi hd n hn (A / √(n:ℝ))
      (div_pos hA hsqrt)

/-- A Gaussian sample has a finite fourth moment, so the empirical second
moment has the ordinary root-`n` Chebyshev bound. This supplies the
variance-estimator rate ingredient from the sampling law, without assuming
an estimator rate or replacing ML/REML by a different estimator. -/
theorem gaussian_second_moment_chebyshev [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ)
    (hGaussian : HasGaussianLaw (X 0) μ)
    (hi : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (n : ℕ) (hn : n ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    μ {ω | ε ≤ |sampleMean (fun i ω ↦ (X i ω)^2) n ω -
      ∫ ω, (X 0 ω)^2 ∂μ|} ≤
      ENNReal.ofReal (Var[fun ω ↦ (X 0 ω)^2; μ] / ((n : ℝ) * ε^2)) := by
  have hfour : MemLp (X 0) 4 μ := hGaussian.memLp (by norm_num)
  have hsq : MemLp (fun ω ↦ (X 0 ω)^2) 2 μ := by
    have hdiv : (4 : ENNReal) / 2 = 2 := by
      symm
      apply (ENNReal.eq_div_iff (by norm_num : (2 : ENNReal) ≠ 0)
        (by norm_num : (2 : ENNReal) ≠ ∞)).2
      norm_num
    simpa [hdiv, Real.norm_eq_abs, Real.rpow_natCast, sq_abs] using
      (hfour.norm_rpow_div 2)
  have hiSq : Pairwise (fun i j ↦ IndepFun (fun ω ↦ (X i ω)^2)
      (fun ω ↦ (X j ω)^2) μ) := by
    intro i j hij
    exact (hi hij).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hdSq : ∀ i, IdentDistrib (fun ω ↦ (X i ω)^2)
      (fun ω ↦ (X 0 ω)^2) μ μ :=
    fun i ↦ (hd i).comp (measurable_id.pow_const 2)
  exact iid_mean_chebyshev (fun i ω ↦ (X i ω)^2) hsq hiSq hdSq n hn ε hε

/-- The same Gaussian second-moment bound, written at root-`n` scale. -/
theorem gaussian_root_n_second_moment_chebyshev [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ)
    (hGaussian : HasGaussianLaw (X 0) μ)
    (hi : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (n : ℕ) (hn : n ≠ 0) (A : ℝ) (hA : 0 < A) :
    μ {ω | A ≤ √(n:ℝ) * |sampleMean (fun i ω ↦ (X i ω)^2) n ω -
      ∫ ω, (X 0 ω)^2 ∂μ|} ≤
      ENNReal.ofReal (Var[fun ω ↦ (X 0 ω)^2; μ] / A^2) := by
  have hfour : MemLp (X 0) 4 μ := hGaussian.memLp (by norm_num)
  have hsq : MemLp (fun ω ↦ (X 0 ω)^2) 2 μ := by
    have hdiv : (4 : ENNReal) / 2 = 2 := by
      symm
      apply (ENNReal.eq_div_iff (by norm_num : (2 : ENNReal) ≠ 0)
        (by norm_num : (2 : ENNReal) ≠ ∞)).2
      norm_num
    simpa [hdiv, Real.norm_eq_abs, Real.rpow_natCast, sq_abs] using
      (hfour.norm_rpow_div 2)
  have hiSq : Pairwise (fun i j ↦ IndepFun (fun ω ↦ (X i ω)^2)
      (fun ω ↦ (X j ω)^2) μ) := by
    intro i j hij
    exact (hi hij).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hdSq : ∀ i, IdentDistrib (fun ω ↦ (X i ω)^2)
      (fun ω ↦ (X 0 ω)^2) μ μ :=
    fun i ↦ (hd i).comp (measurable_id.pow_const 2)
  exact iid_root_n_mean_chebyshev (fun i ω ↦ (X i ω)^2)
    hsq hiSq hdSq n hn A hA

/-- The exact ML variance error splits into the empirical second-moment
error and a product of sample-mean errors. Together with the two proved
Chebyshev bounds this is the algebra behind the root-`n` rate. -/
theorem mlVariance_error_identity [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hGaussian : HasGaussianLaw (X 0) μ)
    (n : ℕ) (ω : Ω) :
    mlVariance X n ω - Var[X 0; μ] =
      (sampleMean (fun i ω ↦ (X i ω)^2) n ω - ∫ x, (X 0 x)^2 ∂μ) -
      (sampleMean X n ω - ∫ x, X 0 x ∂μ) *
      (sampleMean X n ω + ∫ x, X 0 x ∂μ) := by
  rw [variance_eq_sub hGaussian.memLp_two]
  unfold mlVariance sampleMean
  simp only [Pi.pow_apply]
  ring

/-- If the sample mean and empirical second moment both have root-`n`
error below `A`, then the actual ML variance estimate has the displayed
root-`n` error bound. -/
theorem mlVariance_root_n_event_inclusion [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ) (hGaussian : HasGaussianLaw (X 0) μ)
    (n : ℕ) (hn : n ≠ 0) (A : ℝ) (hA : 0 < A) :
    let m := ∫ x, X 0 x ∂μ
    let R := A + A * (A + 2*|m|)
    {ω | R ≤ √(n:ℝ) * |mlVariance X n ω - Var[X 0; μ]|} ⊆
      {ω | A ≤ √(n:ℝ) * |sampleMean X n ω - m|} ∪
      {ω | A ≤ √(n:ℝ) * |sampleMean (fun i ω ↦ (X i ω)^2) n ω -
        ∫ x, (X 0 x)^2 ∂μ|} := by
  dsimp
  intro ω hω
  let q := √(n:ℝ)
  let m := ∫ x, X 0 x ∂μ
  let d := sampleMean X n ω - m
  let e := sampleMean (fun i ω ↦ (X i ω)^2) n ω -
    ∫ x, (X 0 x)^2 ∂μ
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hqnonneg : 0 ≤ q := Real.sqrt_nonneg _
  have hqone : 1 ≤ q := by
    have hsq : q^2 = n := Real.sq_sqrt hnpos.le
    have hnOne : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    nlinarith
  by_contra hnot
  have hnot' : ¬ (A ≤ q*|d| ∨ A ≤ q*|e|) := by
    simpa only [Set.mem_union, Set.mem_ofPred_eq, q, d, e, m] using hnot
  push Not at hnot'
  obtain ⟨hd,he⟩ := hnot'
  have hdsmall : |d| ≤ q*|d| := by
    nlinarith [abs_nonneg d]
  have hfactor : |d + 2*m| ≤ |d| + 2*|m| := by
    calc
      |d + 2*m| ≤ |d| + |2*m| := abs_add_le _ _
      _ = |d| + 2*|m| := by simp [abs_mul]
  have hidentity : mlVariance X n ω - Var[X 0; μ] = e - d*(d+2*m) := by
    rw [mlVariance_error_identity X hGaussian n ω]
    dsimp [d, e, m]
    ring
  have herr : |mlVariance X n ω - Var[X 0; μ]| ≤
      |e| + |d| * (|d|+2*|m|) := by
    rw [hidentity]
    calc
      |e-d*(d+2*m)| ≤ |e| + |d*(d+2*m)| := abs_sub _ _
      _ = |e| + |d| * |d+2*m| := by rw [abs_mul]
      _ ≤ |e| + |d| * (|d|+2*|m|) := by
        gcongr
  have hqerr : q*|mlVariance X n ω - Var[X 0; μ]| ≤
      q*|e| + (q*|d|)*(|d|+2*|m|) := by
    nlinarith [mul_le_mul_of_nonneg_left herr hqnonneg]
  have hfirst : (q*|d|)*(|d|+2*|m|) ≤
      (q*|d|)*(A+2*|m|) := by
    apply mul_le_mul_of_nonneg_left
    · linarith
    · exact mul_nonneg hqnonneg (abs_nonneg d)
  have hsecond : (q*|d|)*(A+2*|m|) < A*(A+2*|m|) :=
    mul_lt_mul_of_pos_right hd (by positivity)
  have hbound : q*|mlVariance X n ω - Var[X 0; μ]| <
      A + A*(A+2*|m|) := by
    linarith
  exact (not_le_of_gt hbound) hω

/-- A uniform root-`n` tail bound for the **actual ML variance formula**
under iid Gaussian sampling. Its constants involve only the two finite
Gaussian variances, so it proves the usual `O_p(n^{-1/2})` rate without
postulating it. -/
theorem gaussian_ml_root_n_tail [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ)
    (hGaussian : HasGaussianLaw (X 0) μ)
    (hi : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (n : ℕ) (hn : n ≠ 0) (A : ℝ) (hA : 0 < A) :
    let m := ∫ x, X 0 x ∂μ
    let R := A + A * (A + 2*|m|)
    μ {ω | R ≤ √(n:ℝ) * |mlVariance X n ω - Var[X 0; μ]|} ≤
      ENNReal.ofReal (Var[X 0; μ] / A^2) +
      ENNReal.ofReal (Var[fun ω ↦ (X 0 ω)^2; μ] / A^2) := by
  dsimp
  have hsub := mlVariance_root_n_event_inclusion X hGaussian n hn A hA
  have hmean := iid_root_n_mean_chebyshev X hGaussian.memLp_two hi hd n hn A hA
  have hsecond := gaussian_root_n_second_moment_chebyshev
    X hGaussian hi hd n hn A hA
  exact (measure_mono hsub).trans
    ((measure_union_le _ _).trans (add_le_add hmean hsecond))

omit [MeasurableSpace Ω] in
/-- REML differs from ML only by its ordinary degrees-of-freedom factor.
For `n ≥ 2`, its root-`n` variance error is controlled by the already
derived ML error and a fixed variance term. -/
theorem remlVariance_root_n_bound
    (X : ℕ → Ω → ℝ) (n : ℕ) (hn : 2 ≤ n) (ω : Ω)
    (v : ℝ) (hv : 0 ≤ v) :
    √(n:ℝ) * |remlVariance X n ω - v| ≤
      2 * (√(n:ℝ) * |mlVariance X n ω - v|) + 2*v := by
  have hnreal : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hden : 0 < (n:ℝ)-1 := by linarith
  have hdenne : (n:ℝ)-1 ≠ 0 := hden.ne'
  have hnnonneg : 0 ≤ (n:ℝ) := by positivity
  have hqnonneg : 0 ≤ √(n:ℝ) := Real.sqrt_nonneg _
  have hqsq : (√(n:ℝ))^2 = n := Real.sq_sqrt hnnonneg
  have hqle : √(n:ℝ) ≤ n := by nlinarith
  have hratio : (n:ℝ) / ((n:ℝ)-1) ≤ 2 :=
    (div_le_iff₀ hden).2 (by linarith)
  have hqratio : √(n:ℝ) / ((n:ℝ)-1) ≤ 2 :=
    (div_le_iff₀ hden).2 (by linarith)
  have hratio_nonneg : 0 ≤ (n:ℝ) / ((n:ℝ)-1) := by positivity
  have heq : remlVariance X n ω - v =
      ((n:ℝ)/((n:ℝ)-1))*(mlVariance X n ω-v) + v/((n:ℝ)-1) := by
    unfold remlVariance
    field_simp [hdenne]
    ring
  rw [heq]
  calc
    √(n:ℝ) * |((n:ℝ)/((n:ℝ)-1))*(mlVariance X n ω-v) +
      v/((n:ℝ)-1)| ≤
      √(n:ℝ) * (|((n:ℝ)/((n:ℝ)-1))*(mlVariance X n ω-v)| +
        |v/((n:ℝ)-1)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) hqnonneg
    _ = ((n:ℝ)/((n:ℝ)-1)) *
          (√(n:ℝ) * |mlVariance X n ω-v|) +
          (√(n:ℝ)/((n:ℝ)-1))*v := by
        rw [abs_mul, abs_of_nonneg hratio_nonneg, abs_div,
          abs_of_nonneg hv, abs_of_pos hden]
        ring
    _ ≤ 2 * (√(n:ℝ) * |mlVariance X n ω-v|) + 2*v := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right hratio
            (mul_nonneg hqnonneg (abs_nonneg _))
        · exact mul_le_mul_of_nonneg_right hqratio hv

/-- The standard REML variance estimate inherits a uniform root-`n` tail
bound from the ML result. No extra rate assumption is imposed on REML. -/
theorem gaussian_reml_root_n_tail [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ)
    (hGaussian : HasGaussianLaw (X 0) μ)
    (hi : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (n : ℕ) (hn : 2 ≤ n) (A : ℝ) (hA : 0 < A) :
    let m := ∫ x, X 0 x ∂μ
    let v := Var[X 0; μ]
    let R := A + A * (A + 2*|m|)
    μ {ω | 2*R + 2*v ≤ √(n:ℝ) * |remlVariance X n ω - v|} ≤
      ENNReal.ofReal (v / A^2) +
      ENNReal.ofReal (Var[fun ω ↦ (X 0 ω)^2; μ] / A^2) := by
  dsimp
  have hv : 0 ≤ Var[X 0; μ] := variance_nonneg _ _
  have hn0 : n ≠ 0 := by omega
  have hsub :
      {ω | 2*(A + A*(A+2*|∫ x, X 0 x ∂μ|)) + 2*Var[X 0; μ] ≤
        √(n:ℝ)*|remlVariance X n ω - Var[X 0; μ]|} ⊆
      {ω | A + A*(A+2*|∫ x, X 0 x ∂μ|) ≤
        √(n:ℝ)*|mlVariance X n ω - Var[X 0; μ]|} := by
    intro ω hω
    have hb := remlVariance_root_n_bound X n hn ω Var[X 0; μ] hv
    change 2*(A + A*(A+2*|∫ x, X 0 x ∂μ|)) + 2*Var[X 0; μ] ≤
      √(n:ℝ)*|remlVariance X n ω - Var[X 0; μ]| at hω
    change A + A*(A+2*|∫ x, X 0 x ∂μ|) ≤
      √(n:ℝ)*|mlVariance X n ω - Var[X 0; μ]|
    linarith
  exact (measure_mono hsub).trans
    (gaussian_ml_root_n_tail X hGaussian hi hd n hn0 A hA)

/-- The empirical threshold averages converge pointwise by the scalar strong law.
The limit is the expectation of the actual indicator, not a stipulated kernel limit. -/
theorem empirical_threshold_strong_law [IsProbabilityMeasure μ]
    (X : ℕ → Ω → ℝ)
    (hi : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) (t : ℝ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ range n, threshold (X i ω) t) / n)
      atTop (𝓝 (∫ ω, threshold (X 0 ω) t ∂μ)) := by
  have ht : Measurable (fun x : ℝ ↦ threshold x t) := by
    unfold threshold
    exact measurable_const.ite measurableSet_Iic measurable_const
  have hint : Integrable (fun ω ↦ threshold (X 0 ω) t) μ := by
    apply (integrable_const (1 : ℝ)).mono'
      (ht.comp_aemeasurable (hd 0).aemeasurable_fst).aestronglyMeasurable
    filter_upwards [] with ω
    change ‖(if X 0 ω ≤ t then (1 : ℝ) else 0)‖ ≤ 1
    split_ifs <;> norm_num
  exact strong_law_ae_real _ hint
    (fun i j hij ↦ (hi hij).comp ht ht) (fun i ↦ (hd i).comp ht)

/-- Gaussian zero-covariance implication used in the oracle proof, with genuine
measure-theoretic independence rather than a new axiom. -/
theorem gaussian_orthogonality {X Y : Ω → ℝ}
    (hJoint : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) μ)
    (hCov : cov[X, Y; μ] = 0) : IndepFun X Y μ :=
  hJoint.indepFun_of_covariance_eq_zero hCov

/-- Error averages and differences are independent under a jointly Gaussian law
with equal variances. No estimator consistency or asymptotic assertion is assumed. -/
theorem gaussian_average_difference_independent [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hJoint : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) μ)
    (hVar : Var[X; μ] = Var[Y; μ]) :
    IndepFun (fun ω ↦ (X ω + Y ω) / 2) (fun ω ↦ (X ω - Y ω) / 2) μ := by
  let f : (ℝ × ℝ) →L[ℝ] ℝ := (1/2 : ℝ) •
    (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
  let g : (ℝ × ℝ) →L[ℝ] ℝ := (1/2 : ℝ) •
    (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hj : HasGaussianLaw (fun ω ↦ ((X ω + Y ω)/2, (X ω - Y ω)/2)) μ := by
    simpa [f, g, div_eq_mul_inv, mul_comm, add_mul] using hJoint.map_fun (f.prod g)
  apply hj.indepFun_of_covariance_eq_zero
  have hx := hJoint.fst.memLp_two
  have hy := hJoint.snd.memLp_two
  have hc : cov[(2 : ℝ)⁻¹ • (X + Y), (2 : ℝ)⁻¹ • (X - Y); μ] = 0 := by
    rw [covariance_smul_left, covariance_smul_right,
      covariance_add_left hx hy (hx.sub hy), covariance_sub_right hx hx hy,
      covariance_sub_right hy hx hy, covariance_self hx.aemeasurable,
      covariance_self hy.aemeasurable, covariance_comm Y X, hVar]
    ring
  have hA : (fun ω ↦ (X ω + Y ω) / 2) = (2 : ℝ)⁻¹ • (X + Y) := by
    ext ω
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hB : (fun ω ↦ (X ω - Y ω) / 2) = (2 : ℝ)⁻¹ • (X - Y) := by
    ext ω
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [hA, hB]
  exact hc

end Probability
end ResidualProcesses
