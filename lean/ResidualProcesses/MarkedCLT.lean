import ResidualProcesses.Paired
import ResidualProcesses.GaussianCDF
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.Integration

/-! Finite-dimensional convergence for the marked indicator process in the
paired example. The random marks and orderings are sampled iid in pairs;
the zero mean and finite second moment are proved for each bounded
measurable weight instead of being postulated for the weighted summand. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped BigOperators Real NNReal

namespace ResidualProcesses
namespace MarkedCLT

/-- A bounded weight applied to iid orderings and independent centered marks
has the scalar Gaussian CLT. Finite linear combinations of threshold
indicators are bounded weights, so this is the Cramér--Wold step for the
finite-dimensional marked process. -/
theorem bounded_weight_clt
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P']
    (C η : ℕ → Ω → ℝ) (g : ℝ → ℝ) (K : ℝ)
    (hC : ∀ n, Measurable (C n)) (hη : ∀ n, Measurable (η n))
    (hg : Measurable g) (hgK : ∀ x, |g x| ≤ K)
    (hi : iIndepFun (fun n ω ↦ (C n ω, η n ω)) P)
    (hd : ∀ n, IdentDistrib (fun ω ↦ (C n ω, η n ω))
      (fun ω ↦ (C 0 ω, η 0 ω)) P P)
    (hCη : IndepFun (C 0) (η 0) P)
    (hηLp : MemLp (η 0) 2 P) (hηmean : (∫ ω, η 0 ω ∂P) = 0)
    (Y : Ω' → ℝ)
    (hY : HasLaw Y
      (gaussianReal 0 (Var[fun ω ↦ η 0 ω * g (C 0 ω); P]).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦ (√n)⁻¹ *
        ∑ j ∈ range n, η j ω * g (C j ω))
      atTop Y (fun _ ↦ P) P' := by
  let Z : ℕ → Ω → ℝ := fun n ω ↦ η n ω * g (C n ω)
  have hm : Measurable (fun p : ℝ × ℝ ↦ p.2 * g p.1) :=
    measurable_snd.mul (hg.comp measurable_fst)
  have hiZ : iIndepFun Z P := by
    exact hi.comp (fun _ ↦ fun p : ℝ × ℝ ↦ p.2 * g p.1) (fun _ ↦ hm)
  have hdZ : ∀ n, IdentDistrib (Z n) (Z 0) P P := by
    intro n
    exact (hd n).comp hm
  have hZmeas : Measurable (Z 0) := (hη 0).mul (hg.comp (hC 0))
  have hZLp : MemLp (Z 0) 2 P := by
    apply MemLp.of_le_mul hηLp hZmeas.aestronglyMeasurable
    filter_upwards [] with ω
    change ‖η 0 ω * g (C 0 ω)‖ ≤ K * ‖η 0 ω‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (hgK (C 0 ω)) (abs_nonneg (η 0 ω))
  have hZmean : (∫ ω, Z 0 ω ∂P) = 0 := by
    have he := hCη.integral_comp_mul_comp (hC 0).aemeasurable
      (hη 0).aemeasurable hg.aestronglyMeasurable
      measurable_id.aestronglyMeasurable
    change (∫ ω, g (C 0 ω) * η 0 ω ∂P) =
      (∫ ω, g (C 0 ω) ∂P) * (∫ ω, η 0 ω ∂P) at he
    change (∫ ω, η 0 ω * g (C 0 ω) ∂P) = 0
    calc
      (∫ ω, η 0 ω * g (C 0 ω) ∂P) =
          ∫ ω, g (C 0 ω) * η 0 ω ∂P := by congr 1; ext ω; ring
      _ = (∫ ω, g (C 0 ω) ∂P) * (∫ ω, η 0 ω ∂P) := he
      _ = 0 := by simp [hηmean]
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub
    (X := Z) hY hZLp hiZ hdZ
  convert hclt using 1
  ext n ω
  simp only [Z, hZmean, mul_zero, sub_zero]

/-- The centered Gaussian marking law discharges the moment assumptions in
the preceding theorem. The target is the identity random variable on its
Gaussian probability space, so no limit law is postulated. -/
theorem gaussian_mark_clt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (C η : ℕ → Ω → ℝ) (g : ℝ → ℝ) (K : ℝ)
    (hC : ∀ n, Measurable (C n)) (hη : ∀ n, Measurable (η n))
    (hg : Measurable g) (hgK : ∀ x, |g x| ≤ K)
    (hi : iIndepFun (fun n ω ↦ (C n ω, η n ω)) P)
    (hd : ∀ n, IdentDistrib (fun ω ↦ (C n ω, η n ω))
      (fun ω ↦ (C 0 ω, η 0 ω)) P P)
    (hCη : IndepFun (C 0) (η 0) P)
    (hηLaw : HasLaw (η 0) (gaussianReal 0 1) P) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦ (√n)⁻¹ *
        ∑ j ∈ range n, η j ω * g (C j ω))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (Var[fun ω ↦ η 0 ω * g (C 0 ω); P]).toNNReal) := by
  have hηLp : MemLp (η 0) 2 P := hηLaw.memLp (memLp_id_gaussianReal 2)
  have hηmean : (∫ ω, η 0 ω ∂P) = 0 := by
    rw [hηLaw.integral_eq]
    simp
  exact bounded_weight_clt C η g K hC hη hg hgK hi hd hCη hηLp hηmean
    id ⟨measurable_id.aemeasurable, by simp⟩

/-- The Gaussian mark contributes unit variance. The variance of a marked
bounded weight is therefore the population second moment of that weight. -/
theorem gaussian_mark_variance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (C η : Ω → ℝ) (g : ℝ → ℝ) (K : ℝ)
    (hC : Measurable C) (hη : Measurable η)
    (hg : Measurable g) (hgK : ∀ x, |g x| ≤ K)
    (hCη : IndepFun C η P)
    (hηLaw : HasLaw η (gaussianReal 0 1) P) :
    Var[fun ω ↦ η ω * g (C ω); P] = ∫ ω, (g (C ω))^2 ∂P := by
  let Z : Ω → ℝ := fun ω ↦ η ω * g (C ω)
  have hηLp : MemLp η 2 P := hηLaw.memLp (memLp_id_gaussianReal 2)
  have hηmean : (∫ ω, η ω ∂P) = 0 := by
    rw [hηLaw.integral_eq]
    simp
  have hZmeas : Measurable Z := hη.mul (hg.comp hC)
  have hZLp : MemLp Z 2 P := by
    apply MemLp.of_le_mul hηLp hZmeas.aestronglyMeasurable
    filter_upwards [] with ω
    change ‖η ω * g (C ω)‖ ≤ K * ‖η ω‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left (hgK (C ω)) (abs_nonneg (η ω))
  have hZmean : (∫ ω, Z ω ∂P) = 0 := by
    have he := hCη.integral_comp_mul_comp hC.aemeasurable
      hη.aemeasurable hg.aestronglyMeasurable
      measurable_id.aestronglyMeasurable
    change (∫ ω, g (C ω) * η ω ∂P) =
      (∫ ω, g (C ω) ∂P) * (∫ ω, η ω ∂P) at he
    change (∫ ω, η ω * g (C ω) ∂P) = 0
    calc
      (∫ ω, η ω * g (C ω) ∂P) = ∫ ω, g (C ω) * η ω ∂P := by
        congr 1; ext ω; ring
      _ = (∫ ω, g (C ω) ∂P) * (∫ ω, η ω ∂P) := he
      _ = 0 := by simp [hηmean]
  have hηsq : (∫ ω, (η ω)^2 ∂P) = 1 := by
    have hv := hηLaw.variance_eq
    simpa [variance_eq_sub hηLp, hηmean] using hv
  have hprod := hCη.integral_comp_mul_comp hC.aemeasurable
    hη.aemeasurable ((hg.pow_const 2).aestronglyMeasurable)
    ((measurable_id.pow_const 2).aestronglyMeasurable)
  change (∫ ω, (g (C ω))^2 * (η ω)^2 ∂P) =
    (∫ ω, (g (C ω))^2 ∂P) * (∫ ω, (η ω)^2 ∂P) at hprod
  rw [variance_eq_sub hZLp, hZmean]
  change (∫ ω, (Z ω)^2 ∂P) - 0^2 = ∫ ω, (g (C ω))^2 ∂P
  norm_num
  calc
    (∫ ω, (Z ω)^2 ∂P) = ∫ ω, (g (C ω))^2 * (η ω)^2 ∂P := by
      congr 1; ext ω; simp only [Z]; ring
    _ = (∫ ω, (g (C ω))^2 ∂P) * (∫ ω, (η ω)^2 ∂P) := hprod
    _ = ∫ ω, (g (C ω))^2 ∂P := by rw [hηsq, mul_one]

/-- Subtracting the population indicator mean yields the Gaussian bridge
finite-projection limit. The centering constant and its bound are derived
from the ordering law; no centered-process CLT is assumed. -/
theorem gaussian_centered_weight_clt
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (C η : ℕ → Ω → ℝ) (g : ℝ → ℝ) (K : ℝ)
    (hC : ∀ n, Measurable (C n)) (hη : ∀ n, Measurable (η n))
    (hg : Measurable g) (hgK : ∀ x, |g x| ≤ K)
    (hi : iIndepFun (fun n ω ↦ (C n ω, η n ω)) P)
    (hd : ∀ n, IdentDistrib (fun ω ↦ (C n ω, η n ω))
      (fun ω ↦ (C 0 ω, η 0 ω)) P P)
    (hCη : IndepFun (C 0) (η 0) P)
    (hηLaw : HasLaw (η 0) (gaussianReal 0 1) P) :
    let H := ∫ ω, g (C 0 ω) ∂P
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦ (√n)⁻¹ *
        ∑ j ∈ range n, η j ω * (g (C j ω) - H))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (∫ ω, (g (C 0 ω) - H)^2 ∂P).toNNReal) := by
  dsimp
  let H := ∫ ω, g (C 0 ω) ∂P
  have hH : |H| ≤ K := by
    have hb : ∀ᵐ ω ∂P, ‖g (C 0 ω)‖ ≤ K := by
      filter_upwards [] with ω
      simpa only [Real.norm_eq_abs] using hgK (C 0 ω)
    have h := norm_integral_le_of_norm_le_const hb
    simpa [H, Real.norm_eq_abs, measureReal_def] using h
  have hg0 : Measurable (fun x ↦ g x - H) := hg.sub measurable_const
  have hg0K (x : ℝ) : |g x - H| ≤ 2*K := by
    calc
      |g x - H| ≤ |g x| + |H| := abs_sub (g x) H
      _ ≤ K + K := add_le_add (hgK x) hH
      _ = 2*K := by ring
  have hv := gaussian_mark_variance (C 0) (η 0) (fun x ↦ g x - H) (2*K)
    (hC 0) (hη 0) hg0 hg0K hCη hηLaw
  simpa only [H, hv] using gaussian_mark_clt C η (fun x ↦ g x - H) (2*K)
    hC hη hg0 hg0K hi hd hCη hηLaw

/-- A single paired-example interval indicator is measurable and bounded by one. -/
theorem measurable_indicator_weight (β t : ℝ) : Measurable (Paired.h β t) := by
  have ht : Measurable (fun x : ℝ ↦ threshold x t) := by
    unfold threshold
    exact measurable_const.ite measurableSet_Iic measurable_const
  exact (ht.comp (measurable_id.add measurable_const)).sub
    (ht.comp (measurable_id.sub measurable_const))

theorem abs_indicator_weight_le_one (β t c : ℝ) : |Paired.h β t c| ≤ 1 := by
  unfold Paired.h threshold
  split_ifs <;> norm_num

/-- The normal-law probability of an interval is the positive part of its
CDF difference, including the case of an empty interval. -/
theorem interval_indicator_expectation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (C : Ω → ℝ)
    (a : ℝ) (v : ℝ≥0) (l r : ℝ)
    (hC : HasLaw C (gaussianReal a v) P) :
    (∫ ω, (if l < C ω ∧ C ω ≤ r then (1 : ℝ) else 0) ∂P) =
      Paired.intervalMass (cdf (gaussianReal a v)) l r := by
  have hf : Measurable (fun x : ℝ ↦ if l < x ∧ x ≤ r then (1 : ℝ) else 0) :=
    measurable_const.ite measurableSet_Ioc measurable_const
  have hint : (∫ ω, (if l < C ω ∧ C ω ≤ r then (1 : ℝ) else 0) ∂P) =
      ∫ x, (if l < x ∧ x ≤ r then (1 : ℝ) else 0) ∂gaussianReal a v := by
    simpa only [Function.comp_def] using hC.integral_comp hf.aestronglyMeasurable
  rw [hint]
  have hfun : (fun x : ℝ ↦ if l < x ∧ x ≤ r then (1 : ℝ) else 0) =
      (Set.Ioc l r).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    simp [Set.indicator]
  rw [hfun]
  rw [integral_indicator_const _ measurableSet_Ioc]
  have hm := (cdf (gaussianReal a v)).measure_Ioc l r
  rw [measure_cdf] at hm
  simp only [smul_eq_mul, mul_one, measureReal_def, hm, ENNReal.toReal_ofReal']
  rfl

/-- The covariance contribution of two interval indicators is the
probability of their interval intersection. -/
theorem indicator_cross_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (C : Ω → ℝ)
    (a : ℝ) (v : ℝ≥0) (β s t : ℝ) (hβ : 0 ≤ β)
    (hC : HasLaw C (gaussianReal a v) P) :
    (∫ ω, Paired.h β s (C ω) * Paired.h β t (C ω) ∂P) =
      Paired.intervalMass (cdf (gaussianReal a v))
        (max (s-β) (t-β)) (min (s+β) (t+β)) := by
  have hpoint (x : ℝ) :
      Paired.h β s x * Paired.h β t x =
      if max (s-β) (t-β) < x ∧ x ≤ min (s+β) (t+β) then (1 : ℝ) else 0 := by
    rw [Paired.h_is_interval β s x hβ, Paired.h_is_interval β t x hβ]
    have heq : (max (s-β) (t-β) < x ∧ x ≤ min (s+β) (t+β)) ↔
        (s-β < x ∧ x ≤ s+β) ∧ (t-β < x ∧ x ≤ t+β) := by
      simp only [max_lt_iff, le_min_iff]
      tauto
    simp only [heq]
    by_cases hs : s-β < x ∧ x ≤ s+β <;>
      by_cases ht : t-β < x ∧ x ≤ t+β <;> simp [hs, ht]
  simp_rw [hpoint]
  exact interval_indicator_expectation C a v _ _ hC

/-- At one threshold the marked-process variance is the probability of
the paired interval. The CDF difference is derived from the normal law. -/
theorem indicator_second_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (C : Ω → ℝ)
    (a : ℝ) (v : ℝ≥0) (β t : ℝ) (hβ : 0 ≤ β)
    (hC : HasLaw C (gaussianReal a v) P) :
    (∫ ω, (Paired.h β t (C ω))^2 ∂P) =
      cdf (gaussianReal a v) (t+β) - cdf (gaussianReal a v) (t-β) := by
  have hpoint (x : ℝ) : (Paired.h β t x)^2 =
      (Set.Ioc (t-β) (t+β)).indicator (fun _ ↦ (1 : ℝ)) x := by
    rw [Paired.h_is_interval β t x hβ]
    by_cases hx : t-β < x ∧ x ≤ t+β <;> simp [Set.indicator, hx]
  have hf : Measurable (fun x : ℝ ↦ (Paired.h β t x)^2) :=
    (measurable_indicator_weight β t).pow_const 2
  have hint : (∫ ω, (Paired.h β t (C ω))^2 ∂P) =
      ∫ x, (Paired.h β t x)^2 ∂gaussianReal a v := by
    simpa only [Function.comp_def] using hC.integral_comp hf.aestronglyMeasurable
  rw [hint]
  simp_rw [hpoint]
  rw [integral_indicator_const _ measurableSet_Ioc]
  have hm := (cdf (gaussianReal a v)).measure_Ioc (t-β) (t+β)
  rw [measure_cdf] at hm
  simp only [smul_eq_mul, mul_one, measureReal_def, hm]
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr
    (monotone_cdf (gaussianReal a v) (by linarith)))]

/-- The signed indicator mean is the difference of the two Gaussian CDF
values that appears in the fixed-effect correction. -/
theorem indicator_first_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (C : Ω → ℝ)
    (a : ℝ) (v : ℝ≥0) (β t : ℝ) (hβ : 0 ≤ β)
    (hC : HasLaw C (gaussianReal a v) P) :
    (∫ ω, Paired.h β t (C ω) ∂P) =
      cdf (gaussianReal a v) (t-β) - cdf (gaussianReal a v) (t+β) := by
  have hpoint (x : ℝ) : Paired.h β t x = -(Paired.h β t x)^2 := by
    rw [Paired.h_is_interval β t x hβ]
    by_cases hx : t-β < x ∧ x ≤ t+β <;> simp [hx]
  calc
    (∫ ω, Paired.h β t (C ω) ∂P) =
        ∫ ω, -(Paired.h β t (C ω))^2 ∂P := by
      congr 1; ext ω; exact hpoint (C ω)
    _ = -(∫ ω, (Paired.h β t (C ω))^2 ∂P) := integral_neg _
    _ = cdf (gaussianReal a v) (t-β) - cdf (gaussianReal a v) (t+β) := by
      rw [indicator_second_moment C a v β t hβ hC]
      ring

/-- The corrected covariance in the paired Brownian-bridge limit is the
covariance of two genuine bounded indicator random variables. -/
theorem indicator_corrected_covariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (C : Ω → ℝ)
    (a : ℝ) (v : ℝ≥0) (β s t : ℝ) (hβ : 0 ≤ β)
    (hC : HasLaw C (gaussianReal a v) P) :
    cov[fun ω ↦ Paired.h β s (C ω),
        fun ω ↦ Paired.h β t (C ω); P] / 4 =
      Paired.oracleKernel (cdf (gaussianReal a v)) β s t -
      (cdf (gaussianReal a v) (s-β) - cdf (gaussianReal a v) (s+β)) *
      (cdf (gaussianReal a v) (t-β) - cdf (gaussianReal a v) (t+β)) / 4 := by
  have hlp (u : ℝ) : MemLp (fun ω ↦ Paired.h β u (C ω)) 2 P := by
    apply MemLp.of_bound
      ((measurable_indicator_weight β u).comp_aemeasurable
        hC.aemeasurable).aestronglyMeasurable 1
    filter_upwards [] with ω
    simpa only [Function.comp_apply, Real.norm_eq_abs] using
      abs_indicator_weight_le_one β u (C ω)
  rw [covariance_eq_sub (hlp s) (hlp t)]
  change ((∫ ω, Paired.h β s (C ω) * Paired.h β t (C ω) ∂P) -
    (∫ ω, Paired.h β s (C ω) ∂P) *
    (∫ ω, Paired.h β t (C ω) ∂P)) / 4 = _
  rw [indicator_cross_moment C a v β s t hβ hC,
    indicator_first_moment C a v β s hβ hC,
    indicator_first_moment C a v β t hβ hC]
  unfold Paired.oracleKernel
  ring

/-- The one-coordinate centered projection has exactly the diagonal
variance in the manuscript's bridge covariance formula. -/
theorem indicator_centered_second_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (C : Ω → ℝ)
    (a : ℝ) (v : ℝ≥0) (β t : ℝ) (hβ : 0 ≤ β)
    (hC : HasLaw C (gaussianReal a v) P) :
    let G := cdf (gaussianReal a v)
    let H := G (t-β) - G (t+β)
    (∫ ω, (Paired.h β t (C ω) - H)^2 ∂P) / 4 =
      Paired.oracleKernel G β t t - H^2/4 := by
  dsimp
  have hmeas : AEMeasurable (fun ω ↦ Paired.h β t (C ω)) P :=
    (measurable_indicator_weight β t).comp_aemeasurable hC.aemeasurable
  have hmean := indicator_first_moment C a v β t hβ hC
  have hv := variance_eq_integral hmeas
  rw [hmean] at hv
  have hc := indicator_corrected_covariance C a v β t t hβ hC
  rw [covariance_self hmeas, hv] at hc
  simpa only [pow_two] using hc

/-- Every finite linear combination of interval indicators is a bounded
measurable weight. This is the precise class needed by Cramér--Wold. -/
noncomputable def indicatorCombination {ι : Type*} (T : Finset ι)
    (a : ι → ℝ) (t : ι → ℝ) (β c : ℝ) : ℝ :=
  ∑ i ∈ T, a i * Paired.h β (t i) c

theorem measurable_indicatorCombination {ι : Type*} (T : Finset ι)
    (a : ι → ℝ) (t : ι → ℝ) (β : ℝ) :
    Measurable (indicatorCombination T a t β) := by
  unfold indicatorCombination
  exact Finset.measurable_fun_sum T (fun i _ ↦
    measurable_const.mul (measurable_indicator_weight β (t i)))

theorem abs_indicatorCombination_le {ι : Type*} (T : Finset ι)
    (a : ι → ℝ) (t : ι → ℝ) (β c : ℝ) :
    |indicatorCombination T a t β c| ≤ ∑ i ∈ T, |a i| := by
  unfold indicatorCombination
  calc
    |∑ i ∈ T, a i * Paired.h β (t i) c| ≤
        ∑ i ∈ T, |a i * Paired.h β (t i) c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ T, |a i| := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      calc
        |a i| * |Paired.h β (t i) c| ≤ |a i| * 1 :=
          mul_le_mul_of_nonneg_left (abs_indicator_weight_le_one β (t i) c)
            (abs_nonneg _)
        _ = |a i| := mul_one _

/-- Cramér--Wold projections of the marked interval-indicator process have
their Gaussian limit under iid Gaussian marks, with no CLT hypothesis. -/
theorem indicator_finite_projection_clt
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (C η : ℕ → Ω → ℝ) (T : Finset ι) (a : ι → ℝ) (t : ι → ℝ) (β : ℝ)
    (hC : ∀ n, Measurable (C n)) (hη : ∀ n, Measurable (η n))
    (hi : iIndepFun (fun n ω ↦ (C n ω, η n ω)) P)
    (hd : ∀ n, IdentDistrib (fun ω ↦ (C n ω, η n ω))
      (fun ω ↦ (C 0 ω, η 0 ω)) P P)
    (hCη : IndepFun (C 0) (η 0) P)
    (hηLaw : HasLaw (η 0) (gaussianReal 0 1) P) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦ (√n)⁻¹ *
        ∑ j ∈ range n, η j ω * indicatorCombination T a t β (C j ω))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0
        (∫ ω, (indicatorCombination T a t β (C 0 ω))^2 ∂P).toNNReal) := by
  have hv := gaussian_mark_variance (C 0) (η 0)
    (indicatorCombination T a t β) (∑ i ∈ T, |a i|)
    (hC 0) (hη 0) (measurable_indicatorCombination T a t β)
    (abs_indicatorCombination_le T a t β) hCη hηLaw
  simpa only [hv] using gaussian_mark_clt C η
    (indicatorCombination T a t β) (∑ i ∈ T, |a i|)
    hC hη (measurable_indicatorCombination T a t β)
    (abs_indicatorCombination_le T a t β) hi hd hCη hηLaw

/-- Every finite linear projection of the population-centered paired
indicator process has a Gaussian limit with its actual corrected variance. -/
theorem indicator_finite_bridge_projection_clt
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    (C η : ℕ → Ω → ℝ) (T : Finset ι) (a : ι → ℝ) (t : ι → ℝ) (β : ℝ)
    (hC : ∀ n, Measurable (C n)) (hη : ∀ n, Measurable (η n))
    (hi : iIndepFun (fun n ω ↦ (C n ω, η n ω)) P)
    (hd : ∀ n, IdentDistrib (fun ω ↦ (C n ω, η n ω))
      (fun ω ↦ (C 0 ω, η 0 ω)) P P)
    (hCη : IndepFun (C 0) (η 0) P)
    (hηLaw : HasLaw (η 0) (gaussianReal 0 1) P) :
    let g := indicatorCombination T a t β
    let H := ∫ ω, g (C 0 ω) ∂P
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦ (√n)⁻¹ *
        ∑ j ∈ range n, η j ω * (g (C j ω) - H))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (∫ ω, (g (C 0 ω) - H)^2 ∂P).toNNReal) := by
  exact gaussian_centered_weight_clt C η (indicatorCombination T a t β)
    (∑ i ∈ T, |a i|) hC hη
    (measurable_indicatorCombination T a t β)
    (abs_indicatorCombination_le T a t β) hi hd hCη hηLaw

end MarkedCLT
end ResidualProcesses
