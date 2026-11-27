import ResidualProcesses.Algebra
import ResidualProcesses.EmpiricalCDF

open Finset
open scoped BigOperators

namespace ResidualProcesses
namespace Paired

noncomputable def pairMean (yp ym : ℝ) := (yp + ym) / 2
noncomputable def pairDifference (yp ym : ℝ) := (yp - ym) / 2

/-- The independent coordinates are obtained by an exact invertible transform. -/
theorem sampling_transform (α β b ep em : ℝ) :
    pairMean (α + β + b + ep) (α - β + b + em) = α + b + (ep + em) / 2 ∧
    pairDifference (α + β + b + ep) (α - β + b + em) = β + (ep - em) / 2 := by
  constructor <;> simp only [pairMean, pairDifference] <;> ring

/-- The zero covariance of the error average and difference. -/
theorem average_difference_covariance (σ2 : ℝ) : (σ2 - σ2) / 4 = 0 := by ring

/-- Positive primitive variances imply the interior covariance constraint. -/
theorem interior_variances (σ2 τ2 : ℝ) (hσ : 0 < σ2) (hτ : 0 < τ2) :
    0 < σ2 / 2 ∧ σ2 / 2 < τ2 + σ2 / 2 := by constructor <;> linarith

/-- Shrinkage stays strictly between zero and one. -/
theorem shrinkage_bounds (v w : ℝ) (hw : 0 < w) (hwv : w < v) :
    0 < 1 - w / v ∧ 1 - w / v < 1 := by
  have hv : 0 < v := lt_trans hw hwv
  constructor
  · have := (div_lt_one hv).2 hwv; linarith
  · have := div_pos hw hv; linarith

noncomputable def pairProjection (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(x 0 - x 1) / 2, (x 1 - x 0) / 2]

/-- Pair projection removes the random intercept and the fixed intercept. -/
theorem projected_pair (α β b ep em : ℝ) :
    pairProjection ![α + β + b + ep, α - β + b + em] =
      ![β + (ep - em) / 2, -(β + (ep - em) / 2)] := by
  ext i
  fin_cases i <;> simp [pairProjection] <;> ring

theorem pairProjection_idempotent (x : Fin 2 → ℝ) :
    pairProjection (pairProjection x) = pairProjection x := by
  ext i
  fin_cases i <;> simp [pairProjection] <;> ring

theorem pairProjection_contracts (x : Fin 2 → ℝ) :
    ∑ i, (pairProjection x i)^2 ≤ ∑ i, (x i)^2 := by
  simp [Fin.sum_univ_two, pairProjection]
  nlinarith [sq_nonneg (x 0 + x 1)]

noncomputable def h (β t c : ℝ) : ℝ := threshold (c + β) t - threshold (c - β) t

/-- An indicator of the fitted BLUP ordering is exactly an indicator of the
common pair-mean coordinate at the inverse affine threshold. The strict
positivity of the shrinkage is derived eventually for ML/REML. -/
theorem affine_ordering_threshold (a β κ r c t : ℝ) (hκ : 0 < κ) :
    threshold (a + κ*(c-a) + r*β) t =
      threshold c (a + (t-a-r*β)/κ) := by
  have hiff : a + κ*(c-a) + r*β ≤ t ↔ c ≤ a + (t-a-r*β)/κ := by
    constructor
    · intro h
      have hd : c-a ≤ (t-a-r*β)/κ := (le_div_iff₀ hκ).2 (by nlinarith)
      linarith
    · intro h
      have hd : c-a ≤ (t-a-r*β)/κ := by linarith
      have hm := (le_div_iff₀ hκ).1 hd
      nlinarith
  simp [threshold, hiff]

/-- The product of two paired indicator differences is exactly the
intersection indicator of their inverse-threshold intervals. -/
theorem indicator_product_is_intersection
    (ls rs lt rt x : ℝ) (hls : ls ≤ rs) (hlt : lt ≤ rt) :
    (threshold x ls-threshold x rs) *
      (threshold x lt-threshold x rt) =
      if max ls lt < x ∧ x ≤ min rs rt then (1 : ℝ) else 0 := by
  unfold threshold
  split_ifs <;> norm_num at * <;> grind

/-- An empirical interval probability is the positive part of the
empirical-cdf difference, including empty intervals and zero sample size. -/
theorem empirical_interval_mass {Ω : Type*} (X : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (l r : ℝ) :
    (∑ i ∈ Finset.range n,
      if l < X i ω ∧ X i ω ≤ r then (1 : ℝ) else 0) / n =
      max (EmpiricalCDF.ecdf X n ω r - EmpiricalCDF.ecdf X n ω l) 0 := by
  by_cases hlr : l < r
  · have hpoint (i : ℕ) :
        (if l < X i ω ∧ X i ω ≤ r then (1 : ℝ) else 0) =
          threshold (X i ω) r - threshold (X i ω) l := by
      unfold threshold
      split_ifs <;> norm_num at * <;> grind
    simp_rw [hpoint]
    rw [Finset.sum_sub_distrib]
    have hm := EmpiricalCDF.ecdf_monotone X n ω hlr.le
    rw [max_eq_left (sub_nonneg.mpr hm)]
    unfold EmpiricalCDF.ecdf
    rw [sub_div]
  · have hz (i : ℕ) :
        (if l < X i ω ∧ X i ω ≤ r then (1 : ℝ) else 0) = 0 := by
      split_ifs with h
      · exfalso
        linarith
      · rfl
    simp_rw [hz]
    simp only [Finset.sum_const_zero, zero_div]
    have hm := EmpiricalCDF.ecdf_monotone X n ω (le_of_not_gt hlr)
    exact (max_eq_right (sub_nonpos.mpr hm)).symm

/-- The indicator-intersection kernel on the common pair-mean coordinate. -/
noncomputable def thresholdKernel (F : ℝ → ℝ) (qp qm : ℝ → ℝ)
    (s t : ℝ) : ℝ :=
  max (F (qm (min s t)) - F (qp (max s t))) 0 / 4

/-- The cdf kernel formula equals the empirical product of the *actual*
indicator differences whenever the two fitted inverse thresholds are
increasing and ordered. Those properties hold eventually for the paired
ML/REML fit. -/
theorem empirical_indicator_kernel {Ω : Type*} (X : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (qp qm : ℝ → ℝ)
    (hqp : Monotone qp) (hqm : Monotone qm)
    (horder : ∀ t, qp t ≤ qm t) (s t : ℝ) :
    (∑ i ∈ Finset.range n,
      (threshold (X i ω) (qp s) - threshold (X i ω) (qm s)) *
      (threshold (X i ω) (qp t) - threshold (X i ω) (qm t))) / n / 4 =
      thresholdKernel (EmpiricalCDF.ecdf X n ω) qp qm s t := by
  have hsum :
      (∑ i ∈ Finset.range n,
        (threshold (X i ω) (qp s) - threshold (X i ω) (qm s)) *
        (threshold (X i ω) (qp t) - threshold (X i ω) (qm t))) =
      ∑ i ∈ Finset.range n,
        if qp (max s t) < X i ω ∧ X i ω ≤ qm (min s t) then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    have hh := indicator_product_is_intersection
      (qp s) (qm s) (qp t) (qm t) (X i ω) (horder s) (horder t)
    simpa only [← hqp.map_max, ← hqm.map_min] using hh
  rw [hsum, empirical_interval_mass]
  rfl

/-- A difference of paired ordering indicators is a negative interval indicator. -/
theorem h_is_interval (β t c : ℝ) (hβ : 0 ≤ β) :
    h β t c = -(if t - β < c ∧ c ≤ t + β then (1 : ℝ) else 0) := by
  unfold h threshold
  split_ifs <;> norm_num at * <;> grind

/-- The projected quadratic form for one pair. -/
theorem pair_kernel (a b c d : ℝ) :
    a * ((c - d) / 2) + b * ((d - c) / 2) = (a - b) * (c - d) / 2 := by ring

/-- Exact subtraction of an estimated mean in any finite marked sum. -/
theorem centered_mark_sum (m : ℕ) (z a : Fin m → ℝ) (c : ℝ) :
    ∑ j, (z j - c) * a j = (∑ j, z j * a j) - c * ∑ j, a j := by
  simp_rw [sub_mul]
  rw [sum_sub_distrib, mul_sum]

/-- Centering both weights produces the secondary covariance correction. -/
theorem centered_kernel (m : ℕ) (hm : m ≠ 0) (a b : Fin m → ℝ) :
    (∑ j, (a j - (∑ i, a i) / m) * (b j - (∑ i, b i) / m)) / m =
      (∑ j, a j * b j) / m - ((∑ j, a j) / m) * ((∑ j, b j) / m) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  simp only [sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- The displayed limiting variance is strictly positive. -/
theorem limit_nondegenerate (p : ℝ) (hp : 0 < p) (hp1 : p < 1) :
    0 < (p - p^2) / 4 := by
  have := mul_pos hp (sub_pos.mpr hp1)
  nlinarith

/-- The covariance expression of the paired Brownian-bridge increment. -/
theorem bridge_correction (bs bt b1 gs gt : ℝ) :
    ((bs - gs * b1) - (bt - gt * b1)) / 2 =
      (bs - bt) / 2 - (gs - gt) * b1 / 2 := by ring

/-- Cdf convergence gives the ordering-cdf error without a new assumption. -/
theorem ordering_cdf_error (Gm G : ℝ → ℝ) (δ β : ℝ)
    (hδ : ∀ x, |Gm x - G x| ≤ δ) (t : ℝ) :
    |(Gm (t - β) + Gm (t + β)) / 2 -
      (G (t - β) + G (t + β)) / 2| ≤ δ := by
  have h1 := abs_le.mp (hδ (t - β))
  have h2 := abs_le.mp (hδ (t + β))
  rw [abs_le]
  constructor <;> linarith

/-- Uniform cdf control gives simultaneous interval-probability control. -/
theorem interval_probability_error (Gm G : ℝ → ℝ) (δ : ℝ)
    (hδ : ∀ x, |Gm x - G x| ≤ δ) (l r : ℝ) :
    |(Gm r - Gm l) - (G r - G l)| ≤ 2 * δ := by
  have h1 := abs_le.mp (hδ l)
  have h2 := abs_le.mp (hδ r)
  rw [abs_le]
  constructor <;> linarith

/-- A quantitative modulus for the fixed-effect correction. -/
theorem coefficient_modulus (G : ℝ → ℝ) (hG : Monotone G) (β s t : ℝ)
    (hst : s ≤ t) :
    |(G (t - β) - G (t + β)) - (G (s - β) - G (s + β))| ≤
      (G (t - β) + G (t + β)) - (G (s - β) + G (s + β)) := by
  have h1 := hG (show s - β ≤ t - β by linarith)
  have h2 := hG (show s + β ≤ t + β by linarith)
  rw [abs_le]
  constructor <;> linarith

noncomputable def intervalMass (F : ℝ → ℝ) (l r : ℝ) : ℝ := max (F r - F l) 0

noncomputable def orderingCDF (F : ℝ → ℝ) (β t : ℝ) : ℝ :=
  (F (t-β) + F (t+β)) / 2

noncomputable def oracleKernel (F : ℝ → ℝ) (β s t : ℝ) : ℝ :=
  intervalMass F (max (s-β) (t-β)) (min (s+β) (t+β)) / 4

/-- Empirical mean of the two indicator thresholds after inversion to the
common pair-mean coordinate. -/
noncomputable def thresholdMean (F : ℝ → ℝ) (qp qm : ℝ → ℝ) (t : ℝ) : ℝ :=
  F (qp t) - F (qm t)

noncomputable def thresholdOrderingCDF (F : ℝ → ℝ)
    (qp qm : ℝ → ℝ) (t : ℝ) : ℝ :=
  (F (qp t) + F (qm t)) / 2

noncomputable def centeredThresholdKernel (F : ℝ → ℝ) (qp qm : ℝ → ℝ)
    (s t : ℝ) : ℝ :=
  thresholdKernel F qp qm s t -
    thresholdMean F qp qm s * thresholdMean F qp qm t / 4

/-- Uniform empirical-cdf and threshold errors control the fitted mean and
intersection kernel simultaneously. This is the deterministic part of the
secondary covariance convergence argument. -/
theorem fitted_threshold_errors (Fm F : ℝ → ℝ)
    (qpm qmm qp qm : ℝ → ℝ) (δ ε : ℝ)
    (hδ : ∀ x, |Fm x-F x| ≤ δ)
    (hp : ∀ t, |F (qpm t)-F (qp t)| ≤ ε)
    (hm : ∀ t, |F (qmm t)-F (qm t)| ≤ ε) :
    (∀ t, |thresholdMean Fm qpm qmm t - thresholdMean F qp qm t|
      ≤ 2*(δ+ε)) ∧
    (∀ s t, |thresholdKernel Fm qpm qmm s t -
      thresholdKernel F qp qm s t| ≤ (δ+ε)/2) := by
  have hpointp (t : ℝ) : |Fm (qpm t)-F (qp t)| ≤ δ+ε := by
    have h1 := abs_le.mp (hδ (qpm t))
    have h2 := abs_le.mp (hp t)
    rw [abs_le]
    constructor <;> linarith
  have hpointm (t : ℝ) : |Fm (qmm t)-F (qm t)| ≤ δ+ε := by
    have h1 := abs_le.mp (hδ (qmm t))
    have h2 := abs_le.mp (hm t)
    rw [abs_le]
    constructor <;> linarith
  constructor
  · intro t
    have hp' := abs_le.mp (hpointp t)
    have hm' := abs_le.mp (hpointm t)
    unfold thresholdMean
    rw [abs_le]
    constructor <;> linarith
  · intro s t
    have hp' := abs_le.mp (hpointp (max s t))
    have hm' := abs_le.mp (hpointm (min s t))
    have hdiff : |(Fm (qmm (min s t)) - Fm (qpm (max s t))) -
        (F (qm (min s t)) - F (qp (max s t)))| ≤ 2*(δ+ε) := by
      rw [abs_le]
      constructor <;> linarith
    have hmax := (abs_max_sub_max_le_abs
      (Fm (qmm (min s t)) - Fm (qpm (max s t)))
      (F (qm (min s t)) - F (qp (max s t))) 0).trans hdiff
    unfold thresholdKernel
    rw [← sub_div, abs_div]
    norm_num only [abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith

/-- The same two pointwise threshold controls give uniform convergence of
the fitted ordering distribution. -/
theorem fitted_ordering_cdf_error (Fm F : ℝ → ℝ)
    (qpm qmm qp qm : ℝ → ℝ) (δ ε : ℝ)
    (hδ : ∀ x, |Fm x-F x| ≤ δ)
    (hp : ∀ t, |F (qpm t)-F (qp t)| ≤ ε)
    (hm : ∀ t, |F (qmm t)-F (qm t)| ≤ ε) (t : ℝ) :
    |thresholdOrderingCDF Fm qpm qmm t -
      thresholdOrderingCDF F qp qm t| ≤ δ+ε := by
  have h1 := abs_le.mp (hδ (qpm t))
  have h2 := abs_le.mp (hδ (qmm t))
  have hp' := abs_le.mp (hp t)
  have hm' := abs_le.mp (hm t)
  unfold thresholdOrderingCDF
  rw [abs_le]
  constructor <;> linarith

/-- Uniform convergence of the fitted mean and leading kernel transfers to
the centered secondary kernel. The factor `1/4` is the exact correction for
estimating the pair-difference mean. -/
theorem corrected_threshold_kernel_error
    (Hm H : ℝ → ℝ) (Km K : ℝ → ℝ → ℝ) (δ : ℝ)
    (hH : ∀ t, |Hm t-H t| ≤ δ)
    (hK : ∀ s t, |Km s t-K s t| ≤ δ)
    (hHm : ∀ t, |Hm t| ≤ 1) (hH0 : ∀ t, |H t| ≤ 1)
    (s t : ℝ) :
    |(Km s t-Hm s*Hm t/4)-(K s t-H s*H t/4)| ≤ 3*δ/2 := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hH s)
  have hprod : |Hm s*Hm t-H s*H t| ≤ 2*δ := by
    have hsplit : Hm s*Hm t-H s*H t =
        (Hm s-H s)*Hm t+H s*(Hm t-H t) := by ring
    rw [hsplit]
    calc
      _ ≤ |(Hm s-H s)*Hm t|+|H s*(Hm t-H t)| := abs_add_le _ _
      _ = |Hm s-H s| * |Hm t| + |H s| * |Hm t-H t| := by rw [abs_mul, abs_mul]
      _ ≤ δ * |Hm t| + |H s| * δ := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (hH s) (abs_nonneg _)
        · exact mul_le_mul_of_nonneg_left (hH t) (abs_nonneg _)
      _ ≤ δ*1+1*δ := by
        have hp := mul_nonneg hδ (sub_nonneg.mpr (hHm t))
        have hq := mul_nonneg hδ (sub_nonneg.mpr (hH0 s))
        nlinarith
      _ = 2*δ := by ring
  have hks := abs_le.mp (hK s t)
  have hps := abs_le.mp hprod
  rw [abs_le]
  constructor <;> nlinarith

/-- The kernel limit follows uniformly from cdf convergence. -/
theorem oracle_kernel_error (Gm G : ℝ → ℝ) (δ β : ℝ)
    (hδ : ∀ x, |Gm x - G x| ≤ δ) (s t : ℝ) :
    |oracleKernel Gm β s t - oracleKernel G β s t| ≤ δ/2 := by
  let l := max (s-β) (t-β)
  let r := min (s+β) (t+β)
  have hi := interval_probability_error Gm G δ hδ l r
  have hm := (abs_max_sub_max_le_abs (Gm r-Gm l) (G r-G l) 0).trans hi
  unfold oracleKernel intervalMass
  rw [← sub_div, abs_div]
  norm_num only [abs_of_pos (by norm_num : (0:ℝ)<4)]
  change |max (Gm r-Gm l) 0 - max (G r-G l) 0| / 4 ≤ δ/2
  linarith

/-- Positivity of the interval mass is obtained from population-cdf properties. -/
theorem interval_mass_between_zero_one (G : ℝ → ℝ) (hG : StrictMono G)
    (h0 : ∀ x, 0 < G x) (h1 : ∀ x, G x < 1) (β t : ℝ) (hβ : 0 < β) :
    0 < G (t+β) - G (t-β) ∧ G (t+β) - G (t-β) < 1 := by
  constructor
  · exact sub_pos.mpr (hG (by linarith))
  · linarith [h0 (t-β), h1 (t+β)]

/-- Nondegeneracy is a consequence of the sampling-cdf conditions and β > 0. -/
theorem nondegenerate_from_cdf (G : ℝ → ℝ) (hG : StrictMono G)
    (h0 : ∀ x, 0 < G x) (h1 : ∀ x, G x < 1) (β t : ℝ) (hβ : 0 < β) :
    0 < ((G (t+β) - G (t-β)) - (G (t+β) - G (t-β))^2) / 4 := by
  have hp := interval_mass_between_zero_one G hG h0 h1 β t hβ
  exact limit_nondegenerate _ hp.1 hp.2

/-- The two-by-two marginal covariance and its genuine inverse. -/
theorem pair_covariance_inverse (v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    (!![v+w, v-w; v-w, v+w] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![1/(4*v)+1/(4*w), 1/(4*v)-1/(4*w);
         1/(4*v)-1/(4*w), 1/(4*v)+1/(4*w)] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    <;> field_simp <;> ring

/-- Multiplying the random-intercept covariance by the inverse yields the BLUP map. -/
theorem pair_blup_matrix (v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    (!![v-w, v-w; v-w, v-w] : Matrix (Fin 2) (Fin 2) ℝ) *
      !![1/(4*v)+1/(4*w), 1/(4*v)-1/(4*w);
         1/(4*v)-1/(4*w), 1/(4*v)+1/(4*w)] =
      !![(1-w/v)/2, (1-w/v)/2; (1-w/v)/2, (1-w/v)/2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    <;> field_simp <;> ring

end Paired
end ResidualProcesses
