import ResidualProcesses.QuinticBump
import ResidualProcesses.WeightedSupremum
import ResidualProcesses.SmoothMatrices
import ResidualProcesses.StochasticBounds
import ResidualProcesses.Consistency
import ResidualProcesses.MeanFunction
import Mathlib.Probability.Independence.Basic

/-! **Ordering replacement for the quintic smooth weights** (Theorem
"Ordering replacement, smooth weights"). The fitted ordering is
`ŷ = y + M d + ∑_k γ_k u_k + r` with root-`n` coefficients `d, γ`, the data
`(y, u)` are independent of the contracted Gaussian marks `Γ ξ`, and the
adjusted marks are `ē = Γ ξ − B_X d`. The remainder
`R(t) = n^{-1/2} ∑ᵢ (σ_λ(ŷᵢ − t) − σ_λ(yᵢ − t)) ēᵢ` vanishes uniformly in
`t` in outer probability. The proof expands `σ_λ` to second order: the
first-order term is a derivative process whose multipliers `M_j`, `u_k` are
handled by the bump decomposition of `σ_λ'` and the uniform supremum bound
of the weighted smooth processes, conditionally on `(y, u)`; the `r` part
and the second-order term are controlled by Cauchy–Schwarz and the
coordinate maximum of the contracted marks. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped ENNReal

namespace ResidualProcesses
namespace OrderingReplacementSmooth

open StochasticBounds SmoothWeights RandomLMMKernels QuinticSmoothing QuinticBump
open WeightedSupremum BoundedProcesses

/-! ### Small/Bounded toolbox -/

section Toolbox

variable {Ω : Type*} [MeasurableSpace Ω]

theorem small_zero {E : Type*} [NormedAddCommGroup E] (P : ℕ → Measure Ω) :
    Small P (fun _ _ ↦ (0 : E)) := by
  intro ε hε
  have h : {ω : Ω | ε < ‖(0:E)‖} = ∅ := by
    ext ω
    simp only [norm_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact hε.le
  simp only [h, measure_empty]
  exact tendsto_const_nhds

/-- A deterministic null sequence is `Small`. -/
theorem small_of_tendsto_zero (P : ℕ → Measure Ω) (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0)) :
    Small P (fun n _ ↦ c n) := by
  intro ε hε
  have hev : ∀ᶠ n in atTop, |c n| < ε := by
    have := hc.eventually (Metric.ball_mem_nhds (0:ℝ) hε)
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using this
  apply tendsto_const_nhds.congr'
  filter_upwards [hev] with n hn
  have h : {ω : Ω | ε < ‖c n‖} = ∅ := by
    ext ω
    simp only [Real.norm_eq_abs, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact hn.le
  rw [h, measure_empty]

theorem small_of_norm_le_eventually {E F : Type*} [Norm E] [Norm F]
    (P : ℕ → Measure Ω) (X : ℕ → Ω → E) (Y : ℕ → Ω → F) (hY : Small P Y)
    (h : ∀ᶠ n in atTop, ∀ ω, ‖X n ω‖ ≤ ‖Y n ω‖) : Small P X := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY ε hε)
    (Eventually.of_forall (fun _ ↦ zero_le)) ?_
  filter_upwards [h] with n hn
  exact measure_mono (fun ω hω ↦ lt_of_lt_of_le hω (hn ω))

theorem small_sum {E ι : Type*} [NormedAddCommGroup E] [DecidableEq ι] (P : ℕ → Measure Ω)
    (s : Finset ι) (X : ι → ℕ → Ω → E) (hX : ∀ j ∈ s, Small P (X j)) :
    Small P (fun n ω ↦ ∑ j ∈ s, X j n ω) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using small_zero P (E := E)
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact small_add P _ _ (hX a (mem_insert_self a s))
      (ih (fun j hj ↦ hX j (mem_insert_of_mem hj)))

theorem small_norm {E : Type*} [NormedAddCommGroup E] (P : ℕ → Measure Ω) (X : ℕ → Ω → E)
    (hX : Small P X) : Small P (fun n ω ↦ ‖X n ω‖) := by
  simpa only [StochasticBounds.Small, Real.norm_eq_abs, abs_norm] using hX

theorem bounded_norm {E : Type*} [NormedAddCommGroup E] (P : ℕ → Measure Ω) (X : ℕ → Ω → E)
    (hX : Bounded P X) : Bounded P (fun n ω ↦ ‖X n ω‖) := by
  simpa only [StochasticBounds.Bounded, Real.norm_eq_abs, abs_norm] using hX

theorem bounded_of_norm_le_eventually {E F : Type*} [Norm E] [Norm F] (P : ℕ → Measure Ω)
    (X : ℕ → Ω → E) (Y : ℕ → Ω → F) (hY : Bounded P Y)
    (h : ∀ᶠ n in atTop, ∀ ω, ‖X n ω‖ ≤ ‖Y n ω‖) : Bounded P X := by
  intro η hη
  obtain ⟨B, hB, hev⟩ := hY η hη
  refine ⟨B, hB, ?_⟩
  filter_upwards [hev, h] with n hn hle
  refine lt_of_le_of_lt (measure_mono ?_) hn
  intro ω hω
  exact lt_of_lt_of_le hω (hle ω)

theorem bounded_of_norm_le {E F : Type*} [Norm E] [Norm F] (P : ℕ → Measure Ω)
    (X : ℕ → Ω → E) (Y : ℕ → Ω → F) (hY : Bounded P Y) (h : ∀ n ω, ‖X n ω‖ ≤ ‖Y n ω‖) :
    Bounded P X :=
  bounded_of_norm_le_eventually P X Y hY (Eventually.of_forall h)

theorem bounded_const (P : ℕ → Measure Ω) (c : ℝ) : Bounded P (fun _ _ ↦ c) := by
  intro η hη
  refine ⟨|c| + 1, by positivity, Eventually.of_forall (fun n ↦ ?_)⟩
  have h : {ω : Ω | |c| + 1 < ‖c‖} = ∅ := by
    ext ω
    simp only [Real.norm_eq_abs, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    linarith
  rw [h, measure_empty]
  exact ENNReal.ofReal_pos.mpr hη

theorem bounded_mul (P : ℕ → Measure Ω) (X Y : ℕ → Ω → ℝ) (hX : Bounded P X)
    (hY : Bounded P Y) : Bounded P (fun n ω ↦ X n ω * Y n ω) := by
  intro η hη
  obtain ⟨B, hB, hb⟩ := hX (η/2) (by positivity)
  obtain ⟨C, hC, hc⟩ := hY (η/2) (by positivity)
  refine ⟨B*C, by positivity, ?_⟩
  filter_upwards [hb, hc] with n hn hnc
  have hsub : {ω | B*C < ‖X n ω * Y n ω‖} ⊆ {ω | B < ‖X n ω‖} ∪ {ω | C < ‖Y n ω‖} := by
    intro ω hω
    by_contra hh
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, Real.norm_eq_abs] at hh
    change B*C < ‖X n ω * Y n ω‖ at hω
    rw [Real.norm_eq_abs, abs_mul] at hω
    have := mul_le_mul hh.1 hh.2 (abs_nonneg _) hB.le
    linarith
  calc
    _ ≤ P n {ω | B < ‖X n ω‖} + P n {ω | C < ‖Y n ω‖} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ < ENNReal.ofReal (η/2) + ENNReal.ofReal (η/2) := ENNReal.add_lt_add hn hnc
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

theorem bounded_const_mul (P : ℕ → Measure Ω) (X : ℕ → Ω → ℝ) (hX : Bounded P X) (c : ℝ) :
    Bounded P (fun n ω ↦ c * X n ω) :=
  bounded_mul P _ _ (bounded_const P c) hX

theorem bounded_sum {ι : Type*} [DecidableEq ι] (P : ℕ → Measure Ω)
    (s : Finset ι) (X : ι → ℕ → Ω → ℝ) (hX : ∀ j ∈ s, Bounded P (X j)) :
    Bounded P (fun n ω ↦ ∑ j ∈ s, X j n ω) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using bounded_const P (0:ℝ)
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact bounded_add P _ _ (hX a (mem_insert_self a s))
      (ih (fun j hj ↦ hX j (mem_insert_of_mem hj)))

theorem bounded_sqrt (P : ℕ → Measure Ω) (X : ℕ → Ω → ℝ) (hX : Bounded P X) :
    Bounded P (fun n ω ↦ Real.sqrt (X n ω)) := by
  apply bounded_of_norm_le P _ _ (bounded_add P _ _ (bounded_const P 1) (bounded_norm P X hX))
  intro n ω
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [abs_nonneg (X n ω), le_abs_self (X n ω), sq_nonneg (X n ω)]

theorem small_sq (P : ℕ → Measure Ω) (X : ℕ → Ω → ℝ) (hX : Small P X) :
    Small P (fun n ω ↦ (X n ω)^2) := by
  simpa only [sq] using small_mul_bounded P X X hX (small_bounded P X hX)

end Toolbox

/-! ### The Euclidean norm on `Fin n → ℝ` -/

section L2

variable {n : ℕ}

/-- The Euclidean norm `‖x‖₂ = √(∑ᵢ xᵢ²)`. -/
noncomputable def l2 (x : Fin n → ℝ) : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖

theorem l2_eq (x : Fin n → ℝ) : l2 x = Real.sqrt (∑ i, (x i)^2) := by
  unfold l2
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]

theorem l2_sq (x : Fin n → ℝ) : (l2 x)^2 = ∑ i, (x i)^2 := by
  unfold l2
  rw [EuclideanSpace.real_norm_sq_eq]

theorem l2_nonneg (x : Fin n → ℝ) : 0 ≤ l2 x := norm_nonneg _

theorem l2_add_le (x y : Fin n → ℝ) : l2 (x + y) ≤ l2 x + l2 y := by
  unfold l2
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

theorem l2_sub_le (x y : Fin n → ℝ) : l2 (x - y) ≤ l2 x + l2 y := by
  unfold l2
  rw [WithLp.toLp_sub]
  exact norm_sub_le _ _

theorem l2_smul (c : ℝ) (x : Fin n → ℝ) : l2 (c • x) = |c| * l2 x := by
  unfold l2
  rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

theorem l2_zero : l2 (0 : Fin n → ℝ) = 0 := by
  unfold l2
  rw [WithLp.toLp_zero, norm_zero]

theorem l2_sum_smul_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℝ)
    (v : ι → Fin n → ℝ) : l2 (∑ k ∈ s, c k • v k) ≤ ∑ k ∈ s, |c k| * l2 (v k) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, l2_zero, le_refl]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    calc l2 (c a • v a + ∑ k ∈ s, c k • v k)
        ≤ l2 (c a • v a) + l2 (∑ k ∈ s, c k • v k) := l2_add_le _ _
      _ ≤ |c a| * l2 (v a) + ∑ k ∈ s, |c k| * l2 (v k) := by
        rw [l2_smul]
        exact add_le_add le_rfl ih

/-- Each coordinate is bounded by the Euclidean norm. -/
theorem abs_le_l2 (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ l2 x := by
  rw [l2_eq, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (fun j _ ↦ sq_nonneg (x j)) (mem_univ i))

/-- The supremum norm is bounded by the Euclidean norm. -/
theorem norm_le_l2 (x : Fin n → ℝ) : ‖x‖ ≤ l2 x := by
  rw [pi_norm_le_iff_of_nonneg (l2_nonneg x)]
  intro i
  rw [Real.norm_eq_abs]
  exact abs_le_l2 x i

/-- The Euclidean norm is bounded by `√n` times the supremum norm. -/
theorem l2_le_sqrt_card_mul_norm (x : Fin n → ℝ) : l2 x ≤ Real.sqrt (n:ℝ) * ‖x‖ := by
  rw [l2_eq, ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul (Nat.cast_nonneg n)]
  apply Real.sqrt_le_sqrt
  calc ∑ i, (x i)^2 ≤ ∑ _i : Fin n, ‖x‖^2 := by
        apply sum_le_sum
        intro i _
        rw [← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
    _ = (n:ℝ) * ‖x‖^2 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Cauchy–Schwarz for absolute values. -/
theorem sum_abs_mul_abs_le (v b : Fin n → ℝ) : ∑ i, |v i| * |b i| ≤ l2 v * l2 b := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i ↦ |v i|) (fun i ↦ |b i|)
  simp only [sq_abs] at h
  rw [← l2_sq, ← l2_sq] at h
  have hnn : 0 ≤ l2 v * l2 b := mul_nonneg (l2_nonneg v) (l2_nonneg b)
  rw [← mul_pow] at h
  exact le_of_sq_le_sq h hnn

/-- The operator-norm type bound for a matrix: `∑ᵢ ((A v)ᵢ)² ≤ C² n ∑ⱼ vⱼ²` gives
`‖A v‖₂ ≤ C √n ‖v‖₂`. -/
theorem l2_mulVec_le {p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (C : ℝ) (hC : 0 ≤ C)
    (v : Fin p → ℝ) (h : ∑ i, ((A *ᵥ v) i)^2 ≤ C^2 * (n:ℝ) * ∑ j, (v j)^2) :
    l2 (A *ᵥ v) ≤ C * Real.sqrt (n:ℝ) * l2 v := by
  rw [l2_eq, l2_eq]
  calc Real.sqrt (∑ i, ((A *ᵥ v) i)^2) ≤ Real.sqrt (C^2 * (n:ℝ) * ∑ j, (v j)^2) :=
        Real.sqrt_le_sqrt h
    _ = C * Real.sqrt (n:ℝ) * Real.sqrt (∑ j, (v j)^2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hC]

/-- `(√n)⁻¹ ‖v‖₂ = √(∑ vᵢ²/n)`. -/
theorem inv_sqrt_mul_l2 (v : Fin n → ℝ) :
    (Real.sqrt (n:ℝ))⁻¹ * l2 v = Real.sqrt ((∑ i, (v i)^2)/(n:ℝ)) := by
  rw [l2_eq, Real.sqrt_div' _ (Nat.cast_nonneg n), div_eq_inv_mul]

end L2

/-! ### Elementary facts about `√n` and `n^{1/4}` -/

section Scaling

theorem quarter_sq (n : ℕ) : ((n:ℝ)^((1:ℝ)/4))^2 = Real.sqrt (n:ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

theorem inv_sqrt_eq_inv_quarter_sq (n : ℕ) :
    (Real.sqrt (n:ℝ))⁻¹ = ((n:ℝ)^((1:ℝ)/4))⁻¹ * ((n:ℝ)^((1:ℝ)/4))⁻¹ := by
  rw [← quarter_sq, sq, mul_inv]

theorem tendsto_inv_quarter (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun m ↦ ((N m : ℝ)^((1:ℝ)/4))⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun m ↦ (N m : ℝ)^((1:ℝ)/4)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp
      (tendsto_natCast_atTop_atTop.comp hN)
  exact h.inv_tendsto_atTop

theorem tendsto_inv_sqrt (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun m ↦ (Real.sqrt (N m : ℝ))⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun m ↦ Real.sqrt (N m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)
  exact h.inv_tendsto_atTop

/-- `2 n e^{−√n/2} → 0`. -/
theorem tendsto_coordinate_tail :
    Tendsto (fun n : ℕ ↦ 2 * (n:ℝ) * Real.exp (-(Real.sqrt (n:ℝ))/2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt (n:ℝ)/2) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp h1).const_mul 8
  rw [mul_zero] at h2
  refine h2.congr (fun n ↦ ?_)
  simp only [Function.comp_apply]
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n), neg_div]
  ring

end Scaling

/-! ### The derivative process -/

section Derivative

variable {n : ℕ}

theorem weight_apply (lam : ℝ) (hlam : 0 < lam) (x : ℝ) : (weight lam hlam) x = sigma lam x := rfl

/-- The derivative process `n^{-1/2} ∑ᵢ λ p'(λ(yᵢ − s)) vᵢ eᵢ` with multipliers `v` and
marks `e`. -/
noncomputable def derivProcess (lam : ℝ) (y v e : Fin n → ℝ) (s : ℝ) : ℝ :=
  (Real.sqrt (n:ℝ))⁻¹ * ∑ i, lam * baseFirst (lam * (y i - s)) * v i * e i

/-- `|a - b - c + d| ≤ |a| + |b| + |c| + |d|`. -/
theorem abs_four_le (a b c d : ℝ) : |a - b - c + d| ≤ |a| + |b| + |c| + |d| := by
  rw [abs_le]
  constructor <;> linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b,
    le_abs_self c, neg_abs_le c, le_abs_self d, neg_abs_le d]

/-- **Second-order Taylor bound** for the difference of the smooth processes with orderings
`y + Δ` and `y`: the remainder after the derivative process is at most
`360 λ² n^{-1/2} ‖Δ‖₂² ‖e‖_∞`. -/
theorem abs_process_diff_sub_deriv_le (lam : ℝ) (hlam : 0 < lam) (y Δ e : Fin n → ℝ) (s : ℝ) :
    |process (weight lam hlam) (y + Δ) e s - process (weight lam hlam) y e s -
      derivProcess lam y Δ e s| ≤
      360 * lam^2 * ((Real.sqrt (n:ℝ))⁻¹ * ((l2 Δ)^2 * ‖e‖)) := by
  have hrw : process (weight lam hlam) (y + Δ) e s - process (weight lam hlam) y e s -
      derivProcess lam y Δ e s = (Real.sqrt (n:ℝ))⁻¹ * ∑ i,
        (sigma lam ((y i - s) + Δ i) - sigma lam (y i - s) -
          lam * baseFirst (lam * (y i - s)) * Δ i) * e i := by
    simp only [process, derivProcess, weight_apply, Pi.add_apply, ← mul_sub, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [show y i + Δ i - s = y i - s + Δ i by ring]
    ring
  rw [hrw, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (Real.sqrt (n:ℝ))⁻¹),
    show 360 * lam^2 * ((Real.sqrt (n:ℝ))⁻¹ * ((l2 Δ)^2 * ‖e‖)) =
      (Real.sqrt (n:ℝ))⁻¹ * (360 * lam^2 * (l2 Δ)^2 * ‖e‖) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc |∑ i, (sigma lam ((y i - s) + Δ i) - sigma lam (y i - s) -
          lam * baseFirst (lam * (y i - s)) * Δ i) * e i|
      ≤ ∑ i, |(sigma lam ((y i - s) + Δ i) - sigma lam (y i - s) -
          lam * baseFirst (lam * (y i - s)) * Δ i) * e i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, 360 * lam^2 * (Δ i)^2 * ‖e‖ := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        apply mul_le_mul (sigma_taylor lam (y i - s) (Δ i)) _ (abs_nonneg _) (by positivity)
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm e i
    _ = 360 * lam^2 * (l2 Δ)^2 * ‖e‖ := by
        rw [l2_sq, mul_sum, sum_mul]

/-- The derivative process is linear in the multipliers. -/
theorem derivProcess_sum_smul {ι : Type*} [Fintype ι] (lam : ℝ) (y e : Fin n → ℝ) (s : ℝ)
    (c : ι → ℝ) (v : ι → Fin n → ℝ) :
    derivProcess lam y (∑ k, c k • v k) e s = ∑ k, c k * derivProcess lam y (v k) e s := by
  unfold derivProcess
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro i _
  ring

theorem derivProcess_add (lam : ℝ) (y e v₁ v₂ : Fin n → ℝ) (s : ℝ) :
    derivProcess lam y (v₁ + v₂) e s = derivProcess lam y v₁ e s + derivProcess lam y v₂ e s := by
  unfold derivProcess
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Pi.add_apply]
  ring

/-- A matrix-vector product as a combination of the columns. -/
theorem mulVec_eq_sum_smul {p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (d : Fin p → ℝ) :
    A *ᵥ d = ∑ j, d j • (fun i ↦ A i j) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl (fun j _ ↦ mul_comm _ _)

/-- **Bump decomposition of the derivative process**: with marks `g − b` it is `(15/8) λ` times
the combination of the smooth processes with the two auxiliary weights. -/
theorem derivProcess_eq (lam : ℝ) (hlam : 0 < lam) (y v g b : Fin n → ℝ) (s : ℝ) :
    derivProcess lam y v (g - b) s = (15/8) * lam *
      (process (lowWeight lam hlam) y (fun i ↦ v i * g i) s -
        process (highWeight lam hlam) y (fun i ↦ v i * g i) s -
        process (lowWeight lam hlam) y (fun i ↦ v i * b i) s +
        process (highWeight lam hlam) y (fun i ↦ v i * b i) s) := by
  unfold derivProcess process
  rw [← mul_sub, ← mul_sub, ← mul_add, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib,
    mul_left_comm]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [derivative_decomposition lam hlam, Pi.sub_apply]
  ring

/-- The derivative process at a path index is bounded by the supremum norms of the two
auxiliary smooth paths of the marks `g` plus the deterministic contribution of `b`. -/
theorem abs_derivProcess_le_path {I : Type*} (lam : ℝ) (hlam : 0 < lam) (t : I → ℝ)
    (y v g b : Fin n → ℝ) (i₀ : I) :
    |derivProcess lam y v (g - b) (t i₀)| ≤ (15/8) * lam *
      (‖SmoothMatrices.path (lowWeight lam hlam) t y (fun i ↦ v i * g i)‖ +
        ‖SmoothMatrices.path (highWeight lam hlam) t y (fun i ↦ v i * g i)‖ +
        2 * ((Real.sqrt (n:ℝ))⁻¹ * ∑ i, |v i| * |b i|)) := by
  rw [derivProcess_eq lam hlam, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 15/8 * lam)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 := Consistency.abs_apply_le_norm
    (SmoothMatrices.path (lowWeight lam hlam) t y (fun i ↦ v i * g i)) i₀
  have h2 := Consistency.abs_apply_le_norm
    (SmoothMatrices.path (highWeight lam hlam) t y (fun i ↦ v i * g i)) i₀
  rw [SmoothMatrices.path_apply] at h1 h2
  have h3 := SmoothMatrices.process_abs_bound (lowWeight lam hlam) y (fun i ↦ v i * b i) (t i₀)
  have h4 := SmoothMatrices.process_abs_bound (highWeight lam hlam) y (fun i ↦ v i * b i) (t i₀)
  simp only [abs_mul] at h3 h4
  have h5 := abs_four_le (process (lowWeight lam hlam) y (fun i ↦ v i * g i) (t i₀))
    (process (highWeight lam hlam) y (fun i ↦ v i * g i) (t i₀))
    (process (lowWeight lam hlam) y (fun i ↦ v i * b i) (t i₀))
    (process (highWeight lam hlam) y (fun i ↦ v i * b i) (t i₀))
  linarith

/-- Cauchy–Schwarz bound for the derivative process. -/
theorem abs_derivProcess_le_l2 (lam : ℝ) (hlam : 0 < lam) (y v e : Fin n → ℝ) (s : ℝ) :
    |derivProcess lam y v e s| ≤ 30 * lam * (l2 v * ((Real.sqrt (n:ℝ))⁻¹ * l2 e)) := by
  unfold derivProcess
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (Real.sqrt (n:ℝ))⁻¹)]
  calc (Real.sqrt (n:ℝ))⁻¹ * |∑ i, lam * baseFirst (lam * (y i - s)) * v i * e i|
      ≤ (Real.sqrt (n:ℝ))⁻¹ * ∑ i, 30 * lam * (|v i| * |e i|) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ ↦ ?_))
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hlam]
        calc lam * |baseFirst (lam * (y i - s))| * |v i| * |e i|
            ≤ lam * 30 * |v i| * |e i| := by
              gcongr
              exact MeanFunction.abs_baseFirst_le _
          _ = 30 * lam * (|v i| * |e i|) := by ring
    _ = (Real.sqrt (n:ℝ))⁻¹ * (30 * lam * ∑ i, |v i| * |e i|) := by simp only [mul_sum]
    _ ≤ (Real.sqrt (n:ℝ))⁻¹ * (30 * lam * (l2 v * l2 e)) := by
        gcongr
        exact sum_abs_mul_abs_le v e
    _ = 30 * lam * (l2 v * ((Real.sqrt (n:ℝ))⁻¹ * l2 e)) := by ring

end Derivative

/-! ### Probabilistic ingredients -/

section Probabilistic

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Transfer of a conditional tail bound through independence**: if `X ⟂ Y` and every
`Y`-section of `E` has `P.map Y`-measure at most `c`, then `P{(X, Y) ∈ E} ≤ c`. -/
theorem indep_tail_transfer {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → A) (Y : Ω → B)
    (hX : Measurable X) (hY : Measurable Y) (hXY : IndepFun X Y P)
    (E : Set (A × B)) (hE : MeasurableSet E) (c : ℝ≥0∞)
    (hc : ∀ a, P.map Y (Prod.mk a ⁻¹' E) ≤ c) :
    P {ω | (X ω, Y ω) ∈ E} ≤ c := by
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).1 hXY
  have h1 : P {ω | (X ω, Y ω) ∈ E} = P.map (fun ω ↦ (X ω, Y ω)) E := by
    rw [Measure.map_apply (hX.prodMk hY) hE]
    rfl
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  rw [h1, hmap, Measure.prod_apply hE]
  calc ∫⁻ a, P.map Y (Prod.mk a ⁻¹' E) ∂(P.map X) ≤ ∫⁻ _, c ∂(P.map X) := lintegral_mono hc
    _ = c := by simp

/-- **Conditional supremum tail of a weighted smooth process of the contracted marks**,
transferred to the data space through the independence of the data `(y, u)` and the marks
`Γ ξ` (condition (V2)): the multiplier vector `V (y, u)` may depend continuously on the data. -/
theorem weighted_sup_tail_transfer (P : Measure Ω) [IsProbabilityMeasure P] {n K : ℕ}
    (ξ : Ω → Fin n → ℝ) (hξm : Measurable ξ) (hξ : P.map ξ = standardNormalLaw (Fin n))
    (Γ : Matrix (Fin n) (Fin n) ℝ)
    (hΓ : ∀ x : Fin n → ℝ, (Γ.transpose *ᵥ x) ⬝ᵥ (Γ.transpose *ᵥ x) ≤ x ⬝ᵥ x)
    (y : Ω → Fin n → ℝ) (hy : Measurable y) (u : Ω → Fin K → Fin n → ℝ) (hu : Measurable u)
    (hind : IndepFun (fun ω ↦ (y ω, u ω)) (fun ω ↦ Γ *ᵥ ξ ω) P)
    (w : Weight) (K' : ℕ) (V : (Fin n → ℝ) × (Fin K → Fin n → ℝ) → Fin n → ℝ)
    (hV : Continuous V) :
    P {ω | ∃ s : ℝ, (96*(K':ℝ)+160) * Real.sqrt ((∑ i, (V (y ω, u ω) i)^2)/(n:ℝ)) <
      |(Real.sqrt (n:ℝ))⁻¹ * ∑ i, w (y ω i - s) * V (y ω, u ω) i * (Γ *ᵥ ξ ω) i|} ≤
      ENNReal.ofReal (60/(2:ℝ)^K') := by
  let b : (Fin n → ℝ) × (Fin K → Fin n → ℝ) → ℝ :=
    fun a ↦ (96*(K':ℝ)+160) * Real.sqrt ((∑ i, (V a i)^2)/(n:ℝ))
  let f : ((Fin n → ℝ) × (Fin K → Fin n → ℝ)) × (Fin n → ℝ) → ℝ → ℝ :=
    fun q s ↦ (Real.sqrt (n:ℝ))⁻¹ * ∑ i, w (q.1.1 i - s) * V q.1 i * q.2 i
  have hb : Continuous b :=
    continuous_const.mul (Real.continuous_sqrt.comp
      ((continuous_finsetSum _ (fun i _ ↦ ((continuous_apply i).comp hV).pow 2)).div_const _))
  have hfs (q : ((Fin n → ℝ) × (Fin K → Fin n → ℝ)) × (Fin n → ℝ)) :
      Continuous (fun s ↦ f q s) :=
    continuous_const.mul (continuous_finsetSum _ (fun i _ ↦
      ((w.continuous.comp (continuous_const.sub continuous_id)).mul continuous_const).mul
        continuous_const))
  have hfq (s : ℝ) : Continuous (fun q ↦ f q s) :=
    continuous_const.mul (continuous_finsetSum _ (fun i _ ↦
      ((w.continuous.comp (((continuous_apply i).comp (continuous_fst.comp continuous_fst)).sub
        continuous_const)).mul ((continuous_apply i).comp (hV.comp continuous_fst))).mul
        ((continuous_apply i).comp continuous_snd)))
  let E : Set (((Fin n → ℝ) × (Fin K → Fin n → ℝ)) × (Fin n → ℝ)) :=
    {q | ∃ s : ℝ, b q.1 < |f q s|}
  have hE : MeasurableSet E := by
    have heq : E = ⋃ r : ℚ, {q | b q.1 < |f q r|} := by
      ext q
      simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨s, hs⟩
        have ho : IsOpen {x : ℝ | b q.1 < |f q x|} := isOpen_lt continuous_const (hfs q).abs
        obtain ⟨r, hr⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨s, hs⟩
        exact ⟨r, hr⟩
      · rintro ⟨r, hr⟩
        exact ⟨r, hr⟩
    rw [heq]
    exact MeasurableSet.iUnion (fun r ↦ measurableSet_lt (hb.comp continuous_fst).measurable
      (hfq r).abs.measurable)
  have hΓm : Measurable (fun z : Fin n → ℝ ↦ Γ *ᵥ z) :=
    (continuous_const.matrix_mulVec continuous_id).measurable
  have hmap : P.map (fun ω ↦ Γ *ᵥ ξ ω) = (P.map ξ).map (fun z ↦ Γ *ᵥ z) := by
    rw [Measure.map_map hΓm hξm]
    rfl
  have h := indep_tail_transfer P (fun ω ↦ (y ω, u ω)) (fun ω ↦ Γ *ᵥ ξ ω) (hy.prodMk hu)
    (hΓm.comp hξm) hind E hE (ENNReal.ofReal (60/(2:ℝ)^K')) (fun a ↦ by
      rw [hmap, hξ, Measure.map_apply hΓm (hE.preimage measurable_prodMk_left)]
      exact weighted_smooth_sup_tail w Γ a.1 (V a) hΓ K')
  exact h

/-- **Stochastic boundedness of the auxiliary smooth paths** with data-dependent multipliers
`V (y, u)` whose normalized squared norm `∑ Vᵢ²/n` is bounded in probability, under the
independence of the data `(y, u)` and the marks `Γ ξ`. -/
theorem weighted_path_bounded {I : Type*} (P : Measure Ω) [IsProbabilityMeasure P]
    (t : I → ℝ) (N : ℕ → ℕ) (K : ℕ)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (Γ : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hΓ : ∀ m (x : Fin (N m) → ℝ), ((Γ m).transpose *ᵥ x) ⬝ᵥ ((Γ m).transpose *ᵥ x) ≤ x ⬝ᵥ x)
    (y : (m : ℕ) → Ω → Fin (N m) → ℝ) (hy : ∀ m, Measurable (y m))
    (u : (m : ℕ) → Ω → Fin K → Fin (N m) → ℝ) (hu : ∀ m, Measurable (u m))
    (hind : ∀ m, IndepFun (fun ω ↦ (y m ω, u m ω)) (fun ω ↦ Γ m *ᵥ ξ m ω) P)
    (w : Weight)
    (V : (m : ℕ) → (Fin (N m) → ℝ) × (Fin K → Fin (N m) → ℝ) → Fin (N m) → ℝ)
    (hV : ∀ m, Continuous (V m))
    (hVb : Bounded (fun _ ↦ P) (fun m ω ↦ (∑ i, (V m (y m ω, u m ω) i)^2)/(N m:ℝ))) :
    Bounded (fun _ ↦ P) (fun m ω ↦ SmoothMatrices.path w t (y m ω)
      (fun i ↦ V m (y m ω, u m ω) i * (Γ m *ᵥ ξ m ω) i)) := by
  intro η hη
  obtain ⟨K', hK'⟩ : ∃ K' : ℕ, 60/(2:ℝ)^K' < η/2 := by
    obtain ⟨K', hK'⟩ := pow_unbounded_of_one_lt (120/η) (one_lt_two : (1:ℝ) < 2)
    refine ⟨K', ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hη] at hK'
    linarith
  obtain ⟨C, hC, hCev⟩ := hVb (η/2) (by positivity)
  refine ⟨(96*(K':ℝ)+160) * Real.sqrt C, by positivity, ?_⟩
  filter_upwards [hCev] with m hm
  have hsub : {ω | (96*(K':ℝ)+160) * Real.sqrt C < ‖SmoothMatrices.path w t (y m ω)
        (fun i ↦ V m (y m ω, u m ω) i * (Γ m *ᵥ ξ m ω) i)‖} ⊆
      {ω | C < ‖(∑ i, (V m (y m ω, u m ω) i)^2)/(N m:ℝ)‖} ∪
      {ω | ∃ s : ℝ, (96*(K':ℝ)+160) * Real.sqrt ((∑ i, (V m (y m ω, u m ω) i)^2)/(N m:ℝ)) <
        |(Real.sqrt (N m:ℝ))⁻¹ * ∑ i, w (y m ω i - s) * V m (y m ω, u m ω) i *
          (Γ m *ᵥ ξ m ω) i|} := by
    intro ω hω
    have hω' : (96*(K':ℝ)+160) * Real.sqrt C < ‖SmoothMatrices.path w t (y m ω)
        (fun i ↦ V m (y m ω, u m ω) i * (Γ m *ᵥ ξ m ω) i)‖ := hω
    by_cases hc : C < ‖(∑ i, (V m (y m ω, u m ω) i)^2)/(N m:ℝ)‖
    · exact Or.inl hc
    · right
      rw [not_lt, Real.norm_eq_abs] at hc
      have hle : (∑ i, (V m (y m ω, u m ω) i)^2)/(N m:ℝ) ≤ C := (le_abs_self _).trans hc
      obtain ⟨i₀, hi₀⟩ := Consistency.exists_coord_of_norm_gt _ (by positivity) hω'
      refine ⟨t i₀, ?_⟩
      rw [SmoothMatrices.path_apply, ← weighted_process_eq w (Γ m) (y m ω)
        (V m (y m ω, u m ω)) (t i₀) (ξ m ω)] at hi₀
      calc (96*(K':ℝ)+160) * Real.sqrt ((∑ i, (V m (y m ω, u m ω) i)^2)/(N m:ℝ))
          ≤ (96*(K':ℝ)+160) * Real.sqrt C := by gcongr
        _ < _ := hi₀
  calc P {ω | (96*(K':ℝ)+160) * Real.sqrt C < ‖SmoothMatrices.path w t (y m ω)
          (fun i ↦ V m (y m ω, u m ω) i * (Γ m *ᵥ ξ m ω) i)‖}
      ≤ P {ω | C < ‖(∑ i, (V m (y m ω, u m ω) i)^2)/(N m:ℝ)‖} +
        P {ω | ∃ s : ℝ, (96*(K':ℝ)+160) * Real.sqrt ((∑ i, (V m (y m ω, u m ω) i)^2)/(N m:ℝ)) <
          |(Real.sqrt (N m:ℝ))⁻¹ * ∑ i, w (y m ω i - s) * V m (y m ω, u m ω) i *
            (Γ m *ᵥ ξ m ω) i|} := (measure_mono hsub).trans (measure_union_le _ _)
    _ < ENNReal.ofReal (η/2) + ENNReal.ofReal (η/2) := by
        apply ENNReal.add_lt_add hm
        refine lt_of_le_of_lt (weighted_sup_tail_transfer P (ξ m) (hξm m) (hξ m) (Γ m) (hΓ m)
          (y m) (hy m) (u m) (hu m) (hind m) w K' (V m) (hV m)) ?_
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hK'
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- **The coordinate maximum of the contracted marks grows slower than `n^{1/4}`**, from the
sub-Gaussian union bound. -/
theorem quarter_inv_mul_norm_mulVec_bounded (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (Γ : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hΓ : ∀ m (x : Fin (N m) → ℝ), ((Γ m).transpose *ᵥ x) ⬝ᵥ ((Γ m).transpose *ᵥ x) ≤ x ⬝ᵥ x) :
    Bounded (fun _ ↦ P) (fun m ω ↦ ((N m : ℝ)^((1:ℝ)/4))⁻¹ * ‖Γ m *ᵥ ξ m ω‖) := by
  intro η hη
  refine ⟨1, one_pos, ?_⟩
  have hlim : Tendsto (fun m ↦ ENNReal.ofReal (2 * (N m : ℝ) *
      Real.exp (-(Real.sqrt (N m : ℝ))/2))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_coordinate_tail.comp hN)
    rwa [ENNReal.ofReal_zero] at this
  filter_upwards [hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))] with m hm
  have hq0 : 0 ≤ (N m : ℝ)^((1:ℝ)/4) := by positivity
  have hsub : {ω | 1 < ‖((N m : ℝ)^((1:ℝ)/4))⁻¹ * ‖Γ m *ᵥ ξ m ω‖‖} ⊆
      ξ m ⁻¹' {z | ∃ i, (N m : ℝ)^((1:ℝ)/4) ≤ |(Γ m *ᵥ z) i|} := by
    intro ω hω
    have hω' : 1 < ‖((N m : ℝ)^((1:ℝ)/4))⁻¹ * ‖Γ m *ᵥ ξ m ω‖‖ := hω
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hω'
    have hqpos : 0 < (N m : ℝ)^((1:ℝ)/4) := by
      rcases hq0.eq_or_lt with h | h
      · rw [← h, _root_.inv_zero, zero_mul] at hω'
        exact absurd hω' (by norm_num)
      · exact h
    rw [lt_inv_mul_iff₀ hqpos, mul_one] at hω'
    by_contra hcon
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_le] at hcon
    have : ‖Γ m *ᵥ ξ m ω‖ ≤ (N m : ℝ)^((1:ℝ)/4) := by
      rw [pi_norm_le_iff_of_nonneg hq0]
      intro i
      rw [Real.norm_eq_abs]
      exact (hcon i).le
    linarith
  calc P {ω | 1 < ‖((N m : ℝ)^((1:ℝ)/4))⁻¹ * ‖Γ m *ᵥ ξ m ω‖‖}
      ≤ P (ξ m ⁻¹' {z | ∃ i, (N m : ℝ)^((1:ℝ)/4) ≤ |(Γ m *ᵥ z) i|}) := measure_mono hsub
    _ ≤ P.map (ξ m) {z | ∃ i, (N m : ℝ)^((1:ℝ)/4) ≤ |(Γ m *ᵥ z) i|} :=
        Measure.le_map_apply (hξm m).aemeasurable _
    _ = standardNormalLaw (Fin (N m)) {z | ∃ i, (N m : ℝ)^((1:ℝ)/4) ≤ |(Γ m *ᵥ z) i|} := by
        rw [hξ m]
    _ ≤ ENNReal.ofReal (2 * (N m : ℝ) * Real.exp (-((N m : ℝ)^((1:ℝ)/4))^2/2)) :=
        contraction_coordinate_max_tail (Γ m) (hΓ m) hq0
    _ = ENNReal.ofReal (2 * (N m : ℝ) * Real.exp (-(Real.sqrt (N m : ℝ))/2)) := by
        rw [quarter_sq]
    _ < ENNReal.ofReal η := hm

/-- **Markov bound for the squared Euclidean norm of the contracted marks**:
`P{∑ (Γ ξ)ᵢ² > s} ≤ n/s`, since `E ∑ (Γ ξ)ᵢ² = tr(Γ Γᵀ) ≤ n`. -/
theorem sum_sq_tail {n : ℕ} (Γ : Matrix (Fin n) (Fin n) ℝ)
    (hΓ : ∀ x : Fin n → ℝ, (Γ.transpose *ᵥ x) ⬝ᵥ (Γ.transpose *ᵥ x) ≤ x ⬝ᵥ x)
    {s : ℝ} (hs : 0 < s) :
    standardNormalLaw (Fin n) {ξ | s < ∑ i, ((Γ *ᵥ ξ) i)^2} ≤ ENNReal.ofReal ((n:ℝ)/s) := by
  set P := standardNormalLaw (Fin n) with hP
  have hf : Integrable (fun ξ ↦ ∑ i, ((Γ *ᵥ ξ) i)^2) P :=
    integrable_finsetSum _ (fun i _ ↦ SecondarySufficient.coordinate_sq_integrable Γ i)
  have hnn : 0 ≤ᵐ[P] (fun ξ ↦ ∑ i, ((Γ *ᵥ ξ) i)^2) :=
    Eventually.of_forall (fun ξ ↦ sum_nonneg (fun i _ ↦ sq_nonneg _))
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hnn hf s
  have hintegral : ∫ ξ, ∑ i, ((Γ *ᵥ ξ) i)^2 ∂P ≤ (n:ℝ) := by
    rw [hP, SecondarySufficient.sum_sq_second_moment]
    calc (Γ * Γ.transpose).trace = ∑ i, (Γ * Γ.transpose) i i := rfl
      _ ≤ ∑ _i : Fin n, (1:ℝ) := sum_le_sum (fun i _ ↦ gram_diag_le_one Γ hΓ i)
      _ = (n:ℝ) := by simp
  have hreal : P.real {ξ | s < ∑ i, ((Γ *ᵥ ξ) i)^2} ≤ (n:ℝ)/s := by
    rw [le_div_iff₀ hs]
    calc P.real {ξ | s < ∑ i, ((Γ *ᵥ ξ) i)^2} * s
        = s * P.real {ξ | s < ∑ i, ((Γ *ᵥ ξ) i)^2} := mul_comm _ _
      _ ≤ s * P.real {ξ | s ≤ ∑ i, ((Γ *ᵥ ξ) i)^2} := by
          apply mul_le_mul_of_nonneg_left _ hs.le
          exact measureReal_mono (Set.ofPred_subset_ofPred.mpr (fun ξ hξ ↦ le_of_lt hξ))
      _ ≤ ∫ ξ, ∑ i, ((Γ *ᵥ ξ) i)^2 ∂P := hmarkov
      _ ≤ (n:ℝ) := hintegral
  calc P {ξ | s < ∑ i, ((Γ *ᵥ ξ) i)^2}
      = ENNReal.ofReal (P.real {ξ | s < ∑ i, ((Γ *ᵥ ξ) i)^2}) :=
        (ofReal_measureReal (by finiteness)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- `n^{-1/2} ‖Γ ξ‖₂` is bounded in probability. -/
theorem inv_sqrt_l2_mulVec_bounded (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (Γ : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hΓ : ∀ m (x : Fin (N m) → ℝ), ((Γ m).transpose *ᵥ x) ⬝ᵥ ((Γ m).transpose *ᵥ x) ≤ x ⬝ᵥ x) :
    Bounded (fun _ ↦ P) (fun m ω ↦ (Real.sqrt (N m : ℝ))⁻¹ * l2 (Γ m *ᵥ ξ m ω)) := by
  intro η hη
  refine ⟨Real.sqrt (2/η), by positivity, ?_⟩
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with m hm
  have hn : (0:ℝ) < N m := by exact_mod_cast hm
  have hspos : 0 < (N m : ℝ) * (2/η) := by positivity
  have hsub : {ω | Real.sqrt (2/η) < ‖(Real.sqrt (N m : ℝ))⁻¹ * l2 (Γ m *ᵥ ξ m ω)‖} ⊆
      ξ m ⁻¹' {z | (N m : ℝ) * (2/η) < ∑ i, ((Γ m *ᵥ z) i)^2} := by
    intro ω hω
    have hω' : Real.sqrt (2/η) < ‖(Real.sqrt (N m : ℝ))⁻¹ * l2 (Γ m *ᵥ ξ m ω)‖ := hω
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (l2_nonneg _)),
      inv_sqrt_mul_l2, Real.sqrt_lt_sqrt_iff (by positivity), lt_div_iff₀ hn] at hω'
    show (N m : ℝ) * (2/η) < ∑ i, ((Γ m *ᵥ ξ m ω) i)^2
    rw [mul_comm]
    exact hω'
  calc P {ω | Real.sqrt (2/η) < ‖(Real.sqrt (N m : ℝ))⁻¹ * l2 (Γ m *ᵥ ξ m ω)‖}
      ≤ P (ξ m ⁻¹' {z | (N m : ℝ) * (2/η) < ∑ i, ((Γ m *ᵥ z) i)^2}) := measure_mono hsub
    _ ≤ P.map (ξ m) {z | (N m : ℝ) * (2/η) < ∑ i, ((Γ m *ᵥ z) i)^2} :=
        Measure.le_map_apply (hξm m).aemeasurable _
    _ = standardNormalLaw (Fin (N m)) {z | (N m : ℝ) * (2/η) < ∑ i, ((Γ m *ᵥ z) i)^2} := by
        rw [hξ m]
    _ ≤ ENNReal.ofReal ((N m : ℝ)/((N m : ℝ) * (2/η))) := sum_sq_tail (Γ m) (hΓ m) hspos
    _ < ENNReal.ofReal η := by
        rw [ENNReal.ofReal_lt_ofReal_iff hη, div_lt_iff₀ hspos]
        have : η * ((N m : ℝ) * (2/η)) = 2 * (N m : ℝ) := by
          field_simp
        linarith

end Probabilistic

/-! ### Deterministic bounds for the `B_X d` terms -/

section Deterministic

variable {n p : ℕ}

/-- `‖A d‖₂ ≤ C √p ‖√n d‖_∞` under the normalized design bound. -/
theorem l2_mulVec_le_norm_smul (A : Matrix (Fin n) (Fin p) ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hA : ∀ v : Fin p → ℝ, ∑ i, ((A *ᵥ v) i)^2 ≤ C^2 * (n:ℝ) * ∑ j, (v j)^2) (d : Fin p → ℝ) :
    l2 (A *ᵥ d) ≤ C * Real.sqrt (p:ℝ) * ‖Real.sqrt (n:ℝ) • d‖ := by
  calc l2 (A *ᵥ d) ≤ C * Real.sqrt (n:ℝ) * l2 d := l2_mulVec_le A C hC d (hA d)
    _ ≤ C * Real.sqrt (n:ℝ) * (Real.sqrt (p:ℝ) * ‖d‖) :=
        mul_le_mul_of_nonneg_left (l2_le_sqrt_card_mul_norm d) (by positivity)
    _ = C * Real.sqrt (p:ℝ) * ‖Real.sqrt (n:ℝ) • d‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        ring

/-- The `B_X d` contribution to a derivative process with multipliers `v` is bounded by
`CB √p √(∑ vᵢ²/n) ‖√n d‖_∞`. -/
theorem bx_term_le (BX : Matrix (Fin n) (Fin p) ℝ) (CB : ℝ) (hCB : 0 ≤ CB)
    (hBX : ∀ v : Fin p → ℝ, ∑ i, ((BX *ᵥ v) i)^2 ≤ CB^2 * (n:ℝ) * ∑ j, (v j)^2)
    (v : Fin n → ℝ) (d : Fin p → ℝ) :
    (Real.sqrt (n:ℝ))⁻¹ * ∑ i, |v i| * |(BX *ᵥ d) i| ≤
      CB * Real.sqrt (p:ℝ) * (Real.sqrt ((∑ i, (v i)^2)/(n:ℝ)) * ‖Real.sqrt (n:ℝ) • d‖) := by
  calc (Real.sqrt (n:ℝ))⁻¹ * ∑ i, |v i| * |(BX *ᵥ d) i|
      ≤ (Real.sqrt (n:ℝ))⁻¹ * (l2 v * l2 (BX *ᵥ d)) :=
        mul_le_mul_of_nonneg_left (sum_abs_mul_abs_le _ _) (by positivity)
    _ ≤ (Real.sqrt (n:ℝ))⁻¹ * (l2 v * (CB * Real.sqrt (p:ℝ) * ‖Real.sqrt (n:ℝ) • d‖)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left (l2_mulVec_le_norm_smul BX CB hCB hBX d) (l2_nonneg v)
    _ = CB * Real.sqrt (p:ℝ) * (((Real.sqrt (n:ℝ))⁻¹ * l2 v) * ‖Real.sqrt (n:ℝ) • d‖) := by
        ring
    _ = CB * Real.sqrt (p:ℝ) * (Real.sqrt ((∑ i, (v i)^2)/(n:ℝ)) * ‖Real.sqrt (n:ℝ) • d‖) := by
        rw [inv_sqrt_mul_l2]

/-- The normalized squared column norms of a matrix with the normalized design bound are at
most `C²`. -/
theorem column_sq_div_le (A : Matrix (Fin n) (Fin p) ℝ) (C : ℝ)
    (hA : ∀ v : Fin p → ℝ, ∑ i, ((A *ᵥ v) i)^2 ≤ C^2 * (n:ℝ) * ∑ j, (v j)^2) (j : Fin p) :
    (∑ i, (A i j)^2)/(n:ℝ) ≤ C^2 := by
  have h := hA (Pi.single j 1)
  rw [Matrix.mulVec_single_one] at h
  simp [Pi.single_apply] at h
  exact div_le_of_le_mul₀ (Nat.cast_nonneg n) (by positivity) h

end Deterministic

/-! ### The main theorem -/

section Main

variable {Ω I : Type*} [MeasurableSpace Ω]

/-- **Ordering replacement for the quintic smooth weights.** Under the expansion (V1)
`ŷ = y + M d + ∑ₖ γₖ uₖ + r` of the fitted ordering with root-`n` coefficients `d, γ`, a
bounded design `M`, normalized multipliers `uₖ` and an `ℓ₂`-small remainder `r`; the
independence (V2) of the data `(y, u)` from the marks `Γ ξ`; and the
normalized design bound (V3) on `B_X`: the ordering-replacement remainder of the smooth
secondary process with marks `ē = Γ ξ − B_X d` vanishes uniformly in the index set, in
outer probability. -/
theorem ordering_replacement_smooth
    (P : Measure Ω) [IsProbabilityMeasure P]
    (t : I → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (p K : ℕ)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (Γ : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hΓ : ∀ m (x : Fin (N m) → ℝ), ((Γ m).transpose *ᵥ x) ⬝ᵥ ((Γ m).transpose *ᵥ x) ≤ x ⬝ᵥ x)
    (y : (m : ℕ) → Ω → Fin (N m) → ℝ) (hy : ∀ m, Measurable (y m))
    (u : (m : ℕ) → Ω → Fin K → Fin (N m) → ℝ) (hu : ∀ m, Measurable (u m))
    (hind : ∀ m, IndepFun (fun ω ↦ (y m ω, u m ω)) (fun ω ↦ Γ m *ᵥ ξ m ω) P)
    (d : (m : ℕ) → Ω → Fin p → ℝ) (γ : (m : ℕ) → Ω → Fin K → ℝ)
    (r : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (M : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CM : ℝ) (hCM : 0 ≤ CM)
    (hM : ∀ m (v : Fin p → ℝ), ∑ i, ((M m *ᵥ v) i)^2 ≤ CM^2 * (N m : ℝ) * ∑ j, (v j)^2)
    (BX : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CB : ℝ) (hCB : 0 ≤ CB)
    (hBX : ∀ m (v : Fin p → ℝ), ∑ i, ((BX m *ᵥ v) i)^2 ≤ CB^2 * (N m : ℝ) * ∑ j, (v j)^2)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • d m ω))
    (hγ : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • γ m ω))
    (hu2 : Bounded (fun _ ↦ P) (fun m ω (k : Fin K) ↦ (N m : ℝ)⁻¹ * ∑ i, (u m ω k i)^2))
    (hr : Small (fun _ ↦ P) (fun m ω ↦ Real.sqrt (∑ i, (r m ω i)^2))) :
    let yhat := fun m ω ↦ y m ω + M m *ᵥ d m ω + ∑ k, γ m ω k • u m ω k + r m ω
    let ebar := fun m ω ↦ Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω
    Small (fun _ ↦ P) (fun m ω ↦
      SmoothMatrices.path (weight lam hlam) t (yhat m ω) (ebar m ω) -
      SmoothMatrices.path (weight lam hlam) t (y m ω) (ebar m ω)) := by
  intro yhat ebar
  simp only [yhat, ebar]
  /- The perturbation of the ordering. -/
  set Δ : (m : ℕ) → Ω → Fin (N m) → ℝ :=
    fun m ω ↦ M m *ᵥ d m ω + ∑ k, γ m ω k • u m ω k + r m ω with hΔ
  have hre : ∀ m ω, y m ω + M m *ᵥ d m ω + ∑ k, γ m ω k • u m ω k + r m ω = y m ω + Δ m ω := by
    intro m ω
    simp only [hΔ, add_assoc]
  simp only [hre]
  /- Deterministic null sequences. -/
  have hsn : Small (fun _ ↦ P) (fun m (_ : Ω) ↦ (Real.sqrt (N m : ℝ))⁻¹) :=
    small_of_tendsto_zero _ _ (tendsto_inv_sqrt N hN)
  have hqn : Small (fun _ ↦ P) (fun m (_ : Ω) ↦ ((N m : ℝ)^((1:ℝ)/4))⁻¹) :=
    small_of_tendsto_zero _ _ (tendsto_inv_quarter N hN)
  have hev : ∀ᶠ m in atTop, 0 < N m := hN.eventually (eventually_gt_atTop 0)
  /- Bounded coefficients. -/
  have hdn : Bounded (fun _ ↦ P) (fun m ω ↦ ‖Real.sqrt (N m : ℝ) • d m ω‖) :=
    bounded_norm _ _ hd
  have hdj : ∀ j, Bounded (fun _ ↦ P) (fun m ω ↦ |Real.sqrt (N m : ℝ) * d m ω j|) := by
    intro j
    apply bounded_of_norm_le _ _ _ hd
    intro m ω
    rw [Real.norm_eq_abs, abs_abs]
    have := norm_le_pi_norm (Real.sqrt (N m : ℝ) • d m ω) j
    simpa only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] using this
  have hγk : ∀ k, Bounded (fun _ ↦ P) (fun m ω ↦ |Real.sqrt (N m : ℝ) * γ m ω k|) := by
    intro k
    apply bounded_of_norm_le _ _ _ hγ
    intro m ω
    rw [Real.norm_eq_abs, abs_abs]
    have := norm_le_pi_norm (Real.sqrt (N m : ℝ) • γ m ω) k
    simpa only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] using this
  have hu2k : ∀ k, Bounded (fun _ ↦ P) (fun m ω ↦ (∑ i, (u m ω k i)^2)/(N m : ℝ)) := by
    intro k
    apply bounded_of_norm_le _ _ _ hu2
    intro m ω
    rw [div_eq_inv_mul]
    exact norm_le_pi_norm (fun k ↦ (N m : ℝ)⁻¹ * ∑ i, (u m ω k i)^2) k
  have hMj : ∀ j, Bounded (fun _ ↦ P) (fun m ω ↦ (∑ i, (M m i j)^2)/(N m : ℝ)) := by
    intro j
    apply bounded_of_norm_le _ _ _ (bounded_const _ (CM^2))
    intro m ω
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    exact column_sq_div_le (M m) CM (hM m) j
  /- The contracted marks. -/
  have hS : Bounded (fun _ ↦ P) (fun m ω ↦ (Real.sqrt (N m : ℝ))⁻¹ * l2 (Γ m *ᵥ ξ m ω)) :=
    inv_sqrt_l2_mulVec_bounded P N hN ξ hξm hξ Γ hΓ
  have hQ : Bounded (fun _ ↦ P) (fun m ω ↦ ((N m : ℝ)^((1:ℝ)/4))⁻¹ * ‖Γ m *ᵥ ξ m ω‖) :=
    quarter_inv_mul_norm_mulVec_bounded P N hN ξ hξm hξ Γ hΓ
  have hrs : Small (fun _ ↦ P) (fun m ω ↦ l2 (r m ω)) := by simpa only [l2_eq] using hr
  /- `‖Δ‖₂` is bounded in probability. -/
  have hΔb : Bounded (fun _ ↦ P) (fun m ω ↦ l2 (Δ m ω)) := by
    apply bounded_of_norm_le_eventually _ _ (fun m ω ↦
      CM * Real.sqrt (p:ℝ) * ‖Real.sqrt (N m : ℝ) • d m ω‖ +
      ∑ k, |Real.sqrt (N m : ℝ) * γ m ω k| * Real.sqrt ((∑ i, (u m ω k i)^2)/(N m : ℝ)) +
      l2 (r m ω))
    · exact bounded_add _ _ _ (bounded_add _ _ _ (bounded_const_mul _ _ hdn _)
        (bounded_sum _ univ _ (fun k _ ↦ bounded_mul _ _ _ (hγk k) (bounded_sqrt _ _ (hu2k k)))))
        (small_bounded _ _ hrs)
    · filter_upwards [hev] with m hm
      intro ω
      have hn : (0:ℝ) < N m := by exact_mod_cast hm
      have hsn0 : Real.sqrt (N m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
      rw [Real.norm_eq_abs, abs_of_nonneg (l2_nonneg _), Real.norm_eq_abs]
      refine le_trans ?_ (le_abs_self _)
      have h1 : l2 (M m *ᵥ d m ω) ≤ CM * Real.sqrt (p:ℝ) * ‖Real.sqrt (N m : ℝ) • d m ω‖ :=
        l2_mulVec_le_norm_smul (M m) CM hCM (hM m) (d m ω)
      have h2 : l2 (∑ k, γ m ω k • u m ω k) ≤
          ∑ k, |Real.sqrt (N m : ℝ) * γ m ω k| * Real.sqrt ((∑ i, (u m ω k i)^2)/(N m : ℝ)) := by
        refine (l2_sum_smul_le _ _ _).trans (le_of_eq (sum_congr rfl (fun k _ ↦ ?_)))
        rw [← inv_sqrt_mul_l2, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        calc |γ m ω k| * l2 (u m ω k)
            = (Real.sqrt (N m : ℝ) * (Real.sqrt (N m : ℝ))⁻¹) * (|γ m ω k| * l2 (u m ω k)) := by
              rw [mul_inv_cancel₀ hsn0, one_mul]
          _ = Real.sqrt (N m : ℝ) * |γ m ω k| * ((Real.sqrt (N m : ℝ))⁻¹ * l2 (u m ω k)) := by
              ring
      calc l2 (Δ m ω) = l2 (M m *ᵥ d m ω + ∑ k, γ m ω k • u m ω k + r m ω) := by simp only [hΔ]
        _ ≤ l2 (M m *ᵥ d m ω + ∑ k, γ m ω k • u m ω k) + l2 (r m ω) := l2_add_le _ _
        _ ≤ l2 (M m *ᵥ d m ω) + l2 (∑ k, γ m ω k • u m ω k) + l2 (r m ω) :=
            add_le_add (l2_add_le _ _) le_rfl
        _ ≤ _ := add_le_add (add_le_add h1 h2) le_rfl
  have hΔ2 : Bounded (fun _ ↦ P) (fun m ω ↦ (l2 (Δ m ω))^2) := by
    simpa only [sq] using bounded_mul _ _ _ hΔb hΔb
  /- The auxiliary smooth paths with multipliers `M_j` and `u_k`. -/
  have hpathM : ∀ (w' : Weight) (j : Fin p), Bounded (fun _ ↦ P) (fun m ω ↦
      ‖SmoothMatrices.path w' t (y m ω) (fun i ↦ M m i j * (Γ m *ᵥ ξ m ω) i)‖) := by
    intro w' j
    exact bounded_norm _ _ (weighted_path_bounded P t N K ξ hξm hξ Γ hΓ y hy u hu hind w'
      (fun m _ ↦ fun i ↦ M m i j) (fun _ ↦ continuous_const) (hMj j))
  have hpathu : ∀ (w' : Weight) (k : Fin K), Bounded (fun _ ↦ P) (fun m ω ↦
      ‖SmoothMatrices.path w' t (y m ω) (fun i ↦ u m ω k i * (Γ m *ᵥ ξ m ω) i)‖) := by
    intro w' k
    exact bounded_norm _ _ (weighted_path_bounded P t N K ξ hξm hξ Γ hΓ y hy u hu hind w'
      (fun m a ↦ a.2 k) (fun _ ↦ (continuous_apply k).comp continuous_snd) (hu2k k))
  /- The deterministic `B_X d` terms. -/
  have hbx : ∀ (v : (m : ℕ) → Ω → Fin (N m) → ℝ),
      Bounded (fun _ ↦ P) (fun m ω ↦ (∑ i, (v m ω i)^2)/(N m : ℝ)) →
      Bounded (fun _ ↦ P) (fun m ω ↦
        (Real.sqrt (N m : ℝ))⁻¹ * ∑ i, |v m ω i| * |(BX m *ᵥ d m ω) i|) := by
    intro v hv
    apply bounded_of_norm_le _ _ _ (bounded_const_mul _ _
      (bounded_mul _ _ _ (bounded_sqrt _ _ hv) hdn) (CB * Real.sqrt (p:ℝ)))
    intro m ω
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (bx_term_le (BX m) CB hCB (hBX m) (v m ω) (d m ω)).trans (le_abs_self _)
  /- The bound `A v` for the derivative process with multipliers `v`. -/
  set A : (m : ℕ) → Ω → (Fin (N m) → ℝ) → ℝ := fun m ω v ↦ (15/8) * lam *
    (‖SmoothMatrices.path (lowWeight lam hlam) t (y m ω) (fun i ↦ v i * (Γ m *ᵥ ξ m ω) i)‖ +
      ‖SmoothMatrices.path (highWeight lam hlam) t (y m ω) (fun i ↦ v i * (Γ m *ᵥ ξ m ω) i)‖ +
      2 * ((Real.sqrt (N m : ℝ))⁻¹ * ∑ i, |v i| * |(BX m *ᵥ d m ω) i|)) with hA
  have hAM : ∀ j, Bounded (fun _ ↦ P) (fun m ω ↦ A m ω (fun i ↦ M m i j)) := by
    intro j
    exact bounded_const_mul _ _ (bounded_add _ _ _ (bounded_add _ _ _ (hpathM _ j) (hpathM _ j))
      (bounded_const_mul _ _ (hbx (fun m _ ↦ fun i ↦ M m i j) (hMj j)) 2)) _
  have hAu : ∀ k, Bounded (fun _ ↦ P) (fun m ω ↦ A m ω (u m ω k)) := by
    intro k
    exact bounded_const_mul _ _ (bounded_add _ _ _ (bounded_add _ _ _ (hpathu _ k) (hpathu _ k))
      (bounded_const_mul _ _ (hbx (fun m ω ↦ u m ω k) (hu2k k)) 2)) _
  /- The dominating real sequence. -/
  set T : ℕ → Ω → ℝ := fun m ω ↦
    ∑ j, ((Real.sqrt (N m : ℝ))⁻¹ * |Real.sqrt (N m : ℝ) * d m ω j|) * A m ω (fun i ↦ M m i j) +
    ∑ k, ((Real.sqrt (N m : ℝ))⁻¹ * |Real.sqrt (N m : ℝ) * γ m ω k|) * A m ω (u m ω k) +
    30 * lam * (l2 (r m ω) * ((Real.sqrt (N m : ℝ))⁻¹ * l2 (Γ m *ᵥ ξ m ω) +
      CB * Real.sqrt (p:ℝ) * ((Real.sqrt (N m : ℝ))⁻¹ * ‖Real.sqrt (N m : ℝ) • d m ω‖))) +
    360 * lam^2 * ((((N m : ℝ)^((1:ℝ)/4))⁻¹ * (l2 (Δ m ω))^2) *
        (((N m : ℝ)^((1:ℝ)/4))⁻¹ * ‖Γ m *ᵥ ξ m ω‖) +
      ((Real.sqrt (N m : ℝ))⁻¹ * (l2 (Δ m ω))^2) *
        (CB * Real.sqrt (p:ℝ) * ‖Real.sqrt (N m : ℝ) • d m ω‖)) with hT
  have hTs : Small (fun _ ↦ P) T := by
    refine small_add _ _ _ (small_add _ _ _ (small_add _ _ _ ?_ ?_) ?_) ?_
    · exact small_sum _ univ _ (fun j _ ↦ small_mul_bounded _ _ _
        (small_mul_bounded _ _ _ hsn (hdj j)) (hAM j))
    · exact small_sum _ univ _ (fun k _ ↦ small_mul_bounded _ _ _
        (small_mul_bounded _ _ _ hsn (hγk k)) (hAu k))
    · exact small_const_mul _ _ (small_mul_bounded _ _ _ hrs (bounded_add _ _ _ hS
        (bounded_const_mul _ _ (small_bounded _ _ (small_mul_bounded _ _ _ hsn hdn)) _))) _
    · exact small_const_mul _ _ (small_add _ _ _
        (small_mul_bounded _ _ _ (small_mul_bounded _ _ _ hqn hΔ2) hQ)
        (small_mul_bounded _ _ _ (small_mul_bounded _ _ _ hsn hΔ2) (bounded_const_mul _ _ hdn _))) _
  /- The pointwise domination, for `n ≥ 1`. -/
  apply small_of_norm_le_eventually _ _ T hTs
  filter_upwards [hev] with m hm
  intro ω
  have hn : (0:ℝ) < N m := by exact_mod_cast hm
  have hsn0 : Real.sqrt (N m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
  have hT0 : 0 ≤ T m ω := by
    simp only [hT, hA, l2]
    positivity
  show ‖SmoothMatrices.path (weight lam hlam) t (y m ω + Δ m ω)
      (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω) -
    SmoothMatrices.path (weight lam hlam) t (y m ω) (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω)‖ ≤ ‖T m ω‖
  rw [Real.norm_eq_abs (T m ω), abs_of_nonneg hT0]
  apply lp.norm_le_of_forall_le hT0
  intro i
  rw [lp.coeFn_sub, Pi.sub_apply, SmoothMatrices.path_apply, SmoothMatrices.path_apply,
    Real.norm_eq_abs]
  set s := t i with hs
  set g := Γ m *ᵥ ξ m ω with hg
  set b := BX m *ᵥ d m ω with hb
  /- The first-order pieces. -/
  have hMj' : ∀ j, |derivProcess lam (y m ω) (fun i ↦ M m i j) (g - b) s| ≤
      A m ω (fun i ↦ M m i j) := by
    intro j
    simp only [hA]
    exact abs_derivProcess_le_path lam hlam t (y m ω) (fun i ↦ M m i j) g b i
  have huk' : ∀ k, |derivProcess lam (y m ω) (u m ω k) (g - b) s| ≤ A m ω (u m ω k) := by
    intro k
    simp only [hA]
    exact abs_derivProcess_le_path lam hlam t (y m ω) (u m ω k) g b i
  have hr' := abs_derivProcess_le_l2 lam hlam (y m ω) (r m ω) (g - b) s
  have h0 := abs_process_diff_sub_deriv_le lam hlam (y m ω) (Δ m ω) (g - b) s
  have hsplit : derivProcess lam (y m ω) (Δ m ω) (g - b) s =
      ∑ j, d m ω j * derivProcess lam (y m ω) (fun i ↦ M m i j) (g - b) s +
      ∑ k, γ m ω k * derivProcess lam (y m ω) (u m ω k) (g - b) s +
      derivProcess lam (y m ω) (r m ω) (g - b) s := by
    simp only [hΔ]
    rw [derivProcess_add, derivProcess_add, mulVec_eq_sum_smul, derivProcess_sum_smul,
      derivProcess_sum_smul]
  have h1 : |∑ j, d m ω j * derivProcess lam (y m ω) (fun i ↦ M m i j) (g - b) s| ≤
      ∑ j, ((Real.sqrt (N m : ℝ))⁻¹ * |Real.sqrt (N m : ℝ) * d m ω j|) *
        A m ω (fun i ↦ M m i j) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _ ↦ ?_))
    rw [abs_mul, abs_mul (Real.sqrt _), abs_of_nonneg (Real.sqrt_nonneg _),
      inv_mul_cancel_left₀ hsn0]
    exact mul_le_mul_of_nonneg_left (hMj' j) (abs_nonneg _)
  have h2 : |∑ k, γ m ω k * derivProcess lam (y m ω) (u m ω k) (g - b) s| ≤
      ∑ k, ((Real.sqrt (N m : ℝ))⁻¹ * |Real.sqrt (N m : ℝ) * γ m ω k|) * A m ω (u m ω k) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun k _ ↦ ?_))
    rw [abs_mul, abs_mul (Real.sqrt _), abs_of_nonneg (Real.sqrt_nonneg _),
      inv_mul_cancel_left₀ hsn0]
    exact mul_le_mul_of_nonneg_left (huk' k) (abs_nonneg _)
  /- The marks. -/
  have hb2 : l2 b ≤ CB * Real.sqrt (p:ℝ) * ‖Real.sqrt (N m : ℝ) • d m ω‖ :=
    l2_mulVec_le_norm_smul (BX m) CB hCB (hBX m) (d m ω)
  have hbn : ‖b‖ ≤ CB * Real.sqrt (p:ℝ) * ‖Real.sqrt (N m : ℝ) • d m ω‖ :=
    (norm_le_l2 b).trans hb2
  have he1 : (Real.sqrt (N m : ℝ))⁻¹ * l2 (g - b) ≤ (Real.sqrt (N m : ℝ))⁻¹ * l2 g +
      CB * Real.sqrt (p:ℝ) * ((Real.sqrt (N m : ℝ))⁻¹ * ‖Real.sqrt (N m : ℝ) • d m ω‖) := by
    calc (Real.sqrt (N m : ℝ))⁻¹ * l2 (g - b)
        ≤ (Real.sqrt (N m : ℝ))⁻¹ * (l2 g + l2 b) :=
          mul_le_mul_of_nonneg_left (l2_sub_le g b) (by positivity)
      _ ≤ (Real.sqrt (N m : ℝ))⁻¹ *
          (l2 g + CB * Real.sqrt (p:ℝ) * ‖Real.sqrt (N m : ℝ) • d m ω‖) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hb2) (by positivity)
      _ = _ := by ring
  have he2 : ‖g - b‖ ≤ ‖g‖ + CB * Real.sqrt (p:ℝ) * ‖Real.sqrt (N m : ℝ) • d m ω‖ :=
    (norm_sub_le g b).trans (add_le_add le_rfl hbn)
  have hB3 : 30 * lam * (l2 (r m ω) * ((Real.sqrt (N m : ℝ))⁻¹ * l2 (g - b))) ≤
      30 * lam * (l2 (r m ω) * ((Real.sqrt (N m : ℝ))⁻¹ * l2 g +
        CB * Real.sqrt (p:ℝ) * ((Real.sqrt (N m : ℝ))⁻¹ * ‖Real.sqrt (N m : ℝ) • d m ω‖))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he1 (l2_nonneg _)) (by positivity)
  have hB4 : 360 * lam^2 * ((Real.sqrt (N m : ℝ))⁻¹ * ((l2 (Δ m ω))^2 * ‖g - b‖)) ≤
      360 * lam^2 * ((((N m : ℝ)^((1:ℝ)/4))⁻¹ * (l2 (Δ m ω))^2) *
          (((N m : ℝ)^((1:ℝ)/4))⁻¹ * ‖g‖) +
        ((Real.sqrt (N m : ℝ))⁻¹ * (l2 (Δ m ω))^2) *
          (CB * Real.sqrt (p:ℝ) * ‖Real.sqrt (N m : ℝ) • d m ω‖)) := by
    calc 360 * lam^2 * ((Real.sqrt (N m : ℝ))⁻¹ * ((l2 (Δ m ω))^2 * ‖g - b‖))
        ≤ 360 * lam^2 * ((Real.sqrt (N m : ℝ))⁻¹ * ((l2 (Δ m ω))^2 *
            (‖g‖ + CB * Real.sqrt (p:ℝ) * ‖Real.sqrt (N m : ℝ) • d m ω‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left he2 (sq_nonneg _)) (by positivity)) (by positivity)
      _ = _ := by
          rw [inv_sqrt_eq_inv_quarter_sq]
          ring
  /- Assemble. -/
  have htri : |∑ j, d m ω j * derivProcess lam (y m ω) (fun i ↦ M m i j) (g - b) s +
      ∑ k, γ m ω k * derivProcess lam (y m ω) (u m ω k) (g - b) s +
      derivProcess lam (y m ω) (r m ω) (g - b) s| ≤
      |∑ j, d m ω j * derivProcess lam (y m ω) (fun i ↦ M m i j) (g - b) s| +
      |∑ k, γ m ω k * derivProcess lam (y m ω) (u m ω k) (g - b) s| +
      |derivProcess lam (y m ω) (r m ω) (g - b) s| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  calc |process (weight lam hlam) (y m ω + Δ m ω) (g - b) s -
        process (weight lam hlam) (y m ω) (g - b) s|
      = |(∑ j, d m ω j * derivProcess lam (y m ω) (fun i ↦ M m i j) (g - b) s +
          ∑ k, γ m ω k * derivProcess lam (y m ω) (u m ω k) (g - b) s +
          derivProcess lam (y m ω) (r m ω) (g - b) s) +
        (process (weight lam hlam) (y m ω + Δ m ω) (g - b) s -
          process (weight lam hlam) (y m ω) (g - b) s -
          derivProcess lam (y m ω) (Δ m ω) (g - b) s)| := by
        congr 1
        rw [hsplit]
        ring
    _ ≤ |∑ j, d m ω j * derivProcess lam (y m ω) (fun i ↦ M m i j) (g - b) s +
          ∑ k, γ m ω k * derivProcess lam (y m ω) (u m ω k) (g - b) s +
          derivProcess lam (y m ω) (r m ω) (g - b) s| +
        |process (weight lam hlam) (y m ω + Δ m ω) (g - b) s -
          process (weight lam hlam) (y m ω) (g - b) s -
          derivProcess lam (y m ω) (Δ m ω) (g - b) s| := abs_add_le _ _
    _ ≤ T m ω := by
        simp only [hT]
        linarith [htri, h1, h2, hr', h0, hB3, hB4]

end Main

end OrderingReplacementSmooth
end ResidualProcesses
