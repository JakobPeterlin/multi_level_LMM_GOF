import ResidualProcesses.GaussianLinear
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! Actual continuous monotone smoothing weights, their averaged cdf,
normalized coefficient vectors, and the universal covariance modulus.
All analytic properties follow from the stated scalar smoothing function. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace ResidualProcesses
namespace SmoothWeights

structure Weight where
  toFun : ℝ → ℝ
  continuous : Continuous toFun
  antitone : Antitone toFun
  bounds : ∀ x, 0 ≤ toFun x ∧ toFun x ≤ 1
  limit_bot : Tendsto toFun atBot (𝓝 1)
  limit_top : Tendsto toFun atTop (𝓝 0)

instance : CoeFun Weight (fun _ ↦ ℝ → ℝ) := ⟨Weight.toFun⟩

noncomputable def mean {n : ℕ} (w : Weight) (u : Fin n → ℝ) (t : ℝ) : ℝ :=
  (∑ i, w (u i-t))/(n:ℝ)

noncomputable def vector {n : ℕ} (w : Weight) (u : Fin n → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ w (u i-t))

noncomputable def coefficient {n : ℕ} (w : Weight) (u : Fin n → ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) := (Real.sqrt (n:ℝ))⁻¹ • Q (vector w u t)

noncomputable def process {n : ℕ} (w : Weight) (u z : Fin n → ℝ) (t : ℝ) : ℝ :=
  (Real.sqrt (n:ℝ))⁻¹ * ∑ i, w (u i-t)*z i

theorem weight_monotone (w : Weight) (u : ℝ) : Monotone (fun t ↦ w (u-t)) := by
  intro s t hst
  exact w.antitone (sub_le_sub_left hst u)

theorem mean_bounds {n : ℕ} (w : Weight) (u : Fin n → ℝ) (t : ℝ) :
    0 ≤ mean w u t ∧ mean w u t ≤ 1 := by
  constructor
  · exact div_nonneg (sum_nonneg (fun i _ ↦ (w.bounds _).1)) (Nat.cast_nonneg n)
  · by_cases hn : n = 0
    · subst n
      simp [mean]
    · have hnr : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      unfold mean
      apply (div_le_iff₀ hnr).mpr
      simpa using sum_le_sum (fun i (_ : i ∈ univ) ↦ (w.bounds (u i-t)).2)

theorem mean_monotone {n : ℕ} (w : Weight) (u : Fin n → ℝ) : Monotone (mean w u) := by
  intro s t hst
  exact div_le_div_of_nonneg_right
    (sum_le_sum (fun i _ ↦ weight_monotone w (u i) hst)) (Nat.cast_nonneg n)

theorem mean_continuous {n : ℕ} (w : Weight) (u : Fin n → ℝ) : Continuous (mean w u) := by
  exact (continuous_finsetSum _ (fun i _ ↦ w.continuous.comp
    (continuous_const.sub continuous_id))).div_const _

theorem mean_limit_bot {n : ℕ} (w : Weight) (u : Fin n → ℝ) :
    Tendsto (mean w u) atBot (𝓝 0) := by
  have ht (i : Fin n) : Tendsto (fun t ↦ w (u i-t)) atBot (𝓝 0) := by
    apply w.limit_top.comp
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_le_atBot (u i-b)] with t ht
    linarith
  change Tendsto (fun t ↦ (∑ i, w (u i-t))/(n:ℝ)) atBot (𝓝 0)
  simpa only [sum_const_zero,zero_div] using
    (tendsto_finsetSum univ (fun i _ ↦ ht i)).div_const (n:ℝ)

theorem mean_limit_top {n : ℕ} (w : Weight) (u : Fin n → ℝ) (hn : n ≠ 0) :
    Tendsto (mean w u) atTop (𝓝 1) := by
  have ht (i : Fin n) : Tendsto (fun t ↦ w (u i-t)) atTop (𝓝 1) := by
    apply w.limit_bot.comp
    apply tendsto_atBot.mpr
    intro b
    filter_upwards [eventually_ge_atTop (u i-b)] with t ht
    linarith
  change Tendsto (fun t ↦ (∑ i, w (u i-t))/(n:ℝ)) atTop (𝓝 1)
  simpa [hn] using (tendsto_finsetSum univ (fun i _ ↦ ht i)).div_const (n:ℝ)

noncomputable def stieltjes {n : ℕ} (w : Weight) (u : Fin n → ℝ) : StieltjesFunction ℝ where
  toFun := mean w u
  mono' := mean_monotone w u
  right_continuous' _ := (mean_continuous w u).continuousAt.continuousWithinAt

theorem vector_continuous {n : ℕ} (w : Weight) (u : Fin n → ℝ) : Continuous (vector w u) := by
  apply (PiLp.continuous_toLp 2 _).comp
  exact continuous_pi (fun i ↦ w.continuous.comp (continuous_const.sub continuous_id))

theorem coefficient_continuous {n : ℕ} (w : Weight) (u : Fin n → ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Continuous (coefficient w u Q) := by
  exact (Q.continuous.comp (vector_continuous w u)).const_smul ((Real.sqrt (n:ℝ))⁻¹)

theorem process_continuous {n : ℕ} (w : Weight) (u z : Fin n → ℝ) :
    Continuous (process w u z) := by
  exact (continuous_finsetSum _ (fun i _ ↦
    (w.continuous.comp (continuous_const.sub continuous_id)).mul_const (z i))).const_mul _

theorem process_measurable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (w : Weight) (u z : Ω → Fin n → ℝ) (hu : Measurable u) (hz : Measurable z) (t : ℝ) :
    Measurable (fun ω ↦ process w (u ω) (z ω) t) := by
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i _
  exact (w.continuous.measurable.comp (((measurable_pi_apply i).comp hu).sub_const t)).mul
    ((measurable_pi_apply i).comp hz)

theorem mean_measurable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (w : Weight) (u : Ω → Fin n → ℝ) (hu : Measurable u) (t : ℝ) :
    Measurable (fun ω ↦ mean w (u ω) t) := by
  apply Measurable.div_const
  exact Finset.measurable_sum _ (fun i _ ↦
    w.continuous.measurable.comp (((measurable_pi_apply i).comp hu).sub_const t))

theorem universal_smooth_modulus {n : ℕ} (w : Weight) (u : Fin n → ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hidem : ∀ x, Q (Q x) = Q x)
    (hsymm : ∀ x y, inner ℝ (Q x) y = inner ℝ x (Q y)) (s t : ℝ) :
    (dist (coefficient w u Q s) (coefficient w u Q t))^2 ≤ |mean w u s-mean w u t| := by
  have hordered (s t : ℝ) (hst : s ≤ t) :
      (dist (coefficient w u Q t) (coefficient w u Q s))^2 ≤ mean w u t-mean w u s := by
    let d : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ w (u i-t)-w (u i-s))
    have hp := projection_contracts Q hidem hsymm d
    have hn : ‖d‖^2 = ∑ i, (w (u i-t)-w (u i-s))^2 := EuclideanSpace.real_norm_sq_eq d
    rw [hn] at hp
    have hsum : (∑ i, (w (u i-t)-w (u i-s))^2) ≤ ∑ i, (w (u i-t)-w (u i-s)) := by
      apply sum_le_sum
      intro i _
      apply smooth_increment_sq
      · exact sub_nonneg.mpr (weight_monotone w (u i) hst)
      · linarith [(w.bounds (u i-t)).2,(w.bounds (u i-s)).1]
    have hh := div_le_div_of_nonneg_right (hp.trans hsum) (Nat.cast_nonneg n)
    have heq : coefficient w u Q t-coefficient w u Q s = (Real.sqrt (n:ℝ))⁻¹ • Q d := by
      simp only [coefficient,← smul_sub,← map_sub]
      rfl
    rw [dist_eq_norm,heq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    simpa only [mean,sum_sub_distrib,div_eq_mul_inv,sub_mul,mul_sub,mul_comm] using hh
  rcases le_total s t with hst|hts
  · rw [dist_comm]
    exact (hordered s t hst).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · exact (hordered t s hts).trans (le_abs_self _)

end SmoothWeights
end ResidualProcesses
