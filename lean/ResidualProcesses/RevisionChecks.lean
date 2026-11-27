import Mathlib

open Matrix

namespace ResidualProcesses
namespace RevisionChecks

/-- The exact grand-mean variance at observation-count normalisation.
This identity exposes why group-count rates cannot be called root-n rates. -/
theorem crossed_scaled_variance (a b u v s : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b) * (u / a + v / b + s / (a * b)) = b * u + a * v + s := by
  field_simp

/-- A positive row contribution cannot disappear through observation-count scaling. -/
theorem crossed_scaled_variance_lower (a b u v s : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hv : 0 ≤ v) (hs : 0 ≤ s) :
    b * u ≤ (a * b) * (u / a + v / b + s / (a * b)) := by
  rw [crossed_scaled_variance a b u v s (ne_of_gt ha) (ne_of_gt hb)]
  nlinarith [mul_nonneg (le_of_lt ha) hv]

/-- Inversion of the three orthogonal coordinate variances in the nested example. -/
theorem nested_variance_inverse (u v s : ℝ) :
    let v₀ := u + v / 2 + s / 4
    let v₁ := v / 2 + s / 4
    let w := s / 2
    v₀ - v₁ = u ∧ 2 * v₁ - w = v ∧ 2 * w = s := by
  dsimp
  constructor
  · ring
  constructor <;> ring

/-- Every weight annihilated by a symmetric matrix gives an identically zero
weighted transformed residual, regardless of the residual vector. -/
theorem zero_weight_statistic {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) (w r : ι → ℝ) (hP : P.transpose = P)
    (hw : P *ᵥ w = 0) : dotProduct w (P *ᵥ r) = 0 := by
  calc
    dotProduct w (P *ᵥ r) = dotProduct w (P.transpose *ᵥ r) := by rw [hP]
    _ = dotProduct r (P *ᵥ w) := Matrix.dotProduct_transpose_mulVec P w r
    _ = 0 := by rw [hw]; simp

/-- In the crossed contrast model, refitting a contrast removes its projection
from the already projected residual. This is an algebraic component, not a
formalisation of the likelihood or functional convergence argument. -/
theorem projected_contrast_removal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : Matrix ι ι ℝ) (hPQ : P * Q = Q) :
    P * (1 - Q) = P - Q := by
  rw [Matrix.mul_sub, Matrix.mul_one, hPQ]

/-- Bounds for the error-variance ML score in the dense crossed example. -/
theorem crossed_ml_error_bounds (S r t L : ℝ)
    (hr : 0 < r) (ht : 0 < t) (hL : t ≤ L)
    (hscore : S = (r + 1) * t - t ^ 2 / L) :
    S / (r + 1) ≤ t ∧ t ≤ S / r := by
  have hLpos : 0 < L := lt_of_lt_of_le ht hL
  have hn : 0 ≤ t ^ 2 / L := div_nonneg (sq_nonneg t) (le_of_lt hLpos)
  have hb : t ^ 2 / L ≤ t := by
    apply (div_le_iff₀ hLpos).2
    nlinarith [mul_nonneg (le_of_lt ht) (sub_nonneg.mpr hL)]
  constructor
  · apply (div_le_iff₀ (by linarith : 0 < r + 1)).2
    linarith
  · apply (le_div_iff₀ hr).2
    nlinarith

/-- Bounds for a factor eigenvalue's ML score, with group count m. -/
theorem crossed_ml_factor_bounds (S m L L₀ : ℝ)
    (hm : 1 < m) (hL : 0 < L) (hL₀ : L ≤ L₀)
    (hscore : S = (m - 1) * L + L ^ 2 / L₀) :
    S / m ≤ L ∧ L ≤ S / (m - 1) := by
  have hpos : 0 < L₀ := lt_of_lt_of_le hL hL₀
  have hn : 0 ≤ L ^ 2 / L₀ := div_nonneg (sq_nonneg L) (le_of_lt hpos)
  have hb : L ^ 2 / L₀ ≤ L := by
    apply (div_le_iff₀ hpos).2
    nlinarith [mul_nonneg (le_of_lt hL) (sub_nonneg.mpr hL₀)]
  constructor
  · apply (div_le_iff₀ (by linarith : 0 < m)).2
    nlinarith
  · apply (le_div_iff₀ (by linarith : 0 < m - 1)).2
    linarith

/-- The scalar likelihood lower bound has its minimum at the empirical
noise variance. This component does not formalise the consistency argument. -/
theorem noise_objective_minimum (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    Real.log a + 1 ≤ Real.log t + a / t := by
  have h := Real.log_le_sub_one_of_pos (div_pos ha ht)
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt ht)] at h
  linarith

/-- Strict scalar separation away from the empirical variance. -/
theorem noise_objective_strict (a t : ℝ) (ha : 0 < a) (ht : 0 < t)
    (hne : a ≠ t) : Real.log a + 1 < Real.log t + a / t := by
  have hratio : a / t ≠ 1 := by
    intro h
    apply hne
    exact (div_eq_one_iff_eq (ne_of_gt ht)).1 h
  have h := Real.log_lt_sub_one_of_pos (div_pos ha ht) hratio
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt ht)] at h
  linarith

/-- Containment removes any fixed-effect estimate from projected marks,
without a consistency assumption on that estimate. -/
theorem contained_fixed_effect_removal {ι κ : Type*} [Fintype ι] [Fintype κ]
    (P : Matrix ι ι ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ)
    (hPX : P * X = 0) :
    P *ᵥ (y - X *ᵥ β) = P *ᵥ y := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hPX, Matrix.zero_mulVec, sub_zero]

/-- A fitted residual operator that fixes the pure-error space splits into
the pure-error projection and an operator on its orthogonal complement. -/
theorem pure_error_operator_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A R : Matrix ι ι ℝ) (hAR : A * R = R) :
    A * (1 - R) + R = A := by
  rw [Matrix.mul_sub, Matrix.mul_one, hAR, sub_add_cancel]

/-- The secondary covariance splits into the pure-error covariance and
the positive covariance of the remaining Gaussian component. -/
theorem secondary_covariance_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J R : Matrix ι ι ℝ) (hRt : R.transpose = R)
    (hRR : R * R = R) (hJR : J * R = R) :
    (J - R) * (J - R).transpose = J * J.transpose - R := by
  have hRJt : R * J.transpose = R := by
    have h := congrArg Matrix.transpose hJR
    simpa [Matrix.transpose_mul, hRt] using h
  rw [Matrix.transpose_sub, hRt, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.sub_mul, hJR, hRJt, hRR]
  abel

end RevisionChecks
end ResidualProcesses
