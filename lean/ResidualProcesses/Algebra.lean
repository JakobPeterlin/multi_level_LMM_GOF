import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Algebraic steps of paper.tex. These are identities, not an encoding of
weak convergence as an uninterpreted proposition. -/

open Matrix Finset
open scoped BigOperators

namespace ResidualProcesses

section MatrixIdentities
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (Q C V H R : Matrix ι ι ℝ)

/-- The projected covariance is Q; no covariance convergence is assumed. -/
theorem projected_covariance (hV : V = 1 + C) (hQC : Q * C = 0)
    (hQ : Q * Q = Q) : Q * V * Q = Q := by
  rw [hV, mul_add, mul_one, hQC, add_zero, hQ]

omit [DecidableEq ι] in
/-- The exact zero cross-covariance in the oracle proof. -/
theorem oracle_cross_covariance (hH : V * H.transpose = C)
    (hQC : Q * C = 0) : Q * V * H.transpose = 0 := by
  rw [mul_assoc, hH, hQC]

/-- The inverse identity used to establish the preceding hypothesis. -/
theorem blup_covariance (Vi : Matrix ι ι ℝ)
    (hC : C.transpose = C) (hi : Vi.transpose = Vi)
    (hinv : V * Vi = 1) : V * (C * Vi).transpose = C := by
  rw [transpose_mul, hi, hC, ← mul_assoc, hinv, one_mul]

/-- Projected fixed-effect estimation generally leaves a cross-covariance. -/
theorem estimated_cross_covariance (M : Matrix ι ι ℝ)
    (hQC : Q * C = 0) : Q * (1 - M) * C = -(Q * M * C) := by
  rw [mul_sub, mul_one, sub_mul, hQC, zero_sub]

end MatrixIdentities

section Projection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A self-adjoint idempotent is a contraction, proved by orthogonal decomposition. -/
theorem projection_contracts (P : E →L[ℝ] E)
    (hidem : ∀ x, P (P x) = P x)
    (hsymm : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y)) (x : E) :
    ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have horth : inner ℝ (P x) (x - P x) = 0 := by
    rw [hsymm, map_sub, hidem, sub_self, inner_zero_right]
  have hdecomp := norm_add_sq_real (P x) (x - P x)
  rw [add_sub_cancel, horth] at hdecomp
  nlinarith [sq_nonneg ‖x - P x‖]

end Projection

noncomputable def threshold (x t : ℝ) : ℝ := if x ≤ t then 1 else 0

/-- Exact squared length of an indicator increment. -/
theorem threshold_increment_sq (x s t : ℝ) (hst : s ≤ t) :
    (threshold x t - threshold x s)^2 = threshold x t - threshold x s := by
  unfold threshold
  split_ifs <;> try norm_num
  all_goals linarith

/-- The sum version used in the universal covariance modulus. -/
theorem indicator_increment_sum (n : ℕ) (u : Fin n → ℝ) (s t : ℝ) (hst : s ≤ t) :
    (∑ i, (threshold (u i) t - threshold (u i) s)^2) =
      (∑ i, threshold (u i) t) - ∑ i, threshold (u i) s := by
  simp_rw [threshold_increment_sq _ _ _ hst]
  rw [sum_sub_distrib]

/-- The indicator-vector version of the universal covariance modulus. -/
theorem universal_indicator_modulus (n : ℕ) (u : Fin n → ℝ) (s t : ℝ) (hst : s ≤ t)
    (P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hidem : ∀ x, P (P x) = P x)
    (hsymm : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y)) :
    ‖P (WithLp.toLp 2 (fun i ↦ threshold (u i) t - threshold (u i) s))‖^2 / n ≤
      ((∑ i, threshold (u i) t) - ∑ i, threshold (u i) s) / n := by
  have hp := projection_contracts P hidem hsymm
    (WithLp.toLp 2 (fun i ↦ threshold (u i) t - threshold (u i) s))
  have hnorm := EuclideanSpace.real_norm_sq_eq
    (WithLp.toLp 2 (fun i ↦ threshold (u i) t - threshold (u i) s))
  change ‖WithLp.toLp 2 (fun i ↦ threshold (u i) t - threshold (u i) s)‖^2 =
    ∑ i, (threshold (u i) t - threshold (u i) s)^2 at hnorm
  rw [hnorm, indicator_increment_sum n u s t hst] at hp
  exact div_le_div_of_nonneg_right hp (Nat.cast_nonneg n)

/-- Smooth monotone weights need only increments in [0,1]. -/
theorem smooth_increment_sq {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) : d^2 ≤ d := by
  nlinarith

/-- The universal two-times-cdf-error domination. -/
theorem cdf_increment_error (Fn F : ℝ → ℝ) (δ : ℝ)
    (h : ∀ x, |Fn x - F x| ≤ δ) (s t : ℝ) :
    Fn t - Fn s ≤ F t - F s + 2 * δ := by
  have hs := (abs_le.mp (h s)).1
  have ht := (abs_le.mp (h t)).2
  linarith

/-- Uniform kernel error produces four-times-error covariance domination. -/
theorem kernel_increment_error (Kn K : ℝ → ℝ → ℝ) (δ : ℝ)
    (h : ∀ s t, |Kn s t - K s t| ≤ δ) (s t : ℝ) :
    Kn s s + Kn t t - 2 * Kn s t ≤ K s s + K t t - 2 * K s t + 4 * δ := by
  have hss := (abs_le.mp (h s s)).2
  have htt := (abs_le.mp (h t t)).2
  have hst := (abs_le.mp (h s t)).1
  linarith

/-- Exact plug-in splitting, before any asymptotic assumption is used. -/
theorem plugin_split (a ah e eh b d : ℝ) :
    ah * eh = a * e - a * b * d +
      (ah - a) * (e - b * d) + ah * (eh - (e - b * d)) := by ring

/-- Correct limiting covariance after fitting the contrast mean. -/
theorem corrected_kernel (k hs ht σ : ℝ) (hσ : σ ≠ 0) :
    k - (hs / (2 * σ)) * (σ * ht / 2) -
      (ht / (2 * σ)) * (σ * hs / 2) +
      (hs / (2 * σ)) * (ht / (2 * σ)) * σ^2 = k - hs * ht / 4 := by
  field_simp
  ring

end ResidualProcesses
