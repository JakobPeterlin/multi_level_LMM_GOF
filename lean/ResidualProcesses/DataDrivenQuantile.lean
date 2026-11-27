import Mathlib

/-! The empirical central range of the ordering values and the relative scale
`λ = c/I_n` (Biometrika draft paper1_A, supplement Lemma S-scale (c)): an
empirical quantile is within `ε` of the limiting quantile as soon as the
empirical distribution function is uniformly within `δ` of a limit that is
strictly identified at the quantile at resolution `ε`, and the resulting
deviation of the central range and of the relative scale. -/

namespace ResidualProcesses
namespace DataDrivenQuantile

/-- **Quantile deviation.** `F` nondecreasing; `Fhat` and `Fhat'` (the empirical
distribution function and its left-limit version) within uniform distance `δ` of
`F`; `qhat` an empirical `u`-quantile, `Fhat' qhat ≤ u + η` and `u − η ≤ Fhat qhat`.
If `F(q − ε) < u − δ − η` and `u + δ + η < F(q + ε)`, then `|qhat − q| < ε`. -/
theorem quantile_deviation {F Fhat Fhat' : ℝ → ℝ} {δ η u q qhat ε : ℝ}
    (hF : Monotone F)
    (hδ : ∀ x, |Fhat x - F x| ≤ δ) (hδ' : ∀ x, |Fhat' x - F x| ≤ δ)
    (hq1 : Fhat' qhat ≤ u + η) (hq2 : u - η ≤ Fhat qhat)
    (hlo : F (q - ε) < u - δ - η) (hhi : u + δ + η < F (q + ε)) :
    |qhat - q| < ε := by
  have h1 : F (q - ε) < F qhat := by
    have := hδ qhat
    rw [abs_le] at this
    linarith
  have h2 : F qhat < F (q + ε) := by
    have := hδ' qhat
    rw [abs_le] at this
    linarith
  have hgt : q - ε < qhat := by
    by_contra h
    push_neg at h
    exact absurd (hF h) (not_le.mpr h1)
  have hlt : qhat < q + ε := by
    by_contra h
    push_neg at h
    exact absurd (hF h) (not_le.mpr h2)
  rw [abs_lt]
  constructor <;> linarith

/-- The central range `q₂ − q₁` deviates by less than `2ε` when each quantile deviates
by less than `ε`. -/
theorem range_deviation {q1 q2 q1h q2h ε : ℝ} (h1 : |q1h - q1| < ε) (h2 : |q2h - q2| < ε) :
    |(q2h - q1h) - (q2 - q1)| < 2*ε := by
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith

/-- The relative scale `c/I_n` deviates from `c/I` by at most `c e/(I I_n)` when
`|I_n − I| ≤ e`. -/
theorem scale_deviation {c I In e : ℝ} (hc : 0 < c) (hI : 0 < I) (hIn : 0 < In)
    (h : |In - I| ≤ e) :
    |c / In - c / I| ≤ c * e / (I * In) := by
  have heq : c / In - c / I = c * (I - In) / (I * In) := by
    field_simp
  rw [heq, abs_div, abs_mul, abs_of_pos hc, abs_of_pos (mul_pos hI hIn), abs_sub_comm]
  apply div_le_div_of_nonneg_right _ (mul_pos hI hIn).le
  exact mul_le_mul_of_nonneg_left h hc.le

end DataDrivenQuantile
end ResidualProcesses
