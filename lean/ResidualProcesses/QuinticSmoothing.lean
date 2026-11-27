import ResidualProcesses.SmoothWeights
import ResidualProcesses.SmoothSplice

/-! The paper's concrete quintic smoothing function is twice continuously
differentiable, monotone, bounded in [0,1], and has the required endpoint
limits. It therefore supplies an actual instance of the smooth oracle
weight assumptions, rather than an assumed admissible smoothing rule. -/

open Filter Topology

namespace ResidualProcesses
namespace QuinticSmoothing

open SmoothSplice

noncomputable def polynomial (x : ℝ) : ℝ := 1-10*x^3+15*x^4-6*x^5
noncomputable def first (x : ℝ) : ℝ := -30*x^2+60*x^3-30*x^4
noncomputable def second (x : ℝ) : ℝ := -60*x+180*x^2-120*x^3

noncomputable def base : ℝ → ℝ := splice 0 (fun _ ↦ 1) (splice 1 polynomial (fun _ ↦ 0))
noncomputable def baseFirst : ℝ → ℝ := splice 0 (fun _ ↦ 0) (splice 1 first (fun _ ↦ 0))
noncomputable def baseSecond : ℝ → ℝ := splice 0 (fun _ ↦ 0) (splice 1 second (fun _ ↦ 0))

noncomputable def sigma (lam x : ℝ) : ℝ := base (lam*x)

theorem polynomial_hasDerivAt (x : ℝ) : HasDerivAt polynomial (first x) x := by
  have h := (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_pow 3 x).const_mul 10)).add
    ((hasDerivAt_pow 4 x).const_mul 15)).sub ((hasDerivAt_pow 5 x).const_mul 6)
  exact h.congr_deriv (by norm_num [first]; ring)

theorem first_hasDerivAt (x : ℝ) : HasDerivAt first (second x) x := by
  have h := (((hasDerivAt_pow 2 x).const_mul (-30)).add
    ((hasDerivAt_pow 3 x).const_mul 60)).sub ((hasDerivAt_pow 4 x).const_mul 30)
  exact h.congr_deriv (by norm_num [second]; ring)

theorem base_hasDerivAt (x : ℝ) : HasDerivAt base (baseFirst x) x := by
  apply splice_hasDerivAt 0 _ _ _ _ (fun x ↦ hasDerivAt_const x (1:ℝ))
    (splice_hasDerivAt 1 polynomial (fun _ ↦ 0) first (fun _ ↦ 0)
      polynomial_hasDerivAt (fun x ↦ hasDerivAt_const x (0:ℝ))
      (by norm_num [polynomial]) (by norm_num [first]))
    (by norm_num [splice,polynomial]) (by norm_num [splice,first])

theorem base_first_hasDerivAt (x : ℝ) : HasDerivAt baseFirst (baseSecond x) x := by
  apply splice_hasDerivAt 0 _ _ _ _ (fun x ↦ hasDerivAt_const x (0:ℝ))
    (splice_hasDerivAt 1 first (fun _ ↦ 0) second (fun _ ↦ 0)
      first_hasDerivAt (fun x ↦ hasDerivAt_const x (0:ℝ))
      (by norm_num [first]) (by norm_num [second]))
    (by norm_num [splice,first]) (by norm_num [splice,second])

theorem base_second_continuous : Continuous baseSecond := by
  apply splice_continuous 0 _ _ continuous_const
    (splice_continuous 1 second (fun _ ↦ 0) (by unfold second; fun_prop) continuous_const
      (by norm_num [second]))
    (by norm_num [splice,second])

theorem base_contDiff : ContDiff ℝ 2 base :=
  contDiff_two_of_derivatives base baseFirst baseSecond base_hasDerivAt
    base_first_hasDerivAt base_second_continuous

theorem sigma_contDiff (lam : ℝ) : ContDiff ℝ 2 (sigma lam) :=
  base_contDiff.comp (contDiff_const.mul contDiff_id)

theorem first_nonpos (x : ℝ) : first x ≤ 0 := by
  have heq : first x = -30*x^2*(1-x)^2 := by unfold first; ring
  rw [heq]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
    (sq_nonneg x)) (sq_nonneg _)

theorem base_antitone : Antitone base := by
  apply antitone_of_deriv_nonpos (fun x ↦ (base_hasDerivAt x).differentiableAt)
  intro x
  rw [(base_hasDerivAt x).deriv]
  dsimp only [baseFirst,splice]
  split_ifs <;> first | exact le_rfl | exact first_nonpos x

theorem base_eq_one {x : ℝ} (hx : x ≤ 0) : base x = 1 := by simp [base,splice,hx]

theorem base_eq_zero {x : ℝ} (hx : 1 ≤ x) : base x = 0 := by
  have h0 : ¬x ≤ 0 := by linarith
  by_cases h1 : x ≤ 1
  · have heq : x = 1 := le_antisymm h1 hx
    simp only [heq,base,splice,polynomial]
    norm_num
  · simp [base,splice,h0,h1]

theorem base_bounds (x : ℝ) : 0 ≤ base x ∧ base x ≤ 1 := by
  by_cases h0 : x ≤ 0
  · rw [base_eq_one h0]
    norm_num
  by_cases h1 : 1 ≤ x
  · rw [base_eq_zero h1]
    norm_num
  have hlo := base_antitone (le_of_not_ge h1)
  have hhi := base_antitone (le_of_not_ge h0)
  rw [base_eq_zero le_rfl] at hlo
  rw [base_eq_one le_rfl] at hhi
  exact ⟨hlo,hhi⟩

theorem sigma_antitone (lam : ℝ) (hlam : 0 < lam) : Antitone (sigma lam) := by
  intro x y hxy
  exact base_antitone (mul_le_mul_of_nonneg_left hxy hlam.le)

theorem sigma_limit_bot (lam : ℝ) (hlam : 0 < lam) : Tendsto (sigma lam) atBot (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
  exact (base_eq_one (mul_nonpos_of_nonneg_of_nonpos hlam.le hx)).symm

theorem sigma_limit_top (lam : ℝ) (hlam : 0 < lam) : Tendsto (sigma lam) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (1/lam)] with x hx
  apply Eq.symm
  apply base_eq_zero
  have h := (div_le_iff₀ hlam).mp hx
  simpa only [mul_comm] using h

theorem sigma_piecewise (lam : ℝ) (hlam : 0 < lam) (x : ℝ) :
    sigma lam x = if x ≤ 0 then 1 else if x < 1/lam then polynomial (lam*x) else 0 := by
  by_cases hx0 : x ≤ 0
  · simp only [hx0,ite_true,sigma]
    exact base_eq_one (mul_nonpos_of_nonneg_of_nonpos hlam.le hx0)
  · simp only [hx0,ite_false]
    have hxpos : 0 < lam*x := mul_pos hlam (lt_of_not_ge hx0)
    by_cases hx1 : x < 1/lam
    · have hxlt : lam*x < 1 := by simpa only [mul_comm] using (lt_div_iff₀ hlam).mp hx1
      rw [if_pos hx1]
      simp only [sigma,base,splice,if_neg (not_le.mpr hxpos),if_pos hxlt.le]
    · simp only [hx1,ite_false,sigma]
      apply base_eq_zero
      have h := (div_le_iff₀ hlam).mp (le_of_not_gt hx1)
      simpa only [mul_comm] using h

noncomputable def weight (lam : ℝ) (hlam : 0 < lam) : SmoothWeights.Weight where
  toFun := sigma lam
  continuous := (sigma_contDiff lam).continuous
  antitone := sigma_antitone lam hlam
  bounds x := base_bounds (lam*x)
  limit_bot := sigma_limit_bot lam hlam
  limit_top := sigma_limit_top lam hlam

end QuinticSmoothing
end ResidualProcesses
