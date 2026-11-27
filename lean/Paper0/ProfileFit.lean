import Paper0.ProfileDesign

/-! Reduction from a fitted random-intercept working covariance to a
stable within-profile ordering, and the variance ratio of the worked example. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped BigOperators Real ENNReal
namespace P0.ProfileFit
open ResidualProcesses
set_option maxHeartbeats 900000

/-- Fitted group intercepts may have any working covariance. On a covariate
orthogonal to their design the working covariance acts as a scalar. -/
theorem intercept_covariance {I L : Type*} [Fintype I] [Fintype L] [DecidableEq I]
    (Z : Matrix I L ℝ) (D : Matrix L L ℝ) (v : ℝ) (x : I → ℝ)
    (hx : Z.transpose *ᵥ x = 0) :
    (v • (1 : Matrix I I ℝ) + Z * D * Z.transpose) *ᵥ x = v • x := by
  simp [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hx, Matrix.smul_mulVec]

/-- A left inverse of the working covariance has the reciprocal eigenvalue. -/
theorem inverse_eigen {I : Type*} [Fintype I] [DecidableEq I]
    (W V : Matrix I I ℝ) (x : I → ℝ) (v : ℝ) (hv : v ≠ 0)
    (inv : W * V = 1) (eig : V *ᵥ x = v • x) : W *ᵥ x = v⁻¹ • x := by
  have e : v • (W *ᵥ x) = x := by
    rw [← Matrix.mulVec_smul, ← eig, Matrix.mulVec_mulVec, inv, Matrix.one_mulVec]
  calc W *ᵥ x = v⁻¹ • (v • (W *ᵥ x)) := by simp [smul_smul, hv]
       _ = _ := by rw [e]

/-- GLS normal equation in the centred slope direction. The intercept
and every fitted group contribution are collected in b, orthogonal to x. -/
theorem gls_slope {I : Type*} [Fintype I] (W : Matrix I I ℝ) (x b e : I → ℝ)
    (β fit a : ℝ) (ha : a ≠ 0) (hn : x ⬝ᵥ x ≠ 0) (hb : x ⬝ᵥ b = 0)
    (eig : W.transpose *ᵥ x = a • x)
    (normal : x ⬝ᵥ (W *ᵥ (b + (β - fit) • x + e)) = 0) :
    fit - β = (x ⬝ᵥ e) / (x ⬝ᵥ x) := by
  have eq : x ᵥ* W = a • x := by simpa only [Matrix.mulVec_transpose] using eig
  rw [Matrix.dotProduct_mulVec, eq, smul_dotProduct, smul_eq_mul] at normal
  have h := (mul_eq_zero.mp normal).resolve_left ha
  rw [dotProduct_add, dotProduct_add, dotProduct_smul, hb, zero_add, smul_eq_mul] at h
  apply (eq_div_iff hn).mpr; linarith only [h]

/-- Independent heterogeneous slope errors with a common variance bound
preserve the positive sign of the fitted slope with probability tending to one.
Z is the within-profile slope contrast divided by the fixed profile energy. -/
theorem slope_sign {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : (n : ℕ) → Fin n → Ω → ℝ) (h2 : ∀ n g, MemLp (Z n g) 2 P)
    (hi : ∀ n, iIndepFun (Z n) P) (hc : ∀ n g, ∫ ω, Z n g ω ∂P = 0)
    (C : ℝ) (hv : ∀ n g, Var[Z n g;P] ≤ C) (β : ℝ) (hβ : 0 < β) :
    Tendsto (fun n : ℕ ↦ P {ω | β + (n:ℝ)⁻¹ * ∑ g, Z n g ω ≤ 0}) atTop (𝓝 0) := by
  let S := fun (n : ℕ) ↦ (n:ℝ)⁻¹ • ∑ g, Z n g
  have hs n : MemLp (S n) 2 P := by
    have eq : (∑ g, Z n g) = fun ω ↦ ∑ g, Z n g ω := by ext; simp [Finset.sum_apply]
    unfold S; rw [eq]; exact (memLp_finsetSum univ (fun g _ ↦ h2 n g)).const_smul (n:ℝ)⁻¹
  have he n : (∫ ω, S n ω ∂P) = 0 := by
    simp [S, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, integral_const_mul,
      integral_finsetSum _ (fun g _ ↦ (h2 n g).integrable (by norm_num)), hc]
  have hvar n : Var[S n;P] ≤ C / (n : ℝ) := by
    change Var[(fun ω ↦ (n:ℝ)⁻¹ * (∑ g, Z n g) ω);P] ≤ _
    rw [variance_const_mul, IndepFun.variance_sum (fun g _ ↦ h2 n g)
      (fun i _ j _ hij ↦ (hi n).indepFun hij)]
    calc _ ≤ (n:ℝ)⁻¹^2 * ∑ _g : Fin n, C :=
           mul_le_mul_of_nonneg_left (sum_le_sum (fun g _ ↦ hv n g)) (sq_nonneg _)
      _ = _ := by by_cases hn : (n:ℝ) = 0 <;> simp [hn] <;> field_simp
  have hl : Tendsto (fun n : ℕ ↦ C / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have small := ProfileCLT.variance_consistent S hs _ hvar hl (β/2) (by positivity)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  intro ω hω
  change β + (n:ℝ)⁻¹ * ∑ g, Z n g ω ≤ 0 at hω
  change β/2 < ‖S n ω - ∫ x, S n x ∂P‖
  rw [he, sub_zero, Real.norm_eq_abs]
  simp only [S, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  linarith [neg_le_abs ((n:ℝ)⁻¹ * ∑ g, Z n g ω)]

theorem indicator_order (a b x t : ℝ) (hb : 0 < b) :
    (a+b*x ≤ a+b*t) ↔ x ≤ t := by rw [add_le_add_iff_left, mul_le_mul_iff_of_pos_left hb]

/-- A smooth weight uses a scaled ordering difference. The relative central
range is b times the original range on the preserved profile ordering. -/
theorem relative_weight (weight : ℝ → ℝ) (a b x t range scale : ℝ) (hb : 0 < b) :
    weight ((scale/(b*range))*((a+b*x)-(a+b*t))) = weight ((scale/range)*(x-t)) := by
  congr 1; by_cases h : range = 0
  · simp [h]
  · field_simp [ne_of_gt hb,h]; ring

/-- In a three-point profile with omitted curvature variance t, the fresh
variance ratio is strictly above one, and equals two at equal variances. -/
theorem curvature_inflation (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    1 < (s+3*t)/(s+t) ∧ (s=t → (s+3*t)/(s+t)=2) := by
  constructor
  · apply (lt_div_iff₀ (by positivity)).mpr; linarith
  · intro h; apply (div_eq_iff (ne_of_gt (by positivity))).mpr; linarith
end P0.ProfileFit
