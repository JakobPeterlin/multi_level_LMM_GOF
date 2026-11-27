import ResidualProcesses.PairedBootstrapLaws
import ResidualProcesses.PairedOracleMatrices

/-! The secondary covariance and ordering cdf from the original paired
design matrices. The projection identity and its indicator modulus hold
even on the exceptional finite-sample branches of the covariance fit. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace PairedCovarianceMatrices

open PairedMatrices PairedMatrixLimit PairedBootstrapLaws

theorem projection_annihilates_groups (m : ℕ) :
    projection m*groupDesign m = 0 := by
  rw [projection,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,group_inverse_left,Matrix.mul_one,sub_self]

theorem projection_idempotent (m : ℕ) : projection m*projection m = projection m := by
  rw [show projection m*projection m = projection m*(1-groupDesign m*groupInverse m)
    from rfl,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,projection_annihilates_groups,Matrix.zero_mul,sub_zero]

theorem projection_symmetric (m : ℕ) : (projection m).transpose = projection m := by
  rw [projection,Matrix.transpose_sub,Matrix.transpose_one,(group_penrose_equations m).2.2.1]

/-- This is the actual Q V Q-transpose identity, with V=I+C as in the paper. -/
theorem projected_relative_covariance (m : ℕ) (v w : ℝ) :
    projection m*relativeCovariance m v w*(projection m).transpose = projection m := by
  have hz : projection m*randomCovariance m v w = 0 := by
    rw [randomCovariance,Matrix.mul_smul,← Matrix.mul_assoc,
      projection_annihilates_groups,Matrix.zero_mul,smul_zero]
  rw [projection_symmetric,relativeCovariance,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,hz,
    smul_zero,add_zero,projection_idempotent]

noncomputable def empiricalOrderingCDF (m : ℕ) (u : Row m → ℝ) (t : ℝ) : ℝ :=
  (∑ i, threshold (u i) t)/(2*m)

noncomputable def leadingKernel (m : ℕ) (v w : ℝ) (u : Row m → ℝ) (s t : ℝ) : ℝ :=
  (∑ i, threshold (u i) s*
    ((projection m*relativeCovariance m v w*(projection m).transpose) *ᵥ
      (fun j ↦ threshold (u j) t)) i)/(2*m)

theorem leading_kernel_pair_formula (m : ℕ) (v w : ℝ) (u : Row m → ℝ) (s t : ℝ) :
    leadingKernel m v w u s t =
      (∑ j, (threshold (u (0,j)) s-threshold (u (1,j)) s)*
        (threshold (u (0,j)) t-threshold (u (1,j)) t))/m/4 := by
  unfold leadingKernel
  rw [projected_relative_covariance,Fintype.sum_prod_type,Fin.sum_univ_two,
    ← sum_add_distrib]
  simp only [(projection_apply m _ _).1,(projection_apply m _ _).2,Paired.pair_kernel]
  rw [← sum_div]
  ring

/-- The universal indicator modulus, derived for the original projection
and every finite sample, with no consistency or regular-fit hypothesis. -/
theorem leading_kernel_modulus (m : ℕ) (v w : ℝ) (u : Row m → ℝ)
    (s t : ℝ) (hst : s ≤ t) :
    leadingKernel m v w u s s+leadingKernel m v w u t t-
      2*leadingKernel m v w u s t ≤ empiricalOrderingCDF m u t-empiricalOrderingCDF m u s := by
  have hpoint (j : Fin m) :
      ((threshold (u (0,j)) t-threshold (u (0,j)) s)-
        (threshold (u (1,j)) t-threshold (u (1,j)) s))^2 ≤
      2*((threshold (u (0,j)) t-threshold (u (0,j)) s)+
        (threshold (u (1,j)) t-threshold (u (1,j)) s)) := by
    have hp := threshold_increment_sq (u (0,j)) s t hst
    have hm := threshold_increment_sq (u (1,j)) s t hst
    nlinarith [sq_nonneg ((threshold (u (0,j)) t-threshold (u (0,j)) s)+
      (threshold (u (1,j)) t-threshold (u (1,j)) s))]
  have hh := div_le_div_of_nonneg_right (sum_le_sum (fun j (_ : j ∈ univ) ↦ hpoint j))
    (show (0:ℝ) ≤ 4*m by positivity)
  have halg (j : Fin m) :
      ((threshold (u (0,j)) t-threshold (u (0,j)) s)-
        (threshold (u (1,j)) t-threshold (u (1,j)) s))^2 =
      (threshold (u (0,j)) s-threshold (u (1,j)) s)*
        (threshold (u (0,j)) s-threshold (u (1,j)) s)+
      (threshold (u (0,j)) t-threshold (u (1,j)) t)*
        (threshold (u (0,j)) t-threshold (u (1,j)) t)-
      2*((threshold (u (0,j)) s-threshold (u (1,j)) s)*
        (threshold (u (0,j)) t-threshold (u (1,j)) t)) := by ring
  simp_rw [halg] at hh
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at hh
  simp only [leading_kernel_pair_formula,empiricalOrderingCDF,
    Fintype.sum_prod_type,Fin.sum_univ_two]
  convert hh using 1 <;> ring

theorem empirical_ordering_monotone (m : ℕ) (u : Row m → ℝ) :
    Monotone (empiricalOrderingCDF m u) := by
  intro s t hst
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i hi
  unfold threshold
  split_ifs <;> norm_num at *
  linarith

theorem empirical_ordering_bounds (m : ℕ) (u : Row m → ℝ) (t : ℝ) :
    0 ≤ empiricalOrderingCDF m u t ∧ empiricalOrderingCDF m u t ≤ 1 := by
  have h0 : 0 ≤ ∑ i, threshold (u i) t := sum_nonneg (fun i _ ↦ by
    unfold threshold; split_ifs <;> norm_num)
  have h1 : (∑ i, threshold (u i) t) ≤ 2*m := by
    calc
      _ ≤ ∑ _ : Row m, (1:ℝ) := sum_le_sum (fun i _ ↦ by
        unfold threshold; split_ifs <;> norm_num)
      _ = 2*m := by simp
  constructor
  · exact div_nonneg h0 (by positivity)
  · by_cases hm : m = 0
    · simp [empiricalOrderingCDF,hm]
    · exact (div_le_one (by positivity : (0:ℝ) < 2*m)).2 h1

noncomputable def matrixOrderingCDF (m : ℕ) (v w : ℝ) (y : Row m → ℝ)
    (a β t : ℝ) : ℝ := empiricalOrderingCDF m (ordering m v w y a β) t

noncomputable def matrixKernel (m : ℕ) (v w : ℝ) (y : Row m → ℝ)
    (a β s t : ℝ) : ℝ := leadingKernel m v w (ordering m v w y a β) s t

theorem matrix_cdf_eq_inverse {Ω : Type*} (M D : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (v w a β : ℝ) (hv : v ≠ 0) (hw : w ≠ 0)
    (hκ : 0 < 1-w/v) (t : ℝ) :
    matrixOrderingCDF n v w (observations M D n ω) a β t =
      Paired.thresholdOrderingCDF (EmpiricalCDF.ecdf M n ω)
        (ExampleLimits.inverseOrdering a β (1-w/v) 1)
        (ExampleLimits.inverseOrdering a β (1-w/v) (-1)) t := by
  have hm (j : Fin n) : (observations M D n ω (0,j)+observations M D n ω (1,j))/2 =
      M j.val ω := by dsimp [observations]; ring
  unfold matrixOrderingCDF empiricalOrderingCDF Paired.thresholdOrderingCDF
  rw [Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [ordering_apply n v w hv hw,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,hm]
  have hp (j : Fin n) := Paired.affine_ordering_threshold a β (1-w/v) 1 (M j.val ω) t hκ
  have hn (j : Fin n) := Paired.affine_ordering_threshold a β (1-w/v) (-1) (M j.val ω) t hκ
  simp only [one_mul,neg_one_mul,← sub_eq_add_neg] at hp hn
  simp_rw [hp,hn]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ threshold (M j ω) (a+(t-a-β)/(1-w/v))),
    Fin.sum_univ_eq_sum_range (fun j ↦ threshold (M j ω) (a+(t-a- -β)/(1-w/v)))]
  simp only [EmpiricalCDF.ecdf,ExampleLimits.inverseOrdering,one_mul,neg_one_mul]
  ring

theorem matrix_kernel_eq_inverse {Ω : Type*} (M D : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (v w a β : ℝ) (hv : v ≠ 0) (hw : w ≠ 0)
    (hκ : 0 < 1-w/v) (hβ : 0 ≤ β) (s t : ℝ) :
    matrixKernel n v w (observations M D n ω) a β s t =
      Paired.thresholdKernel (EmpiricalCDF.ecdf M n ω)
        (ExampleLimits.inverseOrdering a β (1-w/v) 1)
        (ExampleLimits.inverseOrdering a β (1-w/v) (-1)) s t := by
  have hm (j : Fin n) : (observations M D n ω (0,j)+observations M D n ω (1,j))/2 =
      M j.val ω := by dsimp [observations]; ring
  unfold matrixKernel
  rw [leading_kernel_pair_formula]
  simp only [ordering_apply n v w hv hw,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,hm]
  have hh (j : ℕ) (t : ℝ) :
      threshold (a+(1-w/v)*(M j ω-a)+β) t-threshold (a+(1-w/v)*(M j ω-a)-β) t =
      threshold (M j ω) (ExampleLimits.inverseOrdering a β (1-w/v) 1 t)-
        threshold (M j ω) (ExampleLimits.inverseOrdering a β (1-w/v) (-1) t) := by
    simpa only [ExampleLimits.inverseOrdering,one_mul,neg_one_mul,sub_eq_add_neg] using
      congrArg₂ (fun x y : ℝ ↦ x-y)
        (Paired.affine_ordering_threshold a β (1-w/v) 1 (M j ω) t hκ)
        (Paired.affine_ordering_threshold a β (1-w/v) (-1) (M j ω) t hκ)
  simp_rw [hh]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦
    (threshold (M j ω) (ExampleLimits.inverseOrdering a β (1-w/v) 1 s)-
      threshold (M j ω) (ExampleLimits.inverseOrdering a β (1-w/v) (-1) s))*
    (threshold (M j ω) (ExampleLimits.inverseOrdering a β (1-w/v) 1 t)-
      threshold (M j ω) (ExampleLimits.inverseOrdering a β (1-w/v) (-1) t)))]
  exact Paired.empirical_indicator_kernel M n ω _ _
    (ExampleLimits.inverseOrdering_strictMono _ _ _ _ hκ).monotone
    (ExampleLimits.inverseOrdering_strictMono _ _ _ _ hκ).monotone
    (ExampleLimits.inverseOrdering_plus_le_minus _ _ _ hκ hβ) s t

theorem observation_gls_eq {Ω : Type*} (M D : ℕ → Ω → ℝ)
    (n : ℕ) (hn : n ≠ 0) (ω : Ω) (v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    gls n v w (observations M D n ω) =
      ![Probability.sampleMean M n ω,Probability.sampleMean D n ω] := by
  rw [gls_eq_means n hn v w hv hw]
  have hp (j : Fin n) : (observations M D n ω (0,j)+observations M D n ω (1,j))/2 =
      M j.val ω := by simp [observations]
  have hd (j : Fin n) : (observations M D n ω (0,j)-observations M D n ω (1,j))/2 =
      D j.val ω := by simp [observations]
  simp only [hp,hd]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ M j ω),Fin.sum_univ_eq_sum_range (fun j ↦ D j ω)]
  rfl

theorem matrix_coefficient_eq_inverse {Ω : Type*} (M D : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (v w a β : ℝ) (hv : v ≠ 0) (hw : w ≠ 0)
    (hκ : 0 < 1-w/v) (t : ℝ) :
    PairedOracleMatrices.matrixCoefficient n v w (observations M D n ω) a β t =
      ![0,Paired.thresholdMean (EmpiricalCDF.ecdf M n ω)
        (ExampleLimits.inverseOrdering a β (1-w/v) 1)
        (ExampleLimits.inverseOrdering a β (1-w/v) (-1)) t/(2*√(2*w))] := by
  rw [PairedOracleMatrices.observation_coefficient_eq M D n ω a β v w hv hw]
  have hh (j : ℕ) : Paired.h β t (a+(1-w/v)*(M j ω-a)) =
      threshold (M j ω) (ExampleLimits.inverseOrdering a β (1-w/v) 1 t)-
        threshold (M j ω) (ExampleLimits.inverseOrdering a β (1-w/v) (-1) t) := by
    simpa only [Paired.h,ExampleLimits.inverseOrdering,one_mul,neg_one_mul,sub_eq_add_neg] using
      congrArg₂ (fun x y : ℝ ↦ x-y)
        (Paired.affine_ordering_threshold a β (1-w/v) 1 (M j ω) t hκ)
        (Paired.affine_ordering_threshold a β (1-w/v) (-1) (M j ω) t hκ)
  simp only [PairedJointCoefficient.coefficient,hh,sum_sub_distrib,
    Paired.thresholdMean,EmpiricalCDF.ecdf,← sub_div,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]

end PairedCovarianceMatrices
end ResidualProcesses
