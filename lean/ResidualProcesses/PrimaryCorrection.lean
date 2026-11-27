import ResidualProcesses.BoundedProcesses

/-! The fixed-effect correction as an actual bounded path. Continuity
and uniform error bounds are deterministic facts; no estimator limit or
functional convergence is hidden in the definition. -/

open Finset
open scoped BigOperators ENNReal

namespace ResidualProcesses
namespace PrimaryCorrection

open BoundedProcesses

noncomputable def correction {I p : Type*} [Fintype p]
    (A : p → BoundedPath I) (T : p → ℝ) : BoundedPath I :=
  ∑ j, T j • A j

theorem correction_apply {I p : Type*} [Fintype p]
    (A : p → BoundedPath I) (T : p → ℝ) (t : I) :
    correction A T t = ∑ j, A j t*T j := by
  change (lp.evalCLM ℝ (fun _ : I ↦ ℝ) ∞ t) (∑ j, T j • A j) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul]
  change T j*A j t = A j t*T j
  ring

theorem correction_continuous {I p : Type*} [Fintype p] :
    Continuous (fun z : (p → BoundedPath I) × (p → ℝ) ↦ correction z.1 z.2) := by
  unfold correction
  fun_prop

theorem correction_norm_le {I p : Type*} [Fintype p]
    (A : p → BoundedPath I) (T : p → ℝ) :
    ‖correction A T‖ ≤ (Fintype.card p : ℝ)*‖A‖*‖T‖ := by
  calc
    _ ≤ ∑ j, ‖T j • A j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : p, ‖A‖*‖T‖ := by
      apply sum_le_sum
      intro j hj
      rw [norm_smul,mul_comm]
      exact mul_le_mul (norm_le_pi_norm A j) (norm_le_pi_norm T j)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [mul_assoc]

theorem correction_sub_left {I p : Type*} [Fintype p]
    (A B : p → BoundedPath I) (T : p → ℝ) :
    correction (A-B) T = correction A T-correction B T := by
  simp [correction,smul_sub,Finset.sum_sub_distrib]

theorem correction_sub_right {I p : Type*} [Fintype p]
    (A : p → BoundedPath I) (T S : p → ℝ) :
    correction A (T-S) = correction A T-correction A S := by
  simp [correction,sub_smul,Finset.sum_sub_distrib]

theorem correction_error_bound {I p : Type*} [Fintype p]
    (A B : p → BoundedPath I) (T S : p → ℝ) :
    ‖correction A T-correction B S‖ ≤
      (Fintype.card p : ℝ)*(‖A-B‖*‖T‖+‖B‖*‖T-S‖) := by
  have hid : correction A T-correction B S =
      correction (A-B) T+correction B (T-S) := by
    rw [correction_sub_left,correction_sub_right]
    abel
  rw [hid]
  exact (norm_add_le _ _).trans ((add_le_add (correction_norm_le _ _)
    (correction_norm_le _ _)).trans_eq (by ring))

/-- The expansion remainder is controlled by the two explicit plug-in
remainders and the coefficient/score approximation errors. -/
theorem primary_expansion_bound {I p : Type*} [Fintype p]
    (W fitted Rord Rcov : BoundedPath I) (An A : p → BoundedPath I)
    (rootError T : p → ℝ)
    (hid : fitted = W-correction An rootError+Rord+Rcov) :
    dist fitted (W-correction A T) ≤
      (Fintype.card p : ℝ)*(‖An-A‖*‖rootError‖+‖A‖*‖rootError-T‖)+‖Rord‖+‖Rcov‖ := by
  rw [dist_eq_norm,hid]
  have heq : W-correction An rootError+Rord+Rcov-(W-correction A T) =
      -(correction An rootError-correction A T)+Rord+Rcov := by abel
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      (by simpa only [norm_neg] using correction_error_bound An A rootError T) le_rfl)) le_rfl)

end PrimaryCorrection
end ResidualProcesses
