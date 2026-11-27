import ResidualProcesses.FiniteGridStatistics
import ResidualProcesses.FiniteRankCalibration

/-! Exact scalar reductions for the implemented grid KS/root-CvM statistics
and smoothing-scale ranks of a single diagnostic. -/
open Finset
set_option autoImplicit false
namespace ResidualProcesses
namespace ScalarGridRanks
open FiniteGridStatistics DataDrivenRanks FiniteRankCalibration

/-- Both actual finite-grid statistics are absolutely homogeneous. -/
theorem statistic_smul {n : ℕ} (useCvM : Bool) (x : Fin n → ℝ) (a : ℝ) :
    gridStatistic useCvM (a • x)=|a| *gridStatistic useCvM x := by
  cases useCvM
  · exact norm_smul a x
  · rw [cvm_eq_norm,cvm_eq_norm]
    have he : WithLp.toLp 2 (a • x)=a • WithLp.toLp 2 x := rfl
    rw [he,norm_smul,Real.norm_eq_abs,mul_div_assoc]

/-- A single nonzero grid coordinate gives a strictly positive multiplier
for either statistic; tied grid values retain their original weights. -/
theorem statistic_positive {n : ℕ} (hn : 0 < n) (useCvM : Bool)
    (x : Fin n → ℝ) (hx : ∃ i, x i≠0) : 0 < gridStatistic useCvM x := by
  have hx0 : x≠0 := by
    intro h
    obtain ⟨i,hi⟩ := hx
    exact hi (congrFun h i)
  cases useCvM
  · exact norm_pos_iff.mpr hx0
  · rw [cvm_eq_norm]
    apply div_pos
    · apply norm_pos_iff.mpr
      intro h
      apply hx0
      exact WithLp.toLp_injective 2 h
    · exact Real.sqrt_pos.mpr (by exact_mod_cast hn)

variable {R J : Type*} [Fintype R] [Fintype J] [Nonempty J]

/-- Positive scale-specific multipliers leave every scalar marginal rank
unchanged, even with tied scalar values. -/
theorem marginal_rank (c : J → ℝ) (hc : ∀ j, 0 < c j) (z : R → ℝ) (b : R) (j : J) :
    rank (fun i ↦ -(c j*|z i|)) b=rank (fun i ↦ -|z i|) b := by
  unfold rank
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and,neg_le_neg_iff,mul_le_mul_iff_right₀ (hc j)]

/-- All smoothing columns are the same scalar ordering, so symmetric
within-test scale calibration reduces exactly to its ordinary scalar rank. -/
theorem scale_rank (c : J → ℝ) (hc : ∀ j, 0 < c j) (z : R → ℝ) (b : R) :
    rank (scaleScore (fun i j ↦ c j*|z i|)) b=rank (fun i ↦ -|z i|) b := by
  have he : scaleScore (fun i j ↦ c j*|z i|)=fun i ↦ (rank (fun i ↦ -|z i|) i : ℝ) := by
    funext i
    simp only [scaleScore,marginal_rank c hc,Finset.inf'_const]
  rw [he,rank_of_rank]

/-- The reduction applies directly to the retained KS/root-CvM grid
functionals, not an abstract postulated statistic transformation. -/
theorem grid_scale_rank {n : ℕ} (hn : 0 < n) (useCvM : Bool)
    (q : J → Fin n → ℝ) (hq : ∀ j, ∃ i, q j i≠0) (z : R → ℝ) (b : R) :
    rank (scaleScore (fun i j ↦ gridStatistic useCvM (z i • q j))) b=
      rank (fun i ↦ -|z i|) b := by
  simp only [statistic_smul]
  have he : (fun i j ↦ |z i| *gridStatistic useCvM (q j))=
      (fun i j ↦ gridStatistic useCvM (q j)*|z i|) := by funext i j; ring
  rw [he]
  exact scale_rank _ (fun j ↦ statistic_positive hn useCvM (q j) (hq j)) z b
end ScalarGridRanks
end ResidualProcesses
