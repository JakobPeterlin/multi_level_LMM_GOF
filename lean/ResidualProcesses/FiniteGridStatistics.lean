import ResidualProcesses.ProjectedStatisticKernel

/-! Exact finite-grid statistic formulas and their 1-Lipschitz property
in the process sup norm, with every observation and tied value retained. -/

open MeasureTheory Matrix Finset
open scoped BigOperators

namespace ResidualProcesses
namespace FiniteGridStatistics

noncomputable def gridStatistic {n : ℕ} (useCvM : Bool) (x : Fin n → ℝ) : ℝ :=
  if useCvM then Real.sqrt ((∑ i, (x i)^2)/(n : ℝ)) else ‖x‖

/-- Root-CvM is the normalized Euclidean norm of the complete grid vector. -/
theorem cvm_eq_norm {n : ℕ} (x : Fin n → ℝ) :
    gridStatistic true x=‖WithLp.toLp 2 x‖/Real.sqrt (n : ℝ) := by
  change Real.sqrt ((∑ i, (x i)^2)/(n : ℝ))=_
  rw [Real.sqrt_div (sum_nonneg (fun _ _ ↦ sq_nonneg _)),
    ← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x),Real.sqrt_sq (norm_nonneg _)]

theorem statistic_measurable (n : ℕ) (useCvM : Bool) :
    Measurable (gridStatistic (n := n) useCvM) := by
  unfold gridStatistic
  cases useCvM <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop

theorem cvm_le_sup {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : gridStatistic true x ≤ ‖x‖ := by
  have hs : (∑ i, (x i)^2) ≤ (n : ℝ)*‖x‖^2 := by
    calc
      _ ≤ ∑ _ : Fin n, ‖x‖^2 := by
        apply sum_le_sum
        intro i hi
        have h : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
        nlinarith [abs_le.mp h]
      _ = _ := by simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : (∑ i, (x i)^2)/(n : ℝ) ≤ ‖x‖^2 := (div_le_iff₀ hnR).mpr (by nlinarith only [hs])
  have hh := Real.sqrt_le_sqrt hsq
  simpa only [gridStatistic,↓reduceIte,Real.sqrt_sq (norm_nonneg x)] using hh

/-- Both retained statistics have the same exact process perturbation bound. -/
theorem statistic_lipschitz {n : ℕ} (hn : 0 < n) (useCvM : Bool) (x y : Fin n → ℝ) :
    |gridStatistic useCvM x-gridStatistic useCvM y| ≤ ‖x-y‖ := by
  cases useCvM
  · exact abs_norm_sub_norm_le x y
  · have hnR : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    rw [cvm_eq_norm,cvm_eq_norm,← sub_div,abs_div,abs_of_pos hnR]
    have h := div_le_div_of_nonneg_right (abs_norm_sub_norm_le (WithLp.toLp 2 x) (WithLp.toLp 2 y)) hnR.le
    have he : WithLp.toLp 2 x-WithLp.toLp 2 y=WithLp.toLp 2 (x-y) := rfl
    rw [he,← cvm_eq_norm] at h
    exact h.trans (cvm_le_sup hn (x-y))

/-- The scalar Gaussian kernel statistic is this same grid functional. -/
theorem projected_statistic_identity {n : ℕ} (useCvM : Bool) (w : Fin n → Fin n → ℝ) (z : Fin n → ℝ) :
    ProjectedStatisticKernel.statistic useCvM w z=
      gridStatistic useCvM (fun t ↦ (Real.sqrt (n : ℝ))⁻¹*(w t ⬝ᵥ z)) := rfl

/-- A process coupling tail dominates the corresponding statistic tail. -/
theorem statistic_error_subset {n : ℕ} {Ω : Type*} (hn : 0 < n) (useCvM : Bool)
    (X Y : Ω → Fin n → ℝ) (e : ℝ) :
    {ω | e < |gridStatistic useCvM (X ω)-gridStatistic useCvM (Y ω)|} ⊆
      {ω | e < ‖X ω-Y ω‖} := by
  intro ω hω
  exact lt_of_lt_of_le hω (statistic_lipschitz hn useCvM (X ω) (Y ω))

end FiniteGridStatistics
end ResidualProcesses
