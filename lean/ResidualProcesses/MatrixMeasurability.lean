import ResidualProcesses.PairedCovarianceMatrices

/-! Measurability of the total matrix-inverse convention, including
singular matrices. This avoids silently discarding exceptional fits when
constructing observed-data covariance and modulus errors. -/

open MeasureTheory Matrix

namespace ResidualProcesses
namespace MatrixMeasurability

theorem inverse_measurable {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (fun A : Matrix ι ι ℝ ↦ A⁻¹) := by
  simp_rw [Matrix.inv_def,Ring.inverse_eq_inv]
  have hd : Continuous (fun A : Matrix ι ι ℝ ↦ A.det) := by fun_prop
  have ha : Continuous (fun A : Matrix ι ι ℝ ↦ A.adjugate) := by fun_prop
  exact hd.measurable.inv.smul ha.measurable

@[fun_prop]
theorem measurable_inverse {E ι : Type*} [MeasurableSpace E] [Fintype ι] [DecidableEq ι]
    (A : E → Matrix ι ι ℝ) (hA : Measurable A) : Measurable (fun e ↦ (A e)⁻¹) :=
  inverse_measurable.comp hA

@[fun_prop]
theorem measurable_mulVec {E ι κ : Type*} [MeasurableSpace E] [Fintype ι] [Fintype κ]
    (A : E → Matrix ι κ ℝ) (y : E → κ → ℝ) (hA : Measurable A) (hy : Measurable y) :
    Measurable (fun e ↦ A e *ᵥ y e) := by
  exact (show Continuous (fun p : Matrix ι κ ℝ × (κ → ℝ) ↦ p.1 *ᵥ p.2) by
    fun_prop).measurable.comp (hA.prodMk hy)

@[fun_prop]
theorem measurable_matrix_mul {E ι κ τ : Type*} [MeasurableSpace E]
    [Fintype ι] [Fintype κ] [Fintype τ]
    (A : E → Matrix ι κ ℝ) (B : E → Matrix κ τ ℝ) (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun e ↦ A e*B e) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  apply Finset.measurable_sum
  intro k hk
  exact ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hA)).mul
    ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hB))

end MatrixMeasurability
end ResidualProcesses
