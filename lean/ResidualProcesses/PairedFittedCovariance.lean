import ResidualProcesses.MatrixMeasurability

/-! Original fitted matrix covariance, cdf and correction coefficient,
with data measurability and exact inverse-threshold identities. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace PairedFittedCovariance

open PairedMatrices PairedMatrixLimit PairedCovarianceMatrices PairedOracleMatrices

noncomputable def fittedOrdering {E : Type*} (useREML : Bool)
    (M D : ℕ → E → ℝ) (n : ℕ) (e : E) : Row n → ℝ :=
  let fit := ExampleLimits.fittedVariances useREML M D n e
  let y := observations M D n e
  ordering n fit.1 fit.2 y (gls n fit.1 fit.2 y 0) (gls n fit.1 fit.2 y 1)

noncomputable def fittedCDF {E : Type*} (useREML : Bool)
    (M D : ℕ → E → ℝ) (n : ℕ) (e : E) (t : ℝ) : ℝ :=
  empiricalOrderingCDF n (fittedOrdering useREML M D n e) t

noncomputable def fittedKernel {E : Type*} (useREML : Bool)
    (M D : ℕ → E → ℝ) (n : ℕ) (e : E) (s t : ℝ) : ℝ :=
  let fit := ExampleLimits.fittedVariances useREML M D n e
  leadingKernel n fit.1 fit.2 (fittedOrdering useREML M D n e) s t

noncomputable def fittedCoefficient {E : Type*} (useREML : Bool)
    (M D : ℕ → E → ℝ) (n : ℕ) (e : E) (t : ℝ) : Fin 2 → ℝ :=
  let fit := ExampleLimits.fittedVariances useREML M D n e
  let y := observations M D n e
  matrixCoefficient n fit.1 fit.2 y (gls n fit.1 fit.2 y 0) (gls n fit.1 fit.2 y 1) t

theorem covariance_continuous (n : ℕ) :
    Continuous (fun p : ℝ × ℝ ↦ PairedMatrices.covariance n p.1 p.2) := by
  unfold PairedMatrices.covariance covarianceBlock
  fun_prop

theorem fitted_ordering_measurable {E : Type*} [MeasurableSpace E]
    (useREML : Bool) (M D : ℕ → E → ℝ)
    (hmM : ∀ j, Measurable (M j)) (hmD : ∀ j, Measurable (D j)) (n : ℕ) :
    Measurable (fittedOrdering useREML M D n) := by
  let fit := ExampleLimits.fittedVariances useREML M D n
  have hf : Measurable fit := FittedThresholds.fitted_variances_measurable M D hmM hmD useREML n
  have hy : Measurable (observations M D n) := by
    apply Measurable.of_eval
    rintro ⟨i,j⟩
    fin_cases i
    · exact (hmM j.val).add (hmD j.val)
    · exact (hmM j.val).sub (hmD j.val)
  have hS : Measurable (fun e ↦ PairedMatrices.covariance n (fit e).1 (fit e).2) :=
    (covariance_continuous n).measurable.comp hf
  have hi : Measurable (fun e ↦ (PairedMatrices.covariance n (fit e).1 (fit e).2)⁻¹) :=
    MatrixMeasurability.measurable_inverse _ hS
  have hg : Measurable (fun e ↦ gls n (fit e).1 (fit e).2 (observations M D n e)) := by
    have hG : Measurable (fun e ↦ (design n).transpose*
        (PairedMatrices.covariance n (fit e).1 (fit e).2)⁻¹*design n) :=
      MatrixMeasurability.measurable_matrix_mul _ _
        (MatrixMeasurability.measurable_matrix_mul _ _ measurable_const hi) measurable_const
    exact MatrixMeasurability.measurable_mulVec _ _
      (MatrixMeasurability.measurable_inverse _ hG)
      (MatrixMeasurability.measurable_mulVec _ _ measurable_const
        (MatrixMeasurability.measurable_mulVec _ _ hi hy))
  change Measurable (fun e ↦ ordering n (fit e).1 (fit e).2 (observations M D n e)
    (gls n (fit e).1 (fit e).2 (observations M D n e) 0)
    (gls n (fit e).1 (fit e).2 (observations M D n e) 1))
  have hB : Measurable (fun e ↦ blup n (fit e).1 (fit e).2) :=
    MatrixMeasurability.measurable_matrix_mul _ _
      ((hf.fst.sub hf.snd).smul measurable_const) hi
  have hb : Measurable (fun e ↦ ![gls n (fit e).1 (fit e).2 (observations M D n e) 0,
      gls n (fit e).1 (fit e).2 (observations M D n e) 1]) := by
    apply Measurable.of_eval
    intro i
    fin_cases i
    · change Measurable (fun e ↦ gls n (fit e).1 (fit e).2 (observations M D n e) (0 : Fin 2))
      exact (measurable_pi_apply (0 : Fin 2)).comp hg
    · change Measurable (fun e ↦ gls n (fit e).1 (fit e).2 (observations M D n e) (1 : Fin 2))
      exact (measurable_pi_apply (1 : Fin 2)).comp hg
  have hXb := MatrixMeasurability.measurable_mulVec (fun _ : E ↦ design n) _ measurable_const hb
  exact hXb.add (MatrixMeasurability.measurable_mulVec _ _ hB (hy.sub hXb))

theorem fitted_cdf_measurable {E : Type*} [MeasurableSpace E]
    (useREML : Bool) (M D : ℕ → E → ℝ)
    (hmM : ∀ j, Measurable (M j)) (hmD : ∀ j, Measurable (D j)) (n : ℕ) (t : ℝ) :
    Measurable (fun e ↦ fittedCDF useREML M D n e t) := by
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i hi
  exact Measurable.ite (measurableSet_le
    ((measurable_pi_apply i).comp (fitted_ordering_measurable useREML M D hmM hmD n))
    measurable_const) measurable_const measurable_const

theorem fitted_matrix_identities {E : Type*} (useREML : Bool) (M D : ℕ → E → ℝ)
    (n : ℕ) (hn : n ≠ 0) (e : E)
    (hv : (ExampleLimits.fittedVariances useREML M D n e).1 ≠ 0)
    (hw : (ExampleLimits.fittedVariances useREML M D n e).2 ≠ 0)
    (hκ : 0 < 1-(ExampleLimits.fittedVariances useREML M D n e).2 /
      (ExampleLimits.fittedVariances useREML M D n e).1)
    (hβ : 0 ≤ Probability.sampleMean D n e) :
    (∀ t, fittedCDF useREML M D n e t =
      Paired.thresholdOrderingCDF (EmpiricalCDF.ecdf M n e)
        (ExampleLimits.fittedInverse useREML M D n e 1)
        (ExampleLimits.fittedInverse useREML M D n e (-1)) t) ∧
    (∀ s t, fittedKernel useREML M D n e s t =
      Paired.thresholdKernel (EmpiricalCDF.ecdf M n e)
        (ExampleLimits.fittedInverse useREML M D n e 1)
        (ExampleLimits.fittedInverse useREML M D n e (-1)) s t) ∧
    (∀ t, fittedCoefficient useREML M D n e t =
      ![0,Paired.thresholdMean (EmpiricalCDF.ecdf M n e)
        (ExampleLimits.fittedInverse useREML M D n e 1)
        (ExampleLimits.fittedInverse useREML M D n e (-1)) t/
          (2*√(2*(ExampleLimits.fittedVariances useREML M D n e).2))]) := by
  have hg := observation_gls_eq M D n hn e _ _ hv hw
  refine ⟨?_,?_,?_⟩
  · intro t
    dsimp only [fittedCDF,fittedOrdering]
    rw [hg]
    exact matrix_cdf_eq_inverse M D n e _ _ _ _ hv hw hκ t
  · intro s t
    dsimp only [fittedKernel,fittedOrdering]
    rw [hg]
    exact matrix_kernel_eq_inverse M D n e _ _ _ _ hv hw hκ hβ s t
  · intro t
    dsimp only [fittedCoefficient]
    rw [hg]
    exact matrix_coefficient_eq_inverse M D n e _ _ _ _ hv hw hκ t

end PairedFittedCovariance
end ResidualProcesses
