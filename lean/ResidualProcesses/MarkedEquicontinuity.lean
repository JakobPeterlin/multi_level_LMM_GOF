import ResidualProcesses.CDFProbability
import ResidualProcesses.ProcessApproximation

/-! Stochastic equicontinuity for the actual Gaussian marked empirical
cdf on an independent product sampling space. The conditional kernel is
constructed as a constant Gaussian-sample law and the covariance error
is derived from the uniform empirical-cdf law. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal BigOperators

namespace ResidualProcesses
namespace MarkedEquicontinuity

noncomputable def markedCDF {E Ω : Type*} (C : ℕ → E → ℝ) (η : ℕ → Ω → ℝ)
    (n : ℕ) (p : E × Ω) (t : ℝ) : ℝ :=
  (Real.sqrt (n:ℝ))⁻¹ * ∑ j ∈ range n, threshold (C j p.1) t * η j p.2

theorem indicator_cdf_eq {E : Type*} (C : ℕ → E → ℝ) (n : ℕ) (e : E) (t : ℝ) :
    GaussianLinear.indicatorCdf (fun i : Fin n ↦ C i e) t =
      EmpiricalCDF.ecdf C n e t := by
  unfold GaussianLinear.indicatorCdf EmpiricalCDF.ecdf
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ threshold (C i e) t)]

theorem identity_projection_process {E Ω : Type*} (C : ℕ → E → ℝ) (η : ℕ → Ω → ℝ)
    (n : ℕ) (p : E × Ω) (t : ℝ) :
    GaussianLinear.linearProcess
      (GaussianLinear.projectedCoefficient (fun i : Fin n ↦ C i p.1)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))
      (fun i p ↦ η i p.2) t p = markedCDF C η n p t := by
  change (∑ i : Fin n, (Real.sqrt (n:ℝ))⁻¹ * threshold (C i p.1) t * η i p.2) = _
  simp_rw [mul_assoc]
  rw [← mul_sum,Fin.sum_univ_eq_sum_range (fun i ↦ threshold (C i p.1) t * η i p.2)]
  rfl

/-- The iid sampling model implies the global stochastic modulus used
for fitted-threshold replacement. Neither tightness nor a covariance
convergence assumption is an input. -/
theorem gaussian_marked_cdf_equicontinuity
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) (P : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (C : ℕ → E → ℝ) (η : ℕ → Ω → ℝ)
    (hC : ∀ i, Measurable (C i)) (hη : ∀ i, Measurable (η i))
    (hiC : Pairwise (fun i j ↦ IndepFun (C i) (C j) ν))
    (hdC : ∀ i, IdentDistrib (C i) (C 0) ν ν)
    (hiη : iIndepFun η P) (hηLaw : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    (μ : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (hCLaw : HasLaw (C 0) (gaussianReal μ v) ν)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      ν.prod P {p | ∃ s t : ℝ,
        Real.sqrt |cdf (gaussianReal μ v) s-cdf (gaussianReal μ v) t| ≤ δ ∧
        ε < |markedCDF C η n p s-markedCDF C η n p t|} < ENNReal.ofReal γ := by
  let G := cdf (gaussianReal μ v)
  have hG0 : ∀ t, 0 ≤ G t := fun t ↦ cdf_nonneg _ t
  have hG1 : ∀ t, G t ≤ 1 := fun t ↦ cdf_le_one _ t
  have hGc : Continuous G := GaussianCDF.continuous_gaussian_cdf μ v hv
  have h := ConditionalIndicators.projected_indicator_array_equicontinuity
    (fun n ↦ n) (fun _ ↦ ν) (fun _ ↦ Kernel.const E P)
    (fun n e i ↦ C i e) (fun n i ↦ hC i)
    (fun n _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
    (fun _ ↦ measurable_const) (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    (fun n i p ↦ η i p.2) (fun n i ↦ (hη i).comp measurable_snd)
    (fun n _ ↦ hiη.precomp Fin.val_injective) (fun n _ i ↦ hηLaw i)
    (fun s t ↦ Real.sqrt |G s-G t|) (fun _ _ ↦ Real.sqrt_nonneg _)
    (fun n e ↦ 2*CDFProbability.uniformError C G n e)
    (fun n ↦ (CDFProbability.uniform_error_measurable C hC G hGc hG0 hG1 n).const_mul 2)
    (by
      intro n e s t
      rw [Real.sq_sqrt (abs_nonneg _)]
      exact (GaussianLinear.projected_indicator_domination (fun i : Fin n ↦ C i e)
        (ContinuousLinearMap.id ℝ _) (fun _ ↦ rfl) (fun _ _ ↦ rfl) s t).trans
        (by simpa only [indicator_cdf_eq] using
          CDFProbability.empirical_increment_comparison C G hG0 hG1 n e s t))
    (by
      intro r hr
      have ht := CDFProbability.gaussian_uniform_cdf_in_probability C hC hiC hdC
        μ v hv hCLaw (show 0 < r/2 by positivity)
      have heq (n : ℕ) : {e | r < 2*CDFProbability.uniformError C G n e} =
          {e | ∃ t, r/2 < |EmpiricalCDF.ecdf C n e t-G t|} := by
        ext e
        change r < 2*CDFProbability.uniformError C G n e ↔
          ∃ t, r/2 < |EmpiricalCDF.ecdf C n e t-G t|
        rw [← CDFProbability.uniform_error_gt_iff C G hG0 hG1]
        constructor <;> intro h <;> linarith
      simpa only [heq] using ht) hε hγ
  simpa only [Measure.compProd_const,identity_projection_process] using h

/-- The preceding source-process modulus supplies the stochastic input
to random-index replacement. Index maps may depend on both samples. -/
theorem gaussian_marked_random_index_replacement
    {E Ω S : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) (P : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (C : ℕ → E → ℝ) (η : ℕ → Ω → ℝ)
    (hC : ∀ i, Measurable (C i)) (hη : ∀ i, Measurable (η i))
    (hiC : Pairwise (fun i j ↦ IndepFun (C i) (C j) ν))
    (hdC : ∀ i, IdentDistrib (C i) (C 0) ν ν)
    (hiη : iIndepFun η P) (hηLaw : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    (μ : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (hCLaw : HasLaw (C 0) (gaussianReal μ v) ν)
    (p q : ℕ → E × Ω → S → ℝ)
    (hindex : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n ↦ ν.prod P {ω | ∃ t, δ <
        |cdf (gaussianReal μ v) (p n ω t)-cdf (gaussianReal μ v) (q n ω t)|})
      atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ν.prod P {ω | ∃ t, ε <
      |markedCDF C η n ω (p n ω t)-markedCDF C η n ω (q n ω t)|}) atTop (𝓝 0) := by
  apply ProcessApproximation.random_index_replacement (fun _ ↦ ν.prod P)
    (fun n t ω ↦ markedCDF C η n ω t)
    (fun s t ↦ Real.sqrt |cdf (gaussianReal μ v) s-cdf (gaussianReal μ v) t|) p q
    (fun _ _ hε hγ ↦ gaussian_marked_cdf_equicontinuity ν P C η hC hη hiC hdC
      hiη hηLaw μ v hv hCLaw hε hγ) ?_ hε
  intro δ hδ
  convert hindex (δ^2) (sq_pos_of_pos hδ) using 1
  ext n
  simp only [Real.lt_sqrt hδ.le]

end MarkedEquicontinuity
end ResidualProcesses
