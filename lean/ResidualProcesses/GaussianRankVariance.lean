import ResidualProcesses.ScalarVarianceReplacement
import ResidualProcesses.ScalarGridRanks
import ResidualProcesses.ScaleRankMonotonicity
import ResidualProcesses.GaussianSeminorm
import ResidualProcesses.MonteCarlo

/-! Gaussian scalar rank comparisons for finite or varying reference size.
These are the probability step following the exact omitted-slope F reduction. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal
set_option autoImplicit false
namespace ResidualProcesses
namespace GaussianRankVariance
open SingleRankReplacement

/-- Replacing only the primary law in an independent scalar rank experiment
costs at most its uniform cdf discrepancy, for every interior rank threshold. -/
theorem replacement (μ ρ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (B k : ℕ) (hk : 0 < k) (hkB : k ≤ B) (d : ℝ)
    (hbound : ∀ x, |μ.real {y | y ≤ x}-ρ.real {y | y ≤ x}| ≤ d) :
    |(μ.prod (Measure.pi (fun _ : Fin B ↦ ν))).real (rejection B k)-
      (ρ.prod (Measure.pi (fun _ : Fin B ↦ ν))).real (rejection B k)| ≤ d := by
  rw [rejection_eq_cutoff B k hk hkB]
  exact ThresholdIntegration.threshold_replacement_bound μ ρ (Measure.pi (fun _ : Fin B ↦ ν))
    (fun v : Fin B → ℝ ↦ v (Tuple.sort v ⟨B-k,by omega⟩))
    (QuantileMeasurability.sorted_value_measurable ⟨B-k,by omega⟩) d hbound

/-- Uniform cdf convergence gives rank-probability convergence without a
condition relating bootstrap size to sample size. -/
theorem varying_reference (μ : ℕ → Measure ℝ) (ρ ν : Measure ℝ)
    [∀ n, IsProbabilityMeasure (μ n)] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (B k : ℕ → ℕ) (hk : ∀ n, 0 < k n) (hkB : ∀ n, k n ≤ B n)
    (hcdf : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x : ℝ,
      |(μ n).real {y | y ≤ x}-ρ.real {y | y ≤ x}| ≤ η) :
    Tendsto (fun n ↦ (μ n |>.prod (Measure.pi (fun _ : Fin (B n) ↦ ν))).real (rejection (B n) (k n))-
      (ρ.prod (Measure.pi (fun _ : Fin (B n) ↦ ν))).real (rejection (B n) (k n))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  filter_upwards [hcdf (η/2) (by positivity)] with n hn
  rw [Real.dist_eq,sub_zero]
  exact (replacement (μ n) ρ ν (B n) (k n) (hk n) (hkB n) (η/2) hn).trans_lt (by linarith)

/-- A nondegenerate Gaussian absolute value is atomless, including at zero. -/
theorem absolute_atomless (v : ℝ≥0) (hv : v ≠ 0) :
    NullSingletonClass ((gaussianReal 0 v).map abs) := by
  letI : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  constructor
  intro x
  rw [Measure.map_apply measurable_abs (measurableSet_singleton x)]
  have hsub : abs ⁻¹' {x} ⊆ {x} ∪ {-x} := by
    intro y hy
    have hy' : |y|=x := hy
    by_cases h : 0 ≤ y
    · left
      simpa only [Set.mem_singleton_iff,abs_of_nonneg h] using hy'
    · right
      rw [abs_of_neg (lt_of_not_ge h)] at hy'
      simp only [Set.mem_singleton_iff]
      linarith
  apply le_antisymm _ bot_le
  calc
    _ ≤ (gaussianReal 0 v) {x}+(gaussianReal 0 v) {-x} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ = 0 := by simp only [measure_singleton,zero_add]
/-- Exact finite-reference rejection formula for any primary law, with
closed-tail tie handling and the plus-one count retained. -/
theorem binomial_probability (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (B k : ℕ) (hk : 0 < k) (hkB : k ≤ B) :
    (μ.prod (Measure.pi (fun _ : Fin B ↦ ν))).real (rejection B k)=
      ∫ x, MonteCarlo.binomCDF B k (ν.real {z | x ≤ z}) ∂μ := by
  classical
  let S := rejection B k
  have hS : MeasurableSet S := rejection_measurable B k hk hkB
  let f := S.indicator (fun _ ↦ (1 : ℝ))
  have hf : Integrable f (μ.prod (Measure.pi (fun _ : Fin B ↦ ν))) :=
    (integrable_const 1).indicator hS
  change (μ.prod (Measure.pi (fun _ : Fin B ↦ ν))).real S=_
  rw [← integral_indicator_one hS]
  change (∫ z, f z ∂μ.prod (Measure.pi (fun _ : Fin B ↦ ν)))=_
  rw [integral_prod f hf]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  have he : (fun v : Fin B → ℝ ↦ f (x,v))=
      {v : Fin B → ℝ | (univ.filter (fun b ↦ x ≤ v b)).card<k}.indicator (fun _ ↦ (1 : ℝ)) := by
    funext v
    simp only [f,S,rejection,Set.indicator,Set.mem_ofPred_eq]
    split_ifs <;> (try rfl) <;> omega
  change (∫ v, f (x,v) ∂Measure.pi (fun _ : Fin B ↦ ν))=MonteCarlo.binomCDF B k (ν.real {z | x ≤ z})
  rw [he]
  change (∫ v, ({v : Fin B → ℝ | (univ.filter (fun b ↦ x ≤ v b)).card<k}).indicator 1 v
    ∂Measure.pi (fun _ : Fin B ↦ ν))=_
  have hm : MeasurableSet {v : Fin B → ℝ | (univ.filter (fun b ↦ x ≤ v b)).card<k} := by
    have hh := hS.preimage ((show Measurable (fun v : Fin B → ℝ ↦ (x,v)) by fun_prop))
    convert hh using 1
    ext v
    simp only [S,rejection,Set.mem_ofPred_eq,Set.mem_preimage]
    omega
  rw [integral_indicator_one hm]
  exact MonteCarlo.binomial_cdf_law ν (measurableSet_le measurable_const measurable_id) B k

end GaussianRankVariance
end ResidualProcesses
