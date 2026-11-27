import ResidualProcesses.MarkedVectorCLT
import ResidualProcesses.BrownianProperties

/-! Identification of the paired indicator finite-dimensional limits
with the constructed tight Gaussian bridge-increment candidate. The
data assumptions are iid Gaussian marks independent of the Gaussian
ordering coordinate; convergence is a conclusion. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace PairedFiniteLimits

noncomputable def normalTime (μ : ℝ) (v : ℝ≥0) (t : ℝ) : BrownianProperties.Time :=
  ⟨cdf (gaussianReal μ v) t,cdf_nonneg _ _,cdf_le_one _ _⟩

theorem normal_time_monotone (μ : ℝ) (v : ℝ≥0) :
    Monotone (fun t ↦ (normalTime μ v t).val) := monotone_cdf _

noncomputable def indicatorMean (μ : ℝ) (v : ℝ≥0) (β t : ℝ) : ℝ :=
  cdf (gaussianReal μ v) (t-β)-cdf (gaussianReal μ v) (t+β)

noncomputable def centeredWeight (μ : ℝ) (v : ℝ≥0) (β t c : ℝ) : ℝ :=
  (Paired.h β t c-indicatorMean μ v β t)/2

theorem centered_weight_measurable (μ : ℝ) (v : ℝ≥0) (β t : ℝ) :
    Measurable (centeredWeight μ v β t) :=
  ((MarkedCLT.measurable_indicator_weight β t).sub_const _).div_const 2

theorem centered_weight_bound (μ : ℝ) (v : ℝ≥0) (β t c : ℝ) :
    |centeredWeight μ v β t c| ≤ 1 := by
  have hm : |indicatorMean μ v β t| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> dsimp [indicatorMean] <;>
      linarith [cdf_nonneg (gaussianReal μ v) (t-β),cdf_nonneg (gaussianReal μ v) (t+β),
        cdf_le_one (gaussianReal μ v) (t-β),cdf_le_one (gaussianReal μ v) (t+β)]
  have hi := MarkedCLT.abs_indicator_weight_le_one β t c
  have hs := abs_sub (Paired.h β t c) (indicatorMean μ v β t)
  dsimp [centeredWeight]
  rw [abs_div]
  norm_num
  linarith

/-- The second moments of the centered indicator weights are exactly
the covariance of the constructed bridge increments. -/
theorem centered_weight_cross_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (C : Ω → ℝ) (μ : ℝ) (v : ℝ≥0) (β s t : ℝ) (hβ : 0 ≤ β)
    (hC : HasLaw C (gaussianReal μ v) P) :
    (∫ ω, centeredWeight μ v β s (C ω)*centeredWeight μ v β t (C ω) ∂P) =
      Paired.oracleKernel (cdf (gaussianReal μ v)) β s t-
        indicatorMean μ v β s*indicatorMean μ v β t/4 := by
  have hs := MarkedCLT.indicator_first_moment C μ v β s hβ hC
  have ht := MarkedCLT.indicator_first_moment C μ v β t hβ hC
  have hc := MarkedCLT.indicator_corrected_covariance C μ v β s t hβ hC
  rw [covariance,hs,ht] at hc
  unfold indicatorMean
  rw [← hc,← integral_div]
  congr 1
  funext ω
  dsimp [centeredWeight,indicatorMean]
  ring

/-- A single tight Gaussian bridge-increment candidate serves as the
joint limit for every finite set of population-centered empirical
indicator coordinates. Both the candidate and convergence are proved. -/
theorem exists_population_centered_finite_limits
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace (BoundedProcesses.BoundedPath ℝ)]
    [BorelSpace (BoundedProcesses.BoundedPath ℝ)]
    (C η : ℕ → Ω → ℝ) (μ : ℝ) (v : ℝ≥0) (β : ℝ) (hβ : 0 ≤ β)
    (hC : ∀ n, Measurable (C n)) (hη : ∀ n, Measurable (η n))
    (hi : iIndepFun (fun n ω ↦ (C n ω,η n ω)) P)
    (hd : ∀ n, IdentDistrib (fun ω ↦ (C n ω,η n ω))
      (fun ω ↦ (C 0 ω,η 0 ω)) P P)
    (hCη : IndepFun (C 0) (η 0) P)
    (hCLaw : HasLaw (C 0) (gaussianReal μ v) P)
    (hηLaw : HasLaw (η 0) (gaussianReal 0 1) P) :
    ∃ (P' : Measure (ℕ → ℝ)) (Z : (ℕ → ℝ) → BoundedProcesses.BoundedPath ℝ),
      ∃ hP' : IsProbabilityMeasure P',
      letI := hP'
      Measurable Z ∧ IsTightMeasureSet {P'.map Z} ∧
      (∀ s t, cov[fun ω ↦ Z ω s,fun ω ↦ Z ω t; P'] =
        Paired.oracleKernel (cdf (gaussianReal μ v)) β s t-
          indicatorMean μ v β s*indicatorMean μ v β t/4) ∧
      (∀ (d : ℕ) (t : Fin d → ℝ), TendstoInDistribution
        (fun (n : ℕ) (ω : Ω) (i : Fin d) ↦ (√n)⁻¹*
          ∑ j ∈ range n, η j ω*centeredWeight μ v β (t i) (C j ω))
        atTop (fun ω i ↦ Z ω (t i)) (fun _ ↦ P) P') := by
  obtain ⟨P',Z,hP',hZ,htight,hmean,hcov,hgauss⟩ :=
    BrownianProperties.exists_paired_bridge_candidate (normalTime μ v)
      (normal_time_monotone μ v) β hβ
  let := hP'
  refine ⟨P',Z,hP',hZ,htight,hcov,?_⟩
  intro d t
  apply MarkedVectorCLT.bounded_weight_vector_clt C η
    (fun i ↦ centeredWeight μ v β (t i)) (fun _ ↦ 1) hC hη
    (fun i ↦ centered_weight_measurable μ v β (t i))
    (fun i ↦ centered_weight_bound μ v β (t i)) hi hd hCη hηLaw
  · intro i
    exact (lp.evalCLM ℝ (fun _ : ℝ ↦ ℝ) ∞ (t i)).continuous.measurable.comp hZ
  · exact hgauss d t
  · exact fun i ↦ hmean (t i)
  · intro i j
    exact (hcov (t i) (t j)).trans
      (centered_weight_cross_moment (C 0) μ v β (t i) (t j) hβ hCLaw).symm

end PairedFiniteLimits
end ResidualProcesses
