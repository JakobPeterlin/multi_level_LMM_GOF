import ResidualProcesses.GaussianVectorLaws
import ResidualProcesses.BrownianProperties
import ResidualProcesses.GaussianLinear
import ResidualProcesses.BoundedProcesses

/-! Exact Brownian-bridge representation of the centered Gaussian
multiplier empirical cdf, conditional on an arbitrary finite data set.
The data may contain ties. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace EmpiricalBridge

open GaussianLinear BrownianProperties BoundedProcesses

noncomputable def empiricalTime {n : ℕ} (u : Fin n → ℝ) (t : ℝ) : Time :=
  ⟨indicatorCdf u t,indicator_cdf_bounds u t⟩

noncomputable def process {Ω : Type*} {n : ℕ} (u : Fin n → ℝ)
    (ξ : Fin n → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  (√n)⁻¹*∑ i, (threshold (u i) t-indicatorCdf u t)*ξ i ω

theorem process_centering {Ω : Type*} {n : ℕ} (u : Fin n → ℝ)
    (ξ : Fin n → Ω → ℝ) (t : ℝ) (ω : Ω) :
    process u ξ t ω = (√n)⁻¹*∑ i, (ξ i ω-(∑ j, ξ j ω)/n)*threshold (u i) t := by
  simp only [process,indicatorCdf,sub_mul,sum_sub_distrib,← mul_sum]
  have hs : (∑ i, threshold (u i) t*ξ i ω) = ∑ i, ξ i ω*threshold (u i) t := by
    apply sum_congr rfl
    intro i hi
    ring
  rw [hs]
  ring

theorem threshold_product (x s t : ℝ) : threshold x s*threshold x t = threshold x (min s t) := by
  by_cases hs : x ≤ s <;> by_cases ht : x ≤ t <;> simp [threshold,hs,ht]

theorem indicator_cdf_monotone {n : ℕ} (u : Fin n → ℝ) : Monotone (indicatorCdf u) := by
  intro s t hst
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply sum_le_sum
  intro i hi
  unfold threshold
  split_ifs <;> norm_num
  linarith

theorem centered_weight_covariance {n : ℕ} (hn : n ≠ 0) (u : Fin n → ℝ) (s t : ℝ) :
    (∑ i, (threshold (u i) s-indicatorCdf u s)*(threshold (u i) t-indicatorCdf u t))/n =
      min (indicatorCdf u s) (indicatorCdf u t)-indicatorCdf u s*indicatorCdf u t := by
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  rw [← (indicator_cdf_monotone u).map_min]
  simp only [mul_sub,sub_mul,threshold_product,sum_sub_distrib,← mul_sum,← sum_mul,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,indicatorCdf]
  field_simp
  ring

theorem weighted_normal_covariance
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (ξ : ι → Ω → ℝ) (hi : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (a b : ι → ℝ) :
    cov[fun ω ↦ ∑ i, a i*ξ i ω,fun ω ↦ ∑ i, b i*ξ i ω;P] = ∑ i, a i*b i := by
  classical
  have hlp (i : ι) := (hξ i).hasGaussianLaw.memLp_two
  have hcov (i j : ι) : cov[ξ i,ξ j;P] = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst j
      rw [covariance_self (hξ i).aemeasurable,(hξ i).variance_eq]
      simp
    · rw [(hi.indepFun hij).covariance_eq_zero (hlp i) (hlp j)]
      simp [hij]
  rw [covariance_fun_sum_fun_sum (fun i ↦ (hlp i).const_mul (a i))
    (fun i ↦ (hlp i).const_mul (b i))]
  simp only [covariance_const_mul_left,covariance_const_mul_right,hcov]
  simp [mul_comm]

theorem process_covariance
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : n ≠ 0) (u : Fin n → ℝ) (ξ : Fin n → Ω → ℝ)
    (hi : iIndepFun ξ P) (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (s t : ℝ) :
    cov[process u ξ s,process u ξ t;P] =
      min (indicatorCdf u s) (indicatorCdf u t)-indicatorCdf u s*indicatorCdf u t := by
  unfold process
  simp only [covariance_const_mul_left,covariance_const_mul_right]
  rw [weighted_normal_covariance ξ hi hξ,← mul_assoc,← pow_two,inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg n),inv_mul_eq_div]
  exact centered_weight_covariance hn u s t

theorem process_mean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (u : Fin n → ℝ) (ξ : Fin n → Ω → ℝ)
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (t : ℝ) :
    (∫ ω, process u ξ t ω ∂P) = 0 := by
  unfold process
  rw [integral_const_mul,integral_finsetSum _ (fun i _ ↦
    (hξ i).hasGaussianLaw.integrable.const_mul _)]
  have hm (i : Fin n) : (∫ ω, ξ i ω ∂P) = 0 := by rw [(hξ i).integral_eq]; simp
  simp only [integral_const_mul,hm,mul_zero,sum_const_zero]

theorem weighted_normal_gaussian
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (ξ : ι → Ω → ℝ) (hi : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) (a : ι → ℝ) :
    HasGaussianLaw (fun ω ↦ ∑ i, a i*ξ i ω) P := by
  let L : (ι → ℝ) →L[ℝ] ℝ := ∑ i, a i • ContinuousLinearMap.proj i
  convert (hi.hasGaussianLaw (fun i ↦ (hξ i).hasGaussianLaw)).map_fun L using 1
  funext ω
  simp [L]

theorem process_projection_gaussian
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (u : Fin n → ℝ) (ξ : Fin n → Ω → ℝ)
    (hi : iIndepFun ξ P) (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P)
    (t : ι → ℝ) (a : ι → ℝ) :
    HasGaussianLaw (fun ω ↦ ∑ i, a i*process u ξ (t i) ω) P := by
  convert weighted_normal_gaussian ξ hi hξ
    (fun j ↦ ∑ i, a i*(√n)⁻¹*(threshold (u j) (t i)-indicatorCdf u (t i))) using 1
  funext ω
  simp only [process,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem bridge_projection_gaussian_fintype
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {Y : Ω → Time → ℝ} (h : HasBrownianLaws Y P) (t : ι → Time) (a : ι → ℝ) :
    HasGaussianLaw (fun ω ↦ ∑ i, a i*(Y ω (t i)-(t i).val*Y ω endpoint)) P := by
  let e := Fintype.equivFin ι
  have hh := bridge_projection_gaussian h (Fintype.card ι)
    (fun i ↦ t (e.symm i)) (fun i ↦ a (e.symm i))
  convert hh using 1
  funext ω
  exact (e.symm.sum_comp _).symm

theorem finite_bridge_law
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {n : ℕ} (hn : n ≠ 0) (u : Fin n → ℝ) (ξ : Fin n → Ω → ℝ)
    (hmξ : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P)
    (Y : Ω' → C(Time,ℝ)) (hY : Measurable Y)
    (hB : HasBrownianLaws (fun ω t ↦ Y ω t) P') (t : ι → ℝ) :
    IdentDistrib (fun ω i ↦ process u ξ (t i) ω)
      (fun ω i ↦ bridge (Y ω) (empiricalTime u (t i))) P P' := by
  apply GaussianVectorLaws.centered_gaussian_identDistrib
  · apply Measurable.of_eval
    intro i
    unfold process
    exact (Finset.measurable_sum _ (fun j _ ↦ (hmξ j).const_mul _)).const_mul _
  · exact Measurable.of_eval (fun i ↦ (continuous_eval_const _).measurable.comp
      (bridge_continuous.measurable.comp hY))
  · exact process_projection_gaussian u ξ hi hξ t
  · intro a
    simp only [bridge_apply]
    exact bridge_projection_gaussian_fintype hB _ a
  · exact fun i ↦ process_mean u ξ hξ (t i)
  · intro i
    simp only [bridge_apply]
    exact bridge_mean hB _
  · intro i j
    simp only [bridge_apply]
    exact (process_covariance hn u ξ hi hξ (t i) (t j)).trans
      (bridge_covariance hB (empiricalTime u (t i)) (empiricalTime u (t j))).symm

noncomputable def pattern {n : ℕ} (u : Fin n → ℝ) (t : ℝ) : Option (Fin n) :=
  Classical.choose (indicator_representative_exists u t)

theorem pattern_threshold {n : ℕ} (u : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    threshold (u i) (patternRepresentative u (pattern u t)) = threshold (u i) t :=
  congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i)
    (Classical.choose_spec (indicator_representative_exists u t))

theorem pattern_time {n : ℕ} (u : Fin n → ℝ) (t : ℝ) :
    empiricalTime u (patternRepresentative u (pattern u t)) = empiricalTime u t := by
  apply Subtype.ext
  simp only [empiricalTime,indicatorCdf,pattern_threshold]

noncomputable def processPath {Ω : Type*} {n : ℕ} (u : Fin n → ℝ)
    (ξ : Fin n → Ω → ℝ) (ω : Ω) : BoundedPath ℝ :=
  embedFinite (pattern u) (fun i ↦ process u ξ (patternRepresentative u i) ω)

theorem process_path_apply {Ω : Type*} {n : ℕ} (u : Fin n → ℝ)
    (ξ : Fin n → Ω → ℝ) (ω : Ω) (t : ℝ) : processPath u ξ ω t = process u ξ t ω := by
  change process u ξ (patternRepresentative u (pattern u t)) ω = _
  simp only [process,indicatorCdf,pattern_threshold]

theorem process_path_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (BoundedPath ℝ)] [BorelSpace (BoundedPath ℝ)]
    {n : ℕ} (u : Fin n → ℝ) (ξ : Fin n → Ω → ℝ) (hξ : ∀ i, Measurable (ξ i)) :
    Measurable (processPath u ξ) := by
  change Measurable ((embedFiniteCLM (pattern u)) ∘
    (fun ω i ↦ process u ξ (patternRepresentative u i) ω))
  apply (embedFiniteCLM (pattern u)).continuous.measurable.comp
  apply Measurable.of_eval
  intro i
  unfold process
  exact (Finset.measurable_sum _ (fun j _ ↦ (hξ j).const_mul _)).const_mul _

/-- Conditional on any finite ordering data, the entire centered
multiplier empirical-cdf path has exactly the law of the constructed
Brownian bridge at empirical-cdf times, in the supremum-norm space. -/
theorem full_bridge_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace (BoundedPath ℝ)] [BorelSpace (BoundedPath ℝ)]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {n : ℕ} (hn : n ≠ 0) (u : Fin n → ℝ) (ξ : Fin n → Ω → ℝ)
    (hmξ : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P)
    (Y : Ω' → C(Time,ℝ)) (hY : Measurable Y)
    (hB : HasBrownianLaws (fun ω t ↦ Y ω t) P') :
    IdentDistrib (processPath u ξ)
      (fun ω ↦ ContinuousPaths.indexedPath (empiricalTime u) (bridge (Y ω))) P P' := by
  have hd := finite_bridge_law hn u ξ hmξ hi hξ Y hY hB (patternRepresentative u)
  have hh := hd.comp (embedFiniteCLM (pattern u)).continuous.measurable
  convert hh using 1
  · funext ω
    ext t
    rfl
  · funext ω
    ext t
    change bridge (Y ω) (empiricalTime u t) =
      bridge (Y ω) (empiricalTime u (patternRepresentative u (pattern u t)))
    rw [pattern_time]

end EmpiricalBridge
end ResidualProcesses
