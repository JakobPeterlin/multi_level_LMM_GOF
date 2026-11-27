import ResidualProcesses.PairedFiniteLimits
import ResidualProcesses.CDFProbability

/-! Replacing population centering by the actual sample mean of the
Gaussian marks. The error vanishes uniformly over all thresholds; no
independence between the multiplier and the empirical cdf is assumed. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace EmpiricalCentering

/-- A stochastically bounded scalar times a uniformly vanishing random
function vanishes in outer probability, with arbitrary dependence. -/
theorem uniform_product_vanish {Ω T : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (A : ℕ → Ω → ℝ) (U : ℕ → Ω → T → ℝ)
    (hA : ∀ η : ℝ, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop,
      P n {ω | M ≤ |A n ω|} < ENNReal.ofReal η)
    (hU : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P n {ω | ∃ t, δ < |U n ω t|})
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P n {ω | ∃ t, ε < |A n ω*U n ω t|}) atTop (𝓝 0) := by
  have hsmall (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop,
      P n {ω | ∃ t, ε < |A n ω*U n ω t|} < ENNReal.ofReal η := by
    have hhalf : 0 < η/2 := by positivity
    obtain ⟨M,hM,hm⟩ := hA (η/2) hhalf
    have hu := (hU (ε/M) (div_pos hε hM)).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.mpr hhalf))
    filter_upwards [hm,hu] with n hn hnu
    have hsub : {ω | ∃ t, ε < |A n ω*U n ω t|} ⊆
        {ω | M ≤ |A n ω|} ∪ {ω | ∃ t, ε/M < |U n ω t|} := by
      rintro ω ⟨t,ht⟩
      by_cases ha : M ≤ |A n ω|
      · exact Or.inl ha
      by_cases hub : ε/M < |U n ω t|
      · exact Or.inr ⟨t,hub⟩
      have hb : |A n ω*U n ω t| ≤ ε := by
        rw [abs_mul]
        calc
          _ ≤ M*(ε/M) := mul_le_mul (le_of_not_ge ha) (le_of_not_gt hub)
            (abs_nonneg _) hM.le
          _ = ε := mul_div_cancel₀ ε hM.ne'
      exact (not_lt_of_ge hb ht).elim
    calc
      _ ≤ P n ({ω | M ≤ |A n ω|} ∪ {ω | ∃ t, ε/M < |U n ω t|}) := measure_mono hsub
      _ ≤ P n {ω | M ≤ |A n ω|}+P n {ω | ∃ t, ε/M < |U n ω t|} := measure_union_le _ _
      _ < ENNReal.ofReal (η/2)+ENNReal.ofReal (η/2) := ENNReal.add_lt_add hn hnu
      _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add hhalf.le hhalf.le]; congr 1; ring
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  by_cases ht : η = ∞
  · simp [ht]
  · have hr := ENNReal.toReal_pos hη.ne' ht
    filter_upwards [hsmall η.toReal hr] with n hn
    simpa only [ENNReal.ofReal_toReal ht] using hn.le

noncomputable def rootMean {Ω : Type*} (η : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (√n)⁻¹*∑ j ∈ range n, η j ω

theorem root_mean_identity {Ω : Type*} (η : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    rootMean η n ω = √n*Probability.sampleMean η n ω := by
  by_cases hn : n = 0
  · simp [hn,rootMean,Probability.sampleMean]
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have hs : √(n:ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn)
  dsimp [rootMean,Probability.sampleMean]
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

/-- Gaussian sampling gives the root-n mark-mean tightness required in
the product argument; it is not an additional estimation assumption. -/
theorem gaussian_root_mean_tight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (η : ℕ → Ω → ℝ)
    (hi : Pairwise (fun i j ↦ IndepFun (η i) (η j) P))
    (hd : ∀ i, IdentDistrib (η i) (η 0) P P)
    (hLaw : HasLaw (η 0) (gaussianReal 0 1) P) :
    ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop,
      P {ω | M ≤ |rootMean η n ω|} < ENNReal.ofReal δ := by
  intro δ hδ
  obtain ⟨M,hM⟩ := exists_gt (max 1 (1/δ))
  have hM1 : 1 < M := (le_max_left _ _).trans_lt hM
  have hM0 : 0 < M := by linarith
  have hdiv : 1/M^2 < δ := by
    have hMd : 1/δ < M := (le_max_right _ _).trans_lt hM
    have hprod : 1 < M*δ := (div_lt_iff₀ hδ).mp hMd
    apply (div_lt_iff₀ (sq_pos_of_pos hM0)).mpr
    nlinarith [mul_pos hδ (show 0 < M^2-M by nlinarith)]
  refine ⟨M,hM0,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hb := Probability.iid_root_n_mean_chebyshev η (hLaw.memLp (memLp_id_gaussianReal 2))
    hi hd n (by omega) M hM0
  have hmean : (∫ ω, η 0 ω ∂P) = 0 := by rw [hLaw.integral_eq]; simp
  have hvar : Var[η 0; P] = 1 := by rw [hLaw.variance_eq]; simp
  simp only [hmean,sub_zero,hvar] at hb
  have heq : {ω | M ≤ |rootMean η n ω|} =
      {ω | M ≤ √(n:ℝ)*|Probability.sampleMean η n ω|} := by
    ext ω
    simp only [root_mean_identity,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [heq]
  exact hb.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr hdiv)

theorem empirical_indicator_mean {Ω : Type*} (C : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (β t : ℝ) :
    (∑ j ∈ range n, Paired.h β t (C j ω))/n =
      EmpiricalCDF.ecdf C n ω (t-β)-EmpiricalCDF.ecdf C n ω (t+β) := by
  have hh (c : ℝ) : Paired.h β t c = threshold c (t-β)-threshold c (t+β) := by
    simp [Paired.h,threshold,le_sub_iff_add_le]
  simp only [hh,sum_sub_distrib,sub_div,EmpiricalCDF.ecdf]

noncomputable def sampleCentered {Ω : Type*} (C η : ℕ → Ω → ℝ) (β : ℝ)
    (n : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
  (√n)⁻¹/2*∑ j ∈ range n,
    (η j ω-Probability.sampleMean η n ω)*Paired.h β t (C j ω)

noncomputable def populationCentered {Ω : Type*} (C η : ℕ → Ω → ℝ)
    (μ : ℝ) (v : ℝ≥0) (β : ℝ) (n : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
  (√n)⁻¹*∑ j ∈ range n, η j ω*PairedFiniteLimits.centeredWeight μ v β t (C j ω)

/-- The exact sample-centering remainder, including the zero-size
convention. This is an identity for the actual sample means. -/
theorem centering_difference {Ω : Type*} (C η : ℕ → Ω → ℝ)
    (μ : ℝ) (v : ℝ≥0) (β : ℝ) (n : ℕ) (ω : Ω) (t : ℝ) :
    sampleCentered C η β n ω t-populationCentered C η μ v β n ω t =
      -rootMean η n ω*((EmpiricalCDF.ecdf C n ω (t-β)-EmpiricalCDF.ecdf C n ω (t+β)-
        PairedFiniteLimits.indicatorMean μ v β t)/2) := by
  rw [← empirical_indicator_mean]
  dsimp [sampleCentered,populationCentered,rootMean,PairedFiniteLimits.centeredWeight,
    Probability.sampleMean]
  simp only [div_eq_mul_inv,sub_mul,mul_sub,sum_sub_distrib]
  simp_rw [← mul_assoc]
  simp only [← sum_mul,← mul_sum]
  ring

/-- Under iid normal sampling, replacing the population correction by
the sample mean of the Gaussian marks changes the entire indicator
process by o_p(1) in the supremum metric. -/
theorem uniform_sample_centering
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (C η : ℕ → Ω → ℝ) (hC : ∀ n, Measurable (C n))
    (hiC : Pairwise (fun i j ↦ IndepFun (C i) (C j) P))
    (hdC : ∀ i, IdentDistrib (C i) (C 0) P P)
    (hiη : Pairwise (fun i j ↦ IndepFun (η i) (η j) P))
    (hdη : ∀ i, IdentDistrib (η i) (η 0) P P)
    (μ : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (β : ℝ)
    (hCLaw : HasLaw (C 0) (gaussianReal μ v) P)
    (hηLaw : HasLaw (η 0) (gaussianReal 0 1) P) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P {ω | ∃ t, ε <
      |sampleCentered C η β n ω t-populationCentered C η μ v β n ω t|}) atTop (𝓝 0) := by
  simp_rw [centering_difference,neg_mul,abs_neg]
  apply uniform_product_vanish (fun _ ↦ P) (rootMean η)
    (fun n ω t ↦ (EmpiricalCDF.ecdf C n ω (t-β)-EmpiricalCDF.ecdf C n ω (t+β)-
      PairedFiniteLimits.indicatorMean μ v β t)/2)
    (gaussian_root_mean_tight η hiη hdη hηLaw) ?_ hε
  intro δ hδ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (CDFProbability.gaussian_uniform_cdf_in_probability C hC hiC hdC μ v hv hCLaw hδ)
    (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  rintro ω ⟨t,ht⟩
  by_contra hb
  change ¬∃ x : ℝ, δ < |EmpiricalCDF.ecdf C n ω x-cdf (gaussianReal μ v) x| at hb
  push Not at hb
  have hl := abs_le.mp (hb (t-β))
  have hr := abs_le.mp (hb (t+β))
  have hbound : |(EmpiricalCDF.ecdf C n ω (t-β)-EmpiricalCDF.ecdf C n ω (t+β)-
      PairedFiniteLimits.indicatorMean μ v β t)/2| ≤ δ := by
    apply abs_le.mpr
    dsimp [PairedFiniteLimits.indicatorMean]
    constructor <;> linarith
  exact not_lt_of_ge hbound ht

/-- Uniform outer-probability replacement implies ordinary convergence
in probability of each finite vector difference. -/
theorem finite_restriction_sub_in_measure
    {Ω T ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (X Y : ℕ → Ω → T → ℝ) (t : ι → T)
    (h : ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n ↦ P {ω | ∃ s, ε < |X n ω s-Y n ω s|}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω i ↦ X n ω (t i)-Y n ω (t i)) atTop (fun _ ↦ 0) := by
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h (ε/2) (by positivity)) (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  intro ω hω
  change ε ≤ dist (fun i ↦ X n ω (t i)-Y n ω (t i)) 0 at hω
  rw [dist_zero_right] at hω
  by_contra hn
  change ¬∃ s, ε/2 < |X n ω s-Y n ω s| at hn
  push Not at hn
  have hb : ‖fun i ↦ X n ω (t i)-Y n ω (t i)‖ ≤ ε/2 := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    exact hn (t i)
  linarith

theorem sample_centered_coordinate_measurable
    {Ω : Type*} [MeasurableSpace Ω] (C η : ℕ → Ω → ℝ)
    (hC : ∀ n, Measurable (C n)) (hη : ∀ n, Measurable (η n)) (β : ℝ) (n : ℕ) (t : ℝ) :
    Measurable (fun ω ↦ sampleCentered C η β n ω t) := by
  have hm : Measurable (Probability.sampleMean η n) :=
    (Finset.measurable_sum _ (fun j _ ↦ hη j)).div_const n
  exact (Finset.measurable_sum _ (fun j _ ↦ ((hη j).sub hm).mul
    ((MarkedCLT.measurable_indicator_weight β t).comp (hC j)))).const_mul _

/-- The actually sample-centered indicator vector converges to the
constructed paired Gaussian bridge candidate for every finite list of
thresholds. Population centering is eliminated by the uniform remainder
result and Slutsky's theorem. -/
theorem exists_sample_centered_finite_limits
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace (BoundedProcesses.BoundedPath ℝ)]
    [BorelSpace (BoundedProcesses.BoundedPath ℝ)]
    (C η : ℕ → Ω → ℝ) (μ : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (β : ℝ) (hβ : 0 ≤ β)
    (hC : ∀ n, Measurable (C n)) (hη : ∀ n, Measurable (η n))
    (hi : iIndepFun (fun n ω ↦ (C n ω,η n ω)) P)
    (hd : ∀ n, IdentDistrib (fun ω ↦ (C n ω,η n ω))
      (fun ω ↦ (C 0 ω,η 0 ω)) P P)
    (hCη : IndepFun (C 0) (η 0) P)
    (hCLaw : HasLaw (C 0) (gaussianReal μ v) P)
    (hηLaw : HasLaw (η 0) (gaussianReal 0 1) P) :
    ∃ (P' : Measure (ℕ → ℝ)) (Z : (ℕ → ℝ) → BoundedProcesses.BoundedPath ℝ),
      ∃ hP' : IsProbabilityMeasure P', letI := hP'
      Measurable Z ∧ IsTightMeasureSet {P'.map Z} ∧
      (∀ s t, cov[fun ω ↦ Z ω s,fun ω ↦ Z ω t; P'] =
        Paired.oracleKernel (cdf (gaussianReal μ v)) β s t-
          PairedFiniteLimits.indicatorMean μ v β s*PairedFiniteLimits.indicatorMean μ v β t/4) ∧
      (∀ (d : ℕ) (t : Fin d → ℝ), TendstoInDistribution
        (fun n ω i ↦ sampleCentered C η β n ω (t i))
        atTop (fun ω i ↦ Z ω (t i)) (fun _ ↦ P) P') := by
  obtain ⟨P',Z,hP',hZ,htight,hcov,hfinite⟩ :=
    PairedFiniteLimits.exists_population_centered_finite_limits C η μ v β hβ
      hC hη hi hd hCη hCLaw hηLaw
  let := hP'
  have hiC : Pairwise (fun i j ↦ IndepFun (C i) (C j) P) :=
    fun i j hij ↦ (hi.indepFun hij).comp measurable_fst measurable_fst
  have hiη : Pairwise (fun i j ↦ IndepFun (η i) (η j) P) :=
    fun i j hij ↦ (hi.indepFun hij).comp measurable_snd measurable_snd
  have hdC : ∀ i, IdentDistrib (C i) (C 0) P P := fun i ↦ (hd i).comp measurable_fst
  have hdη : ∀ i, IdentDistrib (η i) (η 0) P P := fun i ↦ (hd i).comp measurable_snd
  refine ⟨P',Z,hP',hZ,htight,hcov,?_⟩
  intro d t
  apply tendstoInDistribution_of_tendstoInMeasure_sub
    (fun n ω i ↦ sampleCentered C η β n ω (t i)) _ (hfinite d t)
  · exact finite_restriction_sub_in_measure P (sampleCentered C η β)
      (populationCentered C η μ v β) t
      (fun _ hε ↦ uniform_sample_centering C η hC hiC hdC hiη hdη μ v hv β hCLaw hηLaw hε)
  · intro n
    exact (Measurable.of_eval (fun i ↦ sample_centered_coordinate_measurable
      C η hC hη β n (t i))).aemeasurable

end EmpiricalCentering
end ResidualProcesses
