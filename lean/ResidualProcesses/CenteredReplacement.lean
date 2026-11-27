import ResidualProcesses.EmpiricalCentering
import ResidualProcesses.MarkedEquicontinuity
import ResidualProcesses.ProductSampling

/-! Uniform replacement for sample-centered Gaussian marks. The empirical
mass of the random threshold bands is derived from the uniform cdf law;
its product with the root-sample-mean vanishes without independence. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace CenteredReplacement

theorem uniform_add_event_bound {Ω T : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (U V : Ω → T → ℝ) (ε : ℝ) :
    P {ω | ∃ t, ε < |U ω t+V ω t|} ≤
      P {ω | ∃ t, ε/2 < |U ω t|}+P {ω | ∃ t, ε/2 < |V ω t|} := by
  apply (measure_mono ?_).trans (measure_union_le _ _)
  rintro ω ⟨t,ht⟩
  by_cases hu : ε/2 < |U ω t|
  · exact Or.inl ⟨t,hu⟩
  by_cases hv : ε/2 < |V ω t|
  · exact Or.inr ⟨t,hv⟩
  have hb := abs_add_le (U ω t) (V ω t)
  have hU := le_of_not_gt hu
  have hV := le_of_not_gt hv
  linarith

/-- Uniform remainders can be added without source measurability. -/
theorem uniform_add_vanish {Ω T : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (U V : ℕ → Ω → T → ℝ)
    (hU : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω | ∃ t, ε < |U n ω t|}) atTop (𝓝 0))
    (hV : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω | ∃ t, ε < |V n ω t|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P n {ω | ∃ t, ε < |U n ω t+V n ω t|}) atTop (𝓝 0) := by
  have ht := (hU (ε/2) (by positivity)).add (hV (ε/2) (by positivity))
  rw [add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ zero_le) (fun n ↦ uniform_add_event_bound (P n) (U n) (V n) ε)

theorem uniform_sub_vanish {Ω T : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (U V : ℕ → Ω → T → ℝ)
    (hU : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω | ∃ t, ε < |U n ω t|}) atTop (𝓝 0))
    (hV : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω | ∃ t, ε < |V n ω t|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P n {ω | ∃ t, ε < |U n ω t-V n ω t|}) atTop (𝓝 0) := by
  simpa only [sub_eq_add_neg] using uniform_add_vanish P U (fun n ω t ↦ -V n ω t)
    hU (fun ε hε ↦ by simpa only [abs_neg] using hV ε hε) hε

/-- The empirical probability of every random threshold band vanishes
when its population probability vanishes uniformly. -/
theorem empirical_random_index_replacement
    {E Ω S : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) (P : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (C : ℕ → E → ℝ) (hC : ∀ i, Measurable (C i))
    (hiC : Pairwise (fun i j ↦ IndepFun (C i) (C j) ν))
    (hdC : ∀ i, IdentDistrib (C i) (C 0) ν ν)
    (μ : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (hCLaw : HasLaw (C 0) (gaussianReal μ v) ν)
    (p q : ℕ → E × Ω → S → ℝ)
    (hindex : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun n ↦ ν.prod P {ω | ∃ t, δ <
        |cdf (gaussianReal μ v) (p n ω t)-cdf (gaussianReal μ v) (q n ω t)|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ν.prod P {ω | ∃ t, ε <
      |EmpiricalCDF.ecdf C n ω.1 (p n ω t)-EmpiricalCDF.ecdf C n ω.1 (q n ω t)|})
      atTop (𝓝 0) := by
  let G := cdf (gaussianReal μ v)
  have hf : HasLaw (Prod.fst : E × Ω → E) ν (ν.prod P) := measurePreserving_fst.hasLaw
  have hΔ : Tendsto (fun n ↦ ν.prod P {ω : E × Ω | ∃ x,
      ε/4 < |EmpiricalCDF.ecdf C n ω.1 x-G x|}) atTop (𝓝 0) := by
    have heq (n : ℕ) := hf.measure_eq
      (CDFProbability.uniform_cdf_error_measurable C hC G
        (GaussianCDF.continuous_gaussian_cdf μ v hv) n (ε/4))
    simp_rw [heq]
    exact CDFProbability.gaussian_uniform_cdf_in_probability C hC hiC hdC μ v hv hCLaw
      (by positivity)
  have ht := hΔ.add (hindex (ε/2) (by positivity))
  rw [add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le)
  intro n
  apply (measure_mono ?_).trans (measure_union_le _ _)
  rintro ω ⟨t,ht⟩
  by_cases hΔ : ∃ x, ε/4 < |EmpiricalCDF.ecdf C n ω.1 x-G x|
  · exact Or.inl hΔ
  by_cases hi : ∃ s, ε/2 < |G (p n ω s)-G (q n ω s)|
  · exact Or.inr hi
  push Not at hΔ hi
  have hp := abs_le.mp (hΔ (p n ω t))
  have hq := abs_le.mp (hΔ (q n ω t))
  have hg := abs_le.mp (hi t)
  have hb : |EmpiricalCDF.ecdf C n ω.1 (p n ω t)-
      EmpiricalCDF.ecdf C n ω.1 (q n ω t)| ≤ ε := by
    apply abs_le.mpr
    constructor <;> linarith
  exact (not_lt_of_ge hb ht).elim

noncomputable def centeredCDF {E Ω : Type*} (C : ℕ → E → ℝ) (η : ℕ → Ω → ℝ)
    (n : ℕ) (p : E × Ω) (t : ℝ) : ℝ :=
  (√n)⁻¹ * ∑ j ∈ range n, threshold (C j p.1) t*(η j p.2-Probability.sampleMean η n p.2)

theorem centered_cdf_decomposition {E Ω : Type*}
    (C : ℕ → E → ℝ) (η : ℕ → Ω → ℝ) (n : ℕ) (p : E × Ω) (t : ℝ) :
    centeredCDF C η n p t = MarkedEquicontinuity.markedCDF C η n p t-
      EmpiricalCentering.rootMean η n p.2*EmpiricalCDF.ecdf C n p.1 t := by
  dsimp [centeredCDF,MarkedEquicontinuity.markedCDF,EmpiricalCentering.rootMean,
    EmpiricalCDF.ecdf,Probability.sampleMean]
  simp only [mul_sub,sum_sub_distrib,div_eq_mul_inv]
  simp_rw [← mul_assoc]
  simp only [← sum_mul]
  ring

theorem product_root_mean_tight
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) (P : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (η : ℕ → Ω → ℝ) (hmη : ∀ i, Measurable (η i))
    (hiη : iIndepFun η P) (hηLaw : ∀ i, HasLaw (η i) (gaussianReal 0 1) P) :
    ∀ δ : ℝ, 0 < δ → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop,
      ν.prod P {ω | M ≤ |EmpiricalCentering.rootMean η n ω.2|} < ENNReal.ofReal δ := by
  have hs : HasLaw (Prod.snd : E × Ω → Ω) P (ν.prod P) := measurePreserving_snd.hasLaw
  intro δ hδ
  obtain ⟨M,hM,hbound⟩ := EmpiricalCentering.gaussian_root_mean_tight η
    (fun _ _ hij ↦ hiη.indepFun hij)
    (fun i ↦ (hηLaw i).identDistrib (hηLaw 0)) (hηLaw 0) δ hδ
  refine ⟨M,hM,?_⟩
  filter_upwards [hbound] with n hn
  have hm : Measurable (EmpiricalCentering.rootMean η n) :=
    (Finset.measurable_sum _ (fun i _ ↦ hmη i)).const_mul _
  have heq : ν.prod P {ω | M ≤ |EmpiricalCentering.rootMean η n ω.2|} =
      P {ω | M ≤ |EmpiricalCentering.rootMean η n ω|} :=
    hs.measure_eq (p := fun ω ↦ M ≤ |EmpiricalCentering.rootMean η n ω|)
      (measurableSet_le measurable_const (continuous_abs.measurable.comp hm))
  rwa [heq]

/-- The actual sample-mean correction is included in random-index
replacement. Neither the estimates nor the empirical bands are required
to be independent of the Gaussian marks. -/
theorem centered_random_index_replacement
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
        |cdf (gaussianReal μ v) (p n ω t)-cdf (gaussianReal μ v) (q n ω t)|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ν.prod P {ω | ∃ t, ε <
      |centeredCDF C η n ω (p n ω t)-centeredCDF C η n ω (q n ω t)|}) atTop (𝓝 0) := by
  have hmark := fun δ hδ ↦ MarkedEquicontinuity.gaussian_marked_random_index_replacement
    ν P C η hC hη hiC hdC hiη hηLaw μ v hv hCLaw p q hindex (ε := δ) hδ
  have hband := fun δ hδ ↦ empirical_random_index_replacement
    ν P C hC hiC hdC μ v hv hCLaw p q hindex (ε := δ) hδ
  have hprod := fun δ hδ ↦ EmpiricalCentering.uniform_product_vanish
    (fun _ ↦ ν.prod P) (fun n ω ↦ EmpiricalCentering.rootMean η n ω.2)
    (fun n ω t ↦ EmpiricalCDF.ecdf C n ω.1 (p n ω t)-EmpiricalCDF.ecdf C n ω.1 (q n ω t))
    (product_root_mean_tight ν P η hη hiη hηLaw) hband (ε := δ) hδ
  have ht := uniform_sub_vanish (fun _ ↦ ν.prod P) _ _ hmark hprod hε
  have heq (n : ℕ) (ω : E × Ω) (t : S) :
      centeredCDF C η n ω (p n ω t)-centeredCDF C η n ω (q n ω t) =
        (MarkedEquicontinuity.markedCDF C η n ω (p n ω t)-
          MarkedEquicontinuity.markedCDF C η n ω (q n ω t))-
        EmpiricalCentering.rootMean η n ω.2*(EmpiricalCDF.ecdf C n ω.1 (p n ω t)-
          EmpiricalCDF.ecdf C n ω.1 (q n ω t)) := by
    rw [centered_cdf_decomposition,centered_cdf_decomposition]
    ring
  simpa only [heq] using ht

end CenteredReplacement
end ResidualProcesses
