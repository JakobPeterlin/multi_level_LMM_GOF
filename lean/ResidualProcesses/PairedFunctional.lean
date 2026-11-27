import ResidualProcesses.PairedEquicontinuity

/-! Functional convergence of the actual sample-centered paired
indicator process to the constructed bridge-increment law. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace PairedFunctional

open BoundedProcesses BrownianProperties PairedFiniteLimits

/-- Continuous increments on the compact square of cdf times. -/
noncomputable def pairContinuous (f : C(Time,ℝ)) : C(Time × Time,ℝ) :=
  (1/2:ℝ) • (f.comp ⟨Prod.fst,continuous_fst⟩-f.comp ⟨Prod.snd,continuous_snd⟩)

theorem pair_continuous_apply (f : C(Time,ℝ)) (p : Time × Time) :
    pairContinuous f p = (f p.1-f p.2)/2 := by
  change (1/2:ℝ)*(f p.1-f p.2) = _
  ring

theorem pair_continuous_continuous : Continuous pairContinuous :=
  ((ContinuousMap.continuous_precomp ⟨Prod.fst,continuous_fst⟩).sub
    (ContinuousMap.continuous_precomp ⟨Prod.snd,continuous_snd⟩)).const_smul (1/2:ℝ)

theorem paired_bridge_gaussian_fintype
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {Y : Ω → Time → ℝ} (h : HasBrownianLaws Y P)
    (l r : ι → Time) (a : ι → ℝ) :
    HasGaussianLaw (fun x ↦ ∑ i, a i*
      ((Y x (l i)-(l i).val*Y x endpoint)-(Y x (r i)-(r i).val*Y x endpoint))/2) P := by
  let e := Fintype.equivFin ι
  have hg := paired_bridge_projection_gaussian h (Fintype.card ι)
    (fun i ↦ l (e.symm i)) (fun i ↦ r (e.symm i)) (fun i ↦ a (e.symm i))
  convert hg using 1
  funext x
  exact (e.symm.sum_comp _).symm

/-- The empirical paired path is bounded for every sample, including
sample size zero; it is therefore an element of the actual ambient space. -/
noncomputable def samplePath {Ω : Type*} (C η : ℕ → Ω → ℝ) (β : ℝ)
    (n : ℕ) (ω : Ω) : BoundedPath ℝ :=
  ⟨EmpiricalCentering.sampleCentered C η β n ω,memℓp_infty (by
    refine ⟨|(√(n:ℝ))⁻¹/2| * ∑ j ∈ range n, |η j ω-Probability.sampleMean η n ω|,?_⟩
    rintro _ ⟨t,rfl⟩
    change |EmpiricalCentering.sampleCentered C η β n ω t| ≤ _
    unfold EmpiricalCentering.sampleCentered
    rw [abs_mul]
    gcongr
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j hj
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (MarkedCLT.abs_indicator_weight_le_one β t (C j ω)))⟩

/-- A specified continuous Brownian sample gives the finite-dimensional
limit of the paired process. Gaussian laws and covariances are derived
from that Brownian construction, rather than postulated for the candidate. -/
theorem sample_finite_limit
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (C η : ℕ → Ω → ℝ) (μ : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (β : ℝ) (hβ : 0 ≤ β)
    (hC : ∀ n, Measurable (C n)) (hη : ∀ n, Measurable (η n))
    (hi : iIndepFun (fun n ω ↦ (C n ω,η n ω)) P)
    (hd : ∀ n, IdentDistrib (fun ω ↦ (C n ω,η n ω))
      (fun ω ↦ (C 0 ω,η 0 ω)) P P)
    (hCη : IndepFun (C 0) (η 0) P)
    (hCLaw : HasLaw (C 0) (gaussianReal μ v) P)
    (hηLaw : HasLaw (η 0) (gaussianReal 0 1) P)
    (Y : Ω' → C(Time,ℝ)) (hY : Measurable Y)
    (hBrownian : HasBrownianLaws (fun ω t ↦ Y ω t) P') (t : ι → ℝ) :
    TendstoInDistribution
      (fun n ω i ↦ EmpiricalCentering.sampleCentered C η β n ω (t i)) atTop
      (fun ω i ↦ pairContinuous (bridge (Y ω)) (PairedEquicontinuity.indexPair μ v β (t i)))
      (fun _ ↦ P) P' := by
  have hm := pair_continuous_continuous.measurable.comp (bridge_continuous.measurable.comp hY)
  have hpop := MarkedVectorCLT.bounded_weight_vector_clt C η
    (fun i ↦ centeredWeight μ v β (t i)) (fun _ ↦ 1) hC hη
    (fun i ↦ centered_weight_measurable μ v β (t i))
    (fun i ↦ centered_weight_bound μ v β (t i)) hi hd hCη hηLaw
    (fun ω i ↦ pairContinuous (bridge (Y ω)) (PairedEquicontinuity.indexPair μ v β (t i)))
    (fun i ↦ (ContinuousMap.measurable_eval _).comp hm) (by
      intro a
      simp only [pair_continuous_apply,bridge_apply,PairedEquicontinuity.indexPair]
      convert paired_bridge_gaussian_fintype hBrownian
        (fun i ↦ normalTime μ v (t i-β)) (fun i ↦ normalTime μ v (t i+β)) a using 1
      funext ω
      apply sum_congr rfl
      intro i hi
      ring) (by
      intro i
      simp only [pair_continuous_apply,bridge_apply,PairedEquicontinuity.indexPair]
      exact paired_bridge_mean hBrownian _ _) (by
      intro i j
      simp only [pair_continuous_apply,bridge_apply,PairedEquicontinuity.indexPair]
      exact (cdf_bridge_increment_covariance hBrownian (normalTime μ v)
        (normal_time_monotone μ v) β hβ (t i) (t j)).trans
        (centered_weight_cross_moment (C 0) μ v β (t i) (t j) hβ hCLaw).symm)
  apply tendstoInDistribution_of_tendstoInMeasure_sub _ _ hpop
  · exact EmpiricalCentering.finite_restriction_sub_in_measure P
      (EmpiricalCentering.sampleCentered C η β) (EmpiricalCentering.populationCentered C η μ v β) t
      (fun _ hε ↦ EmpiricalCentering.uniform_sample_centering C η hC
        (fun i j hij ↦ (hi.indepFun hij).comp measurable_fst measurable_fst)
        (fun i ↦ (hd i).comp measurable_fst)
        (fun i j hij ↦ (hi.indepFun hij).comp measurable_snd measurable_snd)
        (fun i ↦ (hd i).comp measurable_snd) μ v hv β hCLaw hηLaw hε)
  · intro n
    exact (Measurable.of_eval fun i ↦ EmpiricalCentering.sample_centered_coordinate_measurable
      C η hC hη β n (t i)).aemeasurable

/-- The complete functional limit for iid paired Gaussian orderings and
marks on their independent product sampling space. Both the limiting
random element and the weak convergence are conclusions. -/
theorem exists_sample_functional_limit
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    [MeasurableSpace (BoundedPath ℝ)] [BorelSpace (BoundedPath ℝ)]
    (ν : Measure E) (P : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (C : ℕ → E → ℝ) (η : ℕ → Ω → ℝ)
    (hC : ∀ i, Measurable (C i)) (hη : ∀ i, Measurable (η i))
    (hiC : iIndepFun C ν) (hdC : ∀ i, IdentDistrib (C i) (C 0) ν ν)
    (hiη : iIndepFun η P) (hηLaw : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    (μ : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (hCLaw : HasLaw (C 0) (gaussianReal μ v) ν)
    (β : ℝ) (hβ : 0 ≤ β) :
    ∃ (P' : Measure (ℕ → ℝ)) (Z : (ℕ → ℝ) → BoundedPath ℝ),
      ∃ hP' : IsProbabilityMeasure P', letI := hP'
      Measurable Z ∧ IsTightMeasureSet {P'.map Z} ∧
      (∀ t, (∫ ω, Z ω t ∂P') = 0) ∧
      (∀ s t, cov[fun ω ↦ Z ω s,fun ω ↦ Z ω t; P'] =
        Paired.oracleKernel (cdf (gaussianReal μ v)) β s t-
          indicatorMean μ v β s*indicatorMean μ v β t/4) ∧
      (∀ (d : ℕ) (t : Fin d → ℝ) (a : Fin d → ℝ),
        HasGaussianLaw (fun ω ↦ ∑ i, a i*Z ω (t i)) P') ∧
      (∀ f : BoundedContinuousFunction (BoundedPath ℝ) ℝ,
        Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean (ν.prod P)
          (samplePath (fun i p ↦ C i p.1) (fun i p ↦ η i p.2) β n) f)
          atTop (𝓝 (∫ ω, f (Z ω) ∂P'))) := by
  classical
  obtain ⟨P',Y,hP',hY,hBrownian⟩ := BrownianConstruction.exists_continuous_brownian
  let := hP'
  let j := PairedEquicontinuity.indexPair μ v β
  let B := fun ω ↦ pairContinuous (bridge (Y ω))
  let Z := fun ω ↦ ContinuousPaths.indexedPath j (B ω)
  have hB : Measurable B :=
    pair_continuous_continuous.measurable.comp (bridge_continuous.measurable.comp hY)
  have hZ : Measurable Z := (ContinuousPaths.indexed_path_continuous j).measurable.comp hB
  have hZeq (ω : ℕ → ℝ) (t : ℝ) : Z ω t =
      ((Y ω (normalTime μ v (t-β))-(normalTime μ v (t-β)).val*Y ω endpoint)-
        (Y ω (normalTime μ v (t+β))-(normalTime μ v (t+β)).val*Y ω endpoint))/2 := by
    change pairContinuous (bridge (Y ω)) (j t) = _
    simp only [pair_continuous_apply,bridge_apply,j,PairedEquicontinuity.indexPair]
  refine ⟨P',Z,hP',hZ,ContinuousPaths.indexed_law_tight P' j B hB,?_,?_,?_,?_⟩
  · intro t
    simp_rw [hZeq]
    exact paired_bridge_mean hBrownian _ _
  · intro s t
    simp_rw [hZeq]
    exact cdf_bridge_increment_covariance hBrownian (normalTime μ v)
      (normal_time_monotone μ v) β hβ s t
  · intro d t a
    simp_rw [hZeq]
    convert paired_bridge_projection_gaussian hBrownian d
      (fun i ↦ normalTime μ v (t i-β)) (fun i ↦ normalTime μ v (t i+β)) a using 1
    funext ω
    apply sum_congr rfl
    intro i hi
    ring
  · let X : ℕ → E × Ω → ℝ := fun i p ↦ C i p.1
    let H : ℕ → E × Ω → ℝ := fun i p ↦ η i p.2
    have hmX (i : ℕ) : Measurable (X i) := (hC i).comp measurable_fst
    have hmH (i : ℕ) : Measurable (H i) := (hη i).comp measurable_snd
    have hi : iIndepFun (fun i p ↦ (X i p,H i p)) (ν.prod P) :=
      ProductSampling.independent_pairs ν P C η hC hη hiC hiη
    have hd : ∀ i, IdentDistrib (fun p ↦ (X i p,H i p))
        (fun p ↦ (X 0 p,H 0 p)) (ν.prod P) (ν.prod P) := fun i ↦
      ProductSampling.identDistrib_pairs ν P (C i) (C 0) (η i) (η 0)
        (hC i) (hC 0) (hη i) (hη 0) (hdC i) ((hηLaw i).identDistrib (hηLaw 0))
    have hXL : HasLaw (X 0) (gaussianReal μ v) (ν.prod P) :=
      hCLaw.comp measurePreserving_fst.hasLaw
    have hHL : HasLaw (H 0) (gaussianReal 0 1) (ν.prod P) :=
      (hηLaw 0).comp measurePreserving_snd.hasLaw
    have herr (ε : ℝ) (hε : 0 < ε) := EmpiricalCentering.uniform_sample_centering
      X H hmX (fun i k hik ↦ (hi.indepFun hik).comp measurable_fst measurable_fst)
      (fun i ↦ (hd i).comp measurable_fst)
      (fun i k hik ↦ (hi.indepFun hik).comp measurable_snd measurable_snd)
      (fun i ↦ (hd i).comp measurable_snd) μ v hv β hXL hHL hε
    intro f
    apply ContinuousPaths.indexed_outer_weak_limit (fun _ ↦ ν.prod P) P' j
      (samplePath X H β) B
      (fun n t ↦ EmpiricalCentering.sample_centered_coordinate_measurable X H hmX hmH β n t) hB
      ?_ ?_ f
    · intro S
      exact sample_finite_limit X H μ v hv β hβ hmX hmH hi hd
        (indepFun_prod (hC 0) (hη 0)) hXL hHL Y hY hBrownian (fun i : S ↦ i.val)
    · intro ε γ hε hγ
      exact ProcessApproximation.equicontinuity_of_uniform_replacement (fun _ ↦ ν.prod P)
        (EmpiricalCentering.sampleCentered X H β) (EmpiricalCentering.populationCentered X H μ v β)
        (fun s t ↦ dist (j s) (j t))
        (fun _ _ he hg ↦ PairedEquicontinuity.population_equicontinuity ν P C η hC hη
          (fun i k hik ↦ hiC.indepFun hik) hdC hiη hηLaw μ v hv hCLaw β he hg)
        herr hε hγ

end PairedFunctional
end ResidualProcesses
