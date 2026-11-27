import ResidualProcesses.PairedFunctional
import ResidualProcesses.PairedScale

/-! The observable paired indicator statistic fitted by constrained ML
or REML has the corrected Gaussian functional limit. All estimation
inputs are derived from the independent Gaussian sampling model. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace PairedFeasibleLimit

open BoundedProcesses PairedFiniteLimits

/-- The actual fitted statistic as an element of the supremum-norm space.
Every finite sample gives a bounded path, including exceptional fits. -/
noncomputable def observationPath {E Ω : Type*} (useREML : Bool)
    (M : ℕ → E → ℝ) (D : ℕ → Ω → ℝ) (n : ℕ) (p : E × Ω) : BoundedPath ℝ :=
  PairedScale.scaleRatio useREML M D 1 n p •
    PairedFunctional.samplePath
      (fun i q ↦ Probability.sampleMean M n p.1+
        PairedOrdering.shrinkage useREML M D n p*(M i q.1-Probability.sampleMean M n p.1))
      (fun i q ↦ D i q.2) (Probability.sampleMean D n p.2) n p

theorem observation_path_apply {E Ω : Type*} (useREML : Bool)
    (M : ℕ → E → ℝ) (D : ℕ → Ω → ℝ) (n : ℕ) (p : E × Ω) (t : ℝ) :
    observationPath useREML M D n p t = PairedScale.observationPair useREML M D n p t := by
  rfl

/-- Full outer weak convergence of the statistic computed from the
observations and their actual constrained ML/REML fit. The covariance
uses the true ordering law, whose variance is the squared shrinkage
factor times the pair-mean variance. -/
theorem exists_observation_functional_limit
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    [MeasurableSpace (BoundedPath ℝ)] [BorelSpace (BoundedPath ℝ)]
    (ν : Measure E) (P : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (M : ℕ → E → ℝ) (η : ℕ → Ω → ℝ)
    (hM : ∀ i, Measurable (M i)) (hη : ∀ i, Measurable (η i))
    (hiM : iIndepFun M ν) (hdM : ∀ i, IdentDistrib (M i) (M 0) ν ν)
    (hiη : iIndepFun η P) (hηLaw : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    (a β τ : ℝ) (v : ℝ≥0) (hβ : 0 ≤ β) (hτ : 0 < τ) (hgap : τ^2 < (v:ℝ))
    (hMLaw : HasLaw (M 0) (gaussianReal a v) ν) (useREML : Bool) :
    let vC : ℝ≥0 := NNReal.mk ((1-τ^2/(v:ℝ))^2) (sq_nonneg _)*v
    ∃ (P' : Measure (ℕ → ℝ)) (Z : (ℕ → ℝ) → BoundedPath ℝ),
      ∃ hP' : IsProbabilityMeasure P', letI := hP'
      Measurable Z ∧ IsTightMeasureSet {P'.map Z} ∧
      (∀ t, (∫ ω, Z ω t ∂P') = 0) ∧
      (∀ s t, cov[fun ω ↦ Z ω s,fun ω ↦ Z ω t; P'] =
        Paired.oracleKernel (cdf (gaussianReal a vC)) β s t-
          indicatorMean a vC β s*indicatorMean a vC β t/4) ∧
      (∀ (d : ℕ) (t : Fin d → ℝ) (c : Fin d → ℝ),
        HasGaussianLaw (fun ω ↦ ∑ i, c i*Z ω (t i)) P') ∧
      (∀ f : BoundedContinuousFunction (BoundedPath ℝ) ℝ,
        Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean (ν.prod P)
          (observationPath useREML M (fun i x ↦ β+τ*η i x) n) f)
          atTop (𝓝 (∫ ω, f (Z ω) ∂P'))) := by
  let κ := 1-τ^2/(v:ℝ)
  let vC : ℝ≥0 := NNReal.mk (κ^2) (sq_nonneg κ)*v
  let C : ℕ → E → ℝ := fun i e ↦ a+κ*(M i e-a)
  have hv : 0 < (v:ℝ) := (sq_nonneg τ).trans_lt hgap
  have hκ : 0 < κ := sub_pos.mpr ((div_lt_one hv).mpr hgap)
  have hvC : vC ≠ 0 := by
    apply ne_of_gt
    change 0 < NNReal.mk (κ^2) (sq_nonneg κ)*v
    exact mul_pos (by exact_mod_cast sq_pos_of_pos hκ) (by exact_mod_cast hv)
  have hmC (i : ℕ) : Measurable (C i) :=
    measurable_const.add (measurable_const.mul ((hM i).sub_const a))
  have hiC : iIndepFun C ν :=
    hiM.comp (fun _ x ↦ a+κ*(x-a)) (fun _ ↦ by fun_prop)
  have hdC (i : ℕ) : IdentDistrib (C i) (C 0) ν ν :=
    (hdM i).comp (show Measurable (fun x : ℝ ↦ a+κ*(x-a)) by fun_prop)
  have hCL : HasLaw (C 0) (gaussianReal a vC) ν := GaussianCDF.blup_center_law hMLaw κ
  obtain ⟨P',Z,hP',hmZ,htight,hmean,hcov,hgauss,hlimit⟩ :=
    PairedFunctional.exists_sample_functional_limit ν P C η hmC hη hiC hdC hiη hηLaw
      a vC hvC hCL β hβ
  let := hP'
  refine ⟨P',Z,hP',hmZ,htight,hmean,hcov,hgauss,?_⟩
  intro f
  apply OuterWeakConvergence.bounded_continuous_limit_transfer (fun _ ↦ ν.prod P) P'
    (observationPath useREML M (fun i x ↦ β+τ*η i x))
    (PairedFunctional.samplePath (fun i p ↦ C i p.1) (fun i p ↦ η i p.2) β) Z
    (fun g hg ↦ hg.measurable.comp hmZ) ?_ hlimit f
  intro δ hδ
  have ht := PairedScale.normal_sample_observation_replacement ν P M η hM hη
    (fun i j hij ↦ hiM.indepFun hij) hdM hiη hηLaw a β τ v hτ hgap hMLaw useREML hδ
  convert ht using 1
  funext n
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq,BoundedProcesses.path_dist_gt_iff _ _ hδ.le]
  rfl

end PairedFeasibleLimit
end ResidualProcesses
