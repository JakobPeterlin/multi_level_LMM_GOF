import ResidualProcesses.EmpiricalBridge

/-! An exact bridge coupling turns uniform empirical-cdf time control
into conditional functional convergence of Gaussian multiplier paths. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace BridgeCoupling

open BoundedProcesses BrownianProperties EmpiricalBridge

noncomputable def differenceCLM (l r : ℝ → ℝ) : BoundedPath ℝ →L[ℝ] BoundedPath ℝ :=
  (1/2:ℝ) • (precomposeCLM l-precomposeCLM r)

theorem difference_apply (l r : ℝ → ℝ) (f : BoundedPath ℝ) (t : ℝ) :
    differenceCLM l r f t = (f (l t)-f (r t))/2 := by
  change (1/2:ℝ)*(f (l t)-f (r t)) = _
  ring

noncomputable def pairedProcess {Ω : Type*} {n : ℕ} (u : Fin n → ℝ)
    (ξ : Fin n → Ω → ℝ) (l r : ℝ → ℝ) (ω : Ω) : BoundedPath ℝ :=
  differenceCLM l r (processPath u ξ ω)

theorem paired_process_apply {Ω : Type*} {n : ℕ} (u : Fin n → ℝ)
    (ξ : Fin n → Ω → ℝ) (l r : ℝ → ℝ) (ω : Ω) (t : ℝ) :
    pairedProcess u ξ l r ω t = (√n)⁻¹/2*∑ i,
      (ξ i ω-(∑ j, ξ j ω)/n)*(threshold (u i) (l t)-threshold (u i) (r t)) := by
  simp only [pairedProcess,difference_apply,process_path_apply,process_centering,
    mul_sub,sum_sub_distrib]
  ring

theorem paired_process_measurable
    {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (BoundedPath ℝ)] [BorelSpace (BoundedPath ℝ)]
    {n : ℕ} (u : Fin n → ℝ) (ξ : Fin n → Ω → ℝ)
    (hξ : ∀ i, Measurable (ξ i)) (l r : ℝ → ℝ) :
    Measurable (pairedProcess u ξ l r) :=
  (differenceCLM l r).continuous.measurable.comp (process_path_measurable u ξ hξ)

theorem paired_bridge_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace (BoundedPath ℝ)] [BorelSpace (BoundedPath ℝ)]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {n : ℕ} (hn : n ≠ 0) (u : Fin n → ℝ) (ξ : Fin n → Ω → ℝ)
    (hmξ : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P)
    (Y : Ω' → C(Time,ℝ)) (hY : Measurable Y)
    (hB : HasBrownianLaws (fun ω t ↦ Y ω t) P') (l r : ℝ → ℝ) :
    IdentDistrib (pairedProcess u ξ l r)
      (fun ω ↦ pairedPath (fun t ↦ empiricalTime u (l t))
        (fun t ↦ empiricalTime u (r t)) (bridge (Y ω))) P P' := by
  have hh := (full_bridge_law hn u ξ hmξ hi hξ Y hY hB).comp
    (differenceCLM l r).continuous.measurable
  convert hh using 1
  · rfl
  · funext ω
    ext t
    simp only [paired_path_apply,Function.comp_apply,difference_apply]
    rfl

/-- Uniform control of the time maps gives supremum-norm convergence
for every continuous path. The time maps need not be continuous. -/
theorem indexed_time_limit {I : Type*} (j : ℕ → I → Time) (j₀ : I → Time)
    (hj : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ t, dist (j n t) (j₀ t) < δ)
    (f : C(Time,ℝ)) :
    Tendsto (fun n ↦ ContinuousPaths.indexedPath (j n) f) atTop
      (𝓝 (ContinuousPaths.indexedPath j₀ f)) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (ε/2) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hj δ hδ)
  refine ⟨N,fun n hn ↦ ?_⟩
  have hb : dist (ContinuousPaths.indexedPath (j n) f) (ContinuousPaths.indexedPath j₀ f) ≤ ε/2 := by
    apply (path_dist_le_iff _ _ (by positivity)).2
    intro t
    exact (hd (hN n hn t)).le
  linarith

theorem paired_time_limit {I : Type*} (l r : ℕ → I → Time) (l₀ r₀ : I → Time)
    (hl : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ t, dist (l n t) (l₀ t) < δ)
    (hr : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ t, dist (r n t) (r₀ t) < δ)
    (f : C(Time,ℝ)) :
    Tendsto (fun n ↦ pairedPath (l n) (r n) f) atTop (𝓝 (pairedPath l₀ r₀ f)) :=
  ((indexed_time_limit l l₀ hl f).sub (indexed_time_limit r r₀ hr f)).const_smul (1/2:ℝ)

/-- Functional weak convergence for any deterministic sequence of
ordering data and threshold maps satisfying uniform cdf-time control.
In the statistical application those controls are proved almost surely
from the actual ML/REML estimates, conditional on the observed data. -/
theorem multiplier_functional_limit
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace (BoundedPath ℝ)] [BorelSpace (BoundedPath ℝ)]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (u : (n : ℕ) → Fin n → ℝ) (ξ : ℕ → Ω → ℝ)
    (hmξ : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P)
    (Y : Ω' → C(Time,ℝ)) (hY : Measurable Y)
    (hB : HasBrownianLaws (fun ω t ↦ Y ω t) P')
    (l r : ℕ → ℝ → ℝ) (l₀ r₀ : ℝ → Time)
    (hl : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ t,
      |GaussianLinear.indicatorCdf (u n) (l n t)-(l₀ t).val| < δ)
    (hr : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ t,
      |GaussianLinear.indicatorCdf (u n) (r n t)-(r₀ t).val| < δ)
    (f : BoundedContinuousFunction (BoundedPath ℝ) ℝ) :
    Tendsto (fun n ↦ ∫ ω, f (pairedProcess (u n) (fun i ↦ ξ i.val) (l n) (r n) ω) ∂P)
      atTop (𝓝 (∫ ω, f (pairedPath l₀ r₀ (bridge (Y ω))) ∂P')) := by
  let L : ℕ → ℝ → Time := fun n t ↦ empiricalTime (u n) (l n t)
  let R : ℕ → ℝ → Time := fun n t ↦ empiricalTime (u n) (r n t)
  have hm (n : ℕ) : Measurable (fun ω ↦ pairedPath (L n) (R n) (bridge (Y ω))) :=
    (paired_path_continuous _ _).measurable.comp (bridge_continuous.measurable.comp hY)
  have hm₀ : Measurable (fun ω ↦ pairedPath l₀ r₀ (bridge (Y ω))) :=
    (paired_path_continuous _ _).measurable.comp (bridge_continuous.measurable.comp hY)
  have hc : TendstoInDistribution (fun n ω ↦ pairedPath (L n) (R n) (bridge (Y ω))) atTop
      (fun ω ↦ pairedPath l₀ r₀ (bridge (Y ω))) (fun _ ↦ P') P' := by
    apply tendstoInDistribution_of_ae_tendsto (fun n ↦ (hm n).aemeasurable) hm₀.aemeasurable
    apply Filter.Eventually.of_forall
    intro ω
    apply paired_time_limit L R l₀ r₀ _ _ (bridge (Y ω))
    · intro δ hδ
      simpa only [L,empiricalTime,Subtype.dist_eq,Real.dist_eq] using hl δ hδ
    · intro δ hδ
      simpa only [R,empiricalTime,Subtype.dist_eq,Real.dist_eq] using hr δ hδ
  have ht := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ (hm n).aemeasurable) hm₀.aemeasurable).1 hc f
  apply ht.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact ((paired_bridge_law hn (u n) (fun i ↦ ξ i.val) (fun i ↦ hmξ i.val)
    (hi.precomp Fin.val_injective) (fun i ↦ hξ i.val) Y hY hB (l n) (r n)).comp
    f.continuous.measurable).integral_eq.symm

end BridgeCoupling
end ResidualProcesses
