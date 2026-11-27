import ResidualProcesses.BridgeCoupling
import ResidualProcesses.PairedJointCoefficient

/-! Conditional functional convergence of the paired Gaussian
multiplier process with the actual constrained ML/REML thresholds. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace PairedBootstrap

open BrownianProperties BoundedProcesses PairedFiniteLimits

theorem inverse_normal_cdf (a β κ r t : ℝ) (v : ℝ≥0) (hκ : 0 < κ) :
    cdf (gaussianReal a v) (ExampleLimits.inverseOrdering a β κ r t) =
      cdf (gaussianReal a (NNReal.mk (κ^2) (sq_nonneg κ)*v)) (t-r*β) := by
  have hId : HasLaw (fun x : ℝ ↦ x) (gaussianReal a v) (gaussianReal a v) :=
    ⟨measurable_id.aemeasurable,Measure.map_id⟩
  have hC := GaussianCDF.blup_center_law hId κ
  rw [← GaussianCDF.threshold_expectation hId,← GaussianCDF.threshold_expectation hC]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  have hh := Paired.affine_ordering_threshold a β κ r x t hκ
  change threshold x (a+(t-a-r*β)/κ) = threshold (a+κ*(x-a)) (t-r*β)
  rw [← hh]
  simp only [threshold,le_sub_iff_add_le]

theorem fitted_empirical_times
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M D : ℕ → Ω → ℝ) (a β : ℝ) (v w : ℝ≥0) (hw : 0 < w) (hgap : w < v)
    (hiM : iIndepFun M P) (hiD : iIndepFun D P)
    (hML : ∀ j, HasLaw (M j) (gaussianReal a v) P)
    (hDL : ∀ j, HasLaw (D j) (gaussianReal β w) P) (useREML : Bool) :
    let κ : ℝ := 1-(w:ℝ)/(v:ℝ)
    let vC : ℝ≥0 := NNReal.mk (κ^2) (sq_nonneg κ)*v
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∀ t, |EmpiricalCDF.ecdf M n ω (ExampleLimits.fittedInverse useREML M D n ω 1 t)-
        cdf (gaussianReal a vC) (t-β)| < ε) ∧
      (∀ t, |EmpiricalCDF.ecdf M n ω (ExampleLimits.fittedInverse useREML M D n ω (-1) t)-
        cdf (gaussianReal a vC) (t+β)| < ε) := by
  intro κ vC
  have hm : (∫ ω, D 0 ω ∂P) = β := by rw [(hDL 0).integral_eq]; simp
  have hVM : Var[M 0;P] = (v:ℝ) := by rw [(hML 0).variance_eq]; simp
  have hVD : Var[D 0;P] = (w:ℝ) := by rw [(hDL 0).variance_eq]; simp
  have hh := ExampleLimits.paired_fitted_mean_kernel_limits M D
    (hML 0).hasGaussianLaw (hDL 0).hasGaussianLaw
    (fun _ _ hij ↦ hiM.indepFun hij) (fun _ _ hij ↦ hiD.indepFun hij)
    (fun j ↦ (hML j).identDistrib (hML 0)) (fun j ↦ (hDL j).identDistrib (hDL 0))
    a v (lt_trans hw hgap).ne' (hML 0)
    (by rw [hVD]; exact hw) (by rw [hVM,hVD]; exact hgap) useREML
  simp only [hm,hVM,hVD] at hh
  have hκ : 0 < κ := (Paired.shrinkage_bounds (v:ℝ) (w:ℝ) hw hgap).1
  filter_upwards [hh] with ω hω
  intro ε hε
  filter_upwards [hω (ε/2) (by positivity)] with n hn
  have hb (t : ℝ) : |(EmpiricalCDF.ecdf M n ω (ExampleLimits.fittedInverse useREML M D n ω 1 t)-
      EmpiricalCDF.ecdf M n ω (ExampleLimits.fittedInverse useREML M D n ω (-1) t))-
      (cdf (gaussianReal a v) (ExampleLimits.inverseOrdering a β κ 1 t)-
        cdf (gaussianReal a v) (ExampleLimits.inverseOrdering a β κ (-1) t))| < ε/2 := hn.1 t
  have hf (t : ℝ) : |(EmpiricalCDF.ecdf M n ω (ExampleLimits.fittedInverse useREML M D n ω 1 t)+
      EmpiricalCDF.ecdf M n ω (ExampleLimits.fittedInverse useREML M D n ω (-1) t))/2-
      (cdf (gaussianReal a v) (ExampleLimits.inverseOrdering a β κ 1 t)+
        cdf (gaussianReal a v) (ExampleLimits.inverseOrdering a β κ (-1) t))/2| < ε/2 := hn.2.2 t
  simp only [inverse_normal_cdf a β κ 1 _ v hκ,
    inverse_normal_cdf a β κ (-1) _ v hκ,one_mul,neg_one_mul,sub_neg_eq_add] at hb hf
  constructor <;> intro t <;> apply abs_lt.2 <;> constructor
  all_goals have h₁ := (abs_lt.1 (hb t)).1
  all_goals have h₂ := (abs_lt.1 (hb t)).2
  all_goals have h₃ := (abs_lt.1 (hf t)).1
  all_goals have h₄ := (abs_lt.1 (hf t)).2
  all_goals linarith

noncomputable def inverseProcess {E Ω : Type*} (useREML : Bool)
    (M D : ℕ → E → ℝ) (ξ : ℕ → Ω → ℝ) (n : ℕ) (e : E) (ω : Ω) : BoundedPath ℝ :=
  BridgeCoupling.pairedProcess (fun i : Fin n ↦ M i.val e) (fun i ↦ ξ i.val)
    (ExampleLimits.fittedInverse useREML M D n e 1)
    (ExampleLimits.fittedInverse useREML M D n e (-1)) ω

/-- Almost surely in the data, all bounded continuous conditional
expectations converge to the same constructed bridge-increment law.
Both cdf-time controls follow from the actual likelihood estimators. -/
theorem inverse_conditional_functional_limit
    {E Ω Ω' : Type*} [MeasurableSpace E] [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace (BoundedPath ℝ)] [BorelSpace (BoundedPath ℝ)]
    {ν : Measure E} {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (M D : ℕ → E → ℝ) (a β : ℝ) (v w : ℝ≥0) (hw : 0 < w) (hgap : w < v)
    (hiM : iIndepFun M ν) (hiD : iIndepFun D ν)
    (hML : ∀ j, HasLaw (M j) (gaussianReal a v) ν)
    (hDL : ∀ j, HasLaw (D j) (gaussianReal β w) ν) (useREML : Bool)
    (ξ : ℕ → Ω → ℝ) (hmξ : ∀ j, Measurable (ξ j)) (hiξ : iIndepFun ξ P)
    (hξ : ∀ j, HasLaw (ξ j) (gaussianReal 0 1) P)
    (Y : Ω' → C(Time,ℝ)) (hY : Measurable Y)
    (hB : HasBrownianLaws (fun ω t ↦ Y ω t) P') :
    let vC : ℝ≥0 := NNReal.mk ((1-(w:ℝ)/(v:ℝ))^2) (sq_nonneg _)*v
    ∀ᵐ e ∂ν, ∀ f : BoundedContinuousFunction (BoundedPath ℝ) ℝ,
      Tendsto (fun n ↦ ∫ ω, f (inverseProcess useREML M D ξ n e ω) ∂P) atTop
        (𝓝 (∫ ω, f (pairedPath (fun t ↦ normalTime a vC (t-β))
          (fun t ↦ normalTime a vC (t+β)) (bridge (Y ω))) ∂P')) := by
  intro vC
  filter_upwards [fitted_empirical_times M D a β v w hw hgap hiM hiD hML hDL useREML]
    with e he
  intro f
  apply BridgeCoupling.multiplier_functional_limit (fun n i ↦ M i.val e) ξ hmξ hiξ hξ Y hY hB
    (fun n ↦ ExampleLimits.fittedInverse useREML M D n e 1)
    (fun n ↦ ExampleLimits.fittedInverse useREML M D n e (-1))
    (fun t ↦ normalTime a vC (t-β)) (fun t ↦ normalTime a vC (t+β)) _ _ f
  · intro δ hδ
    filter_upwards [he δ hδ] with n hn
    intro t
    change |(∑ i : Fin n, threshold (M i.val e) (ExampleLimits.fittedInverse useREML M D n e 1 t))/n-
      cdf (gaussianReal a vC) (t-β)| < δ
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ threshold (M i e)
      (ExampleLimits.fittedInverse useREML M D n e 1 t))]
    exact hn.1 t
  · intro δ hδ
    filter_upwards [he δ hδ] with n hn
    intro t
    change |(∑ i : Fin n, threshold (M i.val e) (ExampleLimits.fittedInverse useREML M D n e (-1) t))/n-
      cdf (gaussianReal a vC) (t+β)| < δ
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ threshold (M i e)
      (ExampleLimits.fittedInverse useREML M D n e (-1) t))]
    exact hn.2 t

noncomputable def fittedProcess {E Ω : Type*} (useREML : Bool)
    (M D : ℕ → E → ℝ) (ξ : ℕ → Ω → ℝ) (n : ℕ) (e : E) (ω : Ω) : BoundedPath ℝ :=
  let a := Probability.sampleMean M n e
  let β := Probability.sampleMean D n e
  let κ := 1-(ExampleLimits.fittedVariances useREML M D n e).2 /
    (ExampleLimits.fittedVariances useREML M D n e).1
  BridgeCoupling.pairedProcess (fun i : Fin n ↦ a+κ*(M i.val e-a)) (fun i ↦ ξ i.val)
    (fun t ↦ t-β) (fun t ↦ t+β) ω

theorem fitted_process_eq_inverse {E Ω : Type*} (useREML : Bool)
    (M D : ℕ → E → ℝ) (ξ : ℕ → Ω → ℝ) (n : ℕ) (e : E)
    (hκ : 0 < 1-(ExampleLimits.fittedVariances useREML M D n e).2 /
      (ExampleLimits.fittedVariances useREML M D n e).1) (ω : Ω) :
    fittedProcess useREML M D ξ n e ω = inverseProcess useREML M D ξ n e ω := by
  ext t
  simp only [fittedProcess,inverseProcess,BridgeCoupling.paired_process_apply]
  congr 1
  apply sum_congr rfl
  intro i hi
  congr 1
  have hp := Paired.affine_ordering_threshold (Probability.sampleMean M n e)
    (Probability.sampleMean D n e) _ 1 (M i.val e) t hκ
  have hm := Paired.affine_ordering_threshold (Probability.sampleMean M n e)
    (Probability.sampleMean D n e) _ (-1) (M i.val e) t hκ
  change _ = threshold (M i.val e) (ExampleLimits.fittedInverse useREML M D n e 1 t)-
    threshold (M i.val e) (ExampleLimits.fittedInverse useREML M D n e (-1) t)
  unfold ExampleLimits.fittedInverse ExampleLimits.inverseOrdering
  rw [← hp,← hm]
  simp only [threshold,one_mul,neg_one_mul]
  simp only [le_sub_iff_add_le,← sub_le_iff_le_add]
  simp only [sub_eq_add_neg]

theorem fitted_conditional_functional_limit
    {E Ω Ω' : Type*} [MeasurableSpace E] [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace (BoundedPath ℝ)] [BorelSpace (BoundedPath ℝ)]
    {ν : Measure E} {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (M D : ℕ → E → ℝ) (a β : ℝ) (v w : ℝ≥0) (hw : 0 < w) (hgap : w < v)
    (hiM : iIndepFun M ν) (hiD : iIndepFun D ν)
    (hML : ∀ j, HasLaw (M j) (gaussianReal a v) ν)
    (hDL : ∀ j, HasLaw (D j) (gaussianReal β w) ν) (useREML : Bool)
    (ξ : ℕ → Ω → ℝ) (hmξ : ∀ j, Measurable (ξ j)) (hiξ : iIndepFun ξ P)
    (hξ : ∀ j, HasLaw (ξ j) (gaussianReal 0 1) P)
    (Y : Ω' → C(Time,ℝ)) (hY : Measurable Y)
    (hB : HasBrownianLaws (fun ω t ↦ Y ω t) P') :
    let vC : ℝ≥0 := NNReal.mk ((1-(w:ℝ)/(v:ℝ))^2) (sq_nonneg _)*v
    ∀ᵐ e ∂ν, ∀ f : BoundedContinuousFunction (BoundedPath ℝ) ℝ,
      Tendsto (fun n ↦ ∫ ω, f (fittedProcess useREML M D ξ n e ω) ∂P) atTop
        (𝓝 (∫ ω, f (pairedPath (fun t ↦ normalTime a vC (t-β))
          (fun t ↦ normalTime a vC (t+β)) (bridge (Y ω))) ∂P')) := by
  intro vC
  have hVM : Var[M 0;ν] = (v:ℝ) := by rw [(hML 0).variance_eq]; simp
  have hVD : Var[D 0;ν] = (w:ℝ) := by rw [(hDL 0).variance_eq]; simp
  have hc := ExampleLimits.fittedVariances_consistency M D
    (hML 0).hasGaussianLaw (hDL 0).hasGaussianLaw
    (fun _ _ hij ↦ hiM.indepFun hij) (fun _ _ hij ↦ hiD.indepFun hij)
    (fun j ↦ (hML j).identDistrib (hML 0)) (fun j ↦ (hDL j).identDistrib (hDL 0))
    (by rw [hVD]; exact hw) (by rw [hVM,hVD]; exact hgap) useREML
  simp only [hVM,hVD] at hc
  filter_upwards [hc,inverse_conditional_functional_limit M D a β v w hw hgap hiM hiD hML hDL
    useREML ξ hmξ hiξ hξ Y hY hB] with e he hlimit
  have hk : Tendsto (fun n ↦ 1-(ExampleLimits.fittedVariances useREML M D n e).2 /
      (ExampleLimits.fittedVariances useREML M D n e).1) atTop (𝓝 (1-(w:ℝ)/(v:ℝ))) :=
    tendsto_const_nhds.sub (he.snd_nhds.div he.fst_nhds
    (show (v:ℝ) ≠ 0 by exact_mod_cast (lt_trans hw hgap).ne'))
  have hpos : ∀ᶠ n in atTop, 0 < 1-(ExampleLimits.fittedVariances useREML M D n e).2 /
      (ExampleLimits.fittedVariances useREML M D n e).1 :=
    (tendsto_order.1 hk).1 0 (Paired.shrinkage_bounds (v:ℝ) (w:ℝ) hw hgap).1
  intro f
  apply (hlimit f).congr'
  filter_upwards [hpos] with n hn
  simp only [fitted_process_eq_inverse useREML M D ξ n e hn]

/-- The conditional functional limit follows from the original
random-intercept/error sampling array and independent Gaussian bootstrap
marks. The tight candidate is constructed, not supplied as a premise. -/
theorem original_array_conditional_functional_limit
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    [MeasurableSpace (BoundedPath ℝ)] [BorelSpace (BoundedPath ℝ)]
    {ν : Measure E} {P : Measure Ω} [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (X : ℕ × Fin 3 → E → ℝ) (hX : ∀ p, Measurable (X p)) (hi : iIndepFun X ν)
    (b e : ℝ≥0) (hb : 0 < b) (he : 0 < e)
    (hB : ∀ j, HasLaw (X (j,0)) (gaussianReal 0 b) ν)
    (hplus : ∀ j, HasLaw (X (j,1)) (gaussianReal 0 e) ν)
    (hminus : ∀ j, HasLaw (X (j,2)) (gaussianReal 0 e) ν)
    (a β : ℝ) (hβ : 0 ≤ β) (useREML : Bool)
    (ξ : ℕ → Ω → ℝ) (hmξ : ∀ j, Measurable (ξ j)) (hiξ : iIndepFun ξ P)
    (hξ : ∀ j, HasLaw (ξ j) (gaussianReal 0 1) P) :
    let v : ℝ≥0 := b+e/2
    let w : ℝ≥0 := e/2
    let vC : ℝ≥0 := NNReal.mk ((1-(w:ℝ)/(v:ℝ))^2) (sq_nonneg _)*v
    let M := fun j ω ↦ PairedSampling.pairMean a (fun i ↦ X (j,i) ω)
    let D := fun j ω ↦ PairedSampling.pairDifference β (fun i ↦ X (j,i) ω)
    ∃ (P' : Measure (ℕ → ℝ)) (Z : (ℕ → ℝ) → BoundedPath ℝ),
      ∃ hP' : IsProbabilityMeasure P', letI := hP'
      Measurable Z ∧ IsTightMeasureSet {P'.map Z} ∧
      (∀ t, (∫ ω, Z ω t ∂P') = 0) ∧
      (∀ s t, cov[fun ω ↦ Z ω s,fun ω ↦ Z ω t;P'] =
        Paired.oracleKernel (cdf (gaussianReal a vC)) β s t-
          indicatorMean a vC β s*indicatorMean a vC β t/4) ∧
      (∀ (d : ℕ) (t : Fin d → ℝ) (c : Fin d → ℝ),
        HasGaussianLaw (fun ω ↦ ∑ i, c i*Z ω (t i)) P') ∧
      (∀ᵐ x ∂ν, ∀ f : BoundedContinuousFunction (BoundedPath ℝ) ℝ,
        Tendsto (fun n ↦ ∫ ω, f (fittedProcess useREML M D ξ n x ω) ∂P)
          atTop (𝓝 (∫ ω, f (Z ω) ∂P'))) := by
  intro v w vC M D
  obtain ⟨P',Y,hP',hY,hBrown⟩ := BrownianConstruction.exists_continuous_brownian
  let := hP'
  let l : ℝ → Time := fun t ↦ normalTime a vC (t-β)
  let r : ℝ → Time := fun t ↦ normalTime a vC (t+β)
  let Z := fun ω ↦ pairedPath l r (bridge (Y ω))
  have hbridge := bridge_continuous.measurable.comp hY
  refine ⟨P',Z,hP',(paired_path_continuous l r).measurable.comp hbridge,
    paired_path_law_tight l r _ hbridge,?_,?_,?_,?_⟩
  · intro t
    simp only [Z,paired_path_apply,bridge_apply]
    exact paired_bridge_mean hBrown _ _
  · intro s t
    simp only [Z,paired_path_apply,bridge_apply]
    exact cdf_bridge_increment_covariance hBrown (normalTime a vC)
      (normal_time_monotone a vC) β hβ s t
  · intro d t c
    simp only [Z,paired_path_apply,bridge_apply]
    convert paired_bridge_projection_gaussian hBrown d (fun i ↦ l (t i)) (fun i ↦ r (t i)) c using 1
    funext ω
    apply sum_congr rfl
    intro i hi
    ring
  · obtain ⟨hML,hDL,hiM,hiD,_⟩ :=
      PairedSampling.original_array_sampling_laws X hX hi b e hB hplus hminus a β
    exact fitted_conditional_functional_limit M D a β v w (by dsimp [w]; positivity)
      (lt_add_of_pos_left _ hb) hiM hiD hML hDL useREML ξ hmξ hiξ hξ Y hY hBrown

end PairedBootstrap
end ResidualProcesses
