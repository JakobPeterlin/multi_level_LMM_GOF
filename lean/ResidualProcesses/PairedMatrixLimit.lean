import ResidualProcesses.PairedMatrices
import ResidualProcesses.PairedOriginalLimit

/-! Identify the original finite-design matrix statistic with the
observable scalar process, and transfer its proved functional limit. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace PairedMatrixLimit

open BoundedProcesses PairedMatrices PairedFiniteLimits

/-- A finite weighted indicator sum is a bounded path, irrespective of
whether its ordering and coefficients arose from a regular fit. -/
noncomputable def indicatorSumPath {ι : Type*} [Fintype ι]
    (u r : ι → ℝ) (c : ℝ) : BoundedPath ℝ :=
  ⟨fun t ↦ c*∑ i, threshold (u i) t*r i,memℓp_infty (by
    refine ⟨|c| * ∑ i, |r i|,?_⟩
    rintro _ ⟨t,rfl⟩
    change |c*∑ i, threshold (u i) t*r i| ≤ _
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro i _
    unfold threshold
    split_ifs <;> simp)⟩

noncomputable def statisticPath (m : ℕ) (v w : ℝ) (y : Row m → ℝ) : BoundedPath ℝ :=
  indicatorSumPath (ordering m v w y (gls m v w y 0) (gls m v w y 1))
    (projection m *ᵥ (y-design m *ᵥ gls m v w y)) ((√(2*m:ℝ))⁻¹/√(2*w))

theorem statistic_path_apply (m : ℕ) (v w : ℝ) (y : Row m → ℝ) (t : ℝ) :
    statisticPath m v w y t = statistic m v w y t := rfl

/-- The original observations reconstructed from their invertible
pair-average/difference coordinates. -/
def observations {Ω : Type*} (M D : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Row n → ℝ :=
  fun i ↦ (![M i.2.val ω+D i.2.val ω,M i.2.val ω-D i.2.val ω] : Fin 2 → ℝ) i.1

noncomputable def fittedPath {Ω : Type*} (useREML : Bool)
    (M D : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : BoundedPath ℝ :=
  let fit := ExampleLimits.fittedVariances useREML M D n ω
  statisticPath n fit.1 fit.2 (observations M D n ω)

/-- The full matrix statistic and the scalar process coincide for every
nonsingular fitted covariance, even on the pooled branch. -/
theorem fitted_path_eq_scalar {Ω : Type*} (useREML : Bool)
    (M D : ℕ → Ω → ℝ) (n : ℕ) (hn : n ≠ 0) (ω : Ω)
    (hv : (ExampleLimits.fittedVariances useREML M D n ω).1 ≠ 0)
    (hw : (ExampleLimits.fittedVariances useREML M D n ω).2 ≠ 0) :
    fittedPath useREML M D n ω = PairedOriginalLimit.dataPath useREML M D n ω := by
  have hp (j : Fin n) : (observations M D n ω (0,j)+observations M D n ω (1,j))/2 = M j.val ω := by
    simp [observations]
  have hd (j : Fin n) : (observations M D n ω (0,j)-observations M D n ω (1,j))/2 = D j.val ω := by
    simp [observations]
  ext t
  change statistic n _ _ (observations M D n ω) t =
    PairedScale.observationPair useREML M D n (ω,ω) t
  rw [statistic_eq_scalar n hn _ _ hv hw]
  simp only [hp,hd]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ D j ω),Fin.sum_univ_eq_sum_range (fun j ↦ M j ω)]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦
    (D j ω-(∑ i ∈ range n, D i ω)/n)*Paired.h ((∑ i ∈ range n, D i ω)/n) t
      ((∑ i ∈ range n, M i ω)/n+
        (1-(ExampleLimits.fittedVariances useREML M D n ω).2/
          (ExampleLimits.fittedVariances useREML M D n ω).1)*
          (M j ω-(∑ i ∈ range n, M i ω)/n)))]
  simp only [PairedScale.observationPair,PairedScale.scaleRatio,PairedOrdering.fittedPair,
    PairedOrdering.affineCenteredPair,PairedOrdering.shrinkage,
    ExampleLimits.fittedVariances,Probability.mlVariance,Probability.remlVariance,
    Probability.sampleMean]
  ring

/-- The exceptional fit event has vanishing probability by the proved
ML/REML consistency; no nonsingularity event is an extra assumption. -/
theorem bad_fit_probability_vanishes
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M D : ℕ → Ω → ℝ) (hmM : ∀ i, Measurable (M i)) (hmD : ∀ i, Measurable (D i))
    (hM : HasGaussianLaw (M 0) P) (hD : HasGaussianLaw (D 0) P)
    (hiM : Pairwise (fun i j ↦ IndepFun (M i) (M j) P))
    (hiD : Pairwise (fun i j ↦ IndepFun (D i) (D j) P))
    (hdM : ∀ i, IdentDistrib (M i) (M 0) P P)
    (hdD : ∀ i, IdentDistrib (D i) (D 0) P P)
    (hpos : 0 < Var[D 0;P]) (hgap : Var[D 0;P] < Var[M 0;P]) (useREML : Bool) :
    Tendsto (fun n ↦ P {ω | n = 0 ∨
      (ExampleLimits.fittedVariances useREML M D n ω).1 ≤ 0 ∨
      (ExampleLimits.fittedVariances useREML M D n ω).2 ≤ 0}) atTop (𝓝 0) := by
  apply CDFProbability.measure_events_tendsto_zero P _ ?_ ?_
  · intro n
    have hf := FittedThresholds.fitted_variances_measurable M D hmM hmD useREML n
    by_cases hn : n = 0
    · simp [hn]
    · simpa only [hn,false_or,Set.ofPred_or] using
        (measurableSet_le hf.fst measurable_const).union (measurableSet_le hf.snd measurable_const)
  · filter_upwards [ExampleLimits.fittedVariances_consistency M D hM hD hiM hiD hdM hdD
      hpos hgap useREML] with ω hω
    have hv := (tendsto_order.1 hω.fst_nhds).1 0 (hpos.trans hgap)
    have hw := (tendsto_order.1 hω.snd_nhds).1 0 hpos
    filter_upwards [hv,hw,eventually_ge_atTop 1] with n hvn hwn hn
    exact fun h ↦ h.elim (by omega) (fun hh ↦ hh.elim (not_le.mpr hvn) (not_le.mpr hwn))

/-- Uniform equivalence of the original matrix and scalar paths follows
from the sampling law and the actual covariance fit. -/
theorem matrix_scalar_distance_vanishes
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M D : ℕ → Ω → ℝ) (hmM : ∀ i, Measurable (M i)) (hmD : ∀ i, Measurable (D i))
    (hM : HasGaussianLaw (M 0) P) (hD : HasGaussianLaw (D 0) P)
    (hiM : Pairwise (fun i j ↦ IndepFun (M i) (M j) P))
    (hiD : Pairwise (fun i j ↦ IndepFun (D i) (D j) P))
    (hdM : ∀ i, IdentDistrib (M i) (M 0) P P)
    (hdD : ∀ i, IdentDistrib (D i) (D 0) P P)
    (hpos : 0 < Var[D 0;P]) (hgap : Var[D 0;P] < Var[M 0;P])
    (useREML : Bool) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n ↦ P {ω | δ < dist (fittedPath useREML M D n ω)
      (PairedOriginalLimit.dataPath useREML M D n ω)}) atTop (𝓝 0) := by
  have hbad := bad_fit_probability_vanishes M D hmM hmD hM hD hiM hiD hdM hdD hpos hgap useREML
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  intro ω hω
  by_contra h
  rcases not_or.mp h with ⟨hn,hfit⟩
  rcases not_or.mp hfit with ⟨hv,hw⟩
  have heq := fitted_path_eq_scalar useREML M D n hn ω (ne_of_gt (not_le.mp hv))
    (ne_of_gt (not_le.mp hw))
  have hdist : dist (fittedPath useREML M D n ω) (PairedOriginalLimit.dataPath useREML M D n ω) = 0 := by
    rw [heq,dist_self]
  exact not_lt_of_ge hδ.le (hdist ▸ hω)

/-- The observations in the matrix theorem are exactly the original
random-intercept observations, not a surrogate Gaussian sample. -/
theorem original_observations {Ω : Type*} (X : ℕ × Fin 3 → Ω → ℝ)
    (a β : ℝ) (n : ℕ) (ω : Ω) (j : Fin n) :
    let M := fun j ω ↦ PairedSampling.pairMean a (fun i ↦ X (j,i) ω)
    let D := fun j ω ↦ PairedSampling.pairDifference β (fun i ↦ X (j,i) ω)
    observations M D n ω (0,j) = a+β+X (j.val,0) ω+X (j.val,1) ω ∧
    observations M D n ω (1,j) = a-β+X (j.val,0) ω+X (j.val,2) ω := by
  constructor <;> simp [observations,PairedSampling.pairMean,PairedSampling.pairDifference] <;> ring

/-- Full functional convergence of the original matrix GLS/BLUP
indicator statistic under either constrained ML or REML, derived from
the independent primitive array and positive variance components. -/
theorem original_array_matrix_functional_limit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace (BoundedPath ℝ)] [BorelSpace (BoundedPath ℝ)]
    (X : ℕ × Fin 3 → Ω → ℝ) (hX : ∀ p, Measurable (X p)) (hi : iIndepFun X P)
    (b e : ℝ≥0) (hb : 0 < b) (he : 0 < e)
    (hB : ∀ j, HasLaw (X (j,0)) (gaussianReal 0 b) P)
    (hplus : ∀ j, HasLaw (X (j,1)) (gaussianReal 0 e) P)
    (hminus : ∀ j, HasLaw (X (j,2)) (gaussianReal 0 e) P)
    (a β : ℝ) (hβ : 0 ≤ β) (useREML : Bool) :
    let v : ℝ≥0 := b+e/2
    let w : ℝ≥0 := e/2
    let vC : ℝ≥0 := NNReal.mk ((1-(w:ℝ)/(v:ℝ))^2) (sq_nonneg _)*v
    let M := fun j ω ↦ PairedSampling.pairMean a (fun i ↦ X (j,i) ω)
    let D := fun j ω ↦ PairedSampling.pairDifference β (fun i ↦ X (j,i) ω)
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
        Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean P (fittedPath useREML M D n) f)
          atTop (𝓝 (∫ ω, f (Z ω) ∂P'))) := by
  obtain ⟨P',Z,hP',hmZ,htight,hmean,hcov,hgauss,hlimit⟩ :=
    PairedOriginalLimit.original_array_functional_limit X hX hi b e hb he hB hplus hminus a β hβ useREML
  let := hP'
  refine ⟨P',Z,hP',hmZ,htight,hmean,hcov,hgauss,?_⟩
  let M := fun j ω ↦ PairedSampling.pairMean a (fun i ↦ X (j,i) ω)
  let D := fun j ω ↦ PairedSampling.pairDifference β (fun i ↦ X (j,i) ω)
  obtain ⟨hML,hDL,hiM,hiD,_⟩ :=
    PairedSampling.original_array_sampling_laws X hX hi b e hB hplus hminus a β
  have hm (j : ℕ) : Measurable (M j) := by dsimp [M,PairedSampling.pairMean]; fun_prop
  have hd (j : ℕ) : Measurable (D j) := by dsimp [D,PairedSampling.pairDifference]; fun_prop
  have hv : Var[M 0;P] = (b:ℝ)+e/2 := by rw [(hML 0).variance_eq]; simp
  have hw : Var[D 0;P] = (e:ℝ)/2 := by rw [(hDL 0).variance_eq]; simp
  intro f
  apply OuterWeakConvergence.bounded_continuous_limit_transfer (fun _ ↦ P) P'
    (fittedPath useREML M D) (PairedOriginalLimit.dataPath useREML M D) Z
    (fun g hg ↦ hg.measurable.comp hmZ) ?_ hlimit f
  intro δ hδ
  exact matrix_scalar_distance_vanishes M D hm hd (hML 0).hasGaussianLaw (hDL 0).hasGaussianLaw
    (fun _ _ hij ↦ hiM.indepFun hij) (fun _ _ hij ↦ hiD.indepFun hij)
    (fun i ↦ (hML i).identDistrib (hML 0)) (fun i ↦ (hDL i).identDistrib (hDL 0))
    (by rw [hw]; exact div_pos he (by norm_num)) (by rw [hv,hw]; linarith [show (0:ℝ) < b from hb])
    useREML δ hδ

end PairedMatrixLimit
end ResidualProcesses
