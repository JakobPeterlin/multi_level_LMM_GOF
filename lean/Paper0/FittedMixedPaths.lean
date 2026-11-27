import Paper0.FixedMixedOracle
import Paper0.FittedIndicatorBand
import Paper0.GridLawTransfer
import Paper0.StudentisedPath
import ResidualProcesses.ConditionalFiniteUnion

/-! The fixed-design indicator extension. Combine the columnwise fitted
ordering comparisons on the same data, and on the same independent draw.
Studentisation is applied once to the joint primary path. -/
open MeasureTheory ProbabilityTheory Filter Topology Set Finset Matrix
open scoped ENNReal BoundedContinuousFunction
namespace P0.FittedMixedPaths
open ResidualProcesses BoundedProcesses StochasticBounds RadialGeneral
variable {J T Ω A L : Type*} [Fintype J] [Nonempty J] [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace L]
  [MeasurableSpace (BoundedPath (J × T))] [BorelSpace (BoundedPath (J × T))]
local notation "E" => BoundedPath (J × T)

omit [Fintype J] [Nonempty J] [MeasurableSpace A] [MeasurableSpace E] [BorelSpace E] in
private theorem event (F X : A → E) (ε : ℝ) (hp : 0≤ε) :
    {z | ε < dist (F z) (X z)} = ⋃ j : J, {z | ∃ t, ε < |F z (j,t)-X z (j,t)|} := by
  ext z; simp only [mem_ofPred_eq,path_dist_gt_iff _ _ hp,mem_iUnion]
  exact Prod.exists

omit [Nonempty J] in
theorem primary (P : ℕ → Measure Ω) [∀ n,IsProbabilityMeasure (P n)] (ν : Measure L) [IsProbabilityMeasure ν]
    (X F : ℕ → Ω → E) (Y : L → E) (mx : ∀ n, Measurable (X n)) (my : Measurable Y)
    (lim : Tendsto (fun n ↦ blDistance ((P n).map (X n)) (ν.map Y)) atTop (𝓝 0))
    (fit : ∀ j (ε : ℝ), 0<ε → Tendsto (fun n ↦ P n {z | ∃ t, ε < |F n z (j,t)-X n z (j,t)|}) atTop (𝓝 0))
    (a : ℕ → Ω → ℝ) (scale : Small P (fun n z ↦ a n z-1)) :
    Small P (fun n z ↦ a n z • F n z-X n z) ∧
      ∀ f : E × E →ᵇ ℝ, Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean (P n)
        (fun z ↦ (X n z,a n z • F n z)) f) atTop (𝓝 (∫ z,f (Y z,Y z) ∂ν)) := by
  let p n : ProbabilityMeasure E := ⟨(P n).map (X n),(Measure.isProbabilityMeasure_map_iff (mx n).aemeasurable).mpr inferInstance⟩
  let q : ProbabilityMeasure E := ⟨ν.map Y,(Measure.isProbabilityMeasure_map_iff my.aemeasurable).mpr inferInstance⟩
  have wk := GridLawTransfer.deterministic p q lim (fun _ ↦ id) id (fun _ ↦ LipschitzWith.id) measurable_id
    (ae_of_all _ (fun _ ↦ tendsto_const_nhds))
  have ident (μ : ProbabilityMeasure E) : μ.map id=μ := Subtype.ext Measure.map_id
  simp only [ident] at wk
  have weak : TendstoInDistribution X atTop Y P ν := ⟨fun n ↦ (mx n).aemeasurable,my.aemeasurable,by simpa [p,q] using wk⟩
  apply StudentisedPath.joint P ν X F a Y mx my weak _ scale
  intro ε he
  simp_rw [← dist_eq_norm,event _ _ _ he.le]
  have cv := tendsto_finsetSum univ (fun j _ ↦ fit j ε he)
  rw [sum_const_zero] at cv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds cv (fun _ ↦ zero_le) (fun _ ↦ measure_iUnion_fintype_le _ _)

private theorem compare {V D : Type*} [PseudoMetricSpace V] [MeasurableSpace V]
    [OpensMeasurableSpace V] [MeasurableSpace D]
    (ν : Measure D) [IsProbabilityMeasure ν] (X Y : D → V) (hX : Measurable X) (hY : Measurable Y)
    (e : ℝ) (he : 0 ≤ e) :
    blDistance (ν.map X) (ν.map Y) ≤ e+2*ν.real {z | e < dist (X z) (Y z)} := by
  have : Nonempty {f : V → ℝ // LipschitzWith 1 f ∧ ∀ x, |f x| ≤ 1} :=
    ⟨⟨fun _ ↦ 0,(LipschitzWith.const 0).weaken zero_le_one,fun _ ↦ by simp⟩⟩
  apply ciSup_le
  rintro ⟨f,hf,hb⟩
  have hfm : Measurable f := hf.continuous.measurable
  have hbound : ∀ x, ‖f x‖ ≤ 1 := fun x ↦ by simpa only [Real.norm_eq_abs] using hb x
  have hiX : Integrable (fun z ↦ f (X z)) ν :=
    Integrable.of_bound (hfm.comp hX).aestronglyMeasurable 1 (Eventually.of_forall (fun z ↦ hbound _))
  have hiY : Integrable (fun z ↦ f (Y z)) ν :=
    Integrable.of_bound (hfm.comp hY).aestronglyMeasurable 1 (Eventually.of_forall (fun z ↦ hbound _))
  let bad := {z | e < dist (X z) (Y z)}
  let A := toMeasurable ν bad
  have hA : MeasurableSet A := measurableSet_toMeasurable ν bad
  have mass : ν.real A = ν.real bad := by simp [A,Measure.real]
  rw [← mass]
  change |∫ x, f x ∂(ν.map X)-∫ x, f x ∂(ν.map Y)| ≤ e+2*ν.real A
  rw [integral_map hX.aemeasurable hfm.aestronglyMeasurable,
    integral_map hY.aemeasurable hfm.aestronglyMeasurable,← integral_sub hiX hiY]
  have hpt : ∀ z, |f (X z)-f (Y z)| ≤ e+2*A.indicator (fun _ ↦ (1 : ℝ)) z := by
    intro z
    have hl : |f (X z)-f (Y z)| ≤ dist (X z) (Y z) := by
      have h := hf.dist_le_mul (X z) (Y z)
      simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using h
    have h2 : |f (X z)-f (Y z)| ≤ 2 := by
      have h1 := hb (X z)
      have h2 := hb (Y z)
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz]
      linarith
    · rw [Set.indicator_of_notMem hz]
      have : dist (X z) (Y z) ≤ e := le_of_not_gt (fun h ↦ hz (subset_toMeasurable ν bad h))
      linarith
  have hiI : Integrable (fun z ↦ e+2*A.indicator (fun _ ↦ (1 : ℝ)) z) ν :=
    (integrable_const e).add ((integrable_indicator_iff hA).mpr (integrable_const 1).integrableOn |>.const_mul 2)
  calc
    |∫ z, (f (X z)-f (Y z)) ∂ν| ≤ ∫ z, |f (X z)-f (Y z)| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ z, (e+2*A.indicator (fun _ ↦ (1 : ℝ)) z) ∂ν :=
      integral_mono (hiX.sub hiY).abs hiI hpt
    _ = e+2*ν.real A := by
      rw [integral_add (integrable_const e) ((integrable_indicator_iff hA).mpr
        (integrable_const 1).integrableOn |>.const_mul 2),integral_const,integral_const_mul,
        integral_indicator_const _ hA]
      simp

theorem secondary (P : ℕ → Measure Ω) [∀ n,IsProbabilityMeasure (P n)]
    (Q : ℕ → Measure A) [∀ n,IsProbabilityMeasure (Q n)] (ν : Measure E) [IsProbabilityMeasure ν]
    (X : ℕ → A → E) (F : ℕ → Ω → A → E) (mx : ∀ n, Measurable (X n)) (mf : ∀ n z, Measurable (F n z))
    (lim : Tendsto (fun n ↦ blDistance ((Q n).map (X n)) ν) atTop (𝓝 0))
    (fit : ∀ j (ε η : ℝ), 0<ε → 0<η → Tendsto (fun n ↦ P n {z | η < (Q n).real
      {v | ∃ t, ε < |F n z v (j,t)-X n v (j,t)|}}) atTop (𝓝 0))
    {η : ℝ} (ha : 0<η) :
    Tendsto (fun n ↦ P n {z | η<blDistance ((Q n).map (F n z)) ν}) atTop (𝓝 0) := by
  let ε := η/4
  have he : 0<ε := by dsimp [ε]; positivity
  let A' := fun n z (j : J) ↦ {v | ∃ t, ε < |F n z v (j,t)-X n v (j,t)|}
  have h := ConditionalFiniteUnion.conditional_union P (fun _ ↦ A) (fun n _ ↦ Q n) A'
    (fun j γ hγ ↦ fit j ε γ he hγ) (η/8) (by positivity)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (Eventually.of_forall (fun _ ↦ zero_le))
  filter_upwards [lim.eventually (gt_mem_nhds he)] with n hn
  apply measure_mono; intro z hz; by_contra! b
  have : IsProbabilityMeasure ((Q n).map (F n z)) := (Measure.isProbabilityMeasure_map_iff (mf n z).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((Q n).map (X n)) := (Measure.isProbabilityMeasure_map_iff (mx n).aemeasurable).mpr inferInstance
  have bound := compare (Q n) _ _ (mf n z) (mx n) ε he.le
  have tri := blDistance_triangle ((Q n).map (F n z)) ((Q n).map (X n)) ν
  rw [event _ _ _ he.le] at bound
  simp only [mem_ofPred_eq,not_lt] at b
  change blDistance ((Q n).map (X n)) ν<ε at hn
  change η<blDistance ((Q n).map (F n z)) ν at hz
  dsimp [A'] at b
  dsimp [ε] at *
  linarith
end P0.FittedMixedPaths
