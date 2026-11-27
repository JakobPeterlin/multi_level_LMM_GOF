import Paper0.GridRoot
import Paper0.NearCompact

/-! For Proposition S27, both versions of the root CvM statistic are
compared on the very same path. Each scalar comparison can therefore be
applied to a column of the joint process with its original dependence. -/
open MeasureTheory ProbabilityTheory Topology Filter Set
open scoped ENNReal BoundedContinuousFunction
namespace P0.GridRootReplacement
open ResidualProcesses BoundedProcesses OuterWeakConvergence CramerVonMises MeasureCramerVonMises
variable {Ω A I : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  [PseudoMetricSpace I] [MeasurableSpace I] [OpensMeasurableSpace I]
  [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
variable (P : Measure Ω) [IsProbabilityMeasure P] (L : Measure A) [IsProbabilityMeasure L]
    (Y : A → BoundedPath I) (my : Measurable Y) (tight : IsTightMeasureSet {L.map Y})
    (uc : ∀ᵐ x ∂L, UniformContinuous (fun t ↦ Y x t))
    (Q : ProbabilityMeasure I) (grid : ℕ → Ω → ProbabilityMeasure I)
    (integration : ∀ η ρ : ℝ, 0<η → 0<ρ → Tendsto (fun n ↦ P {z | ¬goodEvent Q η ρ (grid n z)}) atTop (𝓝 0))

private theorem real_zero {D : Type*} [MeasurableSpace D] (μ : Measure D) [IsProbabilityMeasure μ] (E : ℕ → Set D)
    (h : Tendsto (fun n ↦ μ.real (E n)) atTop (𝓝 0)) : Tendsto (fun n ↦ μ (E n)) atTop (𝓝 0) := by
  simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h

include my tight uc integration in
theorem primary (X : ℕ → Ω → BoundedPath I)
    (law : ∀ f : BoundedPath I →ᵇ ℝ, Tendsto (fun n ↦ boundedUpperMean P (X n) f) atTop (𝓝 (∫ x, f (Y x) ∂L)))
    (ε : ℝ) (he : 0<ε) :
    Tendsto (fun n ↦ P {z | ε < |GridRoot.stat (grid n z) (X n z)-GridRoot.stat Q (X n z)|}) atTop (𝓝 0) := by
  apply real_zero
  apply Metric.tendsto_nhds.mpr; intro tol hp
  let a := min (tol/4) (1/2)
  have ap : 0<a := lt_min (by positivity) (by norm_num)
  have a1 : a<1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨K,hK,hU,ne,tail⟩ := exists_compact_uniformContinuous L Y my tight uc ap a1
  obtain ⟨δ,η,ρ,dp,ep,rp,h⟩ := GridRoot.compact Q K hK ne hU he
  let d := min δ 1
  have hd : 0<d := lt_min dp zero_lt_one
  have h1 : d≤1 := min_le_right _ _
  let f := NearCompact.cutoff K hd h1
  have upper := (NearCompact.outside K hd h1 L Y my hK.isClosed).trans (mul_le_mul_of_nonneg_left tail hd.le)
  have step n := NearCompact.far K hd h1 P (X n)
  have bad := (real_tendsto_zero P _ (integration η ρ ep rp)).eventually (gt_mem_nhds ap)
  have lim := (law f).eventually (gt_mem_nhds (lt_add_of_pos_right _ (mul_pos hd ap)))
  filter_upwards [lim,bad] with n hn hb
  have far : P.real {z | d≤Metric.infDist (X n z) K} ≤ 2*a := by
    apply le_of_mul_le_mul_left (a:=d) _ hd
    have u := (step n).trans hn.le
    change (∫ x, f (Y x) ∂L) ≤ d*a at upper
    linarith
  have inc : {z | ε < |GridRoot.stat (grid n z) (X n z)-GridRoot.stat Q (X n z)|} ⊆
      {z | ¬goodEvent Q η ρ (grid n z)} ∪ {z | d≤Metric.infDist (X n z) K} := by
    intro z hz
    by_contra b
    simp only [mem_union,mem_ofPred_eq,not_or,not_not,not_le] at b
    exact (not_lt_of_ge (h (grid n z) b.1 _ (b.2.trans_le (min_le_left _ _)))) hz
  have u := (measureReal_mono inc).trans ((measureReal_union_le _ _).trans (add_le_add hb.le far))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  linarith [min_le_left (tol/4) (1/2:ℝ)]

include my tight uc integration in
theorem secondary {D : ℕ → Type*} [∀ n,MeasurableSpace (D n)] (ν : ∀ n, Measure (D n)) [∀ n, IsProbabilityMeasure (ν n)]
    (X : (n : ℕ) → Ω → D n → BoundedPath I) (mx : ∀ n z, Measurable (X n z))
    (law : ∀ c>0, Tendsto (fun n ↦ P {z | ∃ f : BoundedPath I →ᵇ ℝ, LipschitzWith 1 f ∧
      (∀ w, |f w|≤1) ∧ c < |(∫ v, f (X n z v) ∂ν n)-∫ x, f (Y x) ∂L|}) atTop (𝓝 0))
    (ε η : ℝ) (he : 0<ε) (hη : 0<η) :
    Tendsto (fun n ↦ P {z | ENNReal.ofReal η < ν n {v | ε < |GridRoot.stat (grid n z) (X n z v)-GridRoot.stat Q (X n z v)|}}) atTop (𝓝 0) := by
  let a := min (η/3) (1/2)
  have ap : 0<a := lt_min (by positivity) (by norm_num)
  have a1 : a<1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨K,hK,hU,ne,tail⟩ := exists_compact_uniformContinuous L Y my tight uc ap a1
  obtain ⟨δ,e,ρ,dp,ep,rp,h⟩ := GridRoot.compact Q K hK ne hU he
  let d := min δ 1
  have hd : 0<d := lt_min dp zero_lt_one
  have h1 : d≤1 := min_le_right _ _
  let f := NearCompact.cutoff K hd h1
  have upper := (NearCompact.outside K hd h1 L Y my hK.isClosed).trans (mul_le_mul_of_nonneg_left tail hd.le)
  have bound w : |f w|≤1 := by
    rw [abs_of_nonneg (NearCompact.bounds K hd h1 w).1]
    exact (NearCompact.bounds K hd h1 w).2.trans h1
  have lim := (integration e ρ ep rp).add (law (d*a) (mul_pos hd ap)); rw [add_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ ↦ zero_le)
  intro n
  apply (measure_mono ?_).trans (measure_union_le _ _)
  intro z hz
  by_cases good : goodEvent Q e ρ (grid n z)
  · right; refine ⟨f,NearCompact.lip K hd h1,bound,?_⟩
    have inc : {v | ε < |GridRoot.stat (grid n z) (X n z v)-GridRoot.stat Q (X n z v)|} ⊆
        {v | d≤Metric.infDist (X n z v) K} := fun v hv ↦ by
      change d ≤ Metric.infDist (X n z v) K
      by_contra! near
      exact (not_lt_of_ge (h _ good _ (near.trans_le (min_le_left _ _)))) hv
    have lo := (ENNReal.ofReal_lt_iff_lt_toReal hη.le (measure_ne_top _ _)).mp hz
    have u := (NearCompact.far_integral K hd h1 (ν n) (X n z) (mx n z))
    have gt := lt_of_lt_of_le lo (measureReal_mono inc)
    change (∫ v, f (Y v) ∂L) ≤ d*a at upper
    change d* _ ≤ ∫ v, f (X n z v) ∂ν n at u
    have a2 : 2*a≤η := by dsimp [a]; linarith [min_le_left (η/3) (1/2:ℝ)]
    have large := (mul_lt_mul_of_pos_left (a2.trans_lt gt) hd).trans_le u
    exact lt_of_lt_of_le (by linarith : d*a < (∫ v, f (X n z v) ∂ν n)-∫ v, f (Y v) ∂L) (le_abs_self _)
  · exact Or.inl good
end P0.GridRootReplacement
