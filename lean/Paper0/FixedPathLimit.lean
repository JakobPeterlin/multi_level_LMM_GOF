import Paper0.OracleExperiments

/-! Fixed-prediction paths on a compact interval. A single fit and a
single multiplier vector serve the whole finite family of scales. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped ENNReal BoundedContinuousFunction
namespace P0.FixedPathLimit
open ResidualProcesses StochasticBounds RadialGeneral QuinticSmoothing
open SmoothFamily OracleExperiments OraclePath ProjectedScore ScoreEnvelope FittedQuintic
variable {J H Ω Δ : Type*} [MetricSpace J] [Fintype J] [Nonempty J] [Fintype H]
  [MeasurableSpace Ω] [MeasurableSpace Δ] {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
  {Q : ℕ → Measure Δ} [∀ n, IsProbabilityMeasure (Q n)]
  {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
variable (D : Design J κ)

/-- Affine representation of the fitted change includes scale changes and
the threshold-dependent intercept in the argument of the quintic. -/
structure Fit (P : ℕ → Measure Ω) (D : Design J κ) (H : Type*) [Fintype H] where
  offset : (n : ℕ) → Ω → J → Fin n → ℝ
  slope : ℕ → Ω → J → ℝ
  rows : (n : ℕ) → Fin n → H → ℝ
  size : ∃ B ≥ 0, ∀ n i h, |rows n i h| ≤ B
  coeff : ℕ → Ω → J → ℝ → H → ℝ
  identity : ∀ n x j t i, offset n x j i + slope n x j*t =
    (D.offset n j i+D.slope n j*t) + shift (rows n) (coeff n x j t) i
  rate : ∀ j d, 0 < d → Tendsto (fun n ↦ P n {x | ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ h,
    d/(n:ℝ)^(1/6:ℝ) < |coeff n x j t h|}) atTop (𝓝 0)

variable {D} (F : Fit P D H)
noncomputable def fitted {Ψ : Type*} [MeasurableSpace Ψ] {μ : ℕ → Measure Ψ}
    (s : Sample μ) (n : ℕ) (x : Ω) (ω : Ψ) : C(J × Time,ℝ) :=
  coordinate (marks (D.matrix n) (s.error n ω)) (F.offset n x) (F.slope n x)

private theorem event_eq {Ψ : Type*} [MeasurableSpace Ψ] {μ : ℕ → Measure Ψ}
    (s : Sample μ) (n : ℕ) (x : Ψ → Ω) {ε : ℝ} (hε : 0≤ε) :
    {ω | ε < dist (fitted F s n (x ω) ω) (oracle D s n ω)} =
    ⋃ j : J, {ω | ∃ t ∈ Set.Icc (0:ℝ) 1, ε <
      |score (marks (D.matrix n) (s.error n ω)) (fun i ↦ base
        ((D.offset n j i+D.slope n j*t)+shift (F.rows n) (F.coeff n (x ω) j t) i)) -
      score (marks (D.matrix n) (s.error n ω)) (fun i ↦ base (D.offset n j i+D.slope n j*t))|} := by
  ext ω
  simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
  rw [← ContinuousPaths.to_bounded_isometry.dist_eq,BoundedProcesses.path_dist_gt_iff _ _ hε]
  constructor
  · rintro ⟨⟨j,t⟩,h⟩
    refine ⟨j,t,t.property,?_⟩
    change ε < |score _ (fun i ↦ base (F.offset n (x ω) j i+F.slope n (x ω) j*t.val))-score _ (fun i ↦ base (D.offset n j i+D.slope n j*t.val))| at h
    simpa only [F.identity] using h
  · rintro ⟨j,t,ht,h⟩
    refine ⟨(j,⟨t,ht⟩),?_⟩
    change ε < |score _ (fun i ↦ base (F.offset n (x ω) j i+F.slope n (x ω) j*t))-score _ (fun i ↦ base (D.offset n j i+D.slope n j*t))|
    simpa only [F.identity] using h

private theorem input_bound {L : ℝ} (hl : ∀ n j, |D.slope n j| ≤ L) (j : J)
    (n : ℕ) (s t : ℝ) (i : Fin n) :
    |(D.offset n j i+D.slope n j*s)-(D.offset n j i+D.slope n j*t)| ≤ L*|s-t| := by
  rw [add_sub_add_left_eq_sub,←mul_sub,abs_mul]; gcongr; exact hl n j

theorem replacement (s : Sample P) :
    Small P (fun n ω ↦ fitted F s n ω ω - oracle D s n ω) := by
  intro ε he
  obtain ⟨L,hL,hl⟩ := D.bounded
  obtain ⟨B,hB,hb⟩ := F.size
  have hj j := FittedOrderLimit.replacement P D.matrix s.error s.lp s.iso
    (fun n t i ↦ D.offset n j i+D.slope n j*t) F.rows (fun n ω ↦ F.coeff n ω j)
    hL hB (input_bound hl j) hb (F.rate j) he
  have hsum := tendsto_finsetSum univ (fun j _ ↦ hj j)
  rw [sum_const_zero] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
  intro n
  simp_rw [← dist_eq_norm]
  change P n {ω | ε < dist (fitted F s n (id ω) ω) (oracle D s n ω)} ≤ _
  rw [event_eq F s n id he.le]
  exact measure_iUnion_fintype_le _ _

theorem conditional_replacement (s : Sample Q) {ε η : ℝ} (he : 0<ε) (ha : 0<η) :
    Tendsto (fun n ↦ P n {x | η < (Q n).real {ω | ε <
      dist (fitted F s n x ω) (oracle D s n ω)}}) atTop (𝓝 0) := by
  obtain ⟨L,hL,hl⟩ := D.bounded
  obtain ⟨B,hB,hb⟩ := F.size
  simp_rw [event_eq F s _ (fun _ ↦ _) he.le]
  apply ConditionalFiniteUnion.conditional_union P (fun _ ↦ Δ) (fun n _ ↦ Q n) _ _ η ha
  intro j a h
  have hh := ConditionalFit.smooth P Q D.matrix s.error s.lp s.iso
    (fun n t i ↦ D.offset n j i+D.slope n j*t) F.rows (fun n x ↦ F.coeff n x j)
    hL hB (input_bound hl j) hb (F.rate j) he h
  apply hh.congr; intro n; congr 1; ext x
  exact ENNReal.ofReal_lt_iff_lt_toReal h.le (measure_ne_top _ _)

/-- The fitted conditional multiplier path law converges to the law of
the primary Gaussian candidate in bounded-Lipschitz distance. -/
theorem reference (s : Sample Q) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (iid : ∀ n i, (Q n).map (fun ω ↦ s.error n ω i)=μ)
    (q : ℕ → J × Time) (hq : DenseRange q) (C : Candidate D q) {η : ℝ} (ha : 0<η) :
    Tendsto (fun n ↦ P n {x | η < blDistance ((Q n).map (fitted F s n x))
      (C.law.map C.path)}) atTop (𝓝 0) := by
  have lim := same_limit D s (s.common μ iid) q hq C
  have bl := ProfileMultiplier.bl_tendsto_of_weak _ _ lim.tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (conditional_replacement F s (ε:=η/4) (η:=η/8) (by positivity) (by positivity))
    (Eventually.of_forall fun _ ↦ zero_le)
  filter_upwards [bl.eventually (gt_mem_nhds (by linarith : 0 < η/4))] with n hn
  have ho := measurable_oracle D s n
  apply measure_mono; intro x hx; by_contra! hbad
  have hf : Measurable (fitted F s n x) :=
    measurable_coordinate D.matrix s.error s.measurable (fun n ↦ F.offset n x) (fun n ↦ F.slope n x) n
  let : IsProbabilityMeasure ((Q n).map (fitted F s n x)) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure ((Q n).map (oracle D s n)) := (Measure.isProbabilityMeasure_map_iff ho.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (C.law.map C.path) := (Measure.isProbabilityMeasure_map_iff C.measurable.aemeasurable).mpr inferInstance
  have bound := blDistance_le_of_coupling (Q n) _ _ hf ho (η/4) (by positivity)
  have tri := blDistance_triangle ((Q n).map (fitted F s n x)) ((Q n).map (oracle D s n)) (C.law.map C.path)
  change blDistance ((Q n).map (oracle D s n)) (C.law.map C.path) < η/4 at hn
  simp only [Set.mem_ofPred_eq,not_lt] at hx hbad
  linarith

/-- Joint oracle/fitted weak convergence on the actual continuous path space.
The studentising factor is calculated from the projected observations. -/
theorem primary (s : Sample P) (M : ℝ)
    (hi : ∀ n i, Integrable (fun ω ↦ (s.error n ω i)^4) (P n))
    (h4 : ∀ n i, ∫ ω, (s.error n ω i)^4 ∂P n ≤ M)
    (rank : Tendsto (fun n ↦ (GeneralProjection.residualMatrix (D.matrix n)).trace) atTop atTop)
    (q : ℕ → J × Time) (hq : DenseRange q) (C : Candidate D q) :
    let a n (ω : Ω) := (Real.sqrt (StudentisedPath.residualEnergy (D.matrix n) (s.error n ω)))⁻¹
    Small P (fun n ω ↦ a n ω • fitted F s n ω ω - oracle D s n ω) ∧
      ∀ f : C(J × Time,ℝ) × C(J × Time,ℝ) →ᵇ ℝ, Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean
        (P n) (fun ω ↦ (oracle D s n ω,a n ω • fitted F s n ω ω)) f)
        atTop (𝓝 (∫ ω, f (C.path ω,C.path ω) ∂C.law)) := by
  exact StudentisedPath.joint P C.law _ _ _ C.path (measurable_oracle D s) C.measurable
    (same_limit D s (s.heterogeneous M hi h4) q hq C) (replacement F s)
    (StudentisedPath.inverse_scale P D.matrix s.error s.measurable s.independent hi s.mean s.second M h4 rank)

/-- Theorem 2 for the fitted processes and secondary processes from fresh draws.
The compact interval is parametrised by [0,1]. The common Gaussian law is
constructed from the observations and works for every eligible law of the draws. -/
theorem fixed_prediction_limit (s : Sample P) (M : ℝ)
    (hi : ∀ n i, Integrable (fun ω ↦ (s.error n ω i)^4) (P n))
    (h4 : ∀ n i, ∫ ω, (s.error n ω i)^4 ∂P n ≤ M)
    (rank : Tendsto (fun n ↦ (GeneralProjection.residualMatrix (D.matrix n)).trace) atTop atTop) :
    ∃ (q : ℕ → J × Time) (C : Candidate D q), DenseRange q ∧
      (∀ (k : ℕ) (t : Fin k → J × Time),
        C.law.map (fun ω i ↦ C.path ω (t i)) =
          FiniteGaussianLaws.centeredLaw (fun i j ↦ D.kernel (t i) (t j))) ∧
      (let a n (ω : Ω) := (Real.sqrt (StudentisedPath.residualEnergy (D.matrix n) (s.error n ω)))⁻¹
       Small P (fun n ω ↦ a n ω • fitted F s n ω ω - oracle D s n ω) ∧
       ∀ f : C(J × Time,ℝ) × C(J × Time,ℝ) →ᵇ ℝ, Tendsto (fun n ↦
         OuterWeakConvergence.boundedUpperMean (P n) (fun ω ↦ (oracle D s n ω,a n ω • fitted F s n ω ω)) f)
         atTop (𝓝 (∫ ω, f (C.path ω,C.path ω) ∂C.law))) ∧
      ∀ (fresh : Sample Q) (μ : Measure ℝ) [IsProbabilityMeasure μ],
        (∀ n i, (Q n).map (fun ω ↦ fresh.error n ω i)=μ) → ∀ η>0,
          Tendsto (fun n ↦ P n {x | η < blDistance ((Q n).map (fitted F fresh n x))
            (C.law.map C.path)}) atTop (𝓝 0) := by
  obtain ⟨q,hq⟩ := TopologicalSpace.exists_dense_seq (J × Time)
  obtain ⟨C⟩ := exists_candidate D s (s.heterogeneous M hi h4) q hq
  exact ⟨q,C,hq,fun _ t ↦ all_finite D s (s.heterogeneous M hi h4) q hq C t,
    primary F s M hi h4 rank q hq C, fun fresh μ _ iid _ hη ↦ reference F fresh μ iid q hq C hη⟩

end P0.FixedPathLimit
