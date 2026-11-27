import Paper0.CorrectedSmoothMesh

/-! Smooth-path conclusion of Proposition 8 on the actual random fitted
orderings. The block energy condition is imposed only at finite lists of
thresholds. The size of the list may depend on the required accuracy. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset Set
open scoped ENNReal Matrix.Norms.L2Operator
namespace P0.CorrectedSmoothLimit
set_option maxHeartbeats 1000000
open ResidualProcesses BoundedProcesses ContinuousPaths RandomLMMKernels RadialGeneral
  GaussianSubspaces ProjectedLikelihood TildeCalibration TildeRepresentation SmoothFamily
  SmoothMeshBound UnitSmoothMoments CorrectedPartition CorrectedSmoothMesh CorrectedFiniteLimit
variable {Ω J : Type*} [MeasurableSpace Ω] [MetricSpace J] [Fintype J] [Nonempty J] [DecidableEq J]
  [MeasurableSpace (BoundedPath (J × Time))] [BorelSpace (BoundedPath (J × Time))]

omit [Nonempty J] [DecidableEq J] in
private theorem embedding_gap {S A D : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace D]
    (P : Measure A) [IsProbabilityMeasure P] (Q : Measure D) [IsProbabilityMeasure Q]
    (X : S → A → BoundedPath (J × Time)) (Y : S → D → BoundedPath (J × Time))
    (mx : Measurable (fun p : S × A ↦ X p.1 p.2)) (my : Measurable (fun p : S × D ↦ Y p.1 p.2))
    (hx : ∀ z a, X z a ∈ range (toBounded : C(J × Time,ℝ) → _))
    (hy : ∀ z b, Y z b ∈ range (toBounded : C(J × Time,ℝ) → _)) :
    Measurable fun z ↦ blDistance (P.map (X z)) (Q.map (Y z)) := by
  let a := TopologicalSpace.denseSeq C(J × Time,ℝ)
  have dense : range (toBounded : C(J × Time,ℝ) → _) ⊆ closure (range (toBounded ∘ a)) := by
    simpa only [← Set.range_comp] using
      (show Isometry (toBounded : C(J × Time,ℝ) → _) from to_bounded_isometry).continuous.range_subset_closure_image_dense
        (TopologicalSpace.denseRange_denseSeq C(J × Time,ℝ))
  exact ConditionalLawDistance.measurable_distance (Kernel.const S P) (Kernel.const S Q)
    X Y (fun z ↦ mx.comp (measurable_const.prodMk measurable_id)) (fun z ↦ my.comp (measurable_const.prodMk measurable_id))
    (fun _ ↦ toBounded ∘ a) (fun z y ↦ dense (hx z y)) (fun z y ↦ dense (hy z y))
    (fun i ↦ (continuous_id.dist (continuous_const (y:=toBounded (a i)))).measurable.comp mx)
    (fun i ↦ (continuous_id.dist (continuous_const (y:=toBounded (a i)))).measurable.comp my)

theorem measurable_gap {N k m : ℕ} {I : Fin m → Type} [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
    (ids : (Σ u,I u) ≃ Fin N) (W : Matrix (Fin N) (Fin k) ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : Ω → J → Fin N → ℝ) (l : Ω → J → ℝ)
    (mv : Measurable v) (ml : Measurable l) :
    Measurable (fun z : Ω × (Fin N → ℝ) ↦ distance ids W μ (v z.1) (l z.1) z.2) := by
  let X (z : Ω × (Fin N → ℝ)) (s : Fin m → ℝ) := path (v z.1) (l z.1) (multiplierMarks ids W z.2 s)
  let Y (z : Ω × (Fin N → ℝ)) (g : Fin N → ℝ) := path (v z.1) (l z.1) (ProjectedScore.marks W g)
  have md := direction_measurable W
  have ma := (matrix ids W).mulVecLin.toContinuousLinearMap.continuous.measurable
  have mr := (noiseProjection W (noFixed N)).mulVecLin.toContinuousLinearMap.continuous.measurable
  have mx : Measurable (fun t : (Ω × (Fin N → ℝ)) × (Fin m → ℝ) ↦ X t.1 t.2) := by
    apply measurable_path _ _ _ _ (mv.comp (measurable_fst.comp measurable_fst)) (ml.comp (measurable_fst.comp measurable_fst))
    unfold multiplierMarks
    refine (mr.comp ?_).const_smul (Real.sqrt N)⁻¹
    apply Measurable.of_eval; intro i
    apply Measurable.mul
    · exact (measurable_pi_apply i).comp <| ma.comp <|
        ((md.const_smul (Real.sqrt (noiseDimension W (noFixed N):ℝ))).comp (measurable_snd.comp measurable_fst))
    · exact (measurable_pi_apply _).comp measurable_snd
  have my : Measurable (fun t : (Ω × (Fin N → ℝ)) × (Fin N → ℝ) ↦ Y t.1 t.2) := by
    apply measurable_path _ _ _ _ (mv.comp (measurable_fst.comp measurable_fst)) (ml.comp (measurable_fst.comp measurable_fst))
    exact (((GeneralProjection.residualMatrix W).mulVecLin.toContinuousLinearMap.continuous.measurable).comp measurable_snd).const_smul (Real.sqrt N)⁻¹
  exact embedding_gap _ _ X Y mx my (fun _ _ ↦ ⟨_,rfl⟩) (fun _ _ ↦ ⟨_,rfl⟩)

theorem converges (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (mean : ∫ x,x ∂μ=0) (second : ∫ x,x^2 ∂μ=1)
    (N k m : ℕ → ℕ) (I : (n : ℕ) → Fin (m n) → Type)
    [∀ n u,Fintype (I n u)] [∀ n u,DecidableEq (I n u)]
    (ids : ∀ n, (Σ u,I n u) ≃ Fin (N n)) (W : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (v : (n : ℕ) → Ω → J → Fin (N n) → ℝ) (l : ℕ → Ω → J → ℝ)
    (mv : ∀ n, Measurable (v n)) (ml : ∀ n, Measurable (l n)) {L : ℝ} (hL : 0≤L)
    (scales : Tendsto (fun n ↦ P {x | ∃ j, L < |l n x j|}) atTop (𝓝 0))
    (rank : ∀ᶠ n in atTop, 0<noiseDimension (W n) (noFixed (N n)))
    (finite : ∀ S : Finset Time, ∃ b : ℕ → Ω → ℝ, (∀ n x, 0≤b n x) ∧
      (∀ n x (t : J × S) u, ∑ i ∈ univ.filter (fun i ↦ unit (ids n) i=u),
        ((noiseProjection (W n) (noFixed (N n)) *ᵥ atGrid (v n x) (l n x) Subtype.val t) i)^2 ≤ b n x) ∧
      ∀ η>0, Tendsto (fun n ↦ P {x | η < ‖matrix (ids n) (W n)*noiseProjection (W n) (noFixed (N n))*matrix (ids n) (W n)‖^2*(b n x/(N n))}) atTop (𝓝 0)) :
    ∀ ε>0, Tendsto (fun n ↦ (P.prod (standardNormalLaw (Fin (N n))))
      {z | ε≤distance (ids n) (W n) μ (v n z.1) (l n z.1) z.2}) atTop (𝓝 0) := by
  classical
  intro ε he
  let E n := {z : Ω × (Fin (N n) → ℝ) | ε≤distance (ids n) (W n) μ (v n z.1) (l n z.1) z.2}
  apply MinimumRankConsistency.unconditional P _ E (fun n ↦ measurableSet_le measurable_const (measurable_gap _ _ _ _ _ (mv n) (ml n)))
  intro η hp
  let C := (Fintype.card J:ℝ)*(30*L+2*(360*L*L))
  have cp : 0≤C := by unfold C; positivity
  let a := min (ε/4) ((η/2)*(ε/4))
  have ap : 0<a := lt_min (by positivity) (by positivity)
  let δ := a/(C+1)
  have dp : 0<δ := div_pos ap (by positivity)
  have cost : δ*C≤a := by
    apply (mul_le_mul_of_nonneg_left (show C≤C+1 by linarith) dp.le).trans_eq
    exact div_mul_cancel₀ _ (by positivity : C+1≠0)
  obtain ⟨S,net⟩ := compact_image_finite_net (fun t : Time ↦ t) dp
  choose pt mem near using net
  let idx (t : Time) : S := ⟨pt t,mem t⟩
  have cover (t : Time) : |t.val-((idx t).val).val|≤δ := near t
  obtain ⟨b,positive,units,rate⟩ := finite S
  obtain ⟨M,hM,comp⟩ := CorrectedFiniteLaw.finite (J:=J × S) μ mean second (half_pos he)
  have lim := scales.add (rate ((η/2)/M) (div_pos (half_pos hp) hM))
  rw [add_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim (Eventually.of_forall fun _ ↦ zero_le)
  filter_upwards [rank] with n hn
  apply (measure_mono ?_).trans (measure_union_le _ _)
  intro x hx
  by_contra bad
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_exists,not_lt] at bad
  let w := atGrid (v n x) (l n x) (Subtype.val : S → Time)
  have hw (t : J × S) i : |w t i|≤1 := norms _ _ (t.1,t.2.val) i
  have f := comp (ids n) (W n) (normalize w) (b n x/(N n)) hn (div_nonneg (positive n x) (Nat.cast_nonneg _))
    (energy w hw) (unit_energy _ _ _ (units n x))
  have h := tail (ids n) (W n) μ mean second hn (v n x) (l n x) bad.1 Subtype.val idx dp.le cover he (cost.trans (min_le_left _ _))
  have half₁ := (le_div_iff₀ hM).mp bad.2
  have half₂ : δ*C/(ε/4)≤η/2 := (div_le_iff₀ (by positivity)).mpr (cost.trans (min_le_right _ _))
  have lo := (ENNReal.ofReal_lt_iff_lt_toReal hp.le (measure_ne_top _ _)).mp hx
  apply (not_lt_of_ge (h.trans _)) lo
  apply (add_le_add f half₂).trans
  rw [mul_comm M]; linarith
end P0.CorrectedSmoothLimit
