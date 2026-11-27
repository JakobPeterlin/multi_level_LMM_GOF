import Paper0.RandomOrderingLimit

/-! Conditional law of the primary process given the fitting summaries.
The coupling is with Gaussian draws at the current fitted weights; it
requires neither diffuse weights nor convergence of the fitted orderings. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset Set
namespace P0.PrimaryOrderingLimit
open ResidualProcesses BoundedProcesses ContinuousPaths ProjectedLikelihood GeneralProjection
  RandomLMMKernels GaussianSubspaces ProjectedMoments PredictionMatrices RadialGeneral QuinticSmoothing
open SmoothFamily MixedOrderings ConditionalPaths TildeCalibration TildeRepresentation

theorem append_empty {n p : ℕ} (W : Matrix (Fin n) (Fin p) ℝ) :
    noiseProjection W (noFixed n)=residualMatrix W := by
  have e : Matrix.fromCols W (noFixed n)=W.submatrix id (Equiv.sumEmpty (Fin p) (Fin 0)) := by
    ext i j; cases j with
    | inl a => rfl
    | inr b => exact b.elim0
  rw [noiseProjection,e,RMarks.residualMatrix_reindex]

variable {Ω J : Type*} [MeasurableSpace Ω] [MetricSpace J] [Fintype J] [Nonempty J]
  [MeasurableSpace (BoundedPath (J × Time))] [BorelSpace (BoundedPath (J × Time))]
variable (D : Family Ω J)
noncomputable def residualRank (n : ℕ) (x : Ω) := noiseDimension (D.design n x) (noFixed (D.N n))
noncomputable def primary (n : ℕ) (x : Ω) (z : Fin (D.N n) → ℝ) :=
  OrderedGaussianBound.paths (D.weight n x) (D.bounds n x) (SphericalLeverage.marks (D.design n x) z)

theorem measurable_primary (n : ℕ) (x : Ω) : Measurable (primary D n x) :=
  (OrderedGaussianBound.paths _ _).continuous.measurable.comp
    ((continuous_const_smul _).measurable.comp (direction_measurable (D.design n x)))

theorem comparison (n : ℕ) (x : Ω) (hr : 0<residualRank D n x) :
    blDistance ((standardNormalLaw (Fin (D.N n))).map (primary D n x))
      ((standardNormalLaw (Fin (D.N n))).map (D.path n x)) ≤ Real.sqrt (24*Fintype.card J/(residualRank D n x:ℝ)) := by
  let u (j : J) (i : Fin (D.N n)) := if D.indicator j then D.order n x j i else D.scale n x j*D.order n x j i
  have h := OrderedGaussianBound.printed_bound (D.weight n x) (D.bounds n x) (D.design n x) hr u (by
    intro j t i l h
    cases hj : D.indicator j with
    | false =>
      simp only [u,hj,Bool.false_eq_true,ite_false] at h
      simp only [Family.weight,hj,Bool.false_eq_true,ite_false]
      exact base_antitone (add_le_add h le_rfl)
    | true =>
      simp only [u,hj,ite_true] at h
      simp only [Family.weight,hj,ite_true,threshold]
      split_ifs <;> norm_num <;> linarith)
  unfold primary Family.path residualRank SphericalLeverage.marks
  simpa only [append_empty] using h

theorem primary_limit (P : Measure Ω) [IsProbabilityMeasure P] (K : Target Ω J)
    (fit : RandomOrderingLimit.Conditions D P K)
    (r : ∀ M : ℕ, Tendsto (fun n ↦ P {x | residualRank D n x≤M}) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n x ↦ blDistance ((standardNormalLaw (Fin (D.N n))).map (primary D n x))
      (((limit K) x).map toBounded)) atTop (fun _ ↦ 0) := by
  have cg := (RandomOrderingLimit.gaussian D P K fit).2
  rw [tendstoInMeasure_iff_dist] at cg ⊢
  intro ε he
  have hlim : Tendsto (fun m : ℕ ↦ Real.sqrt (24*Fintype.card J/(m:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop : Tendsto
        (fun m : ℕ ↦ 24*Fintype.card J/(m:ℝ)) atTop (𝓝 0))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (half_pos he)))
  have small := (r M).add (cg (ε/2) (half_pos he)); rw [add_zero] at small
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small (fun _ ↦ zero_le)
  intro n
  apply (measure_mono ?_).trans (measure_union_le _ _)
  intro x hx
  by_cases h : residualRank D n x≤M
  · exact Or.inl h
  · right
    let G := standardNormalLaw (Fin (D.N n))
    have : IsProbabilityMeasure (G.map (primary D n x)) := (Measure.isProbabilityMeasure_map_iff (measurable_primary D n x).aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (G.map (D.path n x)) := (Measure.isProbabilityMeasure_map_iff (D.experiment.continuous n x).measurable.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (((limit K) x).map toBounded) := (Measure.isProbabilityMeasure_map_iff to_bounded_isometry.continuous.measurable.aemeasurable).mpr inferInstance
    have bound := (comparison D n x (by omega)).trans_lt (hM _ (by omega))
    have tri := blDistance_triangle (G.map (primary D n x)) (G.map (D.path n x)) (((limit K) x).map toBounded)
    change ε ≤ dist (blDistance (G.map (primary D n x)) _) 0 at hx
    change ε/2 ≤ dist (blDistance (G.map (D.path n x)) _) 0
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (blDistance_nonneg ..)] at hx ⊢
    change blDistance (G.map (primary D n x)) (G.map (D.path n x))<ε/2 at bound
    linarith

end P0.PrimaryOrderingLimit
