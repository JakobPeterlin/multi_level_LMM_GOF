import Paper0.CorrectedFiniteLaw

/-! **Proposition `prop:gauss-unit`** (sections/theory.tex), the clause
"given `𝓗`, the covariance of their secondary process is unbiased for the
kernel of Gaussian draws", for the data model.

`P0.CorrectedFiniteLaw.mean` proves the identity for a fixed list of weight
vectors, as an expectation over a standard Gaussian vector whose direction
gives the marks.  Here the data follow the Gaussian error null
`y = W b + σ ε` (`ε ∼ N(0, I)` independent of the coefficients `b`, of
arbitrary law), the marks are the primary marks `R y/σ̃ = √r U_0`
(`SphericalLeverage.marks W y`), and the weight vectors `w_j(Q)` are measurable
functions of the fitting summary `Q = (Πy, ‖Ry‖²)` with entries in `[-1, 1]`.
With unit-variance multipliers, the covariance given the data of the secondary
process of the corrected unit multipliers between columns `i` and `j` is
`∑_U s_{U,i} s_{U,j}`, with `s = CorrectedFiniteLaw.score`; the kernel of
Gaussian draws is `(R w_i)ᵀ (R w_j) = CorrectedFiniteLaw.gram`.  The theorem
states that the conditional expectation of the former given `𝓗 = σ(Q)` is the
latter. -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset
open scoped ENNReal

namespace P0.AssembledUnbiased

open ResidualProcesses RandomLMMKernels ProjectedLikelihood GaussianSubspaces PredictionMatrices
  TildeCalibration TildeRepresentation SphericalLeverage CorrectedKernel CorrectedPartition
  CorrectedFiniteLaw

variable {N k m : ℕ} {I : Fin m → Type*} [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
    {J : Type*} [Fintype J] [DecidableEq J]

/-- **Proposition `prop:gauss-unit`, unbiasedness given `𝓗`, for the data.**
Under the Gaussian error null `y = W b + σ ε`, with weight vectors `w_j(Q)`
that are measurable functions of the fitting summary `Q` and have entries in
`[-1, 1]`, the conditional expectation given `𝓗 = σ(Q)` of the covariance
`∑_U s_{U,i} s_{U,j}` of the secondary process of the corrected unit
multipliers, computed from the actual primary marks, is the kernel
`(R w_i)ᵀ (R w_j)` of Gaussian draws.

Combines `P0.CorrectedFiniteLaw.mean` (the identity under a Gaussian
direction) with `P0.TildeRepresentation.primary_direction_law` (the direction
of `R y` is independent of `Q`, with the sphere law) and `direction_law`. -/
theorem unbiased {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ids : (Σ u,I u) ≃ Fin N) (W : Matrix (Fin N) (Fin k) ℝ)
    (hR : 0 < noiseDimension W (noFixed N)) (σ : ℝ) (hσ : 0 < σ)
    (b : Ω → Fin k → ℝ) (ε : Ω → Fin N → ℝ) (mb : Measurable b) (mε : Measurable ε)
    (law : HasLaw ε (standardNormalLaw (Fin N)) P) (ind : IndepFun b ε P)
    (w : (Fin N → ℝ) × ℝ → J → Fin N → ℝ) (mw : Measurable w)
    (hw : ∀ q j i, |w q j i| ≤ 1) (i j : J) :
    let y := fun ω ↦ W *ᵥ b ω+σ • ε ω
    let Q := fun ω ↦ LikelihoodSummaries.summary W (noFixed N) (y ω)
    P[fun ω ↦ ∑ u, score ids W (w (Q ω)) (y ω) u i * score ids W (w (Q ω)) (y ω) u j |
        MeasurableSpace.comap Q inferInstance] =ᵐ[P]
      fun ω ↦ gram W (w (Q ω)) i j := by
  intro y Q
  have : Nonempty (Fin (noiseDimension W (noFixed N))) := ⟨⟨0,hR⟩⟩
  have my : Measurable y := by dsimp only [y]; fun_prop
  have mQ : Measurable Q := (LikelihoodSummaries.summary_measurable _ _).comp my
  have mU : Measurable (fun ω ↦ direction W (y ω)) := (direction_measurable W).comp my
  let s := Real.sqrt (noiseDimension W (noFixed N) : ℝ)
  -- the covariance as a continuous function of the weight vectors and the direction
  let g : (J → Fin N → ℝ) × (Fin N → ℝ) → ℝ := fun p ↦
    ∑ u, contribution (unit ids) (noiseProjection W (noFixed N) *ᵥ p.1 i)
        (matrix ids W *ᵥ (s • p.2)) u *
      contribution (unit ids) (noiseProjection W (noFixed N) *ᵥ p.1 j)
        (matrix ids W *ᵥ (s • p.2)) u
  have hg : Continuous g := by
    dsimp only [g]
    unfold contribution mulVec dotProduct
    fun_prop
  let f : ((Fin N → ℝ) × ℝ) × (Fin N → ℝ) → ℝ := fun p ↦ g (w p.1, p.2)
  have mf : Measurable f := hg.measurable.comp ((mw.comp measurable_fst).prodMk measurable_snd)
  -- it is bounded along directions, because the weights and the directions are
  obtain ⟨C,hC⟩ := (((isCompact_closedBall (0 : J → Fin N → ℝ) 1).prod
    (isCompact_closedBall (0 : Fin N → ℝ) 1)).image hg).isBounded.exists_norm_le
  have hb : ∀ q z, ‖f (q, direction W z)‖ ≤ C := by
    intro q z
    refine hC _ ⟨(w q, direction W z), ⟨?_, ?_⟩, rfl⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j' ↦
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i' ↦ ?_))
      rw [Real.norm_eq_abs]
      exact hw q j' i'
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact TildeBL.direction_norm_le W z
  have hint : Integrable f (P.map (fun ω ↦ (Q ω, direction W (y ω)))) :=
    (integrable_map_measure mf.aestronglyMeasurable (mQ.prodMk mU).aemeasurable).mpr
      (Integrable.of_bound (mf.comp (mQ.prodMk mU)).aestronglyMeasurable C
        (ae_of_all _ (fun ω ↦ hb (Q ω) (y ω))))
  -- conditional expectation through the conditional law of the direction
  have h4 := condExp_prod_ae_eq_integral_condDistrib' (μ := P) (f := f) mQ mU.aemeasurable hint
  have hpd : P.map (fun ω ↦ (Q ω, direction W (y ω))) =
      P.map Q ⊗ₘ Kernel.const _ (sphereLaw W) := by
    rw [Measure.compProd_const]
    exact primary_direction_law P W hR σ hσ b ε mb mε law ind
  have h5 := condDistrib_ae_eq_of_measure_eq_compProd mQ.aemeasurable mU.aemeasurable hpd
  have h6 := ae_of_ae_map mQ.aemeasurable h5
  have h7 : ∀ q, ∫ u, f (q, u) ∂sphereLaw W = gram W (w q) i j := by
    intro q
    have hmq : Measurable (fun u ↦ f (q, u)) := mf.comp measurable_prodMk_left
    rw [← direction_law W hR, integral_map (direction_measurable W).aemeasurable
      hmq.aestronglyMeasurable]
    exact CorrectedFiniteLaw.mean ids W hR (w q) i j
  change P[fun ω ↦ f (Q ω, direction W (y ω)) | MeasurableSpace.comap Q inferInstance] =ᵐ[P] _
  refine h4.trans ?_
  filter_upwards [h6] with ω hω
  rw [hω, Kernel.const_apply]
  exact h7 (Q ω)

end P0.AssembledUnbiased
