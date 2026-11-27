import Paper0.AuditModel
import ResidualProcesses.EstimatedProcesses
import ResidualProcesses.SecondaryIndicator
import ResidualProcesses.CovarianceReplacement

/-! **Audit of assumed hypotheses (16 November 2026): the limit theorems.**

Every hypothesis of the formal counterparts of Theorems `thm:oracle`, `thm:estimated` and
`thm:secondary` holds at once in the instance of `Paper0.AuditModel` (one standard normal
observation, `σ = 1`, zero variance components, one threshold `I = Unit`, a constant conditioning
variable).  Each theorem below applies the audited theorem to the instance, so that Lean checks
that the hypotheses are exactly those of its statement, and records part of its conclusion.

* `oracle_instance`: `LMMGlobalOracle.original_global_indicator_limit` (the `O` process, indicator
  weights, condition (O3)), with a design without random-effect columns and the ordering `−1`
  below the threshold `0`.
* `estimated_instance`: `EstimatedProcesses.estimated_projected_indicator` (conditions (O2), (O3),
  (E1)–(E4)) with one random-effect column for the single observation (so that the projection
  `R` and the process vanish), no fixed effects (`p = 0`) and estimates equal to the true values.
* `secondary_instance`: `SecondaryIndicator.secondary_projected_indicator` (conditions (O2), (O3),
  the joint limit of (E2), (S0), (S1), (S3), (S4)) in the same instance, with the secondary
  quantities computed from the true parameters.  Its statement only records that the conclusion
  of the audited theorem was obtained (`∃ p : Prop, p` with the conclusion as witness); the content
  is the proof term, in which Lean checks every hypothesis.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology

namespace P0
namespace Audit

open ResidualProcesses LMMOracle LMMFiniteLaws LMMFiniteIndicators MixedGaussianConstruction
open GaussianMatrixTransforms RandomLMMKernels LMMGlobalOracle LMMIndicatorOracle

noncomputable instance : MeasurableSpace (BoundedProcesses.BoundedPath Unit) := borel _
instance : BorelSpace (BoundedProcesses.BoundedPath Unit) := ⟨rfl⟩

theorem totallyBounded_unit : TotallyBounded (Set.univ : Set Unit) :=
  Set.finite_univ.totallyBounded

/-- The design without random-effect columns. -/
noncomputable abbrev G0 : Matrix (Fin 1) (Fin 0) ℝ := 0

theorem predictor_zero {J : ℕ} (G : Matrix (Fin 1) (Fin J) ℝ) :
    predictor G 0 0 = 0 := by
  simp [predictor, contribution]

/-- **`thm:oracle`.** The hypotheses of `original_global_indicator_limit` hold at once for one
standard normal observation; the theorem gives a tight measurable limit. -/
theorem oracle_instance :
    ∃ (Q : Measure (ℕ → ℝ)) (Y : (ℕ → ℝ) → BoundedProcesses.BoundedPath Unit)
      (_ : IsProbabilityMeasure Q), Measurable Y ∧ IsTightMeasureSet {Q.map Y} := by
  have hU : ∀ ω : Ω1, (fun _ ↦ (-1 : ℝ)) + predictor G0 0 0 *ᵥ ω = fun _ ↦ (-1 : ℝ) := by
    intro ω; rw [predictor_zero]; simp
  obtain ⟨Q, Y, hQ, hY, htY, -⟩ := original_global_indicator_limit (Ω := Ω1) (I := Unit)
    (E := fun _ ↦ Unit) totallyBounded_unit (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 0) P1
    (fun _ _ ↦ ()) (fun _ z ↦ z) (fun _ ↦ measurable_const) (fun _ ↦ measurable_id)
    (fun _ _ ↦ G0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ fun _ ↦ -1)
    (fun _ ↦ measurable_const) (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)
    (fun _ ↦ measurable_const) (fun _ ↦ measurable_const) (fun _ ↦ model_hypothesis G0)
    (fun _ ↦ fixedKernel G0 (fun _ ↦ -1) (fun _ ↦ (0 : ℝ))) (fun _ _ ↦ measurable_const)
    (fun S ↦ Eventually.of_forall fun _ ↦ by
      rw [← kernel_eq]; exact weighted_covariance_posSemidef _ _)
    (fun _ _ ↦ 0)
    (fun S ↦ by
      intro ε hε
      have hk := kernel_eq G0 (fun _ ↦ (-1 : ℝ)) (fun _ : Unit ↦ (0 : ℝ)) S
      simp only [hU] at hk ⊢
      rw [hk]
      simp [not_le.mpr hε])
    (fun _ ↦ Eventually.of_forall fun _ s v ↦ by
      cases s; cases v; simp [canonicalMetric])
    (fun r hr ↦ by simp [not_lt.mpr hr.le])
  exact ⟨Q, Y, hQ, hY, htY⟩

/-- One random-effect column for the single observation: the projection annihilates the marks. -/
noncomputable abbrev G1 : Matrix (Fin 1) (Fin 1) ℝ := 1

theorem residual_G1 : GeneralProjection.residualMatrix G1 = 0 := by
  simpa using GeneralProjection.residual_matrix_annihilates G1

theorem oraclePath_zero {I : Type*} {n : ℕ} (t : I → ℝ) (u : Fin n → ℝ) :
    oraclePath t u 0 = 0 := by
  have h := CovarianceReplacement.oraclePath_norm_le t u 0
  simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero] at h
  exact norm_le_zero_iff.mp h

theorem tight_dirac {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [MeasurableSingletonClass α] (x : α) :
    IsTightMeasureSet {Measure.dirac x} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  refine ⟨{x}, isCompact_singleton, fun μ hμ ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hμ, Measure.dirac_apply' _ (measurableSet_singleton x).compl]
  simp

theorem tight_const {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [TopologicalSpace α]
    [MeasurableSingletonClass α] (P : Measure Ω) [IsProbabilityMeasure P] (x : α) :
    IsTightMeasureSet {P.map (fun _ ↦ x)} := by
  rw [Measure.map_const, measure_univ, one_smul]; exact tight_dirac x

theorem small_of_zero {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (P : ℕ → Measure Ω) (X : ℕ → Ω → E) (h : ∀ n ω, X n ω = 0) :
    StochasticBounds.Small P X := by
  intro ε hε
  simp [h, not_lt.mpr hε.le]

noncomputable instance : MeasurableSpace (Fin 0 → BoundedProcesses.BoundedPath Unit) := borel _
instance : BorelSpace (Fin 0 → BoundedProcesses.BoundedPath Unit) := ⟨rfl⟩

/-- **`thm:estimated`.** The hypotheses of `estimated_projected_indicator` hold at once (one
standard normal observation, one random-effect column, no fixed effects, true parameters used
as estimates); the theorem gives a tight measurable limit of the primary process. -/
theorem estimated_instance :
    ∃ Y : Ω1 → BoundedProcesses.BoundedPath Unit, Measurable Y ∧ IsTightMeasureSet {P1.map Y} := by
  have hU : ∀ ω : Ω1, (fun _ ↦ (1 : ℝ)) + predictor G1 0 0 *ᵥ ω = fun _ ↦ (1 : ℝ) := by
    intro ω; rw [predictor_zero]; simp
  have hZ : ∀ (c : ℝ) (v : Ω1), (c • GeneralProjection.residualMatrix G1) *ᵥ v = 0 := by
    intro c v; rw [residual_G1, smul_zero, zero_mulVec]
  obtain ⟨Y, hY, htY, -⟩ := EstimatedProcesses.estimated_projected_indicator (Ω := Ω1) (I := Unit)
    (E := fun _ ↦ Unit) (q := Fin 0) (Ω' := Ω1) totallyBounded_unit (fun _ ↦ (0 : ℝ))
    (fun _ ↦ 1) (fun _ ↦ 1) P1
    (fun _ _ ↦ ()) (fun _ z ↦ z) (fun _ ↦ measurable_const) (fun _ ↦ measurable_id)
    (fun _ _ ↦ G1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ fun _ ↦ 1)
    (fun _ ↦ measurable_const) (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)
    (fun _ ↦ measurable_const) (fun _ ↦ measurable_const) (fun _ ↦ model_hypothesis G1)
    (fun _ ↦ fixedKernel G1 (fun _ ↦ 1) (fun _ ↦ (0 : ℝ))) (fun _ _ ↦ measurable_const)
    (fun S ↦ Eventually.of_forall fun _ ↦ by
      rw [← kernel_eq]; exact weighted_covariance_posSemidef _ _)
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ measurable_const) (fun _ _ ↦ 0) (fun _ _ ↦ 1)
    (fun _ _ ↦ fun _ ↦ 1) (fun _ _ ↦ 0) (fun _ ↦ measurable_const) (fun _ ↦ 0) measurable_const
    (tight_const P1 _) P1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) measurable_const measurable_const
    measurable_const (tight_const P1 _) (tight_const P1 _)
    (fun S ↦ by
      intro ε hε
      have hk := kernel_eq G1 (fun _ ↦ (1 : ℝ)) (fun _ : Unit ↦ (0 : ℝ)) S
      simp only [hU] at hk ⊢
      rw [hk]
      simp [not_le.mpr hε])
    (fun _ ↦ Eventually.of_forall fun _ s v ↦ by
      cases s; cases v; simp [canonicalMetric])
    (fun r hr ↦ by simp [not_lt.mpr hr.le])
    (tendstoInDistribution_const measurable_const.aemeasurable)
    (small_of_zero _ _ fun _ _ ↦ Subsingleton.elim _ _)
    (small_of_zero _ _ fun _ _ ↦ Subsingleton.elim _ _)
    (fun S ↦ by
      convert tendstoInDistribution_const (l := atTop) (μ' := P1)
        (Z := fun _ : Ω1 ↦ ((fun s : S ↦ (0 : BoundedProcesses.BoundedPath Unit) s.val),
          (0 : Fin 0 → ℝ), (fun (s : S) (j : Fin 0) ↦ (0 : Fin 0 → BoundedProcesses.BoundedPath Unit) j s.val)))
        measurable_const.aemeasurable using 2
      beta_reduce
      simp only [hZ, oraclePath_zero]
      funext ω
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · funext j; exact Fin.elim0 j
      · funext s j; exact Fin.elim0 j)
    (small_of_zero _ _ fun _ _ ↦ by simp only [residual_G1]; simp [oraclePath_zero])
    (small_of_zero _ _ fun _ _ ↦ by simp only [residual_G1]; simp [oraclePath_zero])
  exact ⟨Y, hY, htY⟩

/-- Constant random variables with the same value converge in distribution, whatever the two
probability spaces. -/
theorem tendstoInDistribution_const_value {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q] (c : E) :
    TendstoInDistribution (fun (_ : ℕ) (_ : Ω) ↦ c) atTop (fun _ ↦ c) (fun _ ↦ P) Q where
  forall_aemeasurable := fun _ ↦ aemeasurable_const
  aemeasurable_limit := aemeasurable_const
  tendsto := by
    have h : (⟨P.map (fun _ ↦ c), inferInstance⟩ : ProbabilityMeasure E) =
        ⟨Q.map (fun _ ↦ c), inferInstance⟩ := by
      apply Subtype.ext
      simp only [Measure.map_const, measure_univ, one_smul]
    simp only [h]
    exact tendsto_const_nhds

/-- **`thm:secondary`.** The hypotheses of `secondary_projected_indicator` hold at once in the
instance of `estimated_instance`; the proof term applies the theorem. -/
theorem secondary_instance : ∃ p : Prop, p := by
  have hU : ∀ ω : Ω1, (fun _ ↦ (1 : ℝ)) + predictor G1 0 0 *ᵥ ω = fun _ ↦ (1 : ℝ) := by
    intro ω; rw [predictor_zero]; simp
  have hZ : ∀ (c : ℝ) (v : Ω1), (c • GeneralProjection.residualMatrix G1) *ᵥ v = 0 := by
    intro c v; rw [residual_G1, smul_zero, zero_mulVec]
  have h2 : ∀ a : ℝ, a + a - 2 * a = 0 := fun a ↦ by ring
  exact ⟨_, SecondaryIndicator.secondary_projected_indicator (Ω := Ω1) (I := Unit)
    (E := fun _ ↦ Unit) (q := Fin 0) (Eenv := Unit) (Ω' := Ω1) totallyBounded_unit
    (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1) P1
    (fun _ _ ↦ ()) (fun _ z ↦ z) (fun _ ↦ measurable_const) (fun _ ↦ measurable_id)
    (fun _ _ ↦ G1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ fun _ ↦ 1)
    (fun _ ↦ measurable_const) (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)
    (fun _ ↦ measurable_const) (fun _ ↦ measurable_const) (fun _ ↦ model_hypothesis G1)
    (fun _ ↦ fixedKernel G1 (fun _ ↦ 1) (fun _ ↦ (0 : ℝ))) (fun _ _ ↦ measurable_const)
    (fun S ↦ Eventually.of_forall fun _ ↦ by
      rw [← kernel_eq]; exact weighted_covariance_posSemidef _ _)
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ fun _ ↦ 1)
    (fun _ ↦ ()) measurable_const (Kernel.const Unit P1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    measurable_const measurable_const measurable_const (fun _ _ _ ↦ 0) (fun _ _ ↦ measurable_const)
    (fun _ _ ↦ 0)
    (fun S ↦ by
      intro ε hε
      have hk := kernel_eq G1 (fun _ ↦ (1 : ℝ)) (fun _ : Unit ↦ (0 : ℝ)) S
      simp only [hU] at hk ⊢
      rw [hk]
      simp [not_le.mpr hε])
    (fun _ ↦ Eventually.of_forall fun _ s v ↦ by
      cases s; cases v; simp [canonicalMetric])
    (fun r hr ↦ by simp [not_lt.mpr hr.le])
    (tight_const _ _)
    (fun S ↦ by
      convert tendstoInDistribution_const_value P1 ((P1.map fun _ ↦ ()) ⊗ₘ Kernel.const Unit P1)
        (fun _ : S ↦ (0 : ℝ)) using 2
      · beta_reduce
        funext ω s
        simp only [hZ, oraclePath_zero]
        rfl
      · rfl)
    (by simp [PosSemidef.zero])
    (fun η hη ↦ ⟨0, by simp⟩)
    (fun ε η hε hη ↦ by
      have : ∀ x : Fin 0 → ℝ, ‖x‖ = 0 := fun x ↦ by rw [Subsingleton.elim x 0, norm_zero]
      simp [this, not_lt.mpr hε.le])
    (fun S ε hε ↦ by
      have hl : ∀ (v : Matrix (Fin 1) (Fin 1) ℝ) (ξ : Fin 1 → ℝ),
          SecondaryProcesses.leadingMarks (GeneralProjection.residualMatrix G1) v ξ = 0 := by
        intro v ξ; simp [SecondaryProcesses.leadingMarks, residual_G1]
      simp only [hl, oraclePath_zero]
      simp [Kernel.const_apply, integral_const, not_lt.mpr hε.le])
    (small_of_zero _ _ fun _ _ ↦ Subsingleton.elim _ _)
    (Eventually.of_forall fun _ j ↦ Fin.elim0 j)
    (fun _ ↦ Eventually.of_forall fun _ s v ↦ by
      cases s; cases v; simp [SecondaryProcesses.secondarySemimetricSq, h2])
    (fun r hr ↦ by simp [not_lt.mpr hr.le])
    1 one_pos⟩

end Audit
end P0
