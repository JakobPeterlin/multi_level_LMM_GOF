import Paper0.ExactRotationRanks

/-! **Rotation-test calibration for the actual data, conditional on the fitting summaries.**

`P0.ExactRotationRanks.rank_bounds` gives the finite-sample rank bounds for a fixed statistic map
under `B + 1` iid uniform directions; `P0.ExactRotationRanks.ensemble` gives the joint law of the
summaries `Q = (Πy, ‖R y‖²)` and the primary and rotation directions as `law(Q) ⊗ unif^{B+1}`.
Combined here: the statistic map may depend measurably on the summary (fitted orderings, scales,
weights), the primary row is computed from the actual marks `R y` and each rotation row from the
same residual radius times the direction of an independent Gaussian draw, and the bounds hold
conditionally on `𝓗` in integrated form: for every `𝓗`-event `{Q ∈ A}`. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal
namespace P0.AssembledLawRotation
open ResidualProcesses ProjectedLikelihood LikelihoodSummaries GaussianSubspaces RandomLMMKernels
  PredictionMatrices TildeRepresentation TildeCalibration DataDrivenRanks FiniteRankCalibration
  ExactRotationRanks

variable {N k : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The residual radius times the direction of `R y` is `R y`. -/
theorem radius_direction (W : Matrix (Fin N) (Fin k) ℝ) (y : Fin N → ℝ) :
    Real.sqrt (summary W (noFixed N) y).2 • direction W y = noiseProjection W (noFixed N) *ᵥ y := by
  change Real.sqrt (sqNorm (noiseProjection W (noFixed N) *ᵥ y)) • direction W y = _
  rw [direction, smul_smul]
  by_cases h : sqNorm (noiseProjection W (noFixed N) *ᵥ y) = 0
  · rw [(sqNorm_eq_zero_iff _).mp h, smul_zero]
  · have hs : Real.sqrt (sqNorm (noiseProjection W (noFixed N) *ᵥ y)) ≠ 0 :=
      (Real.sqrt_pos.mpr (lt_of_le_of_ne (sqNorm_nonneg _) (Ne.symm h))).ne'
    rw [mul_inv_cancel₀ hs, one_smul]

/-- **Rotation-test calibration given `𝓗` (theory.tex, Section `sec:exact-link`; the rotation
test of `prop:gaussian-O-main` with radial factor one).**  Model `y = W b + σ ε`, `ε ~ N(0, I)`
independent of `b` (arbitrary law), `r ≥ 1`.  The statistic table has rows
`stat (Q) (marks)`, with `stat` jointly measurable in the summary and the marks.  Row `0` uses the
actual marks `R y` (`marks z 0 = R y`), row `b ≥ 1` uses `‖R y‖ U_b` with `U_b` the direction of
an independent Gaussian draw `ξ_b`.  For every measurable set `A` of summary values:
`(B+1) P(Q ∈ A, rank_0 ≤ k₀) ≤ k₀ P(Q ∈ A)`, and, if the marginal statistic laws under the
uniform direction have no atoms for almost every summary value,
`(k₀+1) P(Q ∈ A) ≤ (B+1) P(Q ∈ A, rank_0 ≤ k₀) + J P(Q ∈ A)`.
Combines `ExactRotationRanks.ensemble` and `ExactRotationRanks.rank_bounds`. -/
theorem calibration {J : Type*} [Fintype J] [Nonempty J] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Matrix (Fin N) (Fin k) ℝ) (hr : 0 < noiseDimension W (noFixed N)) (σ : ℝ) (hs : 0 < σ)
    (b : Ω → Fin k → ℝ) (e : Ω → Fin N → ℝ) (mb : Measurable b) (me : Measurable e)
    (law : HasLaw e (standardNormalLaw (Fin N)) P) (ind : IndepFun b e P)
    (stat : (Fin N → ℝ) × ℝ → (Fin N → ℝ) → J → ℝ)
    (ms : Measurable (fun p : ((Fin N → ℝ) × ℝ) × (Fin N → ℝ) ↦ stat p.1 p.2))
    (B k₀ : ℕ) (hk : k₀ ≤ B+1) (A : Set ((Fin N → ℝ) × ℝ)) (hA : MeasurableSet A) :
    let y := fun x ↦ W *ᵥ b x + σ • e x
    let q := fun x ↦ summary W (noFixed N) (y x)
    let marks := fun (z : Ω × (Fin B → Fin N → ℝ)) (i : Fin (B+1)) ↦ Real.sqrt (q z.1).2 •
      (Fin.cons (direction W (y z.1)) (fun j ↦ direction W (z.2 j)) : Fin (B+1) → Fin N → ℝ) i
    let low := {z : Ω × (Fin B → Fin N → ℝ) |
      q z.1 ∈ A ∧ rank (scaleScore (fun i ↦ stat (q z.1) (marks z i))) 0 ≤ k₀}
    let Pr := P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin N)))
    (∀ z, marks z 0 = noiseProjection W (noFixed N) *ᵥ y z.1) ∧
    (B+1 : ℝ≥0∞) * Pr low ≤ k₀ * P (q ⁻¹' A) ∧
    ((∀ᵐ v ∂(P.map q), ∀ j, NullSingletonClass ((sphereLaw W).map (fun u ↦ stat v (Real.sqrt v.2 • u) j))) →
      ((k₀:ℝ≥0∞)+1) * P (q ⁻¹' A) ≤ (B+1 : ℝ≥0∞) * Pr low + Fintype.card J * P (q ⁻¹' A)) := by
  intro y q marks low Pr
  have : Nonempty (Fin (noiseDimension W (noFixed N))) := ⟨⟨0,hr⟩⟩
  have my : Measurable y := by dsimp [y]; fun_prop
  have mq : Measurable q := (summary_measurable _ _).comp my
  let S := {p : ((Fin N → ℝ) × ℝ) × (Fin (B+1) → Fin N → ℝ) |
    p.1 ∈ A ∧ rank (scaleScore (fun i ↦ stat p.1 (Real.sqrt p.1.2 • p.2 i))) 0 ≤ k₀}
  have mrows : Measurable (fun p : ((Fin N → ℝ) × ℝ) × (Fin (B+1) → Fin N → ℝ) ↦
      fun i ↦ stat p.1 (Real.sqrt p.1.2 • p.2 i)) :=
    measurable_pi_iff.mpr (fun i ↦ ms.comp (measurable_fst.prodMk
      ((measurable_snd.comp measurable_fst).sqrt.smul ((measurable_pi_apply i).comp measurable_snd))))
  have mS : MeasurableSet S :=
    (measurable_fst hA).inter (measurableSet_le ((measurable_rank 0).comp
      (scale_score_measurable.comp mrows)) measurable_const)
  let G := fun z : Ω × (Fin B → Fin N → ℝ) ↦
    (q z.1, (Fin.cons (direction W (y z.1)) (fun j ↦ direction W (z.2 j)) : Fin (B+1) → Fin N → ℝ))
  have mG : Measurable G := by
    have hc := (cons_law (B:=B) (sphereLaw W)).measurable
    have h1 : Measurable (fun z : Ω × (Fin B → Fin N → ℝ) ↦ direction W (y z.1)) :=
      (direction_measurable W).comp (my.comp measurable_fst)
    have h2 : Measurable (fun z : Ω × (Fin B → Fin N → ℝ) ↦ fun j ↦ direction W (z.2 j)) :=
      measurable_pi_iff.mpr (fun j ↦ (direction_measurable W).comp
        ((measurable_pi_apply j).comp measurable_snd))
    exact (mq.comp measurable_fst).prodMk (hc.comp (h1.prodMk h2))
  have hlow : low = G ⁻¹' S := rfl
  let μ := P.map q
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff mq.aemeasurable).mpr inferInstance
  let πs := Measure.pi (fun _ : Fin (B+1) ↦ sphereLaw W)
  let E := fun v : (Fin N → ℝ) × ℝ ↦
    {z : Fin (B+1) → Fin N → ℝ | rank (scaleScore (fun i ↦ stat v (Real.sqrt v.2 • z i))) 0 ≤ k₀}
  have hPr : Pr low = ∫⁻ v in A, πs (E v) ∂μ := by
    rw [hlow, ← Measure.map_apply mG mS, ensemble P W hr σ hs b e mb me law ind B,
      Measure.prod_apply mS, ← lintegral_indicator hA]
    congr 1; funext v
    by_cases hv : v ∈ A
    · rw [Set.indicator_of_mem hv]
      have : Prod.mk v ⁻¹' S = E v := by
        ext z; simp only [S, E, Set.mem_preimage, Set.mem_ofPred_eq, hv, true_and]
      rw [this]
    · rw [Set.indicator_of_notMem hv]
      have : Prod.mk v ⁻¹' S = ∅ := by
        ext z; simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        exact fun h ↦ absurd h hv
      rw [this, measure_empty]
  have hA' : P (q ⁻¹' A) = μ A := (Measure.map_apply mq hA).symm
  have hmv (v : (Fin N → ℝ) × ℝ) : Measurable (stat v) :=
    ms.comp (measurable_const.prodMk measurable_id)
  have bounds (v : (Fin N → ℝ) × ℝ) := rank_bounds W hr (stat v) (hmv v) (Real.sqrt v.2) B k₀ hk
  have hB : (B+1 : ℝ≥0∞) ≠ ⊤ := by simp
  refine ⟨fun z ↦ radius_direction W (y z.1), ?_, fun atoms ↦ ?_⟩
  · rw [hPr, hA', ← lintegral_const_mul' _ _ hB, ← setLIntegral_const]
    exact lintegral_mono (fun v ↦ (bounds v).1)
  · rw [hPr, hA', ← lintegral_const_mul' _ _ hB, ← setLIntegral_const, ← setLIntegral_const,
      ← lintegral_add_right _ measurable_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_of_ae atoms] with v hv
    exact (bounds v).2 hv

end P0.AssembledLawRotation
