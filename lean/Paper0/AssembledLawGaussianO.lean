import Paper0.AssembledLawPaths

/-! **Proposition `prop:gaussian-O-main` (ii) (theory.tex) and supplement `prop:gaussian-O` (ii)
given the fitting summaries.**

`P0.OrderedGaussianBound.printed_bound` bounds the BL distance between the law of the path built
from the exact marks `√r U` and that built from Gaussian marks `R z`, for fixed weights.  In the
model the weights are functions of the summary `Q = (Πy, ‖R y‖²)`.  Composed here with
`P0.TildeRepresentation.primary_direction_law` (the direction of `R y` is uniform and independent
of `𝓗`), `primary_marks_eq` (the primary marks `R y/σ̃` are `√r U_0`) and `exact_marks_law` (the
uniform law scaled by `√r` is the law of `√r` times the direction of a Gaussian draw): at every
summary value the conditional law of the primary path given `𝓗` is the image of the uniform
law, and its BL distance to the conditional law of the secondary path from Gaussian draws is at
most `(24J/r)^{1/2}`.  As in the base library, the conditional law is specified by the product
identity, without selecting a disintegration. -/

open MeasureTheory ProbabilityTheory Matrix
namespace P0.AssembledLawGaussianO
open ResidualProcesses BoundedProcesses RandomLMMKernels ProjectedLikelihood LikelihoodSummaries
  GaussianSubspaces QuinticSmoothing TildeRepresentation TildeCalibration OrderedGaussianBound
open P0.SmoothFamily (Time)

set_option linter.unusedSectionVars false

variable {N k : ℕ} {J T : Type*} [Fintype J]

/-- **`prop:gaussian-O-main` (ii), general ordered weights.**  Model `y = W b + σ ε` with `ε ~ N(0, I)`
independent of `b` (arbitrary law), `r ≥ 1`.  The weights `w q` of the `J` columns at summary value
`q` lie in `[0, 1]` and decrease along the column orderings `u q` (scale columns, including
indicator weights and relative scales).  Conclusions: `(Q, U_0)` has the product law
`law(Q) ⊗ unif`; the actual primary path (marks `R y/σ̃`) is the path at `√r U_0`; the conditional
law of the primary path given `Q = q` (image of the uniform law) equals the law of the path at
`√r` times the direction of a Gaussian draw; and for every summary value `q` its BL distance to
the conditional law of the secondary path from Gaussian draws is at most `(24J/r)^{1/2}`.
Combines `primary_direction_law`, `primary_marks_eq`, `exact_marks_law` and
`OrderedGaussianBound.printed_bound`. -/
theorem conditional_bl {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [MeasurableSpace (BoundedPath (J × T))] [BorelSpace (BoundedPath (J × T))]
    (W : Matrix (Fin N) (Fin k) ℝ) (hR : 0 < noiseDimension W (noFixed N)) (σ : ℝ) (hσ : 0 < σ)
    (b : Ω → Fin k → ℝ) (ε : Ω → Fin N → ℝ) (hmb : Measurable b) (hmε : Measurable ε)
    (hε : HasLaw ε (standardNormalLaw (Fin N)) P) (hbε : IndepFun b ε P)
    (w : (Fin N → ℝ) × ℝ → J × T → Fin N → ℝ) (hw : ∀ q t i, 0 ≤ w q t i ∧ w q t i ≤ 1)
    (u : (Fin N → ℝ) × ℝ → J → Fin N → ℝ)
    (mono : ∀ q j t i l, u q j i ≤ u q j l → w q (j,t) l ≤ w q (j,t) i) :
    let y := fun ω ↦ W *ᵥ b ω+σ • ε ω
    let Q := fun ω ↦ summary W (noFixed N) (y ω)
    let r := noiseDimension W (noFixed N)
    P.map (fun ω ↦ (Q ω, direction W (y ω))) = (P.map Q).prod (sphereLaw W) ∧
    (∀ ω, paths (w (Q ω)) (hw (Q ω))
        ((Real.sqrt (tildeVar W (Q ω)))⁻¹ • (noiseProjection W (noFixed N) *ᵥ y ω)) =
      paths (w (Q ω)) (hw (Q ω)) (Real.sqrt (r:ℝ) • direction W (y ω))) ∧
    (∀ q, (sphereLaw W).map (fun v ↦ paths (w q) (hw q) (Real.sqrt (r:ℝ) • v)) =
      (standardNormalLaw (Fin N)).map (fun z ↦ paths (w q) (hw q) (Real.sqrt (r:ℝ) • direction W z))) ∧
    ∀ q, RadialGeneral.blDistance
      ((sphereLaw W).map (fun v ↦ paths (w q) (hw q) (Real.sqrt (r:ℝ) • v)))
      ((standardNormalLaw (Fin N)).map (fun z ↦ paths (w q) (hw q) (noiseProjection W (noFixed N) *ᵥ z))) ≤
      Real.sqrt (24*Fintype.card J/(r:ℝ)) := by
  intro y Q r
  have law (q : (Fin N → ℝ) × ℝ) : (sphereLaw W).map (fun v ↦ paths (w q) (hw q) (Real.sqrt (r:ℝ) • v)) =
      (standardNormalLaw (Fin N)).map (fun z ↦ paths (w q) (hw q) (Real.sqrt (r:ℝ) • direction W z)) := by
    have hp : Measurable (paths (w q) (hw q)) := (paths (w q) (hw q)).continuous.measurable
    have hs : Measurable (fun v : Fin N → ℝ ↦ Real.sqrt (r:ℝ) • v) := (continuous_const_smul _).measurable
    have h1 : (sphereLaw W).map (fun v ↦ paths (w q) (hw q) (Real.sqrt (r:ℝ) • v)) =
        ((sphereLaw W).map (fun v ↦ Real.sqrt (r:ℝ) • v)).map (paths (w q) (hw q)) := by
      rw [Measure.map_map hp hs]; rfl
    have hd : Measurable (fun z ↦ Real.sqrt (noiseDimension W (noFixed N) : ℝ) • direction W z) :=
      (continuous_const_smul _).measurable.comp (direction_measurable W)
    rw [h1, ← exact_marks_law W hR, Measure.map_map hp hd]
    rfl
  refine ⟨primary_direction_law P W hR σ hσ b ε hmb hmε hε hbε, fun ω ↦ ?_, law, fun q ↦ ?_⟩
  · rw [primary_marks_eq]
  · rw [law q]
    exact printed_bound (w q) (hw q) W hR (u q) (mono q)

/-- **`prop:gaussian-O-main` (ii) for indicator and quintic scale columns** with fitted orderings
`o q` and scales `s q` that are functions of the summary value `q`.  The monotonicity required
by `conditional_bl` is derived, not assumed. -/
theorem scale_columns {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [MeasurableSpace (BoundedPath (J × Time))] [BorelSpace (BoundedPath (J × Time))]
    (W : Matrix (Fin N) (Fin k) ℝ) (hR : 0 < noiseDimension W (noFixed N)) (σ : ℝ) (hσ : 0 < σ)
    (b : Ω → Fin k → ℝ) (ε : Ω → Fin N → ℝ) (hmb : Measurable b) (hmε : Measurable ε)
    (hε : HasLaw ε (standardNormalLaw (Fin N)) P) (hbε : IndepFun b ε P)
    (ind : J → Bool) (o : (Fin N → ℝ) × ℝ → J → Fin N → ℝ) (s : (Fin N → ℝ) × ℝ → J → ℝ) :
    let y := fun ω ↦ W *ᵥ b ω+σ • ε ω
    let Q := fun ω ↦ summary W (noFixed N) (y ω)
    let r := noiseDimension W (noFixed N)
    P.map (fun ω ↦ (Q ω, direction W (y ω))) = (P.map Q).prod (sphereLaw W) ∧
    (∀ ω, AssembledLawPaths.pathAt ind (o (Q ω)) (s (Q ω))
        ((Real.sqrt (tildeVar W (Q ω)))⁻¹ • (noiseProjection W (noFixed N) *ᵥ y ω)) =
      AssembledLawPaths.pathAt ind (o (Q ω)) (s (Q ω)) (Real.sqrt (r:ℝ) • direction W (y ω))) ∧
    ∀ q, RadialGeneral.blDistance
      ((sphereLaw W).map (fun v ↦ AssembledLawPaths.pathAt ind (o q) (s q) (Real.sqrt (r:ℝ) • v)))
      ((standardNormalLaw (Fin N)).map
        (fun z ↦ AssembledLawPaths.pathAt ind (o q) (s q) (noiseProjection W (noFixed N) *ᵥ z))) ≤
      Real.sqrt (24*Fintype.card J/(r:ℝ)) := by
  intro y Q r
  let u (q : (Fin N → ℝ) × ℝ) (j : J) (i : Fin N) := if ind j then o q j i else s q j*o q j i
  have mono : ∀ q j (t : Time) i l, u q j i ≤ u q j l →
      AssembledLawPaths.weightAt ind (o q) (s q) (j,t) l ≤
        AssembledLawPaths.weightAt ind (o q) (s q) (j,t) i := by
    intro q j t i l h
    cases hj : ind j with
    | false =>
      simp only [u,hj,Bool.false_eq_true,ite_false] at h
      simp only [AssembledLawPaths.weightAt,hj,Bool.false_eq_true,ite_false]
      exact base_antitone (add_le_add h le_rfl)
    | true =>
      simp only [u,hj,ite_true] at h
      simp only [AssembledLawPaths.weightAt,hj,ite_true,threshold]
      split_ifs <;> norm_num <;> linarith
  obtain ⟨h1, h2, -, h4⟩ := conditional_bl P W hR σ hσ b ε hmb hmε hε hbε
    (fun q ↦ AssembledLawPaths.weightAt ind (o q) (s q))
    (fun q ↦ AssembledLawPaths.weightAt_bounds ind (o q) (s q)) u mono
  exact ⟨h1, h2, h4⟩

end P0.AssembledLawGaussianO
