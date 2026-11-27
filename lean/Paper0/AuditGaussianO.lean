import Paper0.TildeBL

/-! **Audit of assumed hypotheses (17 November 2026): Proposition `prop:gaussian-O-main`.**

Every hypothesis of the two new main theorems holds at once in a concrete instance, so that their
hypothesis bundles are satisfiable (not vacuous):

* `gaussian_O_size_instance`: `TildeCalibration.gaussian_O_size` (part (iii)) with `N_n = n + 1`
  observations, no columns at all (`W = 0`, so `R = I` and `r = n + 1 → ∞`), `σ = 1`, standard
  normal errors on one product space (`ΩG`, `PG`, as `AuditEstimation.ΩN`, `PN`), one scale column with all
  weights equal to one (in `[0, 1]`, ordered) and the KS statistic; (PN) holds with `a = 1`,
  since `v̂ = 1ᵀ R 1/n = 1` (`pn_instance`).
* `representation_instance`: `TildeRepresentation.representation` (part (i)) with one
  observation, `W = 0`, `σ = 1`, `B = 2` draws.
* `bl_rate_instance`: `TildeBL.bl_rate_two` (part (ii) up to the Gaussian supremum constant) with
  one observation, `W = 0`, real-valued process map `L = 0` and test function `h = 0`.

Each statement is `∃ p : Prop, p` with the conclusion of the audited theorem as witness; the
content is the proof term, in which Lean checks every hypothesis.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace P0
namespace Audit

open ResidualProcesses ProjectedLikelihood GaussianSubspaces GeneralProjection RandomLMMKernels
  ProjectedStatisticKernel TildeCalibration TildeRepresentation

/-- The sample space carrying a standard normal vector of length `m` for every `m`. -/
abbrev ΩG := (m : ℕ) → (Fin m → ℝ)

noncomputable abbrev PG : Measure ΩG := Measure.infinitePi (fun m ↦ standardNormalLaw (Fin m))

/-- With no columns, `R = I`. -/
theorem noiseProjection_empty (m : ℕ) :
    noiseProjection (0 : Matrix (Fin m) (Fin 0) ℝ) (noFixed m) = 1 := by
  rw [noiseProjection,noFixed,Matrix.fromCols_zero]
  apply Matrix.toEuclideanLin.injective
  rw [residual_matrix_lin,residual_projection_zero]
  exact (Matrix.toLpLin_one 2).symm

/-- With no columns, `r = n`. -/
theorem noiseDimension_empty (m : ℕ) :
    noiseDimension (0 : Matrix (Fin m) (Fin 0) ℝ) (noFixed m) = m := by
  have h0 : Matrix.fromCols (0 : Matrix (Fin m) (Fin 0) ℝ) (noFixed m) = 0 := Matrix.fromCols_zero
  change Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin
    (Matrix.fromCols (0 : Matrix (Fin m) (Fin 0) ℝ) (noFixed m))))ᗮ = m
  rw [h0,map_zero,LinearMap.range_zero,Submodule.bot_orthogonal_eq_top,finrank_top,
    finrank_euclideanSpace_fin]

/-- (PN) in the instance: `v̂ = 1` for the all-ones weights. -/
theorem pn_instance (m : ℕ) (w : Fin (m+1) → Fin (m+1) → ℝ) (hw : ∀ t i, w t i = 1) :
    Nondegenerate false (Matrix.fromCols (0 : Matrix (Fin (m+1)) (Fin 0) ℝ) (noFixed (m+1))) w 1 := by
  have hR : residualMatrix (Matrix.fromCols (0 : Matrix (Fin (m+1)) (Fin 0) ℝ) (noFixed (m+1))) = 1 :=
    noiseProjection_empty (m+1)
  refine ⟨0,?_⟩
  rw [hR,Matrix.one_mulVec]
  have h1 : w 0 ⬝ᵥ w 0 = (m+1 : ℕ) := by
    simp [dotProduct,hw]
  rw [h1,div_self (by positivity)]

/-- **Audit of `TildeCalibration.gaussian_O_size`** (part (iii) of `prop:gaussian-O-main`). -/
theorem gaussian_O_size_instance : ∃ p : Prop, p := by
  have hR : ∀ n, 0 < noiseDimension (0 : Matrix (Fin (n+1)) (Fin 0) ℝ) (noFixed (n+1)) := by
    intro n
    rw [noiseDimension_empty]
    exact Nat.succ_pos n
  have hrlim : Tendsto (fun n ↦ (noiseDimension (0 : Matrix (Fin (n+1)) (Fin 0) ℝ)
      (noFixed (n+1)) : ℝ)) atTop atTop := by
    simp only [noiseDimension_empty]
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h := gaussian_O_size (Ω := ΩG) (J := Unit) (fun _ ↦ PG) (fun n ↦ n+1) (fun _ ↦ 0)
    (fun n ↦ Nat.succ_pos n) (fun _ ↦ 0) hR hrlim 1 one_pos (fun _ _ ↦ 0) (fun n ω ↦ ω (n+1))
    (fun _ ↦ measurable_const) (fun n ↦ measurable_pi_apply (n+1))
    (fun n ↦ ⟨(measurable_pi_apply (n+1)).aemeasurable,
      (measurePreserving_eval_infinitePi _ (n+1)).map_eq⟩)
    (fun n ↦ indepFun_const_left _ _) (fun _ _ _ _ _ ↦ 1) (fun _ ↦ measurable_const)
    (fun _ _ _ _ _ ↦ ⟨zero_le_one,le_rfl⟩) (fun _ _ _ _ _ ↦ Or.inl (fun _ ↦ le_rfl)) false
  refine ⟨_,h ?_⟩
  intro c γ hγ
  refine ⟨1,one_pos,Eventually.of_forall fun n ↦ ?_⟩
  have he : {ω : ΩG | ¬Nondegenerate false (Matrix.fromCols (0 : Matrix (Fin (n+1)) (Fin 0) ℝ)
      (noFixed (n+1))) (fun _ _ ↦ (1 : ℝ)) 1} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false,not_not]
    exact pn_instance n _ (fun _ _ ↦ rfl)
  simp only [he,measure_empty]
  exact ENNReal.ofReal_pos.mpr hγ

/-- **Audit of `TildeRepresentation.representation`** (part (i) of `prop:gaussian-O-main`). -/
theorem representation_instance : ∃ p : Prop, p := by
  have hR : 0 < noiseDimension (0 : Matrix (Fin 1) (Fin 0) ℝ) (noFixed 1) := by
    rw [noiseDimension_empty]
    exact one_pos
  exact ⟨_,representation (Ω := ΩG) PG (0 : Matrix (Fin 1) (Fin 0) ℝ) hR 1 one_pos
    (fun _ ↦ 0) (fun ω ↦ ω 1) measurable_const (measurable_pi_apply 1)
    ⟨(measurable_pi_apply 1).aemeasurable,(measurePreserving_eval_infinitePi _ 1).map_eq⟩
    (indepFun_const_left _ _) 2⟩

/-- **Audit of `TildeBL.bl_rate_two`** (part (ii) of `prop:gaussian-O-main`, rate form). -/
theorem bl_rate_instance : ∃ p : Prop, p := by
  have hR : 0 < noiseDimension (0 : Matrix (Fin 1) (Fin 0) ℝ) (noFixed 1) := by
    rw [noiseDimension_empty]
    exact one_pos
  exact ⟨_,TildeBL.bl_rate_two (E := ℝ) (0 : Matrix (Fin 1) (Fin 0) ℝ) hR 0 (fun _ ↦ 0)
    (fun _ ↦ by simp) ((LipschitzWith.const 0).weaken zero_le_one)⟩

end Audit
end P0
