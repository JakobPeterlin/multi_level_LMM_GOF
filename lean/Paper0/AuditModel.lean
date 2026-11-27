import ResidualProcesses.LMMGlobalOracle
import ResidualProcesses.PairedGeneralModel

/-! **Audit of assumed hypotheses (16 November 2026): the model instance.**

A degenerate but legitimate instance of the Gaussian mixed model (M1)–(M2) in the form used by the
formal limit theorems: one observation, a standard normal error, a constant conditioning
variable (`E m = Unit`), error scale `σ = 1`, a random-effect design `G` with any number `J` of
columns and zero variance components (`Λ = ΛS = 0`).  The lemma `model_hypothesis` proves the
model hypothesis `hmodel` of the oracle, estimated and secondary theorems for this instance, and
`kernel_eq` gives the limit kernel of condition (O2) when the ordering does not depend on `m`.
Used by `Paper0.AuditLimits`. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology

namespace P0
namespace Audit

open ResidualProcesses LMMOracle LMMFiniteLaws LMMFiniteIndicators MixedGaussianConstruction
open GaussianMatrixTransforms RandomLMMKernels

/-- The sample space: one standard normal coordinate. -/
abbrev Ω1 := Fin 1 → ℝ

/-- The law of the sample: the standard normal law on `ℝ¹`. -/
noncomputable abbrev P1 : Measure Ω1 := standardNormalLaw (Fin 1)

theorem gaussian_id : HasGaussianLaw (fun z : Ω1 ↦ z) P1 :=
  iIndepFun.hasGaussianLaw (fun i ↦ (standard_normal_coordinate_law i).hasGaussianLaw)
    (standard_normal_independent (Fin 1))

theorem integral_coord (i : Fin 1) : ∫ r : Ω1, r i ∂P1 = 0 := by
  rw [(standard_normal_coordinate_law i).integral_eq, integral_id_gaussianReal]

theorem covariance_id : covarianceMatrix id P1 = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp only [covarianceMatrix, id_eq, Fin.zero_eta, Fin.isValue, one_apply_eq]
  have h := standard_normal_coordinate_law (ι := Fin 1) 0
  rw [covariance_self (measurable_pi_apply 0).aemeasurable, h.variance_eq, variance_id_gaussianReal]
  simp

/-- With zero variance components the relative covariance is the identity. -/
theorem relativeCovariance_zero {J : ℕ} (G : Matrix (Fin 1) (Fin J) ℝ) :
    relativeCovariance G 0 = 1 := by
  simp [relativeCovariance, contribution]

/-- **The model hypothesis `hmodel`** of the formal limit theorems holds for one standard normal
observation with `σ = 1`, any random-effect design `G` and zero variance components. -/
theorem model_hypothesis {J : ℕ} (G : Matrix (Fin 1) (Fin J) ℝ) :
    ∀ᵐ e ∂P1.map (fun _ : Ω1 ↦ ()), (0 : Matrix (Fin J) (Fin J) ℝ).PosSemidef ∧
      (0 : Matrix (Fin J) (Fin J) ℝ).transpose = 0 ∧ (1 : ℝ) ≠ 0 ∧
      HasGaussianLaw id (condDistrib (fun z : Ω1 ↦ z) (fun _ ↦ ()) P1 e) ∧
      (∀ i, (∫ r : Fin 1 → ℝ, r i ∂condDistrib (fun z : Ω1 ↦ z) (fun _ ↦ ()) P1 e) = 0) ∧
      covarianceMatrix id (condDistrib (fun z : Ω1 ↦ z) (fun _ ↦ ()) P1 e) =
        (1 : ℝ)^2 • relativeCovariance G 0 := by
  filter_upwards [PairedGeneralForm.condDistrib_const_unit P1 (fun z : Ω1 ↦ z) measurable_id]
    with e he
  have hmap : P1.map (fun z : Ω1 ↦ z) = P1 := Measure.map_id
  rw [he, hmap]
  refine ⟨PosSemidef.zero, transpose_zero, one_ne_zero, ?_, integral_coord, ?_⟩
  · have h : HasLaw id P1 P1 := HasLaw.id
    have := gaussian_id.isGaussian_map
    simp only [Measure.map_id'] at this
    exact h.hasGaussianLaw
  · rw [covariance_id, relativeCovariance_zero, one_pow, one_smul]

/-- The (O2) limit kernel of a fixed design `G` and a fixed ordering `u`: entry `(s, v)` of the
weighted covariance matrix. -/
noncomputable def fixedKernel {I : Type*} {J : ℕ} (G : Matrix (Fin 1) (Fin J) ℝ) (u : Fin 1 → ℝ)
    (t : I → ℝ) (s v : I) : ℝ :=
  ∑ i, (∑ k, (Real.sqrt 1)⁻¹ * threshold (u k) (t s) * GeneralProjection.residualMatrix G k i) *
    (∑ k, (Real.sqrt 1)⁻¹ * threshold (u k) (t v) * GeneralProjection.residualMatrix G k i)

theorem kernel_eq {I : Type*} [DecidableEq I] {J : ℕ} (G : Matrix (Fin 1) (Fin J) ℝ)
    (u : Fin 1 → ℝ) (t : I → ℝ) (S : Finset I) :
    weightedCovariance G (indicatorWeights u (fun s : S ↦ t s.val)) =
      finiteCovariance (fixedKernel G u t) S := by
  ext s v
  simp [weightedCovariance, indicatorWeights, finiteCovariance, fixedKernel, Matrix.mul_apply,
    Matrix.transpose_apply]
  left; ring

end Audit
end P0
