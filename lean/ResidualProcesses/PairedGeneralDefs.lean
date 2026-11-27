import ResidualProcesses.PairedRemainders
import ResidualProcesses.PairedOracleConditions
import ResidualProcesses.EstimatedProcesses
import ResidualProcesses.SecondaryIndicator

/-! The paired example written in the notation of the general theorems.
The general oracle, estimated and secondary theorems index observations
by `Fin (N m)`, take the design as a measurable map into a design space
`E m`, and describe the model through `G`, `Λ`, `ΛS`, `σ`, `μ`. This file
fixes the corresponding data for the paired example: the design space is
`Unit` (deterministic design), rows `(k, j)` are enumerated by
`finProdFinEquiv : Fin 2 × Fin m ≃ Fin (2m)`, `G` is the group design,
`Λ = ΛS = D₁ I` with `D₁ = (v−w)/(2w) = τ²/σ²`, `σ = √(2w)`, and
`μ = Xβ`. The threshold index is a copy of `ℝ` carrying the cdf
comparison semimetric `ρ₀(s,t) = |F⁰(t)−F⁰(s)|^{1/2}` of (O3). -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace PairedGeneralForm

open PairedMatrices PairedMatrixLimit PairedRemainders CDFGeometry

/-- The paired rows `(k, j)` enumerated by `Fin (2m)`. -/
def rowEquiv (m : ℕ) : Row m ≃ Fin (2*m) := finProdFinEquiv

/-- The threshold index of the general theorems: a copy of `ℝ` carrying
the cdf comparison semimetric of (O3) built from the deterministic
ordering cdf `F0`. -/
def Index (_F0 : StieltjesFunction ℝ) : Type := ℝ

/-- The identity map from the index copy to the thresholds. -/
def toThreshold (F0 : StieltjesFunction ℝ) : Index F0 → ℝ := fun x ↦ x

noncomputable instance (F0 : StieltjesFunction ℝ) : PseudoMetricSpace (Index F0) :=
  cdfPseudoMetric (fun x : Index F0 ↦ F0 (toThreshold F0 x)) 1 1 one_pos one_le_two

instance (F0 : StieltjesFunction ℝ) : Nonempty (Index F0) := ⟨(0:ℝ)⟩

noncomputable instance (F0 : StieltjesFunction ℝ) : DecidableEq (Index F0) :=
  Classical.decEq _

theorem index_dist (F0 : StieltjesFunction ℝ) (s t : Index F0) :
    dist s t = cdfDistance (fun x : Index F0 ↦ F0 (toThreshold F0 x)) 1 1 s t := rfl

theorem index_dist_sq (F0 : StieltjesFunction ℝ) (s t : Index F0) :
    (dist s t)^2 = |F0 (toThreshold F0 s)-F0 (toThreshold F0 t)| := by
  rw [index_dist,cdf_distance_sq _ _ _ zero_le_one,Real.rpow_one,one_mul]

theorem index_totallyBounded (F0 : StieltjesFunction ℝ) (hF0 : ∀ t, 0 ≤ F0 t ∧ F0 t ≤ 1) :
    TotallyBounded (Set.univ : Set (Index F0)) :=
  cdf_geometry_totally_bounded (fun x : Index F0 ↦ F0 (toThreshold F0 x))
    (fun x ↦ hF0 (toThreshold F0 x)) 1 1 one_pos one_pos one_le_two

section Model

variable {Ω : Type*} (M D : ℕ → Ω → ℝ) (a β : ℝ) (v w : ℝ≥0)

/-- The fixed-effect residual `r = Y − Xβ` in `Fin (2m)` coordinates. -/
noncomputable def residual (m : ℕ) (ω : Ω) : Fin (2*m) → ℝ :=
  fun i ↦ (observations M D m ω-design m *ᵥ ![a,β]) ((rowEquiv m).symm i)

/-- The group (random-intercept) design in `Fin (2m)` coordinates. -/
def groupDesignFin (m : ℕ) : Matrix (Fin (2*m)) (Fin m) ℝ :=
  (groupDesign m).submatrix (rowEquiv m).symm id

/-- The fixed-effect design in `Fin (2m)` coordinates. -/
def designFin (m : ℕ) : Matrix (Fin (2*m)) (Fin 2) ℝ :=
  (design m).submatrix (rowEquiv m).symm id

/-- The relative random-intercept covariance `Λ = D₁ I`, `D₁ = (v−w)/(2w)`. -/
noncomputable def relativeIntercept (m : ℕ) (v w : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ((v-w)/(2*w)) • (1 : Matrix (Fin m) (Fin m) ℝ)

/-- The scale `σ = √(2w)`. -/
noncomputable def scale (w : ℝ) : ℝ := √(2*w)

/-- The mean `Xβ` in `Fin (2m)` coordinates. -/
noncomputable def meanFin (m : ℕ) : Fin (2*m) → ℝ :=
  fun i ↦ (design m *ᵥ ![a,β]) ((rowEquiv m).symm i)

/-- The fitted GLS error `d = β̂ − β` from the constrained ML/REML fit. -/
noncomputable def fittedError (useREML : Bool) (m : ℕ) (ω : Ω) : Fin 2 → ℝ :=
  fittedGLS useREML M D m ω-![a,β]

/-- The fitted BLUP ordering in `Fin (2m)` coordinates. -/
noncomputable def fittedOrderingFin (useREML : Bool) (m : ℕ) (ω : Ω) : Fin (2*m) → ℝ :=
  fun i ↦ fittedOrdering useREML M D m ω ((rowEquiv m).symm i)

/-- The fitted scale `σ̂ = √(2ŵ)`. -/
noncomputable def fittedScale (useREML : Bool) (m : ℕ) (ω : Ω) : ℝ :=
  scale (ExampleLimits.fittedVariances useREML M D m ω).2

/-- The fitted relative random-intercept covariance `Λ̂ = D̂₁ I`. -/
noncomputable def fittedIntercept (useREML : Bool) (m : ℕ) (ω : Ω) :
    Matrix (Fin m) (Fin m) ℝ :=
  relativeIntercept m (ExampleLimits.fittedVariances useREML M D m ω).1
    (ExampleLimits.fittedVariances useREML M D m ω).2

/-- The score `T_m = √(2m)(M̄−α, D̄−β)` of (E1). -/
noncomputable def score (m : ℕ) (ω : Ω) : Fin 2 → ℝ :=
  ![√(2*m:ℝ)*(Probability.sampleMean M m ω-a),√(2*m:ℝ)*(Probability.sampleMean D m ω-β)]

end Model

end PairedGeneralForm
end ResidualProcesses
