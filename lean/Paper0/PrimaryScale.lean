import Paper0.QuinticVisibility
import ResidualProcesses.EstimatedProcesses
import ResidualProcesses.OuterExpectation

/-! Primary-process scale replacement and the design-measurable
normalisation of the fixed-effect error in conditions (E1) and (E2). -/
open MeasureTheory ProbabilityTheory Topology Filter Matrix
open scoped ENNReal
namespace P0.PrimaryScale
open ResidualProcesses OuterExpectation SecondaryProcesses
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem replacement (P : Measure Ω) (X : ℕ → Ω → E) (ratio : ℕ → Ω → ℝ)
    (consistent : ∀ ε>0, Tendsto (fun n ↦ P {z | ε < |ratio n z-1|}) atTop (𝓝 0))
    (tight : ∀ η : ℝ≥0∞, 0<η → ∃ M : ℝ, 0<M ∧ ∀ᶠ n in atTop, P {z | M<‖X n z‖}≤η)
    (ε : ℝ) (he : 0<ε) :
    Tendsto (fun n ↦ P {z | ε<dist (ratio n z • X n z) (X n z)}) atTop (𝓝 0) := by
  have eq (a : ℝ) (v : E) : dist (a • v) v=|a-1| * ‖v‖ := by
    rw [dist_eq_norm,show a • v - v = (a-1) • v by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
  simp_rw [eq]
  exact QuinticVisibility.tendsto_mul_of_bounded P _ _ (fun _ _ ↦ abs_nonneg _) consistent tight ε he

theorem limit (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → E) (ratio : ℕ → Ω → ℝ)
    (consistent : ∀ ε>0, Tendsto (fun n ↦ P {z | ε < |ratio n z-1|}) atTop (𝓝 0))
    (tight : ∀ η : ℝ≥0∞, 0<η → ∃ M : ℝ, 0<M ∧ ∀ᶠ n in atTop, P {z | M<‖X n z‖}≤η)
    (f : E → ℝ) (hf : LipschitzWith 1 f) (h₀ : ∀ x, 0≤f x) (h₁ : ∀ x, f x≤1)
    {a : ℝ} (h : Tendsto (fun n ↦ upperMean P (fun x ↦ f (X n x))) atTop (𝓝 a)) :
    Tendsto (fun n ↦ upperMean P (fun x ↦ f (ratio n x • X n x))) atTop (𝓝 a) :=
  upper_mean_limit_transfer (fun _ ↦ P) _ X (replacement P X ratio consistent tight) f hf h₀ h₁ h

/-- Re-express the fixed-effect design and estimation error in the
coordinates of any invertible design-measurable normalisation. All three
equalities are pointwise in the design. -/
theorem normalisation {n : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (X : Matrix (Fin n) D ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (M Mi : Matrix D D ℝ)
    (inv : Mi*M=1) (delta : D → ℝ) (σ : ℝ) (hn : 0<n) :
    let s := Real.sqrt n
    let Xd := s • (X*Mi)
    let d := s⁻¹ • (M *ᵥ delta)
    Xd *ᵥ d=X *ᵥ delta ∧ s • d=M *ᵥ delta ∧
      ∀ j i, coefficientMarks B Xd σ j i = σ⁻¹*((B*X)*Mi) i j := by
  intro s Xd d
  have hs : s≠0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  constructor
  · simp [Xd,d,Matrix.smul_mulVec,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mul_assoc,inv,smul_smul,hs]
  constructor
  · simp [d,smul_smul,hs]
  · intro j i
    simp [coefficientMarks,Xd,Matrix.mul_smul,Matrix.mul_assoc,Pi.smul_apply,smul_eq_mul,
      mul_inv,s,← mul_assoc,mul_comm, mul_left_comm,hs]

end P0.PrimaryScale
