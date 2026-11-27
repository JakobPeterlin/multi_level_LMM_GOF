import Paper0.PrimaryOrderingLimit
import ResidualProcesses.ProjectionRemarks

/-! Joint conditioning on all oracle predictions under Gaussian observation
errors and independent random effects of arbitrary law. The design is fixed. -/
open MeasureTheory ProbabilityTheory Matrix
namespace P0.OracleOrderingLaw
open ResidualProcesses RandomLMMKernels GeneralProjection GaussianSubspaces GaussianMatrixTransforms
  ProjectedMoments PredictionMatrices ProjectionRemarks LMMOracle
variable {n p : ℕ} {Ω A J : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Matrix (Fin n) (Fin p) ℝ) (ε : Ω → Fin n → ℝ) (b : Ω → A)
    (mε : Measurable ε) (mb : Measurable b) (law : HasLaw ε (standardNormalLaw (Fin n)) P)
    (indep : IndepFun b ε P)
local notation "R" => residualMatrix G

include mε mb law indep in
theorem information : IndepFun (fun ω ↦ (b ω, (1-R) *ᵥ ε ω)) (fun ω ↦ R *ᵥ ε ω) P := by
  have mz := (matrix_transforms_independent ε law.hasGaussianLaw (1-R) R (by
    rw [normal_vector_covariance ε (law.identDistrib HasLaw.id),Matrix.mul_one,residual_matrix_symmetric,
      Matrix.sub_mul,Matrix.one_mul,residual_matrix_idempotent,sub_self]))
  apply independent_regroup b (fun ω ↦ (1-R) *ᵥ ε ω) (fun ω ↦ R *ᵥ ε ω) mb (by fun_prop) (by fun_prop) _ mz
  exact indep.comp measurable_id (show Measurable (fun z : Fin n → ℝ ↦ ((1-R) *ᵥ z,R *ᵥ z)) by fun_prop)

include mε mb law indep in
/-- The complete vector of ordering values is independent of the marks. Its
random-effect component may have any measurable distribution. The product
identity specifies the conditional law without selecting a disintegration. -/
theorem predictions (H : J → Matrix (Fin n) (Fin n) ℝ) (zero : ∀ j, H j*R=0)
    (offset : A → J → Fin n → ℝ) (mo : Measurable offset) (σ : ℝ) :
    let order := fun ω j ↦ offset (b ω) j + σ • (H j *ᵥ ε ω)
    P.map (fun ω ↦ (order ω,R *ᵥ ε ω)) =
      (P.map order).prod ((standardNormalLaw (Fin n)).map (fun z ↦ R *ᵥ z)) := by
  let F (t : A × (Fin n → ℝ)) := fun j ↦ offset t.1 j + σ • (H j *ᵥ t.2)
  have mf : Measurable F := by unfold F; fun_prop
  have eq (z : Fin n → ℝ) (j : J) : H j *ᵥ ((1-R) *ᵥ z)=H j *ᵥ z := by
    rw [mulVec_mulVec,Matrix.mul_sub,Matrix.mul_one,zero,sub_zero]
  have h := (information P G ε b mε mb law indep).comp mf measurable_id
  change IndepFun (fun ω j ↦ offset (b ω) j+σ • (H j *ᵥ ((1-R) *ᵥ ε ω))) (fun ω ↦ R *ᵥ ε ω) P at h
  simp_rw [eq] at h
  dsimp only
  have m (j : J) : Measurable (fun ω ↦ offset (b ω) j+σ • (H j *ᵥ ε ω)) :=
    ((measurable_pi_apply j).comp (mo.comp mb)).add (by fun_prop)
  rw [h.map_prod_eq_prod_map_map (measurable_pi_iff.mpr m).aemeasurable (by fun_prop)]
  congr 1
  rw [← law.map_eq,Measure.map_map (by fun_prop) mε]
  rfl

include mε mb law indep in
theorem oracle (Λ ΛS : J → Matrix (Fin p) (Fin p) ℝ) (psd : ∀ j, (Λ j).PosSemidef)
    (offset : A → J → Fin n → ℝ) (mo : Measurable offset) (σ : ℝ) :
    let order := fun ω j ↦ offset (b ω) j + σ • (predictor G (Λ j) (ΛS j) *ᵥ ε ω)
    P.map (fun ω ↦ (order ω,R *ᵥ ε ω)) =
      (P.map order).prod ((standardNormalLaw (Fin n)).map (fun z ↦ R *ᵥ z)) :=
  predictions P G ε b mε mb law indep _ (fun j ↦ predictor_residual_annihilates G _ _ (psd j)) offset mo σ
end P0.OracleOrderingLaw
