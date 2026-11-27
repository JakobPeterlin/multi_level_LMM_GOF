import ResidualProcesses.GeneralPenrose
import ResidualProcesses.ProjectedLikelihood

/-! Lemma S4(i). Every real function on the finite spectrum acts as a
scalar on the residual space. No continuity assumption on the function
and no rank assumption on the design are needed. -/
open Matrix Unitary
namespace P0.SpectralAction
variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def spectral (C : Matrix I I ℝ) (hC : C.IsHermitian) (f : ℝ → ℝ) : Matrix I I ℝ :=
  conjStarAlgAut ℝ _ hC.eigenvectorUnitary (Matrix.diagonal (fun i ↦ f (hC.eigenvalues i)))

theorem action (C R : Matrix I I ℝ) (hC : C.IsHermitian) (t : ℝ)
    (left : C*R=t • R) (right : R*C=t • R) (f : ℝ → ℝ) :
    spectral C hC f * R = f t • R ∧ R * spectral C hC f = f t • R := by
  let φ := conjStarAlgAut ℝ _ hC.eigenvectorUnitary
  let d := hC.eigenvalues
  let S := φ.symm R
  have ce : C=φ (diagonal d) := by
    simpa only [Function.comp_def,RCLike.ofReal_real_eq_id,id_eq] using hC.spectral_theorem
  have re : R=φ S := (φ.apply_symm_apply R).symm
  have l : diagonal d*S=t • S := by
    apply (show Function.Injective (fun z ↦ φ z) from φ.injective)
    simpa only [map_mul,map_smul,← ce,← re] using left
  have r : S*diagonal d=t • S := by
    apply (show Function.Injective (fun z ↦ φ z) from φ.injective)
    simpa only [map_mul,map_smul,← ce,← re] using right
  have point (a b : ℝ) (h : a*b=t*b) : f a*b=f t*b := by
    by_cases hb : b=0
    · simp [hb]
    · rw [mul_right_cancel₀ hb h]
  have lf : diagonal (fun i ↦ f (d i))*S = f t • S := by
    ext i j
    simpa [diagonal_mul,Matrix.smul_apply] using point (d i) (S i j)
      (by simpa [diagonal_mul,Matrix.smul_apply] using congrFun (congrFun l i) j)
  have rf : S*diagonal (fun i ↦ f (d i)) = f t • S := by
    ext i j
    simpa [mul_diagonal,Matrix.smul_apply,mul_comm] using point (d j) (S i j)
      (by simpa [mul_diagonal,Matrix.smul_apply,mul_comm] using congrFun (congrFun r i) j)
  change φ (diagonal (fun i ↦ f (d i)))*R=f t • R ∧ R*φ (diagonal (fun i ↦ f (d i)))=f t • R
  constructor
  · simpa only [map_mul,map_smul,← re] using congrArg φ lf
  · simpa only [map_mul,map_smul,← re] using congrArg φ rf

open ResidualProcesses ProjectedLikelihood PredictionMatrices
theorem feasible {K H : Type*} [Fintype K] [DecidableEq K] [Fintype H] [DecidableEq H]
    (Z : Matrix I K ℝ) (X : Matrix I H ℝ) (G : Matrix K K ℝ) (t : ℝ)
    (hG : G.PosSemidef) (ht : 0<t) (f : ℝ → ℝ) :
    let C := covariance Z G t
    let R := noiseProjection Z X
    let hC := (covariance_posDef Z G t hG ht).isHermitian
    spectral C hC f*R=f t • R ∧ R*spectral C hC f=f t • R := by
  have right := noise_covariance Z X G t
  have sym : (covariance Z G t).transpose=covariance Z G t :=
    (covariance_posDef Z G t hG ht).isHermitian.eq
  apply action _ _ _ _ _ right f
  simpa only [Matrix.transpose_mul,Matrix.transpose_smul,sym,
    show (noiseProjection Z X).transpose=noiseProjection Z X from GeneralProjection.residual_matrix_symmetric _]
    using congrArg Matrix.transpose right

end P0.SpectralAction
