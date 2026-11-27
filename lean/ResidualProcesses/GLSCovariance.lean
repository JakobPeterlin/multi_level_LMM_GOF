import ResidualProcesses.GLSProjections
import ResidualProcesses.GeneralPenrose

/-! Exact covariance identities explaining why the original projection
does not generally preserve independence after GLS mean estimation. -/

open Matrix
open scoped Real MatrixOrder

namespace ResidualProcesses
namespace GLSCovariance

open GeneralProjection LMMOracle GLSProjections

variable {ι κ p : Type*} [Fintype ι] [Fintype κ] [Fintype p]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]

theorem estimator_times_covariance (X : Matrix ι p ℝ) (V : Matrix ι ι ℝ)
    (hV : V.PosDef) : estimator X V*V = (information X V)⁻¹*X.transpose := by
  rw [estimator,Matrix.mul_assoc,Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp hV.isUnit),Matrix.mul_one]

theorem residual_annihilates_design (X : Matrix ι p ℝ) (V : Matrix ι ι ℝ)
    (hX : Function.Injective X.mulVec) (hV : V.PosDef) : residual X V*X = 0 := by
  rw [GLSProjections.residual,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,
    estimator_left_inverse X V hX hV,Matrix.mul_one,sub_self]

theorem residual_score_cross_covariance (X : Matrix ι p ℝ) (V : Matrix ι ι ℝ)
    (hX : Function.Injective X.mulVec) (hV : V.PosDef) :
    residual X V*V*(estimator X V).transpose = 0 := by
  have hVs : V.transpose = V := by
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hV.isHermitian
  have ht := congrArg Matrix.transpose (estimator_times_covariance X V hV)
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,hVs] at ht
  rw [Matrix.mul_assoc,ht,← Matrix.mul_assoc,residual_annihilates_design X V hX hV,Matrix.zero_mul]

theorem residual_covariance (X : Matrix ι p ℝ) (V : Matrix ι ι ℝ)
    (hX : Function.Injective X.mulVec) (hV : V.PosDef) :
    residual X V*V*(residual X V).transpose = residual X V*V := by
  conv_lhs => arg 2; rw [GLSProjections.residual,Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_mul]
  rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,
    residual_score_cross_covariance X V hX hV,Matrix.zero_mul,sub_zero]

theorem basic_projected_gls_cross_covariance (G : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (Λ ΛS : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (hΛS : ΛS.transpose = ΛS)
    (hX : Function.Injective X.mulVec) :
    residualMatrix G*residual X (relativeCovariance G Λ)*relativeCovariance G Λ*
      (fittedOrderingMap G X Λ ΛS).transpose =
    -(residualMatrix G*(X*estimator X (relativeCovariance G Λ))*contribution G ΛS) := by
  let V := relativeCovariance G Λ
  let R := residual X V
  let D := estimator X V
  let H := predictor G Λ ΛS
  let Q := residualMatrix G
  have hV : V.PosDef := relative_covariance_posDef G Λ hΛ
  have hs : R*V*D.transpose = 0 := residual_score_cross_covariance X V hX hV
  have hr : R*V*R.transpose = R*V := residual_covariance X V hX hV
  have hh : V*H.transpose = contribution G ΛS := predictor_cross_covariance G Λ ΛS hΛ hΛS
  change Q*R*V*(X*D+H*R).transpose = -(Q*(X*D)*contribution G ΛS)
  rw [Matrix.transpose_add,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.mul_add]
  have hfirst : Q*R*V*(D.transpose*X.transpose) = 0 := by
    calc
      _ = Q*(R*V*D.transpose)*X.transpose := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hs,Matrix.mul_zero,Matrix.zero_mul]
  rw [hfirst,zero_add]
  calc
    _ = Q*(R*V*R.transpose)*H.transpose := by simp only [Matrix.mul_assoc]
    _ = Q*R*contribution G ΛS := by rw [hr]; simp only [Matrix.mul_assoc,hh]
    _ = -(Q*(X*D)*contribution G ΛS) :=
      estimated_cross_covariance Q (contribution G ΛS) (X*D)
        (residual_covariance_annihilates G ΛS)

/-- The paper's three-observation example has a nonzero cross-covariance.
Every matrix here is evaluated from the displayed design and GLS formula. -/
theorem three_observation_counterexample :
    let G : Matrix (Fin 3) (Fin 1) ℝ := !![1;0;0]
    let X : Matrix (Fin 3) (Fin 1) ℝ := !![1;1;1]
    let V := relativeCovariance G 1
    residualMatrix G*residual X V*contribution G 1 =
      (-1/5:ℝ) • (!![0,0,0;1,0,0;1,0,0] : Matrix (Fin 3) (Fin 3) ℝ) ∧
    residualMatrix G*residual X V*contribution G 1 ≠ 0 := by
  intro G X V
  have hQ : residualMatrix G = !![0,0,0;0,1,0;0,0,1] := by
    have h := penrose_residual_eq G (!![1,0,0] : Matrix (Fin 1) (Fin 3) ℝ)
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [G,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ])
      (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [G,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ])
    rw [← h]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [G,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]
  have hV : V = !![2,0,0;0,1,0;0,0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [V,G,relativeCovariance,contribution,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]
  have hVi : V⁻¹ = !![1/2,0,0;0,1,0;0,0,1] := by
    apply Matrix.inv_eq_right_inv
    rw [hV]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]
  have hJ : information X V = (!![5/2] : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [information,hVi]
    ext i j
    fin_cases i; fin_cases j
    norm_num [X,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]
  have hJi : (information X V)⁻¹ = (!![2/5] : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [hJ]
    ext i j
    fin_cases i; fin_cases j
    norm_num [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]
  have hid : residualMatrix G*residual X V*contribution G 1 =
      (-1/5:ℝ) • (!![0,0,0;1,0,0;1,0,0] : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [hQ,GLSProjections.residual,estimator,hVi,hJi]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [G,X,contribution,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ]
  refine ⟨hid,?_⟩
  rw [hid]
  intro h
  have hh := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A 1 0) h
  norm_num at hh

end GLSCovariance
end ResidualProcesses
