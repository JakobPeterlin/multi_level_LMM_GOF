import ResidualProcesses.PairedBootstrap
import ResidualProcesses.PairedMatrixLimit

/-! The secondary matrix statistic with GLS re-estimation and fixed
primary ordering. Its covariance factor and scalar reduction are derived. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace PairedBootstrapMatrices

open PairedMatrices PairedMatrixLimit BoundedProcesses

noncomputable def factorBlock (v w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![√v,√w;√v,-√w]

noncomputable def covarianceFactor (m : ℕ) (v w : ℝ) : Matrix (Row m) (Row m) ℝ :=
  Matrix.blockDiagonal (fun _ : Fin m ↦ factorBlock v w)

/-- The pair-average and pair-difference Gaussian generators preserve
the complete fitted observation covariance, including its off-diagonal. -/
theorem factor_gram (m : ℕ) (v w : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    covarianceFactor m v w*(covarianceFactor m v w).transpose = PairedMatrices.covariance m v w := by
  rw [covarianceFactor,Matrix.blockDiagonal_transpose,← Matrix.blockDiagonal_mul,PairedMatrices.covariance]
  congr 1
  funext j
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [factorBlock,covarianceBlock,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_two,
      Real.mul_self_sqrt hv,Real.mul_self_sqrt hw,sub_eq_add_neg]

theorem factor_apply (m : ℕ) (v w : ℝ) (z : Row m → ℝ) (j : Fin m) :
    (covarianceFactor m v w *ᵥ z) (0,j) = √v*z (0,j)+√w*z (1,j) ∧
    (covarianceFactor m v w *ᵥ z) (1,j) = √v*z (0,j)-√w*z (1,j) := by
  simp [covarianceFactor,block_mulVec,Fin.sum_univ_two,factorBlock,sub_eq_add_neg]

noncomputable def pseudoOutcome (m : ℕ) (v w : ℝ) (y z : Row m → ℝ) : Row m → ℝ :=
  design m *ᵥ gls m v w y+covarianceFactor m v w *ᵥ z

theorem pseudo_pair_coordinates (m : ℕ) (v w : ℝ) (y z : Row m → ℝ) (j : Fin m) :
    (pseudoOutcome m v w y z (0,j)+pseudoOutcome m v w y z (1,j))/2 =
      gls m v w y 0+√v*z (0,j) ∧
    (pseudoOutcome m v w y z (0,j)-pseudoOutcome m v w y z (1,j))/2 =
      gls m v w y 1+√w*z (1,j) := by
  have hb : gls m v w y = ![gls m v w y 0,gls m v w y 1] := by
    ext i; fin_cases i <;> rfl
  simp only [pseudoOutcome,Pi.add_apply]
  rw [hb]
  simp only [design_mulVec,(factor_apply m v w z j).1,(factor_apply m v w z j).2]
  constructor <;> norm_num <;> ring

/-- The residual in the paper's pseudo-outcome definition is exactly
the ordinary GLS residual of that pseudo-outcome. -/
theorem pseudo_residual_identity (m : ℕ) (v w : ℝ) (y z : Row m → ℝ) :
    covarianceFactor m v w *ᵥ z-
      design m *ᵥ (gls m v w (pseudoOutcome m v w y z)-gls m v w y) =
    pseudoOutcome m v w y z-design m *ᵥ gls m v w (pseudoOutcome m v w y z) := by
  rw [Matrix.mulVec_sub,pseudoOutcome]
  abel

noncomputable def secondaryPath (m : ℕ) (v w : ℝ) (y z : Row m → ℝ) : BoundedPath ℝ :=
  let b := gls m v w y
  let y' := pseudoOutcome m v w y z
  indicatorSumPath (ordering m v w y (b 0) (b 1))
    (projection m *ᵥ (y'-design m *ᵥ gls m v w y')) ((√(2*m:ℝ))⁻¹/√(2*w))

theorem pseudo_gls_difference (m : ℕ) (hm : m ≠ 0) (v w : ℝ)
    (hv : v ≠ 0) (hw : w ≠ 0) (y z : Row m → ℝ) :
    gls m v w (pseudoOutcome m v w y z) 1 =
      gls m v w y 1+√w*((∑ j, z (1,j))/m) := by
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  rw [gls_eq_means m hm v w hv hw]
  simp only [Matrix.cons_val_one,Matrix.cons_val_fin_one,(pseudo_pair_coordinates m v w y z _).2,
    sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  field_simp

/-- The original secondary matrix statistic, with primary ordering
held fixed, equals the centered Gaussian-multiplier scalar statistic. -/
theorem secondary_eq_scalar (m : ℕ) (hm : m ≠ 0) (v w : ℝ)
    (hv : v ≠ 0) (hw : 0 < w) (y z : Row m → ℝ) (t : ℝ) :
    secondaryPath m v w y z t = (√m)⁻¹/2*∑ j,
      (z (1,j)-(∑ k, z (1,k))/m)*Paired.h (gls m v w y 1) t
        (gls m v w y 0+(1-w/v)*((y (0,j)+y (1,j))/2-gls m v w y 0)) := by
  have hs : √w ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  let y' := pseudoOutcome m v w y z
  have hb : gls m v w y' = ![gls m v w y' 0,gls m v w y' 1] := by
    ext i; fin_cases i <;> rfl
  change (√(2*m:ℝ))⁻¹/√(2*w)*∑ i,
    threshold (ordering m v w y (gls m v w y 0) (gls m v w y 1) i) t *
      (projection m *ᵥ (y'-design m *ᵥ gls m v w y')) i = _
  rw [hb,paired_normalization,Fintype.sum_prod_type,Fin.sum_univ_two,← sum_add_distrib,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  simp only [ordering_apply m v w hv hw.ne',projected_residual,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  change (1/√w)*((√(m:ℝ))⁻¹/2)*
    (threshold _ t*((y' (0,j)-y' (1,j))/2-gls m v w y' 1)+
      threshold _ t*(-((y' (0,j)-y' (1,j))/2-gls m v w y' 1))) = _
  rw [show (y' (0,j)-y' (1,j))/2 = gls m v w y 1+√w*z (1,j) from
    (pseudo_pair_coordinates m v w y z j).2,
    pseudo_gls_difference m hm v w hv hw.ne' y z]
  dsimp only [Paired.h]
  field_simp
  ring

noncomputable def fittedSecondary {E Ω : Type*} (useREML : Bool)
    (M D : ℕ → E → ℝ) (ξ : Fin 2 × ℕ → Ω → ℝ) (n : ℕ) (e : E) (ω : Ω) : BoundedPath ℝ :=
  let fit := ExampleLimits.fittedVariances useREML M D n e
  secondaryPath n fit.1 fit.2 (observations M D n e) (fun i ↦ ξ (i.1,i.2.val) ω)

theorem fitted_secondary_eq_scalar {E Ω : Type*} (useREML : Bool)
    (M D : ℕ → E → ℝ) (ξ : Fin 2 × ℕ → Ω → ℝ) (n : ℕ) (hn : n ≠ 0) (e : E)
    (hv : (ExampleLimits.fittedVariances useREML M D n e).1 ≠ 0)
    (hw : 0 < (ExampleLimits.fittedVariances useREML M D n e).2) (ω : Ω) :
    fittedSecondary useREML M D ξ n e ω =
      PairedBootstrap.fittedProcess useREML M D (fun j ↦ ξ (1,j)) n e ω := by
  have hp (j : Fin n) : (observations M D n e (0,j)+observations M D n e (1,j))/2 = M j.val e := by
    simp [observations]
  have hd (j : Fin n) : (observations M D n e (0,j)-observations M D n e (1,j))/2 = D j.val e := by
    simp [observations]
  ext t
  rw [fittedSecondary,secondary_eq_scalar n hn _ _ hv hw]
  simp only [gls_eq_means n hn _ _ hv hw.ne',Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,hp,hd]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ M j e),Fin.sum_univ_eq_sum_range (fun j ↦ D j e)]
  simp only [PairedBootstrap.fittedProcess,BridgeCoupling.paired_process_apply,
    Probability.sampleMean,Paired.h,threshold,← sub_le_iff_le_add,sub_eq_add_neg,neg_neg]

end PairedBootstrapMatrices
end ResidualProcesses
