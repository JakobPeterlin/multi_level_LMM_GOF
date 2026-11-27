import ResidualProcesses.Paired
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Full finite-design matrix identities for the paired random-intercept
model. Rows are indexed by (sign, group); no projection, inverse or GLS
identity is assumed. -/

open Matrix Finset
open scoped BigOperators Real

namespace ResidualProcesses
namespace PairedMatrices

abbrev Row (m : ℕ) := Fin 2 × Fin m

def design (m : ℕ) : Matrix (Row m) (Fin 2) ℝ :=
  fun i k ↦ (!![1,1;1,-1] : Matrix (Fin 2) (Fin 2) ℝ) i.1 k

def groupDesign (m : ℕ) : Matrix (Row m) (Fin m) ℝ :=
  fun i j ↦ if i.2 = j then 1 else 0

noncomputable def groupInverse (m : ℕ) : Matrix (Fin m) (Row m) ℝ :=
  fun j i ↦ if j = i.2 then 1/2 else 0

noncomputable def contrastBlock : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1/2,-1/2;-1/2,1/2]

noncomputable def projection (m : ℕ) : Matrix (Row m) (Row m) ℝ :=
  1-groupDesign m*groupInverse m

/-- The proposed random-intercept inverse is a left inverse. -/
theorem group_inverse_left (m : ℕ) : groupInverse m*groupDesign m = 1 := by
  ext i j
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
    groupInverse,groupDesign]
  by_cases hij : i = j
  · subst j; norm_num
  · simp [hij]

theorem group_projection_entries (m : ℕ) :
    groupDesign m*groupInverse m =
      Matrix.blockDiagonal (fun _ : Fin m ↦ (!![1/2,1/2;1/2,1/2] : Matrix (Fin 2) (Fin 2) ℝ)) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases k <;>
    simp [Matrix.mul_apply,groupDesign,groupInverse,Matrix.blockDiagonal_apply]

/-- All four defining Moore--Penrose equations hold for the explicit
random-intercept inverse. -/
theorem group_penrose_equations (m : ℕ) :
    groupDesign m*groupInverse m*groupDesign m = groupDesign m ∧
    groupInverse m*groupDesign m*groupInverse m = groupInverse m ∧
    (groupDesign m*groupInverse m).transpose = groupDesign m*groupInverse m ∧
    (groupInverse m*groupDesign m).transpose = groupInverse m*groupDesign m := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [Matrix.mul_assoc,group_inverse_left,Matrix.mul_one]
  · rw [group_inverse_left,Matrix.one_mul]
  · rw [group_projection_entries,Matrix.blockDiagonal_transpose]
    congr 1; funext j; ext i k
    fin_cases i <;> fin_cases k <;> norm_num [Matrix.transpose_apply]
  · rw [group_inverse_left,Matrix.transpose_one]

/-- The full residual projection consists of the derived contrast blocks. -/
theorem projection_blocks (m : ℕ) : projection m =
    Matrix.blockDiagonal (fun _ : Fin m ↦ contrastBlock) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [projection,group_projection_entries,Matrix.sub_apply,
    Matrix.one_apply,Matrix.blockDiagonal_apply,Prod.mk.injEq]
  by_cases hjl : j = l
  · subst l
    fin_cases i <;> fin_cases k <;> norm_num [contrastBlock]
  · simp [hjl]

theorem block_mulVec (m : ℕ) (A : Fin m → Matrix (Fin 2) (Fin 2) ℝ)
    (y : Row m → ℝ) (i : Fin 2) (j : Fin m) :
    (Matrix.blockDiagonal A *ᵥ y) (i,j) = ∑ k, A j i k*y (k,j) := by
  simp [Matrix.mulVec, dotProduct,Fintype.sum_prod_type,Matrix.blockDiagonal_apply]

theorem projection_apply (m : ℕ) (y : Row m → ℝ) (j : Fin m) :
    (projection m *ᵥ y) (0,j) = (y (0,j)-y (1,j))/2 ∧
    (projection m *ᵥ y) (1,j) = (y (1,j)-y (0,j))/2 := by
  rw [projection_blocks]
  simp only [block_mulVec,Fin.sum_univ_two]
  constructor <;> norm_num [contrastBlock] <;> ring

noncomputable def covarianceBlock (v w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![v+w,v-w;v-w,v+w]

noncomputable def inverseBlock (v w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1/(4*v)+1/(4*w),1/(4*v)-1/(4*w);
     1/(4*v)-1/(4*w),1/(4*v)+1/(4*w)]

noncomputable def covariance (m : ℕ) (v w : ℝ) : Matrix (Row m) (Row m) ℝ :=
  Matrix.blockDiagonal (fun _ : Fin m ↦ covarianceBlock v w)

noncomputable def randomCovariance (m : ℕ) (v w : ℝ) : Matrix (Row m) (Row m) ℝ :=
  (v-w) • (groupDesign m*(groupDesign m).transpose)

/-- The covariance is precisely the observation-error covariance plus
the random-intercept covariance constructed from the group design. -/
theorem covariance_decomposition (m : ℕ) (v w : ℝ) :
    covariance m v w = (2*w) • (1 : Matrix (Row m) (Row m) ℝ)+randomCovariance m v w := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [covariance,Matrix.blockDiagonal_apply,randomCovariance,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply,groupDesign,
    Matrix.one_apply,Prod.mk.injEq]
  by_cases hjl : j = l
  · subst l
    fin_cases i <;> fin_cases k <;> simp [covarianceBlock] <;> ring
  · simp [hjl]

/-- The explicit block inverse is the actual matrix inverse. -/
theorem covariance_inverse (m : ℕ) (v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    (covariance m v w)⁻¹ = Matrix.blockDiagonal (fun _ : Fin m ↦ inverseBlock v w) := by
  apply Matrix.inv_eq_right_inv
  rw [covariance,← Matrix.blockDiagonal_mul]
  simp only [covarianceBlock,inverseBlock,Paired.pair_covariance_inverse v w hv hw]
  exact Matrix.blockDiagonal_one

noncomputable def blup (m : ℕ) (v w : ℝ) : Matrix (Row m) (Row m) ℝ :=
  randomCovariance m v w*(covariance m v w)⁻¹

theorem blup_blocks (m : ℕ) (v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    blup m v w = Matrix.blockDiagonal (fun _ : Fin m ↦
      (!![(1-w/v)/2,(1-w/v)/2;(1-w/v)/2,(1-w/v)/2] : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hr : randomCovariance m v w = Matrix.blockDiagonal (fun _ : Fin m ↦
      (!![v-w,v-w;v-w,v-w] : Matrix (Fin 2) (Fin 2) ℝ)) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases k <;>
      simp [randomCovariance,Matrix.smul_apply,Matrix.mul_apply,Matrix.transpose_apply,
        groupDesign,Matrix.blockDiagonal_apply]
  rw [blup,hr,covariance_inverse m v w hv hw,← Matrix.blockDiagonal_mul]
  simp only [inverseBlock,Paired.pair_blup_matrix v w hv hw]

theorem blup_apply (m : ℕ) (v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0)
    (y : Row m → ℝ) (i : Fin 2) (j : Fin m) :
    (blup m v w *ᵥ y) (i,j) = (1-w/v)*(y (0,j)+y (1,j))/2 := by
  rw [blup_blocks m v w hv hw,block_mulVec,Fin.sum_univ_two]
  fin_cases i <;> norm_num <;> ring

noncomputable def gls (m : ℕ) (v w : ℝ) (y : Row m → ℝ) : Fin 2 → ℝ :=
  ((design m).transpose*(covariance m v w)⁻¹*design m)⁻¹ *ᵥ
    ((design m).transpose *ᵥ ((covariance m v w)⁻¹ *ᵥ y))

/-- Using the paper's relative covariance V=I+C gives exactly the same
BLUP map as using the physical covariance sigma squared times V. -/
theorem relative_blup_eq (m : ℕ) (v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    ((2*w)⁻¹ • randomCovariance m v w)*
      (1+(2*w)⁻¹ • randomCovariance m v w)⁻¹ = blup m v w := by
  have hs : (2*w) ≠ 0 := mul_ne_zero (by norm_num) hw
  have hV : (1 : Matrix (Row m) (Row m) ℝ)+(2*w)⁻¹ • randomCovariance m v w =
      (2*w)⁻¹ • covariance m v w := by
    rw [covariance_decomposition,smul_add,smul_smul,inv_mul_cancel₀ hs,one_smul]
  have hS : covariance m v w*(covariance m v w)⁻¹ = 1 := by
    rw [covariance_inverse m v w hv hw,covariance,← Matrix.blockDiagonal_mul]
    simp only [covarianceBlock,inverseBlock,Paired.pair_covariance_inverse v w hv hw]
    exact Matrix.blockDiagonal_one
  have hinv : ((2*w)⁻¹ • covariance m v w)⁻¹ = (2*w) • (covariance m v w)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ hs,one_smul,hS]
  rw [hV,hinv,Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ hs,one_smul]
  rfl

theorem weighted_transpose (m : ℕ) (v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    (design m).transpose*(covariance m v w)⁻¹ =
      Matrix.of (fun k i ↦ (!![1/(2*v),1/(2*v);1/(2*w),-1/(2*w)] :
        Matrix (Fin 2) (Fin 2) ℝ) k i.1) := by
  rw [covariance_inverse m v w hv hw]
  ext k ⟨i,j⟩
  fin_cases k <;> fin_cases i <;>
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
      Matrix.transpose_apply,design,Matrix.blockDiagonal_apply,inverseBlock]
    <;> field_simp <;> ring

theorem gls_gram (m : ℕ) (v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    (design m).transpose*(covariance m v w)⁻¹*design m =
      (!![(m:ℝ)/v,0;0,(m:ℝ)/w] : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [weighted_transpose m v w hv hw]
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,design]
    <;> field_simp <;> ring

theorem gls_gram_inverse (m : ℕ) (hm : m ≠ 0) (v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    ((design m).transpose*(covariance m v w)⁻¹*design m)⁻¹ =
      (!![v/(m:ℝ),0;0,w/(m:ℝ)] : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  rw [gls_gram m v w hv hw]
  apply Matrix.inv_eq_right_inv
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two]
    <;> field_simp

/-- GLS with any admissible fitted covariance yields the pair sample
means. This computes the full matrix formula, rather than assuming the
normal equations or a sample-mean estimator. -/
theorem gls_eq_means (m : ℕ) (hm : m ≠ 0) (v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0)
    (y : Row m → ℝ) :
    gls m v w y = ![(∑ j, (y (0,j)+y (1,j))/2)/m,
      (∑ j, (y (0,j)-y (1,j))/2)/m] := by
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  rw [gls,gls_gram_inverse m hm v w hv hw,
    Matrix.mulVec_mulVec y (design m).transpose,weighted_transpose m v w hv hw]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,
      sum_add_distrib,sum_sub_distrib,← sum_div,← mul_sum]
    <;> field_simp
  all_goals ring

/-- A nonzero common covariance scale cancels in GLS. -/
theorem gls_covariance_scale {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (X : Matrix ι κ ℝ)
    (hA : A*A⁻¹ = 1)
    (hG : (X.transpose*A⁻¹*X)*(X.transpose*A⁻¹*X)⁻¹ = 1)
    (c : ℝ) (hc : c ≠ 0) (y : ι → ℝ) :
    (X.transpose*(c • A)⁻¹*X)⁻¹ *ᵥ (X.transpose *ᵥ ((c • A)⁻¹ *ᵥ y)) =
      (X.transpose*A⁻¹*X)⁻¹ *ᵥ (X.transpose *ᵥ (A⁻¹ *ᵥ y)) := by
  have hinv : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ hc,one_smul,hA]
  have hginv : (c⁻¹ • (X.transpose*A⁻¹*X))⁻¹ = c • (X.transpose*A⁻¹*X)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ hc,one_smul,hG]
  rw [hinv,Matrix.mul_smul,Matrix.smul_mul,hginv,Matrix.smul_mulVec,
    Matrix.smul_mulVec,Matrix.mulVec_smul,Matrix.mulVec_smul,smul_smul,mul_inv_cancel₀ hc,one_smul]

/-- The relative-covariance GLS convention of the paper is the same
sample-mean estimator already computed with the physical covariance. -/
theorem relative_gls_eq (m : ℕ) (hm : m ≠ 0) (v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0)
    (y : Row m → ℝ) :
    let V : Matrix (Row m) (Row m) ℝ := 1+(2*w)⁻¹ • randomCovariance m v w
    ((design m).transpose*V⁻¹*design m)⁻¹ *ᵥ ((design m).transpose *ᵥ (V⁻¹ *ᵥ y)) =
      gls m v w y := by
  have hs : (2*w) ≠ 0 := mul_ne_zero (by norm_num) hw
  have hV : (1 : Matrix (Row m) (Row m) ℝ)+(2*w)⁻¹ • randomCovariance m v w =
      (2*w)⁻¹ • covariance m v w := by
    rw [covariance_decomposition,smul_add,smul_smul,inv_mul_cancel₀ hs,one_smul]
  have hS : covariance m v w*(covariance m v w)⁻¹ = 1 := by
    rw [covariance_inverse m v w hv hw,covariance,← Matrix.blockDiagonal_mul]
    simp only [covarianceBlock,inverseBlock,Paired.pair_covariance_inverse v w hv hw]
    exact Matrix.blockDiagonal_one
  have hG : ((design m).transpose*(covariance m v w)⁻¹*design m)*
      ((design m).transpose*(covariance m v w)⁻¹*design m)⁻¹ = 1 := by
    rw [gls_gram_inverse m hm v w hv hw,gls_gram m v w hv hw]
    have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast hm
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp
  dsimp only
  rw [hV]
  exact gls_covariance_scale _ _ hS hG _ (inv_ne_zero hs) y

theorem design_mulVec (m : ℕ) (a β : ℝ) (i : Fin 2) (j : Fin m) :
    (design m *ᵥ ![a,β]) (i,j) = (![a+β,a-β] : Fin 2 → ℝ) i := by
  fin_cases i <;> simp [design,Matrix.mulVec,dotProduct,Fin.sum_univ_two,sub_eq_add_neg]

/-- The fixed-effect design has independent columns as soon as there
is one observed pair. -/
theorem design_injective (m : ℕ) (hm : m ≠ 0) :
    Function.Injective (fun b : Fin 2 → ℝ ↦ design m *ᵥ b) := by
  intro b c h
  let j : Fin m := ⟨0,Nat.pos_of_ne_zero hm⟩
  have hp := congrFun h (0,j)
  have hn := congrFun h (1,j)
  simp [design,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at hp hn
  ext i
  fin_cases i <;> dsimp <;> linarith

/-- The verified equations identify the random-intercept inverse
uniquely, not just a convenient generalized inverse. -/
theorem group_inverse_unique (m : ℕ) (J : Matrix (Fin m) (Row m) ℝ)
    (hGJG : groupDesign m*J*groupDesign m = groupDesign m)
    (hSymm : (groupDesign m*J).transpose = groupDesign m*J) :
    J = groupInverse m := by
  have hJG : J*groupDesign m = 1 := by
    have h := congrArg (fun A ↦ groupInverse m*A) hGJG
    simpa only [← Matrix.mul_assoc,group_inverse_left,Matrix.one_mul] using h
  have hSymm₀ := (group_penrose_equations m).2.2.1
  have hprod : (groupDesign m*J)*(groupDesign m*groupInverse m) =
      groupDesign m*groupInverse m := by
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc J, hJG,Matrix.one_mul]
  have hrev := congrArg Matrix.transpose hprod
  rw [Matrix.transpose_mul,hSymm₀,hSymm] at hrev
  have hsame : groupDesign m*J = groupDesign m*groupInverse m := by
    simpa only [Matrix.mul_assoc,← Matrix.mul_assoc (groupInverse m),
      group_inverse_left,Matrix.one_mul] using hrev
  have h := congrArg (fun A ↦ groupInverse m*A) hsame
  simpa only [← Matrix.mul_assoc,group_inverse_left,Matrix.one_mul] using h

noncomputable def ordering (m : ℕ) (v w : ℝ) (y : Row m → ℝ) (a β : ℝ) : Row m → ℝ :=
  design m *ᵥ ![a,β]+blup m v w *ᵥ (y-design m *ᵥ ![a,β])

theorem ordering_apply (m : ℕ) (v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0)
    (y : Row m → ℝ) (a β : ℝ) (i : Fin 2) (j : Fin m) :
    ordering m v w y a β (i,j) =
      (![a+(1-w/v)*((y (0,j)+y (1,j))/2-a)+β,
        a+(1-w/v)*((y (0,j)+y (1,j))/2-a)-β] : Fin 2 → ℝ) i := by
  simp only [ordering,Pi.add_apply,blup_apply m v w hv hw,Pi.sub_apply,design_mulVec]
  fin_cases i <;> norm_num <;> ring

theorem projected_residual (m : ℕ) (y : Row m → ℝ) (a β : ℝ) (j : Fin m) :
    (projection m *ᵥ (y-design m *ᵥ ![a,β])) (0,j) = (y (0,j)-y (1,j))/2-β ∧
    (projection m *ᵥ (y-design m *ᵥ ![a,β])) (1,j) = -((y (0,j)-y (1,j))/2-β) := by
  have h := projection_apply m (y-design m *ᵥ ![a,β]) j
  simp only [Pi.sub_apply,design_mulVec] at h
  constructor
  · rw [h.1]; norm_num; ring
  · rw [h.2]; norm_num; ring

/-- The paper's normalization n=2m and sigma squared=2w. -/
theorem paired_normalization (m : ℕ) (w : ℝ) :
    (√(2*m:ℝ))⁻¹/√(2*w) = (1/√w)*((√(m:ℝ))⁻¹/2) := by
  have h₂ : √(2:ℝ)*√(2:ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
  have heq : √(2*m:ℝ)*√(2*w) = 2*√(m:ℝ)*√w := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    calc
      _ = (√(2:ℝ)*√(2:ℝ))*√(m:ℝ)*√w := by ring
      _ = _ := by rw [h₂]
  calc
    _ = (√(2*m:ℝ)*√(2*w))⁻¹ := by simp only [mul_inv,div_eq_mul_inv]
    _ = (2*√(m:ℝ)*√w)⁻¹ := by rw [heq]
    _ = _ := by simp only [mul_inv,div_eq_mul_inv,one_mul]; ring

/-- The original indicator-vector matrix statistic, evaluated using GLS
and the full random-intercept BLUP and residual projection. -/
noncomputable def statistic (m : ℕ) (v w : ℝ) (y : Row m → ℝ) (t : ℝ) : ℝ :=
  let b := gls m v w y
  (√(2*m:ℝ))⁻¹/√(2*w) *
    ∑ i, threshold (ordering m v w y (b 0) (b 1) i) t *
      (projection m *ᵥ (y-design m *ᵥ b)) i

/-- Before fitting any particular covariance formula, the full matrix
statistic equals the scalar paired formula for every nonsingular fit. -/
theorem statistic_eq_scalar (m : ℕ) (hm : m ≠ 0) (v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0)
    (y : Row m → ℝ) (t : ℝ) :
    let a := (∑ j, (y (0,j)+y (1,j))/2)/m
    let β := (∑ j, (y (0,j)-y (1,j))/2)/m
    statistic m v w y t = (1/√w)*((√(m:ℝ))⁻¹/2)*
      ∑ j, ((y (0,j)-y (1,j))/2-β)*
        Paired.h β t (a+(1-w/v)*((y (0,j)+y (1,j))/2-a)) := by
  dsimp only
  rw [statistic,gls_eq_means m hm v w hv hw,paired_normalization]
  congr 1
  rw [Fintype.sum_prod_type,Fin.sum_univ_two,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [ordering_apply m v w hv hw,projected_residual,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  dsimp only [Paired.h]
  ring

end PairedMatrices
end ResidualProcesses
