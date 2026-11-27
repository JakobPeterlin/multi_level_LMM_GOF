import ResidualProcesses.ProjectionGeometry
import Mathlib.Analysis.Matrix.Spectrum

/-! Constructing Moore--Penrose inverses of arbitrary finite real
matrices from the spectral theorem, including rank-deficient matrices. -/

open Matrix Unitary
open scoped Real

namespace ResidualProcesses
namespace GeneralPenrose

open GeneralProjection ProjectionGeometry

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

noncomputable def symmetricInverse (A : Matrix κ κ ℝ) (hA : A.IsHermitian) : Matrix κ κ ℝ :=
  conjStarAlgAut ℝ _ hA.eigenvectorUnitary (Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹))

theorem symmetric_inverse_symmetric (A : Matrix κ κ ℝ) (hA : A.IsHermitian) :
    (symmetricInverse A hA).transpose = symmetricInverse A hA := by
  simp only [symmetricInverse,conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_mul,
    Matrix.diagonal_transpose,Matrix.transpose_transpose,Matrix.mul_assoc]

theorem symmetric_inverse_equations (A : Matrix κ κ ℝ) (hA : A.IsHermitian) :
    A*symmetricInverse A hA*A = A ∧
    symmetricInverse A hA*A*symmetricInverse A hA = symmetricInverse A hA ∧
    A*symmetricInverse A hA = symmetricInverse A hA*A := by
  let φ := conjStarAlgAut ℝ _ hA.eigenvectorUnitary
  let d := Matrix.diagonal hA.eigenvalues
  let e := Matrix.diagonal (fun i ↦ (hA.eigenvalues i)⁻¹)
  have hAeq : A = φ d := by
    simpa only [Function.comp_def,RCLike.ofReal_real_eq_id,id_eq] using hA.spectral_theorem
  have hJeq : symmetricInverse A hA = φ e := rfl
  have hde : d*e*d = d := by
    dsimp [d,e]
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : hA.eigenvalues i = 0 <;> simp [h]
  have hed : e*d*e = e := by
    dsimp [d,e]
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : hA.eigenvalues i = 0 <;> simp [h]
  have hcomm : d*e = e*d := by
    dsimp [d,e]
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  rw [hJeq,hAeq]
  refine ⟨?_,?_,?_⟩
  · rw [← map_mul,← map_mul,hde]
  · rw [← map_mul,← map_mul,hed]
  · rw [← map_mul,← map_mul,hcomm]

noncomputable def gramInverse (Y : Matrix ι κ ℝ) : Matrix κ κ ℝ :=
  symmetricInverse (Y.transpose*Y)
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self Y).isHermitian)

omit [DecidableEq ι] in
theorem gram_inverse_symmetric (Y : Matrix ι κ ℝ) :
    (gramInverse Y).transpose = gramInverse Y := symmetric_inverse_symmetric _ _

omit [DecidableEq ι] in
theorem gram_inverse_equations (Y : Matrix ι κ ℝ) :
    (Y.transpose*Y)*gramInverse Y*(Y.transpose*Y) = Y.transpose*Y ∧
    gramInverse Y*(Y.transpose*Y)*gramInverse Y = gramInverse Y ∧
    (Y.transpose*Y)*gramInverse Y = gramInverse Y*(Y.transpose*Y) :=
  symmetric_inverse_equations _ _

omit [DecidableEq ι] in
theorem gram_factor_identity (Y : Matrix ι κ ℝ) :
    Y*gramInverse Y*Y.transpose*Y = Y := by
  have hzero : (Y.transpose*Y)*(gramInverse Y*(Y.transpose*Y)-1) = 0 := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc,(gram_inverse_equations Y).1,Matrix.mul_one,sub_self]
  have h := (Matrix.conjTranspose_mul_self_mul_eq_zero Y
    (gramInverse Y*(Y.transpose*Y)-1)).mp (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hzero)
  rw [Matrix.mul_sub,Matrix.mul_one] at h
  simpa only [Matrix.mul_assoc] using sub_eq_zero.mp h

noncomputable def pseudoinverse (Y : Matrix ι κ ℝ) : Matrix κ ι ℝ :=
  gramInverse Y*Y.transpose

omit [DecidableEq ι] in
/-- All four Moore--Penrose equations are conclusions for the
constructed inverse, with no rank assumption. -/
theorem penrose_equations (Y : Matrix ι κ ℝ) :
    Y*pseudoinverse Y*Y = Y ∧
    pseudoinverse Y*Y*pseudoinverse Y = pseudoinverse Y ∧
    (Y*pseudoinverse Y).transpose = Y*pseudoinverse Y ∧
    (pseudoinverse Y*Y).transpose = pseudoinverse Y*Y := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [pseudoinverse,Matrix.mul_assoc] using gram_factor_identity Y
  · have h := congrArg (fun A : Matrix κ κ ℝ ↦ A*Y.transpose) (gram_inverse_equations Y).2.1
    simpa only [pseudoinverse,Matrix.mul_assoc] using h
  · simp only [pseudoinverse,Matrix.transpose_mul,Matrix.transpose_transpose,
      gram_inverse_symmetric,Matrix.mul_assoc]
  · simpa only [pseudoinverse,Matrix.transpose_mul,Matrix.transpose_transpose,
      gram_inverse_symmetric,Matrix.mul_assoc] using (gram_inverse_equations Y).2.2

theorem residual_pseudoinverse_formula (Y : Matrix ι κ ℝ) :
    residualMatrix Y = 1-Y*pseudoinverse Y :=
  (penrose_residual_eq Y (pseudoinverse Y) (penrose_equations Y).1 (penrose_equations Y).2.2.1).symm

/-- The defining equations identify the constructed inverse uniquely. -/
theorem pseudoinverse_unique (Y : Matrix ι κ ℝ) (J : Matrix κ ι ℝ)
    (hYJY : Y*J*Y = Y) (hJYJ : J*Y*J = J)
    (hYJ : (Y*J).transpose = Y*J) (hJY : (J*Y).transpose = J*Y) :
    J = pseudoinverse Y := by
  let K := pseudoinverse Y
  obtain ⟨hYKY,hKYK,hYK,hKY⟩ := penrose_equations Y
  have hleft : Y*J = Y*K := by
    have h := (penrose_residual_eq Y J hYJY hYJ).trans
      (penrose_residual_eq Y K hYKY hYK).symm
    exact sub_right_injective h
  have hright : J*Y = K*Y := by
    have hJt : Y.transpose*J.transpose*Y.transpose = Y.transpose := by
      simpa only [Matrix.transpose_mul,Matrix.mul_assoc] using congrArg Matrix.transpose hYJY
    have hKt : Y.transpose*K.transpose*Y.transpose = Y.transpose := by
      simpa only [Matrix.transpose_mul,Matrix.mul_assoc] using congrArg Matrix.transpose hYKY
    have hJs : (Y.transpose*J.transpose).transpose = Y.transpose*J.transpose := by
      simpa only [Matrix.transpose_mul,Matrix.transpose_transpose] using hJY.symm
    have hKs : (Y.transpose*K.transpose).transpose = Y.transpose*K.transpose := by
      simpa only [Matrix.transpose_mul,Matrix.transpose_transpose] using hKY.symm
    have h := (penrose_residual_eq Y.transpose J.transpose hJt hJs).trans
      (penrose_residual_eq Y.transpose K.transpose hKt hKs).symm
    have hh := congrArg Matrix.transpose (sub_right_injective h)
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose] using hh
  calc
    J = J*Y*J := hJYJ.symm
    _ = K*Y*J := by rw [hright]
    _ = K*Y*K := by rw [Matrix.mul_assoc,hleft,← Matrix.mul_assoc]
    _ = K := hKYK

omit [DecidableEq ι] in
theorem gram_inverse_is_pseudoinverse (Y : Matrix ι κ ℝ) :
    gramInverse Y = pseudoinverse (Y.transpose*Y) := by
  obtain ⟨hKJK,hJKJ,hcomm⟩ := gram_inverse_equations Y
  apply pseudoinverse_unique (Y.transpose*Y) (gramInverse Y) hKJK hJKJ
  · simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,gram_inverse_symmetric] using hcomm.symm
  · simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,gram_inverse_symmetric] using hcomm

theorem residual_gram_formula (Y : Matrix ι κ ℝ) :
    residualMatrix Y = 1-Y*pseudoinverse (Y.transpose*Y)*Y.transpose := by
  rw [residual_pseudoinverse_formula,pseudoinverse,gram_inverse_is_pseudoinverse,Matrix.mul_assoc]

theorem augmented_gram_formula {p : Type*} [Fintype p] [DecidableEq p]
    (G : Matrix ι κ ℝ) (X : Matrix ι p ℝ) :
    residualMatrix (Matrix.fromCols G X) = residualMatrix G-
      residualMatrix G*X*pseudoinverse (X.transpose*residualMatrix G*X)*X.transpose*residualMatrix G := by
  have hgram : (residualMatrix G*X).transpose*(residualMatrix G*X) =
      X.transpose*residualMatrix G*X := by
    rw [Matrix.transpose_mul,residual_matrix_symmetric,← Matrix.mul_assoc,
      Matrix.mul_assoc X.transpose,residual_matrix_idempotent]
  rw [sequential_projection,residual_gram_formula (residualMatrix G*X),hgram,
    Matrix.transpose_mul,residual_matrix_symmetric]
  simp only [Matrix.mul_assoc]
  abel

end GeneralPenrose
end ResidualProcesses
