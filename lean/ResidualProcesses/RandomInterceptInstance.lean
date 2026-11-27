import ResidualProcesses.GeneralProjection
import Mathlib.Algebra.Order.Chebyshev

/-! The random-intercept instance of the proposition "ML and REML with bounded
group sizes": `n` observations in `m` groups with group label `g`, variance
ratio `c = τ²/σ² ≥ 0`. All matrices are block diagonal with blocks a scalar
multiple of the within-group averaging matrix, so the BLUP matrix
`H(c) = C V(c)⁻¹`, its derivative, the inverse `V(c)⁻¹ = I − H(c)` and the
whitening matrix `V(c)^{-1/2}` are explicit. Everything here is finite
dimensional linear algebra plus scalar inequalities. -/

open Matrix
open scoped BigOperators

namespace ResidualProcesses
namespace RandomInterceptInstance

noncomputable section

variable {n m : ℕ} (g : Fin n → Fin m)

/-- Group sizes. -/
def cnt (j : Fin m) : ℕ := (Finset.univ.filter (fun i ↦ g i = j)).card

/-- The group indicator matrix. -/
def Z : Matrix (Fin n) (Fin m) ℝ := fun i j ↦ if g i = j then 1 else 0

/-- The within-group averaging matrix. -/
def A : Matrix (Fin n) (Fin n) ℝ :=
  fun i i' ↦ if g i = g i' then ((cnt g (g i) : ℝ))⁻¹ else 0

/-- `diag_g(f_g A_g)`: the block diagonal matrix with scalar multiples of the averaging
blocks. -/
def blockMatrix (f : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i i' ↦ f (g i) * A g i i'

def kappa (c : ℝ) (j : Fin m) : ℝ := (cnt g j : ℝ) * c / (1 + (cnt g j : ℝ) * c)

def kappaDeriv (c : ℝ) (j : Fin m) : ℝ := (cnt g j : ℝ) / (1 + (cnt g j : ℝ) * c)^2

/-- The BLUP matrix `H(c) = C V(c)⁻¹`. -/
def H (c : ℝ) : Matrix (Fin n) (Fin n) ℝ := blockMatrix g (kappa g c)

/-- `∂_c H(c)`. -/
def Hderiv (c : ℝ) : Matrix (Fin n) (Fin n) ℝ := blockMatrix g (kappaDeriv g c)

/-- The relative covariance `V(c) = I + c Z Zᵀ`. -/
def V (c : ℝ) : Matrix (Fin n) (Fin n) ℝ := 1 + c • (Z g * (Z g).transpose)

def aCoef (c : ℝ) (j : Fin m) : ℝ :=
  1 - (Real.sqrt (1 + (cnt g j : ℝ) * c))⁻¹

def aCoefDeriv (c : ℝ) (j : Fin m) : ℝ :=
  (cnt g j : ℝ) / 2 * ((Real.sqrt (1 + (cnt g j : ℝ) * c))^3)⁻¹

/-- The whitening matrix `V(c)^{-1/2}`. -/
def W (c : ℝ) : Matrix (Fin n) (Fin n) ℝ := 1 - blockMatrix g (aCoef g c)

/-! ### Structure of the blocks -/

theorem cnt_pos (i : Fin n) : 0 < cnt g (g i) :=
  Finset.card_pos.2 ⟨i, by simp⟩

theorem cnt_ne_zero (i : Fin n) : (cnt g (g i) : ℝ) ≠ 0 := by
  exact_mod_cast (cnt_pos g i).ne'

theorem cnt_nonneg (j : Fin m) : (0 : ℝ) ≤ cnt g j := Nat.cast_nonneg _

theorem ZZt_apply (i i' : Fin n) :
    (Z g * (Z g).transpose) i i' = if g i = g i' then 1 else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Z]
  rcases eq_or_ne (g i) (g i') with h | h
  · simp [h]
  · simp [h]

theorem A_apply (i i' : Fin n) :
    A g i i' = if g i = g i' then ((cnt g (g i) : ℝ))⁻¹ else 0 := rfl

theorem blockMatrix_apply (f : Fin m → ℝ) (i i' : Fin n) :
    blockMatrix g f i i' = f (g i) * A g i i' := rfl

theorem A_eq : A g = blockMatrix g (fun _ ↦ 1) := by
  ext i i'
  simp [blockMatrix]

theorem blockMatrix_congr {f f' : Fin m → ℝ} (h : ∀ j, f j = f' j) :
    blockMatrix g f = blockMatrix g f' := by
  ext i i'
  simp only [blockMatrix, h]

theorem blockMatrix_add (f f' : Fin m → ℝ) :
    blockMatrix g f + blockMatrix g f' = blockMatrix g (fun j ↦ f j + f' j) := by
  ext i i'
  simp only [Matrix.add_apply, blockMatrix]
  ring

theorem blockMatrix_sub (f f' : Fin m → ℝ) :
    blockMatrix g f - blockMatrix g f' = blockMatrix g (fun j ↦ f j - f' j) := by
  ext i i'
  simp only [Matrix.sub_apply, blockMatrix]
  ring

theorem blockMatrix_smul (a : ℝ) (f : Fin m → ℝ) :
    a • blockMatrix g f = blockMatrix g (fun j ↦ a * f j) := by
  ext i i'
  simp only [Matrix.smul_apply, blockMatrix, smul_eq_mul]
  ring

theorem blockMatrix_neg (f : Fin m → ℝ) :
    -blockMatrix g f = blockMatrix g (fun j ↦ -f j) := by
  ext i i'
  simp only [Matrix.neg_apply, blockMatrix]
  ring

theorem blockMatrix_zero : blockMatrix g (fun _ ↦ (0 : ℝ)) = 0 := by
  ext i i'
  simp [blockMatrix]

theorem blockMatrix_transpose (f : Fin m → ℝ) :
    (blockMatrix g f).transpose = blockMatrix g f := by
  ext i i'
  simp only [Matrix.transpose_apply, blockMatrix, A]
  rcases eq_or_ne (g i) (g i') with h | h
  · simp [h]
  · simp [h, Ne.symm h]

/-- The rows of the averaging matrix sum to one. -/
theorem sum_A_row (i : Fin n) : ∑ i', A g i i' = 1 := by
  have h1 : ∑ i', A g i i' = ∑ i', (if g i' = g i then ((cnt g (g i) : ℝ))⁻¹ else 0) := by
    apply Finset.sum_congr rfl
    intro i' _
    simp only [A]
    rcases eq_or_ne (g i) (g i') with h | h
    · simp [h]
    · simp [h, Ne.symm h]
  rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (cnt_ne_zero g i)

theorem blockMatrix_mul (f f' : Fin m → ℝ) :
    blockMatrix g f * blockMatrix g f' = blockMatrix g (fun j ↦ f j * f' j) := by
  ext i i'
  simp only [Matrix.mul_apply, blockMatrix]
  have h1 : ∀ i'', f (g i) * A g i i'' * (f' (g i'') * A g i'' i') =
      f (g i) * f' (g i) * A g i i' * A g i i'' := by
    intro i''
    simp only [A]
    rcases eq_or_ne (g i) (g i'') with h | h
    · simp only [h, ite_true]
      ring
    · simp [h]
  simp only [h1]
  rw [← Finset.mul_sum, sum_A_row, mul_one]

theorem A_mul_A : A g * A g = A g := by
  rw [A_eq, blockMatrix_mul]
  exact blockMatrix_congr g (fun _ ↦ by ring)

theorem ZZt_eq : Z g * (Z g).transpose = blockMatrix g (fun j ↦ (cnt g j : ℝ)) := by
  ext i i'
  rw [ZZt_apply]
  simp only [blockMatrix, A]
  rcases eq_or_ne (g i) (g i') with h | h
  · simp only [h, ite_true]
    rw [mul_inv_cancel₀ (cnt_ne_zero g i')]
  · simp [h]


/-! ### The inverse, the BLUP matrix and the square root -/

theorem one_add_cnt_mul_pos (c : ℝ) (hc : 0 ≤ c) (j : Fin m) :
    0 < 1 + (cnt g j : ℝ) * c := by
  have := mul_nonneg (cnt_nonneg g j) hc
  linarith

theorem one_le_one_add_cnt_mul (c : ℝ) (hc : 0 ≤ c) (j : Fin m) :
    1 ≤ 1 + (cnt g j : ℝ) * c := by
  have := mul_nonneg (cnt_nonneg g j) hc
  linarith

/-- The key scalar identity `κ (1 + cnt c) = cnt c`. -/
theorem kappa_mul (c : ℝ) (hc : 0 ≤ c) (j : Fin m) :
    kappa g c j * (1 + (cnt g j : ℝ) * c) = (cnt g j : ℝ) * c := by
  unfold kappa
  exact div_mul_cancel₀ _ (one_add_cnt_mul_pos g c hc j).ne'

theorem V_eq (c : ℝ) : V g c = 1 + blockMatrix g (fun j ↦ c * (cnt g j : ℝ)) := by
  rw [V, ZZt_eq, blockMatrix_smul]

theorem V_mul_blockMatrix (c : ℝ) (f : Fin m → ℝ) :
    V g c * blockMatrix g f = blockMatrix g (fun j ↦ (1 + (cnt g j : ℝ) * c) * f j) := by
  rw [V_eq, Matrix.add_mul, Matrix.one_mul, blockMatrix_mul, blockMatrix_add]
  exact blockMatrix_congr g (fun j ↦ by ring)

theorem blockMatrix_mul_V (c : ℝ) (f : Fin m → ℝ) :
    blockMatrix g f * V g c = blockMatrix g (fun j ↦ (1 + (cnt g j : ℝ) * c) * f j) := by
  rw [V_eq, Matrix.mul_add, Matrix.mul_one, blockMatrix_mul, blockMatrix_add]
  exact blockMatrix_congr g (fun j ↦ by ring)

theorem V_mul_one_sub_H (c : ℝ) (hc : 0 ≤ c) : V g c * (1 - H g c) = 1 := by
  rw [Matrix.mul_sub, Matrix.mul_one, H, V_mul_blockMatrix, V_eq]
  have h : blockMatrix g (fun j ↦ (1 + (cnt g j : ℝ) * c) * kappa g c j) =
      blockMatrix g (fun j ↦ c * (cnt g j : ℝ)) :=
    blockMatrix_congr g (fun j ↦ by rw [mul_comm, kappa_mul g c hc j]; ring)
  rw [h]
  abel

theorem one_sub_H_mul_V (c : ℝ) (hc : 0 ≤ c) : (1 - H g c) * V g c = 1 := by
  rw [Matrix.sub_mul, Matrix.one_mul, H, blockMatrix_mul_V, V_eq]
  have h : blockMatrix g (fun j ↦ (1 + (cnt g j : ℝ) * c) * kappa g c j) =
      blockMatrix g (fun j ↦ c * (cnt g j : ℝ)) :=
    blockMatrix_congr g (fun j ↦ by rw [mul_comm, kappa_mul g c hc j]; ring)
  rw [h]
  abel

theorem V_inv (c : ℝ) (hc : 0 ≤ c) : (V g c)⁻¹ = 1 - H g c :=
  Matrix.inv_eq_right_inv (V_mul_one_sub_H g c hc)

/-- `H` is the BLUP matrix `C V⁻¹` of the paper, with `C = c Z Zᵀ`. -/
theorem H_eq_C_mul_Vinv (c : ℝ) (hc : 0 ≤ c) :
    H g c = (c • (Z g * (Z g).transpose)) * (V g c)⁻¹ := by
  rw [V_inv g c hc, H, ZZt_eq, blockMatrix_smul, Matrix.mul_sub, Matrix.mul_one, blockMatrix_mul,
    blockMatrix_sub]
  refine blockMatrix_congr g (fun j ↦ ?_)
  have := kappa_mul g c hc j
  linear_combination this

theorem H_transpose (c : ℝ) : (H g c).transpose = H g c := blockMatrix_transpose g _

theorem Hderiv_transpose (c : ℝ) : (Hderiv g c).transpose = Hderiv g c :=
  blockMatrix_transpose g _

theorem V_mul_H_transpose (c : ℝ) (hc : 0 ≤ c) :
    V g c * (H g c).transpose = c • (Z g * (Z g).transpose) := by
  rw [H_transpose, H, V_mul_blockMatrix, ZZt_eq, blockMatrix_smul]
  refine blockMatrix_congr g (fun j ↦ ?_)
  have := kappa_mul g c hc j
  linear_combination this

theorem W_transpose (c : ℝ) : (W g c).transpose = W g c := by
  rw [W, Matrix.transpose_sub, Matrix.transpose_one, blockMatrix_transpose]

/-- The block scalar identity `2a − a² = κ`, from `(1 − a)² = (1 + cnt c)⁻¹`. -/
theorem aCoef_identity (c : ℝ) (hc : 0 ≤ c) (j : Fin m) :
    2 * aCoef g c j - aCoef g c j ^ 2 = kappa g c j := by
  have hu : 0 < 1 + (cnt g j : ℝ) * c := one_add_cnt_mul_pos g c hc j
  have hs : Real.sqrt (1 + (cnt g j : ℝ) * c) ^ 2 = 1 + (cnt g j : ℝ) * c := Real.sq_sqrt hu.le
  have hs0 : Real.sqrt (1 + (cnt g j : ℝ) * c) ≠ 0 := (Real.sqrt_pos.2 hu).ne'
  unfold aCoef kappa
  field_simp
  linear_combination hs

/-- `W` is a symmetric square root of `V⁻¹ = I − H`. -/
theorem W_mul_W (c : ℝ) (hc : 0 ≤ c) : W g c * W g c = 1 - H g c := by
  rw [W, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, blockMatrix_mul, H,
    sub_sub]
  have h : blockMatrix g (aCoef g c) + (blockMatrix g (aCoef g c) -
      blockMatrix g (fun j ↦ aCoef g c j * aCoef g c j)) = blockMatrix g (kappa g c) := by
    rw [blockMatrix_sub, blockMatrix_add]
    exact blockMatrix_congr g (fun j ↦ by rw [← aCoef_identity g c hc j]; ring)
  rw [h]

/-! ### Orthogonality: the residual projection annihilates every block matrix -/

/-- Every block matrix factors through the indicator matrix `Z`. -/
theorem blockMatrix_eq_Z_mul (f : Fin m → ℝ) :
    blockMatrix g f =
      Z g * Matrix.of (fun j i' ↦ f j * (if g i' = j then ((cnt g j : ℝ))⁻¹ else 0)) := by
  ext i i'
  simp only [Matrix.mul_apply, Z, blockMatrix, A, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rcases eq_or_ne (g i) (g i') with h | h
  · simp [h]
  · simp [h, Ne.symm h]

theorem residual_mul_blockMatrix (f : Fin m → ℝ) :
    GeneralProjection.residualMatrix (Z g) * blockMatrix g f = 0 := by
  rw [blockMatrix_eq_Z_mul, ← Matrix.mul_assoc, GeneralProjection.residual_matrix_annihilates,
    Matrix.zero_mul]

theorem residual_mul_H (c : ℝ) : GeneralProjection.residualMatrix (Z g) * H g c = 0 :=
  residual_mul_blockMatrix g _

theorem residual_mul_Hderiv (c : ℝ) :
    GeneralProjection.residualMatrix (Z g) * Hderiv g c = 0 :=
  residual_mul_blockMatrix g _

set_option linter.unusedVariables false in
theorem residual_mul_V_mul_H_transpose (c : ℝ) (hc : 0 ≤ c) :
    GeneralProjection.residualMatrix (Z g) * (V g c * (H g c).transpose) = 0 := by
  rw [H_transpose, H, V_mul_blockMatrix, residual_mul_blockMatrix]

set_option linter.unusedVariables false in
theorem residual_mul_V_mul_Hderiv_transpose (c : ℝ) (hc : 0 ≤ c) :
    GeneralProjection.residualMatrix (Z g) * (V g c * (Hderiv g c).transpose) = 0 := by
  rw [Hderiv_transpose, Hderiv, V_mul_blockMatrix, residual_mul_blockMatrix]

/-! ### Scalar Taylor bounds for `κ` -/

theorem kappa_sub (c ĉ : ℝ) (hc : 0 ≤ c) (hĉ : 0 ≤ ĉ) (j : Fin m) :
    kappa g ĉ j - kappa g c j =
      (cnt g j : ℝ) * (ĉ - c) / ((1 + (cnt g j : ℝ) * ĉ) * (1 + (cnt g j : ℝ) * c)) := by
  have h1 := (one_add_cnt_mul_pos g c hc j).ne'
  have h2 := (one_add_cnt_mul_pos g ĉ hĉ j).ne'
  unfold kappa
  field_simp
  ring

theorem abs_kappa_sub_le (c ĉ : ℝ) (hc : 0 ≤ c) (hĉ : 0 ≤ ĉ) (j : Fin m) :
    |kappa g ĉ j - kappa g c j| ≤ (cnt g j : ℝ) * |ĉ - c| := by
  rw [kappa_sub g c ĉ hc hĉ j, abs_div, abs_mul, abs_of_nonneg (cnt_nonneg g j),
    abs_of_pos (mul_pos (one_add_cnt_mul_pos g ĉ hĉ j) (one_add_cnt_mul_pos g c hc j))]
  exact div_le_self (mul_nonneg (cnt_nonneg g j) (abs_nonneg _))
    (one_le_mul_of_one_le_of_one_le (one_le_one_add_cnt_mul g ĉ hĉ j)
      (one_le_one_add_cnt_mul g c hc j))

/-- The exact first-order Taylor remainder of `κ`. -/
theorem kappa_taylor (c ĉ : ℝ) (hc : 0 ≤ c) (hĉ : 0 ≤ ĉ) (j : Fin m) :
    kappa g ĉ j - kappa g c j - kappaDeriv g c j * (ĉ - c) =
      -((cnt g j : ℝ)^2 * (ĉ - c)^2 /
        ((1 + (cnt g j : ℝ) * ĉ) * (1 + (cnt g j : ℝ) * c)^2)) := by
  have h1 := (one_add_cnt_mul_pos g c hc j).ne'
  have h2 := (one_add_cnt_mul_pos g ĉ hĉ j).ne'
  unfold kappa kappaDeriv
  field_simp
  ring

theorem abs_kappa_taylor_le (c ĉ : ℝ) (hc : 0 ≤ c) (hĉ : 0 ≤ ĉ) (j : Fin m) :
    |kappa g ĉ j - kappa g c j - kappaDeriv g c j * (ĉ - c)| ≤
      (cnt g j : ℝ)^2 * (ĉ - c)^2 := by
  rw [kappa_taylor g c ĉ hc hĉ j, abs_neg, abs_div, abs_of_nonneg (by positivity),
    abs_of_pos (mul_pos (one_add_cnt_mul_pos g ĉ hĉ j)
      (pow_pos (one_add_cnt_mul_pos g c hc j) 2))]
  exact div_le_self (by positivity)
    (one_le_mul_of_one_le_of_one_le (one_le_one_add_cnt_mul g ĉ hĉ j)
      (one_le_pow₀ (one_le_one_add_cnt_mul g c hc j)))

theorem kappa_nonneg (c : ℝ) (hc : 0 ≤ c) (j : Fin m) : 0 ≤ kappa g c j :=
  div_nonneg (mul_nonneg (cnt_nonneg g j) hc) (one_add_cnt_mul_pos g c hc j).le

theorem kappa_le_one (c : ℝ) (hc : 0 ≤ c) (j : Fin m) : kappa g c j ≤ 1 := by
  unfold kappa
  rw [div_le_one (one_add_cnt_mul_pos g c hc j)]
  linarith

theorem abs_kappa_le_one (c : ℝ) (hc : 0 ≤ c) (j : Fin m) : |kappa g c j| ≤ 1 := by
  rw [abs_of_nonneg (kappa_nonneg g c hc j)]
  exact kappa_le_one g c hc j

theorem kappaDeriv_nonneg (c : ℝ) (j : Fin m) : 0 ≤ kappaDeriv g c j :=
  div_nonneg (cnt_nonneg g j) (sq_nonneg _)

theorem abs_kappaDeriv_le (c : ℝ) (hc : 0 ≤ c) (j : Fin m) :
    |kappaDeriv g c j| ≤ (cnt g j : ℝ) := by
  rw [abs_of_nonneg (kappaDeriv_nonneg g c j)]
  exact div_le_self (cnt_nonneg g j) (one_le_pow₀ (one_le_one_add_cnt_mul g c hc j))

/-! ### Scalar Taylor bounds for `a = 1 − (1 + cnt c)^{-1/2}` -/

theorem one_le_sqrt_one_add (c : ℝ) (hc : 0 ≤ c) (j : Fin m) :
    1 ≤ Real.sqrt (1 + (cnt g j : ℝ) * c) :=
  Real.one_le_sqrt.2 (one_le_one_add_cnt_mul g c hc j)

theorem sq_sqrt_one_add (c : ℝ) (hc : 0 ≤ c) (j : Fin m) :
    Real.sqrt (1 + (cnt g j : ℝ) * c) ^ 2 = 1 + (cnt g j : ℝ) * c :=
  Real.sq_sqrt (one_add_cnt_mul_pos g c hc j).le

theorem aCoef_nonneg (c : ℝ) (hc : 0 ≤ c) (j : Fin m) : 0 ≤ aCoef g c j := by
  unfold aCoef
  have := inv_le_one_of_one_le₀ (one_le_sqrt_one_add g c hc j)
  linarith

theorem aCoef_le_one (c : ℝ) (hc : 0 ≤ c) (j : Fin m) : aCoef g c j ≤ 1 := by
  unfold aCoef
  have : 0 < (Real.sqrt (1 + (cnt g j : ℝ) * c))⁻¹ :=
    inv_pos.2 (by linarith [one_le_sqrt_one_add g c hc j])
  linarith

theorem abs_aCoef_le_one (c : ℝ) (hc : 0 ≤ c) (j : Fin m) : |aCoef g c j| ≤ 1 := by
  rw [abs_of_nonneg (aCoef_nonneg g c hc j)]
  exact aCoef_le_one g c hc j

theorem aCoefDeriv_nonneg (c : ℝ) (j : Fin m) : 0 ≤ aCoefDeriv g c j := by
  unfold aCoefDeriv
  positivity

theorem abs_aCoefDeriv_le (c : ℝ) (hc : 0 ≤ c) (j : Fin m) :
    |aCoefDeriv g c j| ≤ (cnt g j : ℝ) / 2 := by
  rw [abs_of_nonneg (aCoefDeriv_nonneg g c j)]
  unfold aCoefDeriv
  have h1 : ((Real.sqrt (1 + (cnt g j : ℝ) * c))^3)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_sqrt_one_add g c hc j))
  have h2 : 0 ≤ (cnt g j : ℝ) / 2 := by positivity
  calc (cnt g j : ℝ) / 2 * ((Real.sqrt (1 + (cnt g j : ℝ) * c))^3)⁻¹
      ≤ (cnt g j : ℝ) / 2 * 1 := mul_le_mul_of_nonneg_left h1 h2
    _ = (cnt g j : ℝ) / 2 := mul_one _

/-- Auxiliary: `|t − s| ≤ (k/2) |ĉ − c|` when `s² = 1 + k c`, `t² = 1 + k ĉ`, `s, t ≥ 1`. -/
theorem abs_sqrt_sub_aux (k c ĉ s t : ℝ) (hk : 0 ≤ k) (hs1 : 1 ≤ s) (ht1 : 1 ≤ t)
    (hs2 : s^2 = 1 + k * c) (ht2 : t^2 = 1 + k * ĉ) :
    |t - s| ≤ k / 2 * |ĉ - c| := by
  have hprod : (t - s) * (t + s) = k * (ĉ - c) := by linear_combination ht2 - hs2
  have habs : |t - s| * (t + s) = k * |ĉ - c| := by
    rw [← abs_of_pos (by linarith : 0 < t + s), ← abs_mul, hprod, abs_mul, abs_of_nonneg hk]
  have h2 : |t - s| * 2 ≤ |t - s| * (t + s) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h3 : k / 2 * |ĉ - c| = (k * |ĉ - c|) / 2 := by ring
  rw [h3]
  linarith

/-- Auxiliary: the Lipschitz bound for `1 − s⁻¹`. -/
theorem abs_one_sub_inv_sub_aux (k c ĉ s t : ℝ) (hk : 0 ≤ k) (hs1 : 1 ≤ s) (ht1 : 1 ≤ t)
    (hs2 : s^2 = 1 + k * c) (ht2 : t^2 = 1 + k * ĉ) :
    |(1 - t⁻¹) - (1 - s⁻¹)| ≤ k / 2 * |ĉ - c| := by
  have hts := abs_sqrt_sub_aux k c ĉ s t hk hs1 ht1 hs2 ht2
  have hs0 : s ≠ 0 := (by linarith : (0:ℝ) < s).ne'
  have ht0 : t ≠ 0 := (by linarith : (0:ℝ) < t).ne'
  have hdiff : (1 - t⁻¹) - (1 - s⁻¹) = (t - s) / (s * t) := by
    field_simp
    ring
  rw [hdiff, abs_div, abs_of_pos (by nlinarith : 0 < s * t)]
  calc |t - s| / (s * t) ≤ |t - s| :=
        div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le hs1 ht1)
    _ ≤ k / 2 * |ĉ - c| := hts

/-- Auxiliary: the second-order Taylor bound for `1 − s⁻¹`; the exact remainder is
`−(t − s)² (2 s + t) / (2 s³ t)`. -/
theorem abs_one_sub_inv_taylor_aux (k c ĉ s t : ℝ) (hk : 0 ≤ k) (hs1 : 1 ≤ s) (ht1 : 1 ≤ t)
    (hs2 : s^2 = 1 + k * c) (ht2 : t^2 = 1 + k * ĉ) :
    |(1 - t⁻¹) - (1 - s⁻¹) - k / 2 * (s^3)⁻¹ * (ĉ - c)| ≤ 3 / 4 * k^2 * (ĉ - c)^2 := by
  have hts := abs_sqrt_sub_aux k c ĉ s t hk hs1 ht1 hs2 ht2
  have hs0' : 0 < s := by linarith
  have ht0' : 0 < t := by linarith
  have hs0 : s ≠ 0 := hs0'.ne'
  have ht0 : t ≠ 0 := ht0'.ne'
  have hkc : k * (ĉ - c) = t^2 - s^2 := by linear_combination hs2 - ht2
  have hE1 : (1 - t⁻¹) - (1 - s⁻¹) - k / 2 * (s^3)⁻¹ * (ĉ - c) =
      s⁻¹ - t⁻¹ - k * (ĉ - c) / (2 * s^3) := by ring
  have hE2 : s⁻¹ - t⁻¹ - (t^2 - s^2) / (2 * s^3) =
      -((t - s)^2 * (2 * s + t) / (2 * s^3 * t)) := by
    field_simp
    ring
  have hE : (1 - t⁻¹) - (1 - s⁻¹) - k / 2 * (s^3)⁻¹ * (ĉ - c) =
      -((t - s)^2 * (2 * s + t) / (2 * s^3 * t)) := by
    rw [hE1, hkc, hE2]
  have hpos : 0 < 2 * s^3 * t := by positivity
  rw [hE, abs_neg, abs_div, abs_of_pos hpos,
    abs_of_nonneg (mul_nonneg (sq_nonneg (t - s)) (by linarith : 0 ≤ 2 * s + t)),
    div_le_iff₀ hpos]
  have h1 : (t - s)^2 ≤ k^2 * (ĉ - c)^2 / 4 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hts 2
    rw [sq_abs, mul_pow, sq_abs] at h
    linarith
  have hs3 : 1 ≤ s^3 := one_le_pow₀ hs1
  have hs2t : 1 ≤ s^2 * t := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs1) ht1
  have hA : s ≤ s^3 * t := by nlinarith
  have hB : t ≤ s^3 * t := by nlinarith
  have h2 : 2 * s + t ≤ 3 * (s^3 * t) := by linarith
  have hst : 0 ≤ s^3 * t := by positivity
  calc (t - s)^2 * (2 * s + t) ≤ (k^2 * (ĉ - c)^2 / 4) * (3 * (s^3 * t)) :=
        mul_le_mul h1 h2 (by linarith) (by positivity)
    _ ≤ 3 / 4 * k^2 * (ĉ - c)^2 * (2 * s^3 * t) := by
        have : 0 ≤ k^2 * (ĉ - c)^2 * (s^3 * t) := by positivity
        nlinarith [this]

theorem abs_aCoef_sub_le (c ĉ : ℝ) (hc : 0 ≤ c) (hĉ : 0 ≤ ĉ) (j : Fin m) :
    |aCoef g ĉ j - aCoef g c j| ≤ (cnt g j : ℝ) / 2 * |ĉ - c| := by
  unfold aCoef
  exact abs_one_sub_inv_sub_aux _ c ĉ _ _ (cnt_nonneg g j) (one_le_sqrt_one_add g c hc j)
    (one_le_sqrt_one_add g ĉ hĉ j) (sq_sqrt_one_add g c hc j) (sq_sqrt_one_add g ĉ hĉ j)

theorem abs_aCoef_taylor_le (c ĉ : ℝ) (hc : 0 ≤ c) (hĉ : 0 ≤ ĉ) (j : Fin m) :
    |aCoef g ĉ j - aCoef g c j - aCoefDeriv g c j * (ĉ - c)| ≤
      3 / 4 * (cnt g j : ℝ)^2 * (ĉ - c)^2 := by
  unfold aCoef aCoefDeriv
  exact abs_one_sub_inv_taylor_aux _ c ĉ _ _ (cnt_nonneg g j) (one_le_sqrt_one_add g c hc j)
    (one_le_sqrt_one_add g ĉ hĉ j) (sq_sqrt_one_add g c hc j) (sq_sqrt_one_add g ĉ hĉ j)

/-! ### Sums of squares -/

theorem sum_sq_nonneg (x : Fin n → ℝ) : 0 ≤ ∑ i, (x i)^2 :=
  Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)

theorem sum_sq_add_le_two (x y : Fin n → ℝ) :
    ∑ i, (x i + y i)^2 ≤ 2 * ∑ i, (x i)^2 + 2 * ∑ i, (y i)^2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ ↦ by nlinarith [sq_nonneg (x i - y i)])

theorem sum_sq_sub_le_two (x y : Fin n → ℝ) :
    ∑ i, (x i - y i)^2 ≤ 2 * ∑ i, (x i)^2 + 2 * ∑ i, (y i)^2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ ↦ by nlinarith [sq_nonneg (x i + y i)])

/-- The triangle inequality in sum-of-squares form. -/
theorem sum_sq_add_le (x y : Fin n → ℝ) :
    ∑ i, (x i + y i)^2 ≤
      (Real.sqrt (∑ i, (x i)^2) + Real.sqrt (∑ i, (y i)^2))^2 := by
  have hx0 := sum_sq_nonneg x
  have hy0 := sum_sq_nonneg y
  have hcs : ∑ i, x i * y i ≤ Real.sqrt (∑ i, (x i)^2) * Real.sqrt (∑ i, (y i)^2) := by
    calc ∑ i, x i * y i ≤ |∑ i, x i * y i| := le_abs_self _
      _ = Real.sqrt ((∑ i, x i * y i)^2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((∑ i, (x i)^2) * ∑ i, (y i)^2) :=
          Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y)
      _ = _ := Real.sqrt_mul hx0 _
  have hexp : ∑ i, (x i + y i)^2 = ∑ i, (x i)^2 + ∑ i, (y i)^2 + 2 * ∑ i, x i * y i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ ↦ by ring)
  rw [hexp, add_sq, Real.sq_sqrt hx0, Real.sq_sqrt hy0]
  linarith

theorem sum_sq_add_le_of_le (x y : Fin n → ℝ) {a b S : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hS : 0 ≤ S) (hx : ∑ i, (x i)^2 ≤ a^2 * S) (hy : ∑ i, (y i)^2 ≤ b^2 * S) :
    ∑ i, (x i + y i)^2 ≤ (a + b)^2 * S := by
  have h1 : Real.sqrt (∑ i, (x i)^2) ≤ a * Real.sqrt S := by
    calc Real.sqrt (∑ i, (x i)^2) ≤ Real.sqrt (a^2 * S) := Real.sqrt_le_sqrt hx
      _ = a * Real.sqrt S := by rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  have h2 : Real.sqrt (∑ i, (y i)^2) ≤ b * Real.sqrt S := by
    calc Real.sqrt (∑ i, (y i)^2) ≤ Real.sqrt (b^2 * S) := Real.sqrt_le_sqrt hy
      _ = b * Real.sqrt S := by rw [Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]
  calc ∑ i, (x i + y i)^2
      ≤ (Real.sqrt (∑ i, (x i)^2) + Real.sqrt (∑ i, (y i)^2))^2 := sum_sq_add_le x y
    _ ≤ (a * Real.sqrt S + b * Real.sqrt S)^2 :=
        pow_le_pow_left₀ (by positivity) (add_le_add h1 h2) 2
    _ = (a + b)^2 * S := by rw [← add_mul, mul_pow, Real.sq_sqrt hS]

theorem sum_sq_smul (a : ℝ) (x : Fin n → ℝ) :
    ∑ i, ((a • x) i)^2 = a^2 * ∑ i, (x i)^2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ ↦ by simp [mul_pow])

theorem sum_sq_neg (x : Fin n → ℝ) : ∑ i, ((-x) i)^2 = ∑ i, (x i)^2 := by
  simp only [Pi.neg_apply, neg_sq]

/-! ### Operator bounds for block matrices -/

/-- The sum of `x` over group `j`. -/
def groupSum (x : Fin n → ℝ) (j : Fin m) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), x i

/-- The mean of `x` over group `j`. -/
def groupMean (x : Fin n → ℝ) (j : Fin m) : ℝ := ((cnt g j : ℝ))⁻¹ * groupSum g x j

theorem groupSum_eq (x : Fin n → ℝ) (j : Fin m) :
    groupSum g x j = ∑ i, if g i = j then x i else 0 := by
  unfold groupSum
  rw [Finset.sum_filter]

theorem blockMatrix_mulVec_apply (f : Fin m → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    (blockMatrix g f *ᵥ x) i = f (g i) * groupMean g x (g i) := by
  simp only [Matrix.mulVec, dotProduct, blockMatrix, A, groupMean, groupSum_eq]
  have h : ∀ i', f (g i) * (if g i = g i' then ((cnt g (g i) : ℝ))⁻¹ else 0) * x i' =
      f (g i) * ((cnt g (g i) : ℝ))⁻¹ * (if g i' = g i then x i' else 0) := by
    intro i'
    rcases eq_or_ne (g i) (g i') with h | h
    · simp [h]
    · simp [h, Ne.symm h]
  simp only [h]
  rw [← Finset.mul_sum, mul_assoc]

/-- The averaging operator is a contraction: `∑ᵢ mean(g i)² ≤ ∑ᵢ xᵢ²` (Cauchy--Schwarz within
each group). -/
theorem sum_sq_groupMean_le (x : Fin n → ℝ) :
    ∑ i, (groupMean g x (g i))^2 ≤ ∑ i, (x i)^2 := by
  rw [← Finset.sum_fiberwise Finset.univ g (fun i ↦ (groupMean g x (g i))^2),
    ← Finset.sum_fiberwise Finset.univ g (fun i ↦ (x i)^2)]
  apply Finset.sum_le_sum
  intro j _
  have h1 : ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (groupMean g x (g i))^2 =
      (cnt g j : ℝ) * (groupMean g x j)^2 := by
    rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.1 hi).2]), Finset.sum_const,
      nsmul_eq_mul]
    rfl
  rw [h1]
  have hcs : (groupSum g x j)^2 ≤
      (cnt g j : ℝ) * ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (x i)^2 :=
    sq_sum_le_card_mul_sum_sq
  have hS : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (x i)^2 :=
    Finset.sum_nonneg (fun i _ ↦ sq_nonneg _)
  unfold groupMean
  rcases Nat.eq_zero_or_pos (cnt g j) with h0 | hpos
  · rw [h0]
    simpa using hS
  · have hk : (0:ℝ) < cnt g j := by exact_mod_cast hpos
    have h2 : (cnt g j : ℝ) * (((cnt g j : ℝ))⁻¹ * groupSum g x j)^2 =
        ((cnt g j : ℝ))⁻¹ * (groupSum g x j)^2 := by
      field_simp
    rw [h2]
    calc ((cnt g j : ℝ))⁻¹ * (groupSum g x j)^2
        ≤ ((cnt g j : ℝ))⁻¹ * ((cnt g j : ℝ) * ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (x i)^2) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.2 hk.le)
      _ = ∑ i ∈ Finset.univ.filter (fun i ↦ g i = j), (x i)^2 := by
          rw [inv_mul_cancel_left₀ hk.ne']

/-- Operator bound for a block matrix with blocks bounded by `F`. -/
theorem blockMatrix_mulVec_sq_le (f : Fin m → ℝ) (F : ℝ) (hF : ∀ j, |f j| ≤ F)
    (x : Fin n → ℝ) :
    ∑ i, ((blockMatrix g f *ᵥ x) i)^2 ≤ F^2 * ∑ i, (x i)^2 := by
  simp only [blockMatrix_mulVec_apply]
  calc ∑ i, (f (g i) * groupMean g x (g i))^2
      = ∑ i, (f (g i))^2 * (groupMean g x (g i))^2 := by simp only [mul_pow]
    _ ≤ ∑ i, F^2 * (groupMean g x (g i))^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hF (g i)) 2
    _ = F^2 * ∑ i, (groupMean g x (g i))^2 := by rw [Finset.mul_sum]
    _ ≤ F^2 * ∑ i, (x i)^2 := mul_le_mul_of_nonneg_left (sum_sq_groupMean_le g x) (sq_nonneg _)

theorem H_mulVec_sq_le (c : ℝ) (hc : 0 ≤ c) (x : Fin n → ℝ) :
    ∑ i, ((H g c *ᵥ x) i)^2 ≤ ∑ i, (x i)^2 := by
  have := blockMatrix_mulVec_sq_le g (kappa g c) 1 (abs_kappa_le_one g c hc) x
  rw [one_pow, one_mul] at this
  exact this

theorem one_sub_H_mulVec_sq_le (c : ℝ) (hc : 0 ≤ c) (x : Fin n → ℝ) :
    ∑ i, (((1 - H g c) *ᵥ x) i)^2 ≤ 4 * ∑ i, (x i)^2 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  have h1 := sum_sq_sub_le_two x (H g c *ᵥ x)
  have h2 := H_mulVec_sq_le g c hc x
  simp only [Pi.sub_apply]
  linarith

theorem Hderiv_mulVec_sq_le (c : ℝ) (hc : 0 ≤ c) (mmax : ℝ)
    (hm : ∀ j, (cnt g j : ℝ) ≤ mmax) (x : Fin n → ℝ) :
    ∑ i, ((Hderiv g c *ᵥ x) i)^2 ≤ mmax^2 * ∑ i, (x i)^2 :=
  blockMatrix_mulVec_sq_le g (kappaDeriv g c) mmax
    (fun j ↦ (abs_kappaDeriv_le g c hc j).trans (hm j)) x

theorem W_mulVec_sq_le (c : ℝ) (hc : 0 ≤ c) (x : Fin n → ℝ) :
    ∑ i, ((W g c *ᵥ x) i)^2 ≤ 4 * ∑ i, (x i)^2 := by
  rw [W, Matrix.sub_mulVec, Matrix.one_mulVec]
  have h1 := sum_sq_sub_le_two x (blockMatrix g (aCoef g c) *ᵥ x)
  have h2 := blockMatrix_mulVec_sq_le g (aCoef g c) 1 (abs_aCoef_le_one g c hc) x
  rw [one_pow, one_mul] at h2
  simp only [Pi.sub_apply]
  linarith

theorem mmax_nonneg (mmax : ℝ) (hm : ∀ j, (cnt g j : ℝ) ≤ mmax) (i : Fin n) : 0 ≤ mmax :=
  (cnt_nonneg g (g i)).trans (hm (g i))

theorem V_mulVec_sq_le (c : ℝ) (hc : 0 ≤ c) (mmax : ℝ) (hm : ∀ j, (cnt g j : ℝ) ≤ mmax)
    (x : Fin n → ℝ) :
    ∑ i, ((V g c *ᵥ x) i)^2 ≤ (1 + mmax * c)^2 * ∑ i, (x i)^2 := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · simp
  · have hmm : 0 ≤ mmax := mmax_nonneg g mmax hm hn.some
    rw [V_eq, Matrix.add_mulVec, Matrix.one_mulVec]
    have hx : ∑ i, (x i)^2 ≤ 1^2 * ∑ i, (x i)^2 := by rw [one_pow, one_mul]
    have hy : ∑ i, ((blockMatrix g (fun j ↦ c * (cnt g j : ℝ)) *ᵥ x) i)^2 ≤
        (mmax * c)^2 * ∑ i, (x i)^2 := by
      apply blockMatrix_mulVec_sq_le
      intro j
      rw [abs_mul, abs_of_nonneg hc, abs_of_nonneg (cnt_nonneg g j), mul_comm]
      exact mul_le_mul_of_nonneg_right (hm j) hc
    have := sum_sq_add_le_of_le x (blockMatrix g (fun j ↦ c * (cnt g j : ℝ)) *ᵥ x) zero_le_one
      (mul_nonneg hmm hc) (sum_sq_nonneg x) hx hy
    simpa only [Pi.add_apply] using this

/-! ### The fitted-value perturbation identity (condition (V1) for the `O` process) -/

theorem fitted_perturbation {p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (β βhat : Fin p → ℝ)
    (e : Fin n → ℝ) (c ĉ : ℝ) :
    let y := X *ᵥ β + e
    let d := βhat - β
    let yO := X *ᵥ β + H g c *ᵥ e
    let yhatO := X *ᵥ βhat + H g ĉ *ᵥ (y - X *ᵥ βhat)
    let u := Hderiv g c *ᵥ e
    let r := -((H g ĉ - H g c) *ᵥ (X *ᵥ d)) + ((H g ĉ - H g c - (ĉ - c) • Hderiv g c) *ᵥ e)
    yhatO - yO = (1 - H g c) *ᵥ (X *ᵥ d) + (ĉ - c) • u + r := by
  intro y d yO yhatO u r
  simp only [y, d, yO, yhatO, u, r, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec]
  abel

theorem H_sub_H (c ĉ : ℝ) :
    H g ĉ - H g c = blockMatrix g (fun j ↦ kappa g ĉ j - kappa g c j) := by
  simp only [H]
  exact blockMatrix_sub g _ _

theorem H_taylor_eq (c ĉ : ℝ) :
    H g ĉ - H g c - (ĉ - c) • Hderiv g c =
      blockMatrix g (fun j ↦ kappa g ĉ j - kappa g c j - kappaDeriv g c j * (ĉ - c)) := by
  rw [H_sub_H, Hderiv, blockMatrix_smul, blockMatrix_sub]
  exact blockMatrix_congr g (fun j ↦ by ring)

theorem remainder_sq_le (c ĉ : ℝ) (hc : 0 ≤ c) (hĉ : 0 ≤ ĉ) (mmax : ℝ)
    (hm : ∀ j, (cnt g j : ℝ) ≤ mmax) (v e : Fin n → ℝ) :
    let r := -((H g ĉ - H g c) *ᵥ v) + ((H g ĉ - H g c - (ĉ - c) • Hderiv g c) *ᵥ e)
    ∑ i, (r i)^2 ≤ 2 * (mmax * |ĉ - c|)^2 * ∑ i, (v i)^2 +
      2 * (mmax^2 * (ĉ - c)^2)^2 * ∑ i, (e i)^2 := by
  intro r
  have b1 : ∑ i, (((H g ĉ - H g c) *ᵥ v) i)^2 ≤ (mmax * |ĉ - c|)^2 * ∑ i, (v i)^2 := by
    rw [H_sub_H]
    apply blockMatrix_mulVec_sq_le
    intro j
    exact (abs_kappa_sub_le g c ĉ hc hĉ j).trans
      (mul_le_mul_of_nonneg_right (hm j) (abs_nonneg _))
  have b2 : ∑ i, (((H g ĉ - H g c - (ĉ - c) • Hderiv g c) *ᵥ e) i)^2 ≤
      (mmax^2 * (ĉ - c)^2)^2 * ∑ i, (e i)^2 := by
    rw [H_taylor_eq]
    apply blockMatrix_mulVec_sq_le
    intro j
    refine (abs_kappa_taylor_le g c ĉ hc hĉ j).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (cnt_nonneg g j) (hm j) 2) (sq_nonneg _)
  have h3 := sum_sq_add_le_two (-((H g ĉ - H g c) *ᵥ v))
    ((H g ĉ - H g c - (ĉ - c) • Hderiv g c) *ᵥ e)
  rw [sum_sq_neg] at h3
  calc ∑ i, (r i)^2
      = ∑ i, ((-((H g ĉ - H g c) *ᵥ v)) i +
          ((H g ĉ - H g c - (ĉ - c) • Hderiv g c) *ᵥ e) i)^2 := rfl
    _ ≤ _ := h3
    _ ≤ _ := by linarith [b1, b2]

/-! ### The whitening expansion -/

theorem rho_eq (σ σhat : ℝ) (hσ : 0 < σ) (hσhat : σ / 2 ≤ σhat) :
    σhat⁻¹ - σ⁻¹ + (σhat - σ) * (σ^2)⁻¹ = (σhat - σ)^2 / (σ^2 * σhat) := by
  have h : 0 < σhat := by linarith
  field_simp
  ring

theorem abs_rho_le (σ σhat : ℝ) (hσ : 0 < σ) (hσhat : σ / 2 ≤ σhat) :
    |σhat⁻¹ - σ⁻¹ + (σhat - σ) * (σ^2)⁻¹| ≤ 2 / σ^3 * (σhat - σ)^2 := by
  have h : 0 < σhat := by linarith
  rw [rho_eq σ σhat hσ hσhat, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have h1 : 2 / σ^3 * (σhat - σ)^2 * (σ^2 * σhat) = (σhat - σ)^2 * (2 * σhat / σ) := by
    field_simp
  rw [h1]
  have h2 : 1 ≤ 2 * σhat / σ := by
    rw [le_div_iff₀ hσ]
    linarith
  exact le_mul_of_one_le_right (sq_nonneg _) h2

theorem abs_inv_sub_inv_le (σ σhat : ℝ) (hσ : 0 < σ) (hσhat : σ / 2 ≤ σhat) :
    |σhat⁻¹ - σ⁻¹| ≤ 2 / σ^2 * |σhat - σ| := by
  have h : 0 < σhat := by linarith
  rw [inv_sub_inv h.ne' hσ.ne', abs_div, abs_of_pos (mul_pos h hσ),
    div_le_iff₀ (mul_pos h hσ), abs_sub_comm]
  have h1 : 2 / σ^2 * |σhat - σ| * (σhat * σ) = |σhat - σ| * (2 * σhat / σ) := by
    field_simp
  rw [h1]
  have h2 : 1 ≤ 2 * σhat / σ := by
    rw [le_div_iff₀ hσ]
    linarith
  exact le_mul_of_one_le_right (abs_nonneg _) h2

theorem inv_le_two_div (σ σhat : ℝ) (hσ : 0 < σ) (hσhat : σ / 2 ≤ σhat) : σhat⁻¹ ≤ 2 / σ := by
  rw [← inv_div]
  exact inv_anti₀ (by linarith) hσhat

/-- The block coefficients of the whitening remainder. -/
def whiteningCoef (σ σhat c ĉ : ℝ) (j : Fin m) : ℝ :=
  σhat⁻¹ * aCoef g ĉ j - σ⁻¹ * aCoef g c j + (σhat - σ) * (σ^2)⁻¹ * aCoef g c j -
    (ĉ - c) * σ⁻¹ * aCoefDeriv g c j

theorem abs_whiteningCoef_le (σ σhat c ĉ : ℝ) (hσ : 0 < σ) (hσhat : σ / 2 ≤ σhat)
    (hc : 0 ≤ c) (hĉ : 0 ≤ ĉ) (mmax : ℝ) (hm : ∀ j, (cnt g j : ℝ) ≤ mmax) (j : Fin m) :
    |whiteningCoef g σ σhat c ĉ j| ≤
      (2 / σ^3 + mmax / σ^2 + 3 / 2 * mmax^2 / σ) * ((σhat - σ)^2 + (ĉ - c)^2) := by
  have hσh : 0 < σhat := by linarith
  have hk0 := cnt_nonneg g j
  have hkm := hm j
  have hmm : 0 ≤ mmax := hk0.trans hkm
  have hq : 0 < σ⁻¹ := inv_pos.2 hσ
  have hdecomp : whiteningCoef g σ σhat c ĉ j =
      σhat⁻¹ * (aCoef g ĉ j - aCoef g c j - aCoefDeriv g c j * (ĉ - c)) +
      (ĉ - c) * aCoefDeriv g c j * (σhat⁻¹ - σ⁻¹) +
      (σhat⁻¹ - σ⁻¹ + (σhat - σ) * (σ^2)⁻¹) * aCoef g c j := by
    unfold whiteningCoef
    ring
  rw [hdecomp]
  refine (abs_add_three _ _ _).trans ?_
  have hT1 : |σhat⁻¹ * (aCoef g ĉ j - aCoef g c j - aCoefDeriv g c j * (ĉ - c))| ≤
      2 / σ * (3 / 4 * (cnt g j : ℝ)^2 * (ĉ - c)^2) := by
    rw [abs_mul, abs_of_pos (inv_pos.2 hσh)]
    exact mul_le_mul (inv_le_two_div σ σhat hσ hσhat) (abs_aCoef_taylor_le g c ĉ hc hĉ j)
      (abs_nonneg _) (by positivity)
  have hT2 : |(ĉ - c) * aCoefDeriv g c j * (σhat⁻¹ - σ⁻¹)| ≤
      |ĉ - c| * ((cnt g j : ℝ) / 2) * (2 / σ^2 * |σhat - σ|) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_aCoefDeriv_le g c hc j) (abs_nonneg _))
      (abs_inv_sub_inv_le σ σhat hσ hσhat) (abs_nonneg _) (by positivity)
  have hT3 : |(σhat⁻¹ - σ⁻¹ + (σhat - σ) * (σ^2)⁻¹) * aCoef g c j| ≤
      2 / σ^3 * (σhat - σ)^2 := by
    rw [abs_mul]
    calc |σhat⁻¹ - σ⁻¹ + (σhat - σ) * (σ^2)⁻¹| * |aCoef g c j|
        ≤ 2 / σ^3 * (σhat - σ)^2 * 1 :=
          mul_le_mul (abs_rho_le σ σhat hσ hσhat) (abs_aCoef_le_one g c hc j) (abs_nonneg _)
            (by positivity)
      _ = 2 / σ^3 * (σhat - σ)^2 := mul_one _
  have hk2 : (cnt g j : ℝ)^2 ≤ mmax^2 := pow_le_pow_left₀ hk0 hkm 2
  have hD1 : (ĉ - c)^2 ≤ (σhat - σ)^2 + (ĉ - c)^2 := le_add_of_nonneg_left (sq_nonneg _)
  have hD2 : (σhat - σ)^2 ≤ (σhat - σ)^2 + (ĉ - c)^2 := le_add_of_nonneg_right (sq_nonneg _)
  have hamgm : 2 * |ĉ - c| * |σhat - σ| ≤ (σhat - σ)^2 + (ĉ - c)^2 := by
    have := two_mul_le_add_sq |ĉ - c| |σhat - σ|
    rw [sq_abs, sq_abs] at this
    linarith
  have hB1 : 2 / σ * (3 / 4 * (cnt g j : ℝ)^2 * (ĉ - c)^2) ≤
      3 / 2 * mmax^2 / σ * ((σhat - σ)^2 + (ĉ - c)^2) := by
    have : (cnt g j : ℝ)^2 * (ĉ - c)^2 ≤ mmax^2 * ((σhat - σ)^2 + (ĉ - c)^2) :=
      mul_le_mul hk2 hD1 (sq_nonneg _) (sq_nonneg _)
    have e1 : 2 / σ * (3 / 4 * (cnt g j : ℝ)^2 * (ĉ - c)^2) =
        3 / 2 * ((cnt g j : ℝ)^2 * (ĉ - c)^2) / σ := by ring
    have e2 : 3 / 2 * mmax^2 / σ * ((σhat - σ)^2 + (ĉ - c)^2) =
        3 / 2 * (mmax^2 * ((σhat - σ)^2 + (ĉ - c)^2)) / σ := by ring
    rw [e1, e2, div_le_div_iff_of_pos_right hσ]
    linarith
  have hB2 : |ĉ - c| * ((cnt g j : ℝ) / 2) * (2 / σ^2 * |σhat - σ|) ≤
      mmax / σ^2 * ((σhat - σ)^2 + (ĉ - c)^2) := by
    have hq2 : 0 < (σ^2)⁻¹ := inv_pos.2 (by positivity)
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    have h1 : (cnt g j : ℝ) * (|ĉ - c| * |σhat - σ|) ≤ mmax * (|ĉ - c| * |σhat - σ|) :=
      mul_le_mul_of_nonneg_right hkm (by positivity)
    have h2 : mmax * (2 * |ĉ - c| * |σhat - σ|) ≤ mmax * ((σhat - σ)^2 + (ĉ - c)^2) :=
      mul_le_mul_of_nonneg_left hamgm hmm
    have h3 : 0 ≤ mmax * ((σhat - σ)^2 + (ĉ - c)^2) := mul_nonneg hmm (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h1 hq2.le, mul_le_mul_of_nonneg_left h2 hq2.le,
      mul_nonneg h3 hq2.le]
  have hB3 : 2 / σ^3 * (σhat - σ)^2 ≤ 2 / σ^3 * ((σhat - σ)^2 + (ĉ - c)^2) :=
    mul_le_mul_of_nonneg_left hD2 (div_nonneg (by norm_num) (pow_nonneg hσ.le 3))
  linarith [hT1, hT2, hT3, hB1, hB2, hB3]

/-- The whitening expansion (paper eq. (whitening-expansion)), random-intercept case, with the
explicit constant `Cst = 4/σ³ + mmax/σ² + (3/2) mmax²/σ`. -/
theorem whitening_expansion (σ σhat c ĉ : ℝ) (hσ : 0 < σ) (hσhat : σ / 2 ≤ σhat)
    (hc : 0 ≤ c) (hĉ : 0 ≤ ĉ) (mmax : ℝ) (hm : ∀ j, (cnt g j : ℝ) ≤ mmax) :
    let M1 := -(σ^2)⁻¹ • W g c
    let M2 := -σ⁻¹ • blockMatrix g (aCoefDeriv g c)
    let Rn := σhat⁻¹ • W g ĉ - σ⁻¹ • W g c - (σhat - σ) • M1 - (ĉ - c) • M2
    ∀ x : Fin n → ℝ, ∑ i, ((Rn *ᵥ x) i)^2 ≤
      ((4 / σ^3 + mmax / σ^2 + 3 / 2 * mmax^2 / σ) * ((σhat - σ)^2 + (ĉ - c)^2))^2 *
        ∑ i, (x i)^2 := by
  intro M1 M2 Rn x
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · simp
  have hmm : 0 ≤ mmax := mmax_nonneg g mmax hm hn.some
  have hRn : Rn = (σhat⁻¹ - σ⁻¹ + (σhat - σ) * (σ^2)⁻¹) • (1 : Matrix (Fin n) (Fin n) ℝ) -
      blockMatrix g (whiteningCoef g σ σhat c ĉ) := by
    ext i i'
    simp only [Rn, M1, M2, W, whiteningCoef, blockMatrix, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hmul : Rn *ᵥ x = (σhat⁻¹ - σ⁻¹ + (σhat - σ) * (σ^2)⁻¹) • x +
      (-(blockMatrix g (whiteningCoef g σ σhat c ĉ) *ᵥ x)) := by
    rw [hRn, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_add_neg]
  have hρb : |σhat⁻¹ - σ⁻¹ + (σhat - σ) * (σ^2)⁻¹| ≤
      2 / σ^3 * ((σhat - σ)^2 + (ĉ - c)^2) := by
    refine (abs_rho_le σ σhat hσ hσhat).trans ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
      (div_nonneg (by norm_num) (pow_nonneg hσ.le 3))
  have hF0 : 0 ≤ (2 / σ^3 + mmax / σ^2 + 3 / 2 * mmax^2 / σ) * ((σhat - σ)^2 + (ĉ - c)^2) := by
    apply mul_nonneg _ (by positivity)
    have h1 : 0 ≤ 2 / σ^3 := div_nonneg (by norm_num) (pow_nonneg hσ.le 3)
    have h2 : 0 ≤ mmax / σ^2 := div_nonneg hmm (by positivity)
    have h3 : 0 ≤ 3 / 2 * mmax^2 / σ := div_nonneg (by positivity) hσ.le
    linarith
  have hx : ∑ i, (((σhat⁻¹ - σ⁻¹ + (σhat - σ) * (σ^2)⁻¹) • x) i)^2 ≤
      |σhat⁻¹ - σ⁻¹ + (σhat - σ) * (σ^2)⁻¹|^2 * ∑ i, (x i)^2 := by
    rw [sum_sq_smul, sq_abs]
  have hy : ∑ i, ((-(blockMatrix g (whiteningCoef g σ σhat c ĉ) *ᵥ x)) i)^2 ≤
      ((2 / σ^3 + mmax / σ^2 + 3 / 2 * mmax^2 / σ) * ((σhat - σ)^2 + (ĉ - c)^2))^2 *
        ∑ i, (x i)^2 := by
    rw [sum_sq_neg]
    exact blockMatrix_mulVec_sq_le g _ _
      (fun j ↦ abs_whiteningCoef_le g σ σhat c ĉ hσ hσhat hc hĉ mmax hm j) x
  have hsum := sum_sq_add_le_of_le ((σhat⁻¹ - σ⁻¹ + (σhat - σ) * (σ^2)⁻¹) • x)
    (-(blockMatrix g (whiteningCoef g σ σhat c ĉ) *ᵥ x)) (abs_nonneg _) hF0
    (sum_sq_nonneg x) hx hy
  rw [hmul]
  calc ∑ i, ((((σhat⁻¹ - σ⁻¹ + (σhat - σ) * (σ^2)⁻¹) • x) +
          (-(blockMatrix g (whiteningCoef g σ σhat c ĉ) *ᵥ x))) i)^2
      = ∑ i, (((σhat⁻¹ - σ⁻¹ + (σhat - σ) * (σ^2)⁻¹) • x) i +
          (-(blockMatrix g (whiteningCoef g σ σhat c ĉ) *ᵥ x)) i)^2 := rfl
    _ ≤ _ := hsum
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sum_sq_nonneg x)
      apply pow_le_pow_left₀ (add_nonneg (abs_nonneg _) hF0)
      have e : (4 / σ^3 + mmax / σ^2 + 3 / 2 * mmax^2 / σ) * ((σhat - σ)^2 + (ĉ - c)^2) =
          2 / σ^3 * ((σhat - σ)^2 + (ĉ - c)^2) +
            (2 / σ^3 + mmax / σ^2 + 3 / 2 * mmax^2 / σ) * ((σhat - σ)^2 + (ĉ - c)^2) := by
        ring
      rw [e]
      linarith [hρb]

end

end RandomInterceptInstance
end ResidualProcesses
