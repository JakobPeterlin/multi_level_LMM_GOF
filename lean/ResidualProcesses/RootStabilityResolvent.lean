import ResidualProcesses.RootStabilityBasic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Relative root stability (Lemma `lem:relative-root-stability`)

Relative parametrisation `C(H) = C₀^{1/2}(I+H)C₀^{1/2}` (principal roots, `CFC.sqrt`),
`J(H) = C(H)^{-1/2}C₀^{1/2}` and `E(H) = C₀^{1/2}C(H)^{-1}C₀^{1/2}`.

Main results (any finite index type, explicit absolute constants):
* `rootRatio_lipschitz`: if `c I ≤ C₀ ≤ b I`, `0 < c ≤ b`, and `H, K` are symmetric with
  `‖H‖, ‖K‖ ≤ 1/2`, then `‖J(H) - J(K)‖ ≤ 8 (1 + log (b/c)) ‖H - K‖`.
  The proof is the paper's resolvent argument: the integral representation
  `C^{-1/2} = (2/π)∫₀^∞ (C+s²)⁻¹ ds` on bilinear forms, the resolvent identity,
  comparability `C(H) ≥ C₀/2`, and the scalar majorants of `√x/(x+s²)` on `[c/2, 3b/2]`.
* `invRatio_eq`, `invRatio_lipschitz`: `E(H) = (I+H)⁻¹`, `‖E(H) - E(K)‖ ≤ 4‖H - K‖`.
* `rootRatio_zero`, `invRatio_zero`: `J(0) = E(0) = I`.
* `rootRatio_lipschitz_commute`: if `C₀, H, K` commute pairwise, `‖J(H) - J(K)‖ ≤ √2 ‖H - K‖`.
* `root_stability_absolute`: the same bounds for arbitrary symmetric covariances `C, C'`
  in terms of the relative errors `C₀^{-1/2}(C - C₀)C₀^{-1/2}` (Theorem
  `thm:relative-boundary-F`); `absolute_comparable`: `C₀/2 ≤ C ≤ 3C₀/2`.
* `root_stability_absolute_commute`: for pairwise commuting `C₀, C, C'` the root bound holds with
  constant `√2` and no logarithm (commuting clause of `thm:relative-boundary-F`).
-/

open Matrix MeasureTheory Set Filter Topology
open scoped MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false

namespace ResidualProcesses
namespace RootStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The relative parametrisation -/

/-- `C(H) = C₀^{1/2}(I+H)C₀^{1/2}`. -/
noncomputable def relCov (C₀ H : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt C₀ * (1 + H) * CFC.sqrt C₀

/-- `J(H) = C(H)^{-1/2} C₀^{1/2}` with principal roots. -/
noncomputable def rootRatio (C₀ H : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (CFC.sqrt (relCov C₀ H))⁻¹ * CFC.sqrt C₀

/-- `E(H) = C₀^{1/2} C(H)^{-1} C₀^{1/2}`. -/
noncomputable def invRatio (C₀ H : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt C₀ * (relCov C₀ H)⁻¹ * CFC.sqrt C₀

omit [DecidableEq ι] in
theorem quad_of_le {A B : Matrix ι ι ℝ} (h : A ≤ B) (x : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x) := by
  have := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg x
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub] at this
  linarith

theorem quad_smul_one (c : ℝ) (x : ι → ℝ) :
    x ⬝ᵥ ((c • (1 : Matrix ι ι ℝ)) *ᵥ x) = c * (x ⬝ᵥ x) := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

omit [Fintype ι] in
/-- Loewner bounds `c I ≤ C₀` with `c > 0` give positive definiteness. -/
theorem posDef_of_ge {C₀ : Matrix ι ι ℝ} {c : ℝ} (hc : 0 < c)
    (hlow : c • (1 : Matrix ι ι ℝ) ≤ C₀) : C₀.PosDef := by
  have h := Matrix.PosDef.posSemidef_add (Matrix.le_iff.mp hlow) (Matrix.PosDef.one.smul hc)
  simpa using h

theorem sqrt_symm (C : Matrix ι ι ℝ) : (CFC.sqrt C)ᵀ = CFC.sqrt C := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (CFC.sqrt_nonneg C).star_eq

theorem sqrt_isUnit {C : Matrix ι ι ℝ} (hC : C.PosDef) : IsUnit (CFC.sqrt C) :=
  (CFC.isUnit_sqrt_iff _ hC.posSemidef.nonneg).mpr hC.isUnit

theorem quad_sqrt {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (x : ι → ℝ) :
    x ⬝ᵥ (C *ᵥ x) = (CFC.sqrt C *ᵥ x) ⬝ᵥ (CFC.sqrt C *ᵥ x) := by
  conv_lhs => rw [← CFC.sqrt_mul_sqrt_self C hC.nonneg]
  rw [← Matrix.mulVec_mulVec, dot_transpose, sqrt_symm]

theorem relCov_quad (C₀ H : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ (relCov C₀ H *ᵥ x) = (CFC.sqrt C₀ *ᵥ x) ⬝ᵥ ((1 + H) *ᵥ (CFC.sqrt C₀ *ᵥ x)) := by
  rw [relCov, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_transpose, sqrt_symm]

theorem relCov_isHermitian (C₀ H : Matrix ι ι ℝ) (hH : H.IsHermitian) :
    (relCov C₀ H).IsHermitian := by
  have h1 : (1 + H).IsHermitian := Matrix.isHermitian_one.add hH
  unfold relCov
  have := Matrix.isHermitian_mul_mul_conjTranspose (CFC.sqrt C₀) h1
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, sqrt_symm] using this

/-- Comparability: `C(H) ≥ C₀/2`. -/
theorem relCov_lower {C₀ H : Matrix ι ι ℝ} (hC₀ : C₀.PosSemidef) (hH : ‖H‖ ≤ 1 / 2)
    (x : ι → ℝ) : 1 / 2 * (x ⬝ᵥ (C₀ *ᵥ x)) ≤ x ⬝ᵥ (relCov C₀ H *ᵥ x) := by
  rw [relCov_quad, quad_sqrt hC₀]
  exact one_add_quad H hH _

/-- Comparability: `C(H) ≤ 3C₀/2`. -/
theorem relCov_upper {C₀ H : Matrix ι ι ℝ} (hC₀ : C₀.PosSemidef) (hH : ‖H‖ ≤ 1 / 2)
    (x : ι → ℝ) : x ⬝ᵥ (relCov C₀ H *ᵥ x) ≤ 3 / 2 * (x ⬝ᵥ (C₀ *ᵥ x)) := by
  rw [relCov_quad, quad_sqrt hC₀]
  exact one_add_quad_upper H hH _

theorem relCov_posDef {C₀ H : Matrix ι ι ℝ} (hC₀ : C₀.PosDef) (hH : H.IsHermitian)
    (hHn : ‖H‖ ≤ 1 / 2) : (relCov C₀ H).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (relCov_isHermitian C₀ H hH)
  intro x hx
  have h1 := relCov_lower hC₀.posSemidef hHn x
  have h2 := hC₀.dotProduct_mulVec_pos hx
  simp only [star_trivial] at h2 ⊢
  linarith

theorem relCov_zero (C₀ : Matrix ι ι ℝ) (hC₀ : C₀.PosSemidef) : relCov C₀ 0 = C₀ := by
  rw [relCov, add_zero, Matrix.mul_one, CFC.sqrt_mul_sqrt_self C₀ hC₀.nonneg]

/-- `J(0) = I`. -/
theorem rootRatio_zero {C₀ : Matrix ι ι ℝ} (hC₀ : C₀.PosDef) : rootRatio C₀ 0 = 1 := by
  rw [rootRatio, relCov_zero C₀ hC₀.posSemidef]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (sqrt_isUnit hC₀))

/-- `E(H) = (I+H)⁻¹`. -/
theorem invRatio_eq {C₀ : Matrix ι ι ℝ} (hC₀ : C₀.PosDef) (H : Matrix ι ι ℝ) :
    invRatio C₀ H = (1 + H)⁻¹ := by
  have hS := (Matrix.isUnit_iff_isUnit_det _).mp (sqrt_isUnit hC₀)
  rw [invRatio, relCov, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  calc CFC.sqrt C₀ * ((CFC.sqrt C₀)⁻¹ * ((1 + H)⁻¹ * (CFC.sqrt C₀)⁻¹)) * CFC.sqrt C₀
      = (CFC.sqrt C₀ * (CFC.sqrt C₀)⁻¹) * (1 + H)⁻¹ * ((CFC.sqrt C₀)⁻¹ * CFC.sqrt C₀) := by
        simp only [Matrix.mul_assoc]
    _ = (1 + H)⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ hS, Matrix.nonsing_inv_mul _ hS, Matrix.one_mul,
          Matrix.mul_one]

/-- `E(0) = I`. -/
theorem invRatio_zero {C₀ : Matrix ι ι ℝ} (hC₀ : C₀.PosDef) : invRatio C₀ 0 = 1 := by
  rw [invRatio_eq hC₀, add_zero, inv_one]

/-- `J(H)ᵀ J(H) = E(H)`. -/
theorem rootRatio_gram {C₀ H : Matrix ι ι ℝ} (hC₀ : C₀.PosDef) (hH : H.IsHermitian)
    (hHn : ‖H‖ ≤ 1 / 2) : (rootRatio C₀ H)ᵀ * rootRatio C₀ H = invRatio C₀ H := by
  have hA := relCov_posDef hC₀ hH hHn
  rw [rootRatio, Matrix.transpose_mul, sqrt_symm, Matrix.transpose_nonsing_inv, sqrt_symm,
    invRatio]
  have : (CFC.sqrt (relCov C₀ H))⁻¹ * (CFC.sqrt (relCov C₀ H))⁻¹ = (relCov C₀ H)⁻¹ := by
    rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg]
  calc CFC.sqrt C₀ * (CFC.sqrt (relCov C₀ H))⁻¹ * ((CFC.sqrt (relCov C₀ H))⁻¹ * CFC.sqrt C₀)
      = CFC.sqrt C₀ * ((CFC.sqrt (relCov C₀ H))⁻¹ * (CFC.sqrt (relCov C₀ H))⁻¹) *
          CFC.sqrt C₀ := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [this]

/-! ### The resolvent integrand -/

/-- Resolvent identity. -/
theorem resolvent_sub (A B : Matrix ι ι ℝ) (t : ℝ) (hA : IsUnit (A + t • (1 : Matrix ι ι ℝ)))
    (hB : IsUnit (B + t • (1 : Matrix ι ι ℝ))) :
    (A + t • (1 : Matrix ι ι ℝ))⁻¹ - (B + t • (1 : Matrix ι ι ℝ))⁻¹ =
      (A + t • (1 : Matrix ι ι ℝ))⁻¹ * (B - A) * (B + t • (1 : Matrix ι ι ℝ))⁻¹ := by
  have hBA : B - A = (B + t • (1 : Matrix ι ι ℝ)) - (A + t • (1 : Matrix ι ι ℝ)) := by abel
  rw [hBA]
  exact mat_inv_sub_inv hA hB

theorem shift_isUnit {A : Matrix ι ι ℝ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 < t) :
    IsUnit (A + t • (1 : Matrix ι ι ℝ)) := by
  refine (inv_bound _ t ht (fun x ↦ ?_)).1
  rw [Matrix.add_mulVec, dotProduct_add, quad_smul_one]
  have := hA.dotProduct_mulVec_nonneg x
  simp only [star_trivial] at this
  linarith

theorem relCov_sub (C₀ H K : Matrix ι ι ℝ) :
    relCov C₀ K - relCov C₀ H = CFC.sqrt C₀ * (K - H) * CFC.sqrt C₀ := by
  simp only [relCov, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
  abel

theorem resolvent_symm {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (t : ℝ) :
    ((A + t • (1 : Matrix ι ι ℝ))⁻¹)ᵀ = (A + t • (1 : Matrix ι ι ℝ))⁻¹ := by
  have hAt : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA
  rw [Matrix.transpose_nonsing_inv, Matrix.transpose_add, hAt, Matrix.transpose_smul,
    Matrix.transpose_one]

/-- `R A R = f(A)` with `f(x) = x/(x+t)²`, `R = (A+tI)⁻¹`. -/
theorem resolvent_sandwich {A : Matrix ι ι ℝ} (hA : A.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    (A + t • (1 : Matrix ι ι ℝ))⁻¹ * A * (A + t • (1 : Matrix ι ι ℝ))⁻¹ =
      cfc (fun x ↦ (x + t)⁻¹ * x * (x + t)⁻¹) A := by
  rw [cfc_mul' A (fun x ↦ (x + t)⁻¹ * x) (fun x ↦ (x + t)⁻¹),
    cfc_mul' A (fun x ↦ (x + t)⁻¹) (fun x ↦ x), cfc_id' ℝ A hA.isHermitian.isSelfAdjoint,
    ← resolvent_eq_cfc hA.isHermitian t
      (fun i ↦ (add_pos_of_pos_of_nonneg (hA.eigenvalues_pos i) ht).ne')]

theorem relCov_eigen {C₀ H : Matrix ι ι ℝ} (hC₀ : C₀.PosDef) {c b : ℝ}
    (hlow : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (C₀ *ᵥ x)) (hup : ∀ x, x ⬝ᵥ (C₀ *ᵥ x) ≤ b * (x ⬝ᵥ x))
    (hH : H.IsHermitian) (hHn : ‖H‖ ≤ 1 / 2) (i : ι) :
    c / 2 ≤ (relCov_posDef hC₀ hH hHn).isHermitian.eigenvalues i ∧
      (relCov_posDef hC₀ hH hHn).isHermitian.eigenvalues i ≤ 3 / 2 * b := by
  apply eigenvalue_mem
  · intro x
    have h1 := relCov_lower hC₀.posSemidef hHn x
    have h2 := hlow x
    linarith
  · intro x
    have h1 := relCov_upper hC₀.posSemidef hHn x
    have h2 := hup x
    linarith

omit [Fintype ι] [DecidableEq ι] in
theorem sandwich_le_inv {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    (x + t)⁻¹ * x * (x + t)⁻¹ ≤ x⁻¹ := by
  have hxt : 0 < x + t := by linarith
  have h : (x + t)⁻¹ * x * (x + t)⁻¹ = x / (x + t) ^ 2 := by field_simp
  rw [h, div_le_iff₀ (by positivity)]
  rw [inv_mul_eq_div, le_div_iff₀ hx]
  nlinarith

/-- Pointwise bound on the resolvent-difference integrand:
`|uᵀ[(C(H)+t)⁻¹ - (C(K)+t)⁻¹]C₀^{1/2}w| ≤ 2√2 g ‖H-K‖ ‖u‖ ‖w‖` whenever
`x/(x+t)² ≤ g²` on `[c/2, 3b/2]`. -/
theorem integrand_bound {C₀ H K : Matrix ι ι ℝ} (hC₀ : C₀.PosDef) {c b : ℝ}
    (hlow : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (C₀ *ᵥ x)) (hup : ∀ x, x ⬝ᵥ (C₀ *ᵥ x) ≤ b * (x ⬝ᵥ x))
    (hH : H.IsHermitian) (hK : K.IsHermitian) (hHn : ‖H‖ ≤ 1 / 2) (hKn : ‖K‖ ≤ 1 / 2)
    {t : ℝ} (ht : 0 < t) (g : ℝ) (hg : 0 ≤ g)
    (hgb : ∀ x, c / 2 ≤ x → x ≤ 3 / 2 * b → (x + t)⁻¹ * x * (x + t)⁻¹ ≤ g ^ 2)
    (u w : ι → ℝ) :
    |u ⬝ᵥ ((relCov C₀ H + t • (1 : Matrix ι ι ℝ))⁻¹ *ᵥ (CFC.sqrt C₀ *ᵥ w)) -
      u ⬝ᵥ ((relCov C₀ K + t • (1 : Matrix ι ι ℝ))⁻¹ *ᵥ (CFC.sqrt C₀ *ᵥ w))| ≤
      2 * Real.sqrt 2 * g * ‖H - K‖ * vnorm u * vnorm w := by
  have hA := relCov_posDef hC₀ hH hHn
  have hB := relCov_posDef hC₀ hK hKn
  set S := CFC.sqrt C₀ with hSdef
  set A := relCov C₀ H with hAdef
  set B := relCov C₀ K with hBdef
  set RA := (A + t • (1 : Matrix ι ι ℝ))⁻¹ with hRAdef
  set RB := (B + t • (1 : Matrix ι ι ℝ))⁻¹ with hRBdef
  have hRA : RAᵀ = RA := resolvent_symm hA.isHermitian t
  have hRB : RBᵀ = RB := resolvent_symm hB.isHermitian t
  have hdiff : RA - RB = RA * (S * (K - H) * S) * RB := by
    rw [hRAdef, hRBdef, resolvent_sub A B t (shift_isUnit hA.posSemidef ht)
      (shift_isUnit hB.posSemidef ht), hAdef, hBdef, relCov_sub]
  set p := S *ᵥ (RA *ᵥ u) with hpdef
  set q := S *ᵥ (RB *ᵥ (S *ᵥ w)) with hqdef
  have hD : u ⬝ᵥ (RA *ᵥ (S *ᵥ w)) - u ⬝ᵥ (RB *ᵥ (S *ᵥ w)) = p ⬝ᵥ ((K - H) *ᵥ q) := by
    rw [← dotProduct_sub, ← Matrix.sub_mulVec, hdiff]
    simp only [← Matrix.mulVec_mulVec]
    rw [dot_transpose RA, hRA, dot_transpose S, hSdef, sqrt_symm]
  -- the left factor
  have hp : vnorm p ≤ Real.sqrt 2 * g * vnorm u := by
    have h1 : vnorm p ^ 2 ≤ (Real.sqrt 2 * g * vnorm u) ^ 2 := by
      rw [vnorm_sq, hpdef, hSdef, ← quad_sqrt hC₀.posSemidef]
      have h2 := relCov_lower hC₀.posSemidef hHn (RA *ᵥ u)
      have h3 : (RA *ᵥ u) ⬝ᵥ (A *ᵥ (RA *ᵥ u)) =
          u ⬝ᵥ (cfc (fun x ↦ (x + t)⁻¹ * x * (x + t)⁻¹) A *ᵥ u) := by
        rw [← resolvent_sandwich hA ht.le, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          dot_transpose RA u, hRA]
      have h4 := quad_cfc_le hA.isHermitian (fun x ↦ (x + t)⁻¹ * x * (x + t)⁻¹) (g ^ 2)
        (fun i ↦ hgb _ (relCov_eigen hC₀ hlow hup hH hHn i).1
          (relCov_eigen hC₀ hlow hup hH hHn i).2) u
      have h5 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [mul_pow, mul_pow, h5, vnorm_sq]
      rw [hAdef] at h3
      nlinarith
    exact le_of_sq_le_sq' (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hg) (vnorm_nonneg u)) h1
      (vnorm_nonneg _)
  -- the right factor
  have hq : vnorm q ≤ 2 * vnorm w := by
    have h1 : vnorm q ^ 2 ≤ (2 * vnorm w) ^ 2 := by
      rw [vnorm_sq, hqdef, hSdef, ← quad_sqrt hC₀.posSemidef]
      have h2 := relCov_lower hC₀.posSemidef hKn (RB *ᵥ (CFC.sqrt C₀ *ᵥ w))
      have h3 : (RB *ᵥ (CFC.sqrt C₀ *ᵥ w)) ⬝ᵥ (B *ᵥ (RB *ᵥ (CFC.sqrt C₀ *ᵥ w))) =
          (CFC.sqrt C₀ *ᵥ w) ⬝ᵥ (cfc (fun x ↦ (x + t)⁻¹ * x * (x + t)⁻¹) B *ᵥ
            (CFC.sqrt C₀ *ᵥ w)) := by
        rw [← resolvent_sandwich hB ht.le, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          dot_transpose RB, hRB]
      have h4 := quad_cfc_mono hB.isHermitian (fun x ↦ (x + t)⁻¹ * x * (x + t)⁻¹)
        (fun x ↦ x⁻¹) (fun i ↦ sandwich_le_inv (hB.eigenvalues_pos i) ht.le)
        (CFC.sqrt C₀ *ᵥ w)
      have h5 : (CFC.sqrt C₀ *ᵥ w) ⬝ᵥ (cfc (fun x : ℝ ↦ x⁻¹) B *ᵥ (CFC.sqrt C₀ *ᵥ w)) =
          w ⬝ᵥ ((1 + K)⁻¹ *ᵥ w) := by
        rw [← inv_eq_cfc hB.isHermitian (fun i ↦ (hB.eigenvalues_pos i).ne'),
          ← invRatio_eq hC₀ K, invRatio, ← hBdef, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, dot_transpose (CFC.sqrt C₀) w, sqrt_symm]
      have h6 : w ⬝ᵥ ((1 + K)⁻¹ *ᵥ w) ≤ 2 * vnorm w ^ 2 := by
        rw [vnorm_sq]
        exact (one_add_inv_quad K hKn w).2
      rw [hBdef] at h3
      nlinarith
    exact le_of_sq_le_sq' (mul_nonneg (by norm_num) (vnorm_nonneg w)) h1 (vnorm_nonneg _)
  rw [hD]
  have h1 := dot_mulVec_le (K - H) p q
  rw [norm_sub_rev] at h1
  calc |p ⬝ᵥ ((K - H) *ᵥ q)| ≤ ‖H - K‖ * vnorm p * vnorm q := h1
    _ ≤ ‖H - K‖ * (Real.sqrt 2 * g * vnorm u) * (2 * vnorm w) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hp (norm_nonneg _)) hq (vnorm_nonneg _)
        exact mul_nonneg (norm_nonneg _)
          (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hg) (vnorm_nonneg u))
    _ = 2 * Real.sqrt 2 * g * ‖H - K‖ * vnorm u * vnorm w := by ring

/-! ### Scalar majorants and the logarithmic integral -/

omit [Fintype ι] [DecidableEq ι] in
/-- Small-`s` majorant: `x/(x+s²)² ≤ (2/(√c'+s))²` for `x ≥ c' > 0`. -/
theorem sandwich_le_small {c' x s : ℝ} (hc' : 0 < c') (hx : c' ≤ x) (hs : 0 < s) :
    (x + s ^ 2)⁻¹ * x * (x + s ^ 2)⁻¹ ≤ (2 / (Real.sqrt c' + s)) ^ 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le hc' hx
  set y := Real.sqrt x with hy
  set a := Real.sqrt c' with ha
  have hy2 : y ^ 2 = x := Real.sq_sqrt hx0.le
  have ha0 : 0 < a := Real.sqrt_pos.mpr hc'
  have hay : a ≤ y := Real.sqrt_le_sqrt hx
  have hxs : 0 < x + s ^ 2 := by positivity
  have h1 : (x + s ^ 2)⁻¹ * x * (x + s ^ 2)⁻¹ = (y / (x + s ^ 2)) ^ 2 := by
    rw [div_pow, hy2]; field_simp
  rw [h1]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_div_iff₀ hxs (by positivity)]
  rw [← hy2]
  nlinarith [mul_pos ha0 hs, sq_nonneg (y - s)]

omit [Fintype ι] [DecidableEq ι] in
/-- Large-`s` majorant: `x/(x+s²)² ≤ (√b'/s²)²` for `0 < x ≤ b'`. -/
theorem sandwich_le_large {b' x s : ℝ} (hx0 : 0 < x) (hx : x ≤ b') (hs : 0 < s) :
    (x + s ^ 2)⁻¹ * x * (x + s ^ 2)⁻¹ ≤ (Real.sqrt b' / s ^ 2) ^ 2 := by
  have hb' : 0 < b' := lt_of_lt_of_le hx0 hx
  have hxs : 0 < x + s ^ 2 := by positivity
  rw [div_pow, Real.sq_sqrt hb'.le]
  have h1 : (x + s ^ 2)⁻¹ * x * (x + s ^ 2)⁻¹ = x / (x + s ^ 2) ^ 2 := by field_simp
  rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (s ^ 2) ^ 2 ≤ (x + s ^ 2) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity); linarith
  calc x * (s ^ 2) ^ 2 ≤ b' * (s ^ 2) ^ 2 := by
        apply mul_le_mul_of_nonneg_right hx (by positivity)
    _ ≤ b' * (x + s ^ 2) ^ 2 := mul_le_mul_of_nonneg_left this hb'.le

omit [Fintype ι] [DecidableEq ι] in
theorem integral_Ioc_inv_add {a β : ℝ} (ha : 0 < a) (hβ : 0 ≤ β) :
    IntegrableOn (fun s : ℝ ↦ (a + s)⁻¹) (Ioc 0 β) ∧
      ∫ s in Ioc 0 β, (a + s)⁻¹ = Real.log ((a + β) / a) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ (a + s)⁻¹) (uIcc 0 β) := by
    apply ContinuousOn.inv₀ (by fun_prop)
    intro s hs
    rw [uIcc_of_le hβ] at hs
    have := hs.1
    linarith
  have hii : IntervalIntegrable (fun s : ℝ ↦ (a + s)⁻¹) volume 0 β := hcont.intervalIntegrable
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hβ).mp hii, ?_⟩
  rw [← intervalIntegral.integral_of_le hβ, intervalIntegral.integral_comp_add_left
    (fun x : ℝ ↦ x⁻¹) a, add_zero]
  apply integral_inv
  rw [uIcc_of_le (by linarith)]
  intro h
  have := h.1
  linarith

omit [Fintype ι] [DecidableEq ι] in
theorem integral_Ioi_inv_sq {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun s : ℝ ↦ (s ^ 2)⁻¹) (Ioi β) ∧ ∫ s in Ioi β, (s ^ 2)⁻¹ = β⁻¹ := by
  have heq : EqOn (fun s : ℝ ↦ (s ^ 2)⁻¹) (fun s : ℝ ↦ s ^ (-2 : ℝ)) (Ioi β) := by
    intro s hs
    have hs0 : 0 < s := lt_trans hβ hs
    simp only
    rw [Real.rpow_neg hs0.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ (-2 : ℝ)) (Ioi β) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hβ
  refine ⟨hint.congr_fun heq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_Ioi_rpow_of_lt (by norm_num) hβ]
  norm_num
  rw [Real.rpow_neg_one]

/-! ### The logarithmic root bound -/

/-- The bilinear form of `J(H) - J(K)`, with the explicit resolvent-integral constant. -/
theorem rootRatio_bilinear {C₀ H K : Matrix ι ι ℝ} (hC₀ : C₀.PosDef) {c b : ℝ} (hc : 0 < c)
    (hcb : c ≤ b)
    (hlow : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (C₀ *ᵥ x)) (hup : ∀ x, x ⬝ᵥ (C₀ *ᵥ x) ≤ b * (x ⬝ᵥ x))
    (hH : H.IsHermitian) (hK : K.IsHermitian) (hHn : ‖H‖ ≤ 1 / 2) (hKn : ‖K‖ ≤ 1 / 2)
    (u w : ι → ℝ) :
    |u ⬝ᵥ ((rootRatio C₀ H - rootRatio C₀ K) *ᵥ w)| ≤
      2 / Real.pi * (2 * Real.log ((Real.sqrt (c / 2) + Real.sqrt (3 / 2 * b)) /
        Real.sqrt (c / 2)) + 1) * (2 * Real.sqrt 2 * ‖H - K‖ * vnorm u * vnorm w) := by
  have hA := relCov_posDef hC₀ hH hHn
  have hB := relCov_posDef hC₀ hK hKn
  set a := Real.sqrt (c / 2) with ha
  set β := Real.sqrt (3 / 2 * b) with hβ
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb0 : 0 < b := lt_of_lt_of_le hc hcb
  have hβ0 : 0 < β := Real.sqrt_pos.mpr (by linarith)
  set K₀ := 2 * Real.sqrt 2 * ‖H - K‖ * vnorm u * vnorm w with hK₀
  set FH : ℝ → ℝ := fun s ↦ u ⬝ᵥ ((relCov C₀ H + (s ^ 2) • (1 : Matrix ι ι ℝ))⁻¹ *ᵥ
    (CFC.sqrt C₀ *ᵥ w)) with hFH
  set FK : ℝ → ℝ := fun s ↦ u ⬝ᵥ ((relCov C₀ K + (s ^ 2) • (1 : Matrix ι ι ℝ))⁻¹ *ᵥ
    (CFC.sqrt C₀ *ᵥ w)) with hFK
  obtain ⟨hIH, hVH⟩ := integral_resolvent hA u (CFC.sqrt C₀ *ᵥ w)
  obtain ⟨hIK, hVK⟩ := integral_resolvent hB u (CFC.sqrt C₀ *ᵥ w)
  have hD : IntegrableOn (fun s ↦ FH s - FK s) (Ioi 0) := hIH.sub hIK
  have hval : ∫ s in Ioi (0:ℝ), (FH s - FK s) =
      Real.pi / 2 * (u ⬝ᵥ ((rootRatio C₀ H - rootRatio C₀ K) *ᵥ w)) := by
    rw [integral_sub hIH hIK, hVH, hVK, Matrix.sub_mulVec, dotProduct_sub, rootRatio, rootRatio,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    ring
  have hsmall : ∀ s ∈ Ioc (0:ℝ) β, ‖FH s - FK s‖ ≤ 2 * K₀ * (a + s)⁻¹ := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have h := integrand_bound hC₀ hlow hup hH hK hHn hKn (t := s ^ 2) (by positivity)
      (2 / (a + s)) (by positivity)
      (fun x hx _ ↦ sandwich_le_small (by linarith) hx hs0) u w
    rw [Real.norm_eq_abs]
    calc |FH s - FK s| ≤ 2 * Real.sqrt 2 * (2 / (a + s)) * ‖H - K‖ * vnorm u * vnorm w := h
      _ = 2 * K₀ * (a + s)⁻¹ := by rw [hK₀]; field_simp
  have hlarge : ∀ s ∈ Ioi β, ‖FH s - FK s‖ ≤ K₀ * β * (s ^ 2)⁻¹ := by
    intro s hs
    have hs0 : 0 < s := lt_trans hβ0 hs
    have h := integrand_bound hC₀ hlow hup hH hK hHn hKn (t := s ^ 2) (by positivity)
      (β / s ^ 2) (by positivity)
      (fun x hx hx' ↦ sandwich_le_large (by linarith) hx' hs0) u w
    rw [Real.norm_eq_abs]
    calc |FH s - FK s| ≤ 2 * Real.sqrt 2 * (β / s ^ 2) * ‖H - K‖ * vnorm u * vnorm w := h
      _ = K₀ * β * (s ^ 2)⁻¹ := by rw [hK₀]; field_simp
  have hsplit : ∫ s in Ioi (0:ℝ), (FH s - FK s) =
      (∫ s in Ioc (0:ℝ) β, (FH s - FK s)) + ∫ s in Ioi β, (FH s - FK s) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hβ0.le]
    exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hD.mono_set Set.Ioc_subset_Ioi_self) (hD.mono_set (Set.Ioi_subset_Ioi hβ0.le))
  obtain ⟨hI1, hV1⟩ := integral_Ioc_inv_add ha0 hβ0.le
  obtain ⟨hI2, hV2⟩ := integral_Ioi_inv_sq hβ0
  have hb1 : ‖∫ s in Ioc (0:ℝ) β, (FH s - FK s)‖ ≤ 2 * K₀ * Real.log ((a + β) / a) := by
    have := norm_integral_le_of_norm_le (hI1.const_mul (2 * K₀))
      (ae_restrict_of_forall_mem measurableSet_Ioc hsmall)
    rwa [integral_const_mul, hV1] at this
  have hb2 : ‖∫ s in Ioi β, (FH s - FK s)‖ ≤ K₀ := by
    have := norm_integral_le_of_norm_le (hI2.const_mul (K₀ * β))
      (ae_restrict_of_forall_mem measurableSet_Ioi hlarge)
    rw [integral_const_mul, hV2] at this
    calc _ ≤ K₀ * β * β⁻¹ := this
      _ = K₀ := by field_simp
  have htot : |Real.pi / 2 * (u ⬝ᵥ ((rootRatio C₀ H - rootRatio C₀ K) *ᵥ w))| ≤
      2 * K₀ * Real.log ((a + β) / a) + K₀ := by
    rw [← hval, hsplit, ← Real.norm_eq_abs]
    exact (norm_add_le _ _).trans (add_le_add hb1 hb2)
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < Real.pi / 2)] at htot
  have hpi : 0 < Real.pi := Real.pi_pos
  set X := |u ⬝ᵥ ((rootRatio C₀ H - rootRatio C₀ K) *ᵥ w)|
  have hX : X = 2 / Real.pi * (Real.pi / 2 * X) := by field_simp
  rw [hX]
  calc 2 / Real.pi * (Real.pi / 2 * X) ≤
        2 / Real.pi * (2 * K₀ * Real.log ((a + β) / a) + K₀) :=
        mul_le_mul_of_nonneg_left htot (by positivity)
    _ = _ := by rw [hK₀]; ring

omit [Fintype ι] [DecidableEq ι] in
/-- Numerical simplification of the resolvent-integral constant. -/
theorem constant_simplify {c b : ℝ} (hc : 0 < c) (hcb : c ≤ b) :
    2 / Real.pi * (2 * Real.log ((Real.sqrt (c / 2) + Real.sqrt (3 / 2 * b)) /
      Real.sqrt (c / 2)) + 1) * (2 * Real.sqrt 2) ≤ 8 * (1 + Real.log (b / c)) := by
  have hb : 0 < b := lt_of_lt_of_le hc hcb
  set a := Real.sqrt (c / 2) with ha
  set β := Real.sqrt (3 / 2 * b) with hβ
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hβ0 : 0 < β := Real.sqrt_pos.mpr (by linarith)
  have hab : a ≤ β := Real.sqrt_le_sqrt (by linarith)
  have hlogbc : 0 ≤ Real.log (b / c) := Real.log_nonneg ((one_le_div hc).mpr hcb)
  have h1 : Real.log ((a + β) / a) ≤ Real.log (2 * β / a) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) ha0.le)
  have h2 : (2 * β / a) ^ 2 = 12 * (b / c) := by
    rw [div_pow, mul_pow, ha, hβ, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    field_simp
    ring
  have h3 : 2 * Real.log (2 * β / a) = Real.log 12 + Real.log (b / c) := by
    have := Real.log_pow (2 * β / a) 2
    rw [h2, Real.log_mul (by norm_num) (by positivity)] at this
    push_cast at this
    linarith
  have h12 : Real.log 12 ≤ 3 := by
    have h16 : Real.log 12 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
    have : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16:ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  have hL : 2 * Real.log ((a + β) / a) + 1 ≤ 4 + Real.log (b / c) := by linarith
  have hL0 : 0 ≤ 2 * Real.log ((a + β) / a) + 1 := by
    have : 0 ≤ Real.log ((a + β) / a) := Real.log_nonneg (by rw [le_div_iff₀ ha0]; linarith)
    linarith
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hpi := Real.pi_gt_three
  have hk : 2 / Real.pi * (2 * Real.sqrt 2) ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  calc 2 / Real.pi * (2 * Real.log ((a + β) / a) + 1) * (2 * Real.sqrt 2)
      = (2 / Real.pi * (2 * Real.sqrt 2)) * (2 * Real.log ((a + β) / a) + 1) := by ring
    _ ≤ 2 * (4 + Real.log (b / c)) := mul_le_mul hk hL hL0 (by norm_num)
    _ ≤ 8 * (1 + Real.log (b / c)) := by linarith

/-- **Relative root stability**, quadratic-form hypotheses `c‖x‖² ≤ xᵀC₀x ≤ b‖x‖²`. -/
theorem rootRatio_lipschitz' {C₀ H K : Matrix ι ι ℝ} (hC₀ : C₀.PosDef) {c b : ℝ} (hc : 0 < c)
    (hcb : c ≤ b)
    (hlow : ∀ x, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (C₀ *ᵥ x)) (hup : ∀ x, x ⬝ᵥ (C₀ *ᵥ x) ≤ b * (x ⬝ᵥ x))
    (hH : H.IsHermitian) (hK : K.IsHermitian) (hHn : ‖H‖ ≤ 1 / 2) (hKn : ‖K‖ ≤ 1 / 2) :
    ‖rootRatio C₀ H - rootRatio C₀ K‖ ≤ 8 * (1 + Real.log (b / c)) * ‖H - K‖ := by
  have hk := constant_simplify hc hcb
  have hlog : 0 ≤ Real.log (b / c) := Real.log_nonneg ((one_le_div hc).mpr hcb)
  apply opNorm_le_of_bilinear _ _ (by positivity)
  intro u w
  have h := rootRatio_bilinear hC₀ hc hcb hlow hup hH hK hHn hKn u w
  have hn : 0 ≤ ‖H - K‖ * vnorm u * vnorm w := by
    have := vnorm_nonneg u; have := vnorm_nonneg w; have := norm_nonneg (H - K); positivity
  calc _ ≤ _ := h
    _ = (2 / Real.pi * (2 * Real.log ((Real.sqrt (c / 2) + Real.sqrt (3 / 2 * b)) /
          Real.sqrt (c / 2)) + 1) * (2 * Real.sqrt 2)) * (‖H - K‖ * vnorm u * vnorm w) := by
        ring
    _ ≤ (8 * (1 + Real.log (b / c))) * (‖H - K‖ * vnorm u * vnorm w) :=
        mul_le_mul_of_nonneg_right hk hn
    _ = 8 * (1 + Real.log (b / c)) * ‖H - K‖ * vnorm u * vnorm w := by ring

/-- **Lemma `lem:relative-root-stability`, root bound** (relative parametrisation).
If `c I ≤ C₀ ≤ b I` with `0 < c ≤ b`, and `H, K` are symmetric with `‖H‖, ‖K‖ ≤ 1/2`, then
`‖C(H)^{-1/2}C₀^{1/2} - C(K)^{-1/2}C₀^{1/2}‖ ≤ 8 (1 + log (b/c)) ‖H - K‖`. -/
theorem rootRatio_lipschitz {C₀ H K : Matrix ι ι ℝ} {c b : ℝ} (hc : 0 < c) (hcb : c ≤ b)
    (hlow : c • (1 : Matrix ι ι ℝ) ≤ C₀) (hup : C₀ ≤ b • (1 : Matrix ι ι ℝ))
    (hH : H.IsHermitian) (hK : K.IsHermitian) (hHn : ‖H‖ ≤ 1 / 2) (hKn : ‖K‖ ≤ 1 / 2) :
    ‖rootRatio C₀ H - rootRatio C₀ K‖ ≤ 8 * (1 + Real.log (b / c)) * ‖H - K‖ :=
  rootRatio_lipschitz' (posDef_of_ge hc hlow) hc hcb
    (fun x ↦ by have := quad_of_le hlow x; rwa [quad_smul_one] at this)
    (fun x ↦ by have := quad_of_le hup x; rwa [quad_smul_one] at this) hH hK hHn hKn

/-! ### The inverse ratio `E` and norm bounds for `J` -/

/-- `‖E(H) - E(K)‖ ≤ 4‖H - K‖`. -/
theorem invRatio_lipschitz {C₀ H K : Matrix ι ι ℝ} (hC₀ : C₀.PosDef) (hHn : ‖H‖ ≤ 1 / 2)
    (hKn : ‖K‖ ≤ 1 / 2) : ‖invRatio C₀ H - invRatio C₀ K‖ ≤ 4 * ‖H - K‖ := by
  rw [invRatio_eq hC₀, invRatio_eq hC₀,
    mat_inv_sub_inv (one_add_isUnit H hHn) (one_add_isUnit K hKn)]
  have h1 : (1 + K) - (1 + H) = -(H - K) := by abel
  rw [h1]
  calc ‖(1 + H)⁻¹ * -(H - K) * (1 + K)⁻¹‖ ≤ ‖(1 + H)⁻¹‖ * ‖-(H - K)‖ * ‖(1 + K)⁻¹‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 2 * ‖H - K‖ * 2 := by
        rw [norm_neg]
        apply mul_le_mul (mul_le_mul_of_nonneg_right (opNorm_one_add_inv_le H hHn)
          (norm_nonneg _)) (opNorm_one_add_inv_le K hKn) (norm_nonneg _) (by positivity)
    _ = 4 * ‖H - K‖ := by ring

/-- `‖E(H) - I‖ ≤ 2‖H‖`. -/
theorem invRatio_sub_one {C₀ H : Matrix ι ι ℝ} (hC₀ : C₀.PosDef) (hHn : ‖H‖ ≤ 1 / 2) :
    ‖invRatio C₀ H - 1‖ ≤ 2 * ‖H‖ := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (one_add_isUnit H hHn)
  rw [invRatio_eq hC₀]
  have h1 : (1 + H)⁻¹ - 1 = -((1 + H)⁻¹ * H) := by
    calc (1 + H)⁻¹ - 1 = (1 + H)⁻¹ - (1 + H)⁻¹ * (1 + H) := by
          rw [Matrix.nonsing_inv_mul _ hu]
      _ = -((1 + H)⁻¹ * H) := by rw [Matrix.mul_add, Matrix.mul_one]; abel
  rw [h1, norm_neg]
  calc ‖(1 + H)⁻¹ * H‖ ≤ ‖(1 + H)⁻¹‖ * ‖H‖ := norm_mul_le _ _
    _ ≤ 2 * ‖H‖ := mul_le_mul_of_nonneg_right (opNorm_one_add_inv_le H hHn) (norm_nonneg _)

/-- `‖J(H) v‖² = vᵀ E(H) v = vᵀ(I+H)⁻¹v`. -/
theorem rootRatio_sq {C₀ H : Matrix ι ι ℝ} (hC₀ : C₀.PosDef) (hH : H.IsHermitian)
    (hHn : ‖H‖ ≤ 1 / 2) (v : ι → ℝ) :
    vnorm (rootRatio C₀ H *ᵥ v) ^ 2 = v ⬝ᵥ ((1 + H)⁻¹ *ᵥ v) := by
  rw [vnorm_sq, dot_transpose, Matrix.mulVec_mulVec, rootRatio_gram hC₀ hH hHn, invRatio_eq hC₀]
  exact dotProduct_comm _ _

/-- `‖J(H)‖ ≤ √2`. -/
theorem rootRatio_norm_le {C₀ H : Matrix ι ι ℝ} (hC₀ : C₀.PosDef) (hH : H.IsHermitian)
    (hHn : ‖H‖ ≤ 1 / 2) : ‖rootRatio C₀ H‖ ≤ Real.sqrt 2 := by
  apply opNorm_le_of_vnorm _ _ (Real.sqrt_nonneg 2)
  intro v
  apply le_of_sq_le_sq' (mul_nonneg (Real.sqrt_nonneg 2) (vnorm_nonneg v)) _ (vnorm_nonneg _)
  rw [rootRatio_sq hC₀ hH hHn, mul_pow, Real.sq_sqrt (by norm_num), vnorm_sq]
  exact (one_add_inv_quad H hHn v).2

/-- `‖J(H) v‖² ≥ (2/3)‖v‖²`: the singular values of `J(H)` are at least `√(2/3)`. -/
theorem rootRatio_lower {C₀ H : Matrix ι ι ℝ} (hC₀ : C₀.PosDef) (hH : H.IsHermitian)
    (hHn : ‖H‖ ≤ 1 / 2) (v : ι → ℝ) :
    2 / 3 * vnorm v ^ 2 ≤ vnorm (rootRatio C₀ H *ᵥ v) ^ 2 := by
  rw [rootRatio_sq hC₀ hH hHn, vnorm_sq]
  exact (one_add_inv_quad H hHn v).1

/-! ### The commuting case -/

theorem sqrt_commute {A B : Matrix ι ι ℝ} (h : Commute A B) : Commute (CFC.sqrt A) B :=
  h.cfcₙ_nnreal NNReal.sqrt

theorem one_add_posDef {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (hHn : ‖H‖ ≤ 1 / 2) :
    (1 + H).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_one.add hH)
  intro x hx
  have h1 := one_add_quad H hHn x
  have h2 : 0 < x ⬝ᵥ x := by
    have := Matrix.PosDef.one.dotProduct_mulVec_pos (n := ι) (R := ℝ) hx
    simpa using this
  simp only [star_trivial]
  linarith

/-- The principal root of `I + H` is at least `1/√2` in quadratic form. -/
theorem sqrt_one_add_quad {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (hHn : ‖H‖ ≤ 1 / 2)
    (x : ι → ℝ) : (Real.sqrt 2)⁻¹ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (CFC.sqrt (1 + H) *ᵥ x) := by
  have hP := one_add_posDef hH hHn
  rw [sqrt_eq_cfc hP.posSemidef]
  apply quad_cfc_ge hP.isHermitian
  intro i
  have hlo := (eigenvalue_mem hP.isHermitian (1 / 2) (3 / 2) (one_add_quad H hHn)
    (one_add_quad_upper H hHn) i).1
  rw [show (Real.sqrt 2)⁻¹ = Real.sqrt (1 / 2) by
    rw [Real.sqrt_div' 1 (by norm_num : (0:ℝ) ≤ 2)]; simp]
  exact Real.sqrt_le_sqrt hlo

/-- In the commuting case `J(H) = (I+H)^{-1/2}`. -/
theorem rootRatio_of_commute {C₀ H : Matrix ι ι ℝ} (hC₀ : C₀.PosDef) (hH : H.IsHermitian)
    (hHn : ‖H‖ ≤ 1 / 2) (hc : Commute C₀ H) : rootRatio C₀ H = (CFC.sqrt (1 + H))⁻¹ := by
  set S := CFC.sqrt C₀ with hS
  set R := CFC.sqrt (1 + H) with hR
  have hP := one_add_posDef hH hHn
  have hSH : Commute S (1 + H) := (Commute.one_right S).add_right (sqrt_commute hc)
  have hRS : Commute R S := sqrt_commute hSH.symm
  have hSR : Commute S R := hRS.symm
  have hnn : 0 ≤ S * R := Commute.mul_nonneg (CFC.sqrt_nonneg C₀) (CFC.sqrt_nonneg (1 + H)) hSR
  have hsq : (S * R) * (S * R) = relCov C₀ H := by
    have h1 : S * R * (S * R) = (S * S) * (R * R) := by
      calc S * R * (S * R) = S * (R * S) * R := by simp only [Matrix.mul_assoc]
        _ = S * (S * R) * R := by rw [hRS.eq]
        _ = (S * S) * (R * R) := by simp only [Matrix.mul_assoc]
    rw [h1, hR, CFC.sqrt_mul_sqrt_self _ hP.posSemidef.nonneg, relCov, ← hS]
    rw [Matrix.mul_assoc S (1 + H) S, ← hSH.eq, ← Matrix.mul_assoc]
  have hroot : CFC.sqrt (relCov C₀ H) = S * R := CFC.sqrt_unique hsq hnn
  have hSu := (Matrix.isUnit_iff_isUnit_det _).mp (sqrt_isUnit hC₀)
  rw [rootRatio, hroot, Matrix.mul_inv_rev, Matrix.mul_assoc, ← hS, Matrix.nonsing_inv_mul _ hSu,
    Matrix.mul_one]

/-- **Commuting case of Lemma `lem:relative-root-stability`**: if `C₀, H, K` commute pairwise,
`‖J(H) - J(K)‖ ≤ √2 ‖H - K‖`, with no logarithm and no spectral bounds on `C₀`. -/
theorem rootRatio_lipschitz_commute {C₀ H K : Matrix ι ι ℝ} (hC₀ : C₀.PosDef)
    (hH : H.IsHermitian) (hK : K.IsHermitian) (hHn : ‖H‖ ≤ 1 / 2) (hKn : ‖K‖ ≤ 1 / 2)
    (hCH : Commute C₀ H) (hCK : Commute C₀ K) (hHK : Commute H K) :
    ‖rootRatio C₀ H - rootRatio C₀ K‖ ≤ Real.sqrt 2 * ‖H - K‖ := by
  rw [rootRatio_of_commute hC₀ hH hHn hCH, rootRatio_of_commute hC₀ hK hKn hCK]
  set RH := CFC.sqrt (1 + H) with hRH
  set RK := CFC.sqrt (1 + K) with hRK
  have hPH := one_add_posDef hH hHn
  have hPK := one_add_posDef hK hKn
  have h1 : Commute (1 + H) (1 + K) :=
    (Commute.one_left (1 + K)).add_left ((Commute.one_right H).add_right hHK)
  have hKH : Commute RK RH := sqrt_commute (sqrt_commute h1).symm
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hqH := sqrt_one_add_quad hH hHn
  have hqK := sqrt_one_add_quad hK hKn
  have hqS : ∀ x, (2 * (Real.sqrt 2)⁻¹) * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((RK + RH) *ᵥ x) := by
    intro x
    rw [Matrix.add_mulVec, dotProduct_add]
    have := hqH x; have := hqK x
    linarith
  obtain ⟨huH, -⟩ := inv_bound RH _ (inv_pos.mpr hs2) hqH
  obtain ⟨huK, -⟩ := inv_bound RK _ (inv_pos.mpr hs2) hqK
  obtain ⟨huS, -⟩ := inv_bound (RK + RH) _ (by positivity) hqS
  have nH : ‖RH⁻¹‖ ≤ Real.sqrt 2 := by
    have := opNorm_inv_le RH _ (inv_pos.mpr hs2) hqH; rwa [inv_inv] at this
  have nK : ‖RK⁻¹‖ ≤ Real.sqrt 2 := by
    have := opNorm_inv_le RK _ (inv_pos.mpr hs2) hqK; rwa [inv_inv] at this
  have nS : ‖(RK + RH)⁻¹‖ ≤ (2 * (Real.sqrt 2)⁻¹)⁻¹ := opNorm_inv_le _ _ (by positivity) hqS
  have hdiff : RK - RH = (K - H) * (RK + RH)⁻¹ := by
    have hprod : (RK - RH) * (RK + RH) = K - H := by
      have e1 : RK * RK = 1 + K := CFC.sqrt_mul_sqrt_self _ hPK.posSemidef.nonneg
      have e2 : RH * RH = 1 + H := CFC.sqrt_mul_sqrt_self _ hPH.posSemidef.nonneg
      rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, e1, e2, hKH.eq]
      abel
    rw [← hprod, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp huS), Matrix.mul_one]
  rw [mat_inv_sub_inv huH huK, hdiff]
  calc ‖RH⁻¹ * ((K - H) * (RK + RH)⁻¹) * RK⁻¹‖
      ≤ ‖RH⁻¹‖ * (‖K - H‖ * ‖(RK + RH)⁻¹‖) * ‖RK⁻¹‖ := by
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ Real.sqrt 2 * (‖K - H‖ * (2 * (Real.sqrt 2)⁻¹)⁻¹) * Real.sqrt 2 := by
        gcongr
    _ = Real.sqrt 2 * ‖H - K‖ := by
        rw [norm_sub_rev]
        field_simp
        rw [Real.sq_sqrt (by norm_num)]
        ring

/-! ### Absolute form: relative covariance errors (Theorem `thm:relative-boundary-F`) -/

/-- The relative covariance error `C₀^{-1/2}(C - C₀)C₀^{-1/2}`. -/
noncomputable def relErr (C₀ C : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (CFC.sqrt C₀)⁻¹ * (C - C₀) * (CFC.sqrt C₀)⁻¹

/-- Every covariance is `C(H)` for `H = C₀^{-1/2}(C - C₀)C₀^{-1/2}`. -/
theorem relCov_relErr {C₀ : Matrix ι ι ℝ} (hC₀ : C₀.PosDef) (C : Matrix ι ι ℝ) :
    relCov C₀ (relErr C₀ C) = C := by
  have hS := (Matrix.isUnit_iff_isUnit_det _).mp (sqrt_isUnit hC₀)
  rw [relCov, relErr, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    CFC.sqrt_mul_sqrt_self C₀ hC₀.posSemidef.nonneg]
  have : CFC.sqrt C₀ * ((CFC.sqrt C₀)⁻¹ * (C - C₀) * (CFC.sqrt C₀)⁻¹) * CFC.sqrt C₀ = C - C₀ := by
    calc CFC.sqrt C₀ * ((CFC.sqrt C₀)⁻¹ * (C - C₀) * (CFC.sqrt C₀)⁻¹) * CFC.sqrt C₀
        = (CFC.sqrt C₀ * (CFC.sqrt C₀)⁻¹) * (C - C₀) * ((CFC.sqrt C₀)⁻¹ * CFC.sqrt C₀) := by
          simp only [Matrix.mul_assoc]
      _ = C - C₀ := by
          rw [Matrix.mul_nonsing_inv _ hS, Matrix.nonsing_inv_mul _ hS, Matrix.one_mul,
            Matrix.mul_one]
  rw [this]
  abel

theorem relErr_sub (C₀ C C' : Matrix ι ι ℝ) :
    relErr C₀ C - relErr C₀ C' = (CFC.sqrt C₀)⁻¹ * (C - C') * (CFC.sqrt C₀)⁻¹ := by
  simp only [relErr, Matrix.mul_sub, Matrix.sub_mul]
  abel

theorem relErr_isHermitian {C₀ C : Matrix ι ι ℝ} (hC₀ : C₀.IsHermitian) (hC : C.IsHermitian) :
    (relErr C₀ C).IsHermitian := by
  have h1 : (C - C₀).IsHermitian := hC.sub hC₀
  have h2 := Matrix.isHermitian_mul_mul_conjTranspose (CFC.sqrt C₀)⁻¹ h1
  have hs : ((CFC.sqrt C₀)⁻¹)ᵀ = (CFC.sqrt C₀)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, sqrt_symm]
  simpa [relErr, Matrix.conjTranspose_eq_transpose_of_trivial, hs] using h2

theorem relErr_self {C₀ : Matrix ι ι ℝ} : relErr C₀ C₀ = 0 := by
  simp [relErr]

/-- **Absolute form of the root and inverse bounds** (proof of Theorem
`thm:relative-boundary-F`): for symmetric covariances `C, C'` whose relative errors are at most
`1/2` in operator norm,
`‖C^{-1/2}C₀^{1/2} - C'^{-1/2}C₀^{1/2}‖ ≤ 8(1 + log(b/c)) ‖C₀^{-1/2}(C - C')C₀^{-1/2}‖` and
`‖C₀^{1/2}C^{-1}C₀^{1/2} - C₀^{1/2}C'^{-1}C₀^{1/2}‖ ≤ 4 ‖C₀^{-1/2}(C - C')C₀^{-1/2}‖`. -/
theorem root_stability_absolute {C₀ C C' : Matrix ι ι ℝ} {c b : ℝ} (hc : 0 < c) (hcb : c ≤ b)
    (hlow : c • (1 : Matrix ι ι ℝ) ≤ C₀) (hup : C₀ ≤ b • (1 : Matrix ι ι ℝ))
    (hC : C.IsHermitian) (hC' : C'.IsHermitian)
    (hρ : ‖relErr C₀ C‖ ≤ 1 / 2) (hρ' : ‖relErr C₀ C'‖ ≤ 1 / 2) :
    ‖(CFC.sqrt C)⁻¹ * CFC.sqrt C₀ - (CFC.sqrt C')⁻¹ * CFC.sqrt C₀‖ ≤
        8 * (1 + Real.log (b / c)) * ‖(CFC.sqrt C₀)⁻¹ * (C - C') * (CFC.sqrt C₀)⁻¹‖ ∧
      ‖CFC.sqrt C₀ * C⁻¹ * CFC.sqrt C₀ - CFC.sqrt C₀ * C'⁻¹ * CFC.sqrt C₀‖ ≤
        4 * ‖(CFC.sqrt C₀)⁻¹ * (C - C') * (CFC.sqrt C₀)⁻¹‖ := by
  have hC₀ := posDef_of_ge hc hlow
  have hH := relErr_isHermitian hC₀.isHermitian hC
  have hK := relErr_isHermitian hC₀.isHermitian hC'
  have e1 := relCov_relErr hC₀ C
  have e2 := relCov_relErr hC₀ C'
  constructor
  · have h := rootRatio_lipschitz hc hcb hlow hup hH hK hρ hρ'
    rwa [rootRatio, rootRatio, e1, e2, relErr_sub] at h
  · have h := invRatio_lipschitz hC₀ hρ hρ'
    rwa [invRatio, invRatio, e1, e2, relErr_sub] at h

/-- Comparability in the absolute form: `C ≥ C₀/2` and `C ≤ 3C₀/2` when the relative error is at
most `1/2`; in particular `C` is positive definite. -/
theorem absolute_comparable {C₀ C : Matrix ι ι ℝ} (hC₀ : C₀.PosDef) (hC : C.IsHermitian)
    (hρ : ‖relErr C₀ C‖ ≤ 1 / 2) :
    C.PosDef ∧ ∀ x, 1 / 2 * (x ⬝ᵥ (C₀ *ᵥ x)) ≤ x ⬝ᵥ (C *ᵥ x) ∧
      x ⬝ᵥ (C *ᵥ x) ≤ 3 / 2 * (x ⬝ᵥ (C₀ *ᵥ x)) := by
  have hH := relErr_isHermitian hC₀.isHermitian hC
  have e1 := relCov_relErr hC₀ C
  refine ⟨e1 ▸ relCov_posDef hC₀ hH hρ, fun x ↦ ⟨?_, ?_⟩⟩
  · have := relCov_lower hC₀.posSemidef hρ x; rwa [e1] at this
  · have := relCov_upper hC₀.posSemidef hρ x; rwa [e1] at this

/-! ### Commuting covariance families in the absolute form -/

theorem inv_commute_of_commute {S M : Matrix ι ι ℝ} (hS : IsUnit S.det) (h : Commute S M) :
    Commute S⁻¹ M := by
  have e : S⁻¹ * M = M * S⁻¹ := by
    calc S⁻¹ * M = S⁻¹ * M * (S * S⁻¹) := by rw [Matrix.mul_nonsing_inv _ hS, Matrix.mul_one]
      _ = S⁻¹ * (M * S) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (S * M) * S⁻¹ := by rw [h.eq]
      _ = (S⁻¹ * S) * M * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = M * S⁻¹ := by rw [Matrix.nonsing_inv_mul _ hS, Matrix.one_mul]
  exact e

/-- If `C₀, C, C'` commute pairwise, so do `C₀` and the relative errors. -/
theorem relErr_commute {C₀ C C' : Matrix ι ι ℝ} (hC₀ : C₀.PosDef) (h1 : Commute C₀ C)
    (h2 : Commute C₀ C') (h3 : Commute C C') :
    Commute C₀ (relErr C₀ C) ∧ Commute C₀ (relErr C₀ C') ∧
      Commute (relErr C₀ C) (relErr C₀ C') := by
  have hS := (Matrix.isUnit_iff_isUnit_det _).mp (sqrt_isUnit hC₀)
  set R := (CFC.sqrt C₀)⁻¹ with hR
  have hRC₀ : Commute R C₀ := inv_commute_of_commute hS (sqrt_commute (Commute.refl C₀))
  have hRC : Commute R C := inv_commute_of_commute hS (sqrt_commute h1)
  have hRC' : Commute R C' := inv_commute_of_commute hS (sqrt_commute h2)
  have hD : Commute R (C - C₀) := hRC.sub_right hRC₀
  have hD' : Commute R (C' - C₀) := hRC'.sub_right hRC₀
  have hDD : Commute (C - C₀) (C' - C₀) :=
    (h3.sub_right h1.symm).sub_left (h2.sub_right (Commute.refl C₀))
  have hC₀D : Commute C₀ (C - C₀) := h1.sub_right (Commute.refl C₀)
  have hC₀D' : Commute C₀ (C' - C₀) := h2.sub_right (Commute.refl C₀)
  refine ⟨?_, ?_, ?_⟩
  · exact (hRC₀.symm.mul_right hC₀D).mul_right hRC₀.symm
  · exact (hRC₀.symm.mul_right hC₀D').mul_right hRC₀.symm
  · have hR1 : Commute R (R * (C' - C₀) * R) :=
      ((Commute.refl R).mul_right hD').mul_right (Commute.refl R)
    have hD1 : Commute (C - C₀) (R * (C' - C₀) * R) :=
      (hD.symm.mul_right hDD).mul_right hD.symm
    exact (hR1.mul_left hD1).mul_left hR1

/-- **Commuting clause of Theorem `thm:relative-boundary-F`**: if `C₀, C, C'` commute pairwise
and the relative errors are at most `1/2`, then
`‖C^{-1/2}C₀^{1/2} - C'^{-1/2}C₀^{1/2}‖ ≤ √2 ‖C₀^{-1/2}(C - C')C₀^{-1/2}‖`, with no logarithm and
no spectral bounds on `C₀`. -/
theorem root_stability_absolute_commute {C₀ C C' : Matrix ι ι ℝ} (hC₀ : C₀.PosDef)
    (hC : C.IsHermitian) (hC' : C'.IsHermitian) (h1 : Commute C₀ C) (h2 : Commute C₀ C')
    (h3 : Commute C C') (hρ : ‖relErr C₀ C‖ ≤ 1 / 2) (hρ' : ‖relErr C₀ C'‖ ≤ 1 / 2) :
    ‖(CFC.sqrt C)⁻¹ * CFC.sqrt C₀ - (CFC.sqrt C')⁻¹ * CFC.sqrt C₀‖ ≤
      Real.sqrt 2 * ‖(CFC.sqrt C₀)⁻¹ * (C - C') * (CFC.sqrt C₀)⁻¹‖ := by
  obtain ⟨c1, c2, c3⟩ := relErr_commute hC₀ h1 h2 h3
  have h := rootRatio_lipschitz_commute hC₀ (relErr_isHermitian hC₀.isHermitian hC)
    (relErr_isHermitian hC₀.isHermitian hC') hρ hρ' c1 c2 c3
  rwa [rootRatio, rootRatio, relCov_relErr hC₀, relCov_relErr hC₀, relErr_sub] at h

end RootStability
end ResidualProcesses
