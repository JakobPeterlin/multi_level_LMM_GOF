import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # Relative root stability: basic matrix analysis

Deterministic tools for Lemma `lem:relative-root-stability` (supplement,
`sections/covariance-stability.tex`):

* a Euclidean vector norm `vnorm` and its interaction with the `L²` operator norm
  (`open scoped Matrix.Norms.L2Operator`), including the passage from bilinear-form
  bounds to operator-norm bounds;
* invertibility and inverse-norm bounds from quadratic-form lower bounds;
* the spectral (eigenbasis) form of the real continuous functional calculus of a
  symmetric matrix, quadratic-form comparison and eigenvalue localisation;
* resolvents, inverses and principal inverse square roots as functional calculus;
* the scalar identity `∫₀^∞ (λ+s²)⁻¹ ds = π/(2√λ)` and the bilinear-form
  integral representation `(π/2) uᵀ M^{-1/2} w = ∫₀^∞ uᵀ (M+s²I)⁻¹ w ds` for `M ≻ 0`.

All results hold for an arbitrary finite index type; no dimension enters any constant.
-/

open Matrix MeasureTheory Set Filter Topology
open scoped MatrixOrder Matrix.Norms.L2Operator
set_option autoImplicit false

namespace ResidualProcesses
namespace RootStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Euclidean vector norm and the `L²` operator norm -/

omit [DecidableEq ι] in
/-- The Euclidean norm of a real vector. -/
noncomputable def vnorm (v : ι → ℝ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℝ ι)‖

omit [DecidableEq ι] in
theorem vnorm_sq (v : ι → ℝ) : vnorm v ^ 2 = v ⬝ᵥ v := by
  rw [vnorm, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

omit [DecidableEq ι] in
theorem vnorm_nonneg (v : ι → ℝ) : 0 ≤ vnorm v := norm_nonneg _

omit [DecidableEq ι] in
theorem dot_self_nonneg (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v := by
  rw [← vnorm_sq]; positivity

omit [DecidableEq ι] in
/-- Cauchy–Schwarz. -/
theorem abs_dot_le (u v : ι → ℝ) : |u ⬝ᵥ v| ≤ vnorm u * vnorm v := by
  have h := abs_real_inner_le_norm (WithLp.toLp 2 u : EuclideanSpace ℝ ι) (WithLp.toLp 2 v)
  have he : inner ℝ (WithLp.toLp 2 u : EuclideanSpace ℝ ι) (WithLp.toLp 2 v) = u ⬝ᵥ v := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [he] at h
  exact h

theorem vnorm_mulVec_le {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ ι ℝ)
    (v : ι → ℝ) : vnorm (A *ᵥ v) ≤ ‖A‖ * vnorm v :=
  Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)

theorem opNorm_le_of_vnorm {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ ι ℝ) (K : ℝ)
    (hK : 0 ≤ K) (h : ∀ v, vnorm (A *ᵥ v) ≤ K * vnorm v) : ‖A‖ ≤ K := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro x
  exact h (WithLp.ofLp x)

omit [Fintype ι] [DecidableEq ι] in
theorem le_of_sq_le_sq' {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) (hx : 0 ≤ x) : x ≤ y :=
  (pow_le_pow_iff_left₀ hx hy (by norm_num)).mp h

theorem dot_mulVec_le {κ : Type*} [Fintype κ] [DecidableEq κ] (A : Matrix κ ι ℝ) (u : κ → ℝ)
    (v : ι → ℝ) : |u ⬝ᵥ (A *ᵥ v)| ≤ ‖A‖ * vnorm u * vnorm v := by
  calc |u ⬝ᵥ (A *ᵥ v)| ≤ vnorm u * vnorm (A *ᵥ v) := abs_dot_le _ _
    _ ≤ vnorm u * (‖A‖ * vnorm v) :=
        mul_le_mul_of_nonneg_left (vnorm_mulVec_le _ _) (vnorm_nonneg _)
    _ = ‖A‖ * vnorm u * vnorm v := by ring

omit [DecidableEq ι] in
theorem dot_transpose {κ : Type*} [Fintype κ] (X : Matrix κ ι ℝ) (u : κ → ℝ) (v : ι → ℝ) :
    u ⬝ᵥ (X *ᵥ v) = (Xᵀ *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- A bilinear-form bound gives the operator-norm bound. -/
theorem opNorm_le_of_bilinear (A : Matrix ι ι ℝ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ u w, |u ⬝ᵥ (A *ᵥ w)| ≤ K * vnorm u * vnorm w) : ‖A‖ ≤ K := by
  apply opNorm_le_of_vnorm A K hK
  intro w
  have h1 := h (A *ᵥ w) w
  rw [← vnorm_sq, abs_of_nonneg (sq_nonneg _)] at h1
  rcases (vnorm_nonneg (A *ᵥ w)).eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg hK (vnorm_nonneg w)
  · nlinarith [vnorm_nonneg w]

theorem quad_le_opNorm (H : Matrix ι ι ℝ) (v : ι → ℝ) :
    |v ⬝ᵥ (H *ᵥ v)| ≤ ‖H‖ * (v ⬝ᵥ v) := by
  have h := dot_mulVec_le H v v
  rw [← vnorm_sq]
  calc _ ≤ _ := h
    _ = _ := by ring

/-- A quadratic lower bound gives invertibility and an inverse bound. -/
theorem inv_bound (A : Matrix ι ι ℝ) (m : ℝ) (hm : 0 < m)
    (h : ∀ x, m * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) :
    IsUnit A ∧ ∀ z, vnorm (A⁻¹ *ᵥ z) ≤ m⁻¹ * vnorm z := by
  have hinj : Function.Injective A.mulVec := by
    intro x y hxy
    have h0 : A *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    have h1 := h (x - y)
    rw [h0, dotProduct_zero] at h1
    have hxx : (x - y) ⬝ᵥ (x - y) = 0 :=
      le_antisymm (by nlinarith [dot_self_nonneg (x - y)]) (dot_self_nonneg _)
    rw [← vnorm_sq] at hxx
    have hn : vnorm (x - y) = 0 := by simpa using hxx
    have h2 : (WithLp.toLp 2 (x - y) : EuclideanSpace ℝ ι) = 0 := norm_eq_zero.mp hn
    have h3 : x - y = 0 := by
      have := congrArg WithLp.ofLp h2
      simpa using this
    exact sub_eq_zero.mp h3
  have hu : IsUnit A := Matrix.mulVec_injective_iff_isUnit.mp hinj
  refine ⟨hu, fun z ↦ ?_⟩
  set x := A⁻¹ *ᵥ z with hx
  have hAx : A *ᵥ x = z := by
    rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      Matrix.one_mulVec]
  have h1 := h x
  rw [hAx] at h1
  have h2 : x ⬝ᵥ z ≤ vnorm x * vnorm z := (le_abs_self _).trans (abs_dot_le _ _)
  rw [← vnorm_sq] at h1
  rcases (vnorm_nonneg x).eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg (inv_nonneg.mpr hm.le) (vnorm_nonneg z)
  · rw [le_inv_mul_iff₀ hm]
    nlinarith

theorem opNorm_inv_le (A : Matrix ι ι ℝ) (m : ℝ) (hm : 0 < m)
    (h : ∀ x, m * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) : ‖A⁻¹‖ ≤ m⁻¹ :=
  opNorm_le_of_vnorm _ _ (inv_nonneg.mpr hm.le) (inv_bound A m hm h).2

/-- `vᵀ(I+H)v ≥ ½ vᵀv` when `‖H‖ ≤ 1/2`. -/
theorem one_add_quad (H : Matrix ι ι ℝ) (hH : ‖H‖ ≤ 1 / 2) (x : ι → ℝ) :
    1 / 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((1 + H) *ᵥ x) := by
  have h := quad_le_opNorm H x
  have hx := dot_self_nonneg x
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  have := neg_abs_le (x ⬝ᵥ (H *ᵥ x))
  nlinarith

/-- `vᵀ(I+H)v ≤ 3/2 vᵀv` when `‖H‖ ≤ 1/2`. -/
theorem one_add_quad_upper (H : Matrix ι ι ℝ) (hH : ‖H‖ ≤ 1 / 2) (x : ι → ℝ) :
    x ⬝ᵥ ((1 + H) *ᵥ x) ≤ 3 / 2 * (x ⬝ᵥ x) := by
  have h := quad_le_opNorm H x
  have hx := dot_self_nonneg x
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  have := le_abs_self (x ⬝ᵥ (H *ᵥ x))
  nlinarith

theorem one_add_isUnit (H : Matrix ι ι ℝ) (hH : ‖H‖ ≤ 1 / 2) : IsUnit (1 + H) :=
  (inv_bound _ _ (by norm_num) (one_add_quad H hH)).1

theorem opNorm_one_add_inv_le (H : Matrix ι ι ℝ) (hH : ‖H‖ ≤ 1 / 2) : ‖(1 + H)⁻¹‖ ≤ 2 := by
  have := opNorm_inv_le _ _ (by norm_num) (one_add_quad H hH)
  norm_num at this
  exact this

/-- `X⁻¹ - Y⁻¹ = X⁻¹ (Y - X) Y⁻¹` for invertible matrices. -/
theorem mat_inv_sub_inv {X Y : Matrix ι ι ℝ} (hX : IsUnit X) (hY : IsUnit Y) :
    X⁻¹ - Y⁻¹ = X⁻¹ * (Y - X) * Y⁻¹ := by
  have hX' := (Matrix.isUnit_iff_isUnit_det _).mp hX
  have hY' := (Matrix.isUnit_iff_isUnit_det _).mp hY
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hY',
    Matrix.mul_one, Matrix.nonsing_inv_mul _ hX', Matrix.one_mul]

/-- `(2/3)‖v‖² ≤ vᵀ(I+H)⁻¹v ≤ 2‖v‖²` when `‖H‖ ≤ 1/2` (no symmetry needed). -/
theorem one_add_inv_quad (H : Matrix ι ι ℝ) (hHn : ‖H‖ ≤ 1 / 2) (v : ι → ℝ) :
    2 / 3 * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((1 + H)⁻¹ *ᵥ v) ∧ v ⬝ᵥ ((1 + H)⁻¹ *ᵥ v) ≤ 2 * (v ⬝ᵥ v) := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (one_add_isUnit H hHn)
  set z := (1 + H)⁻¹ *ᵥ v with hz
  have hv : v = z + H *ᵥ z := by
    have : (1 + H) *ᵥ z = v := by
      rw [hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    rw [Matrix.add_mulVec, Matrix.one_mulVec] at this
    exact this.symm
  constructor
  · set h := H *ᵥ z
    have hzz := vnorm_sq z
    have hhh := vnorm_sq h
    have hhz : h ⬝ᵥ z ≤ vnorm h * vnorm z := (le_abs_self _).trans (abs_dot_le _ _)
    have hnh : vnorm h ≤ 1 / 2 * vnorm z :=
      (vnorm_mulVec_le H z).trans (mul_le_mul_of_nonneg_right hHn (vnorm_nonneg z))
    have h0 := vnorm_nonneg h
    have h0' := vnorm_nonneg z
    rw [hv]
    simp only [add_dotProduct, dotProduct_add]
    rw [dotProduct_comm z h]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ vnorm z - 2 * vnorm h) (add_nonneg h0' h0)]
  · have h1 := abs_dot_le v z
    have h2 : vnorm z ≤ 2 * vnorm v := by
      have := vnorm_mulVec_le (1 + H)⁻¹ v
      have h8 := opNorm_one_add_inv_le H hHn
      calc vnorm z ≤ ‖(1 + H)⁻¹‖ * vnorm v := this
        _ ≤ 2 * vnorm v := mul_le_mul_of_nonneg_right h8 (vnorm_nonneg v)
    rw [← vnorm_sq]
    have := le_abs_self (v ⬝ᵥ z)
    have := vnorm_nonneg v
    nlinarith

/-! ### Spectral form of the real functional calculus -/

/-- Coordinates of a vector in the orthonormal eigenbasis of a symmetric matrix. -/
noncomputable def coords {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (v : ι → ℝ) : ι → ℝ :=
  (star (hM.eigenvectorUnitary : Matrix ι ι ℝ)) *ᵥ v

/-- `uᵀ f(M) w = Σᵢ f(λᵢ) (Uᵀu)ᵢ (Uᵀw)ᵢ`. -/
theorem cfc_dot {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (f : ℝ → ℝ) (u w : ι → ℝ) :
    u ⬝ᵥ (cfc f M *ᵥ w) = ∑ i, f (hM.eigenvalues i) * (coords hM u i * coords hM w i) := by
  rw [hM.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  set U : Matrix ι ι ℝ := (hM.eigenvectorUnitary : Matrix ι ι ℝ)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  have h1 : u ᵥ* U = star U *ᵥ u := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mulVec_transpose]
  rw [h1]
  simp only [coords, dotProduct, Matrix.mulVec_diagonal, Function.comp_apply,
    RCLike.ofReal_real_eq_id, id]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem dot_coords {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (u w : ι → ℝ) :
    u ⬝ᵥ w = ∑ i, coords hM u i * coords hM w i := by
  have h := cfc_dot hM (fun _ ↦ 1) u w
  rw [cfc_const_one ℝ M] at h
  simpa using h

theorem dot_mulVec_self {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (u w : ι → ℝ) :
    u ⬝ᵥ (M *ᵥ w) = ∑ i, hM.eigenvalues i * (coords hM u i * coords hM w i) := by
  have h := cfc_dot hM id u w
  rwa [cfc_id ℝ M] at h

theorem quad_cfc_le {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (f : ℝ → ℝ) (G : ℝ)
    (hf : ∀ i, f (hM.eigenvalues i) ≤ G) (u : ι → ℝ) :
    u ⬝ᵥ (cfc f M *ᵥ u) ≤ G * (u ⬝ᵥ u) := by
  rw [cfc_dot hM, dot_coords hM u u, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (hf i) (mul_self_nonneg _)

theorem quad_cfc_ge {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (f : ℝ → ℝ) (G : ℝ)
    (hf : ∀ i, G ≤ f (hM.eigenvalues i)) (u : ι → ℝ) :
    G * (u ⬝ᵥ u) ≤ u ⬝ᵥ (cfc f M *ᵥ u) := by
  rw [cfc_dot hM, dot_coords hM u u, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (hf i) (mul_self_nonneg _)

theorem quad_cfc_mono {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (f g : ℝ → ℝ)
    (hfg : ∀ i, f (hM.eigenvalues i) ≤ g (hM.eigenvalues i)) (u : ι → ℝ) :
    u ⬝ᵥ (cfc f M *ᵥ u) ≤ u ⬝ᵥ (cfc g M *ᵥ u) := by
  rw [cfc_dot hM, cfc_dot hM]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (hfg i) (mul_self_nonneg _)

/-- Quadratic-form bounds localise every eigenvalue. -/
theorem eigenvalue_mem {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (lo hi : ℝ)
    (hlo : ∀ x, lo * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x)) (hhi : ∀ x, x ⬝ᵥ (M *ᵥ x) ≤ hi * (x ⬝ᵥ x))
    (i : ι) : lo ≤ hM.eigenvalues i ∧ hM.eigenvalues i ≤ hi := by
  set U : Matrix ι ι ℝ := (hM.eigenvectorUnitary : Matrix ι ι ℝ)
  set x : ι → ℝ := U *ᵥ Pi.single i 1
  have hc : coords hM x = Pi.single i 1 := by
    simp only [coords, x, U, Matrix.mulVec_mulVec, Unitary.coe_star_mul_self, Matrix.one_mulVec]
  have h1 : x ⬝ᵥ x = 1 := by
    rw [dot_coords hM, hc]
    simp [Pi.single_apply]
  have h2 : x ⬝ᵥ (M *ᵥ x) = hM.eigenvalues i := by
    rw [dot_mulVec_self hM, hc]
    simp [Pi.single_apply]
  have := hlo x
  have := hhi x
  rw [h1, h2] at *
  constructor <;> linarith

/-- A symmetric matrix whose quadratic form is bounded by `ε` has operator norm at most `ε`. -/
theorem opNorm_le_of_quad {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ x, |x ⬝ᵥ (M *ᵥ x)| ≤ ε * (x ⬝ᵥ x)) : ‖M‖ ≤ ε := by
  have hMt : Mᵀ = M := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM
  have hev : ∀ i, -ε ≤ hM.eigenvalues i ∧ hM.eigenvalues i ≤ ε := by
    intro i
    apply eigenvalue_mem hM
    · intro x; have := neg_abs_le (x ⬝ᵥ (M *ᵥ x)); have := h x; linarith
    · intro x; have := le_abs_self (x ⬝ᵥ (M *ᵥ x)); have := h x; linarith
  apply opNorm_le_of_vnorm M ε hε
  intro v
  apply le_of_sq_le_sq' (mul_nonneg hε (vnorm_nonneg v)) _ (vnorm_nonneg _)
  rw [vnorm_sq, mul_pow, vnorm_sq, dot_transpose, hMt, Matrix.mulVec_mulVec]
  have hsq : M * M = cfc (fun x : ℝ ↦ x * x) M := by
    rw [cfc_mul (fun x : ℝ ↦ x) (fun x : ℝ ↦ x) M, cfc_id' ℝ M hM.isSelfAdjoint]
  rw [hsq, dotProduct_comm]
  apply quad_cfc_le hM
  intro i
  have := hev i
  nlinarith

/-! ### Resolvents, inverses and inverse square roots as functional calculus -/

theorem cfc_cont (M : Matrix ι ι ℝ) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ M) :=
  (Matrix.finite_real_spectrum (A := M)).continuousOn f

theorem cfc_mul' (M : Matrix ι ι ℝ) (f g : ℝ → ℝ) :
    cfc (fun x ↦ f x * g x) M = cfc f M * cfc g M :=
  cfc_mul f g M (cfc_cont M f) (cfc_cont M g)

theorem mem_spectrum_iff {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (x : ℝ) :
    x ∈ spectrum ℝ M ↔ ∃ i, hM.eigenvalues i = x := by
  rw [hM.spectrum_real_eq_range_eigenvalues]
  rfl

/-- The inverse of a functional calculus whose function does not vanish at any eigenvalue. -/
theorem cfc_inv_of_ne {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (f : ℝ → ℝ)
    (hf : ∀ i, f (hM.eigenvalues i) ≠ 0) : (cfc f M)⁻¹ = cfc (fun x ↦ (f x)⁻¹) M := by
  apply Matrix.inv_eq_right_inv
  rw [← cfc_mul' M f (fun x ↦ (f x)⁻¹)]
  rw [← cfc_const_one ℝ M (ha := hM.isSelfAdjoint)]
  apply cfc_congr
  intro x hx
  obtain ⟨i, rfl⟩ := (mem_spectrum_iff hM x).1 hx
  exact mul_inv_cancel₀ (hf i)

theorem cfc_add_smul_one {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (t : ℝ) :
    cfc (fun x ↦ x + t) M = M + t • (1 : Matrix ι ι ℝ) := by
  rw [cfc_add_const t (fun x : ℝ ↦ x) M (cfc_cont M _) hM.isSelfAdjoint,
    cfc_id' ℝ M hM.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]

theorem resolvent_eq_cfc {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (t : ℝ)
    (ht : ∀ i, hM.eigenvalues i + t ≠ 0) :
    (M + t • (1 : Matrix ι ι ℝ))⁻¹ = cfc (fun x ↦ (x + t)⁻¹) M := by
  rw [← cfc_add_smul_one hM t]
  exact cfc_inv_of_ne hM (fun x ↦ x + t) ht

theorem inv_eq_cfc {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (h : ∀ i, hM.eigenvalues i ≠ 0) : M⁻¹ = cfc (fun x : ℝ ↦ x⁻¹) M := by
  conv_lhs => rw [← cfc_id' ℝ M hM.isSelfAdjoint]
  exact cfc_inv_of_ne hM (fun x ↦ x) h

theorem sqrt_eq_cfc {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    CFC.sqrt M = cfc Real.sqrt M := by
  rw [CFC.sqrt_eq_real_sqrt M hM.nonneg]
  exact cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn (by simp)

theorem inv_sqrt_eq_cfc {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (CFC.sqrt M)⁻¹ = cfc (fun x ↦ (Real.sqrt x)⁻¹) M := by
  rw [sqrt_eq_cfc hM.posSemidef]
  apply cfc_inv_of_ne hM.isHermitian
  intro i
  exact (Real.sqrt_pos.mpr (hM.eigenvalues_pos i)).ne'

/-! ### The integral representation of the inverse square root -/

theorem arctan_primitive_hasDerivAt (l : ℝ) (hl : 0 < l) (s : ℝ) :
    HasDerivAt (fun s ↦ Real.arctan (s / Real.sqrt l) / Real.sqrt l) ((l + s ^ 2)⁻¹) s := by
  have hq : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl
  have hd : HasDerivAt (fun s ↦ s / Real.sqrt l) (1 / Real.sqrt l) s := by
    simpa using (hasDerivAt_id s).div_const (Real.sqrt l)
  have h := (hd.arctan).div_const (Real.sqrt l)
  convert h using 1
  have hsq : Real.sqrt l ^ 2 = l := Real.sq_sqrt hl.le
  field_simp
  rw [hsq]

/-- `∫₀^∞ (λ+s²)⁻¹ ds = π/(2√λ)` for `λ > 0`. -/
theorem integral_inv_add_sq (l : ℝ) (hl : 0 < l) :
    IntegrableOn (fun s : ℝ ↦ (l + s ^ 2)⁻¹) (Ioi 0) ∧
      ∫ s in Ioi (0:ℝ), (l + s ^ 2)⁻¹ = Real.pi / 2 * (Real.sqrt l)⁻¹ := by
  have hq : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl
  set g : ℝ → ℝ := fun s ↦ Real.arctan (s / Real.sqrt l) / Real.sqrt l with hg
  have hcont : ContinuousWithinAt g (Ici 0) 0 := by
    apply Continuous.continuousWithinAt
    fun_prop
  have hder : ∀ x ∈ Ioi (0:ℝ), HasDerivAt g ((l + x ^ 2)⁻¹) x :=
    fun x _ ↦ arctan_primitive_hasDerivAt l hl x
  have hpos : ∀ x ∈ Ioi (0:ℝ), 0 ≤ (l + x ^ 2)⁻¹ := fun x _ ↦ by positivity
  have hlim : Tendsto g atTop (𝓝 (Real.pi / 2 / Real.sqrt l)) := by
    have h1 : Tendsto (fun s : ℝ ↦ s / Real.sqrt l) atTop atTop :=
      Tendsto.atTop_div_const hq tendsto_id
    have h2 := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
    exact h2.div_const _
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hcont hder hpos hlim, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hder hpos hlim]
  simp [g]
  ring

theorem resolvent_dot {M : Matrix ι ι ℝ} (hM : M.PosDef) (u w : ι → ℝ) (s : ℝ) :
    u ⬝ᵥ ((M + (s ^ 2) • (1 : Matrix ι ι ℝ))⁻¹ *ᵥ w) =
      ∑ i, (coords hM.isHermitian u i * coords hM.isHermitian w i) *
        (hM.isHermitian.eigenvalues i + s ^ 2)⁻¹ := by
  rw [resolvent_eq_cfc hM.isHermitian (s ^ 2)
    (fun i ↦ (add_pos_of_pos_of_nonneg (hM.eigenvalues_pos i) (sq_nonneg s)).ne'),
    cfc_dot hM.isHermitian]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- **Integral representation** of the principal inverse square root, on bilinear forms:
`∫₀^∞ uᵀ(M+s²I)⁻¹w ds = (π/2) uᵀ M^{-1/2} w` for `M ≻ 0`; the integrand is integrable. -/
theorem integral_resolvent {M : Matrix ι ι ℝ} (hM : M.PosDef) (u w : ι → ℝ) :
    IntegrableOn (fun s : ℝ ↦ u ⬝ᵥ ((M + (s ^ 2) • (1 : Matrix ι ι ℝ))⁻¹ *ᵥ w)) (Ioi 0) ∧
      ∫ s in Ioi (0:ℝ), u ⬝ᵥ ((M + (s ^ 2) • (1 : Matrix ι ι ℝ))⁻¹ *ᵥ w) =
        Real.pi / 2 * (u ⬝ᵥ ((CFC.sqrt M)⁻¹ *ᵥ w)) := by
  have hfun : (fun s : ℝ ↦ u ⬝ᵥ ((M + (s ^ 2) • (1 : Matrix ι ι ℝ))⁻¹ *ᵥ w)) =
      fun s ↦ ∑ i, (coords hM.isHermitian u i * coords hM.isHermitian w i) *
        (hM.isHermitian.eigenvalues i + s ^ 2)⁻¹ := by
    funext s
    exact resolvent_dot hM u w s
  have hint : ∀ i, IntegrableOn (fun s : ℝ ↦ (coords hM.isHermitian u i *
      coords hM.isHermitian w i) * (hM.isHermitian.eigenvalues i + s ^ 2)⁻¹) (Ioi 0) := fun i ↦
    ((integral_inv_add_sq _ (hM.eigenvalues_pos i)).1).const_mul _
  rw [hfun]
  refine ⟨integrable_finsetSum _ (fun i _ ↦ hint i), ?_⟩
  rw [integral_finsetSum _ (fun i _ ↦ hint i)]
  simp only [integral_const_mul, (integral_inv_add_sq _ (hM.eigenvalues_pos _)).2]
  rw [inv_sqrt_eq_cfc hM, cfc_dot hM.isHermitian, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end RootStability
end ResidualProcesses
