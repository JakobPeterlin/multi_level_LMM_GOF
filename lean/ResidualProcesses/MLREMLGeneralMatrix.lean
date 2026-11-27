import ResidualProcesses.RootStabilityResolvent
import ResidualProcesses.LMMWhitening

/-! # General multi-level ML/REML: deterministic matrix analysis

Matrix calculus behind Proposition `prop:ml-reml` (supplement, proof of
"ML and REML with bounded group sizes") for an arbitrary finite index type,
with constants that do not depend on the dimension.

* `GeOne V` is the quadratic-form order `V ⪰ I`.  It gives invertibility and
  `‖V⁻¹‖ ≤ 1`, and it passes to the principal square root.
* `norm_le_half_of_sylvester`: for symmetric `D` and `S₀, S₁ ⪰ I`,
  `‖D‖ ≤ ‖S₁ D + D S₀‖ / 2` (eigenvector argument).
* `sylv S`: the solution of the Sylvester equation `S X + X S = E` built in the
  eigenbasis of `S` (a linear map in `E`); `‖sylv S E‖ ≤ ‖E‖/2` for symmetric `E`.
* `invSqrt V = (CFC.sqrt V)⁻¹` (the whitening of `LMMWhitening`), its derivative
  `dInvSqrt V Δ = −V^{-1/2} (sylv V^{1/2} Δ) V^{-1/2}` and the exact second-order
  expansion `‖V₁^{-1/2} − V₀^{-1/2} − dInvSqrt V₀ (V₁ − V₀)‖ ≤ (3/8)‖V₁ − V₀‖²` for
  `V₀, V₁ ⪰ I`, together with the Lipschitz bound `‖V₁^{-1/2} − V₀^{-1/2}‖ ≤ ‖V₁ − V₀‖/2`.
  This replaces the resolvent-integral argument of the written proof by the
  Sylvester-equation route (same constants `1/2` and `3/8`).
* `blup_second_order`: the exact identity for the second-order remainder of
  `θ ↦ C(θ) V(θ)⁻¹` and its operator-norm bounds.
-/

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ResidualProcesses
namespace MLREMLGeneralMatrix

open RootStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The order `V ⪰ I` -/

/-- `V ⪰ I` in the quadratic-form sense. -/
def GeOne (V : Matrix ι ι ℝ) : Prop := ∀ x : ι → ℝ, x ⬝ᵥ x ≤ x ⬝ᵥ (V *ᵥ x)

theorem isHermitian_of_transpose {A : Matrix ι ι ℝ} (h : Aᵀ = A) : A.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.2 h

theorem transpose_of_isHermitian {A : Matrix ι ι ℝ} (h : A.IsHermitian) : Aᵀ = A :=
  Matrix.isHermitian_iff_isSymm.1 h

theorem geOne_isUnit {V : Matrix ι ι ℝ} (h : GeOne V) : IsUnit V :=
  (inv_bound V 1 one_pos (fun x ↦ by rw [one_mul]; exact h x)).1

theorem geOne_det {V : Matrix ι ι ℝ} (h : GeOne V) : IsUnit V.det :=
  (Matrix.isUnit_iff_isUnit_det _).1 (geOne_isUnit h)

theorem geOne_inv_norm {V : Matrix ι ι ℝ} (h : GeOne V) : ‖V⁻¹‖ ≤ 1 := by
  have := opNorm_inv_le V 1 one_pos (fun x ↦ by rw [one_mul]; exact h x)
  simpa using this

theorem geOne_mul_inv {V : Matrix ι ι ℝ} (h : GeOne V) : V * V⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (geOne_det h)

theorem geOne_inv_mul {V : Matrix ι ι ℝ} (h : GeOne V) : V⁻¹ * V = 1 :=
  Matrix.nonsing_inv_mul _ (geOne_det h)

theorem one_le_norm_of_geOne [Nonempty ι] {V : Matrix ι ι ℝ} (h : GeOne V) : (1:ℝ) ≤ ‖V‖ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h1 := h (Pi.single i 1)
  have h2 := quad_le_opNorm V (Pi.single i 1)
  have h3 : (Pi.single i (1:ℝ)) ⬝ᵥ (Pi.single i 1) = 1 := by simp
  rw [h3] at h1 h2
  linarith [le_abs_self ((Pi.single i (1:ℝ)) ⬝ᵥ (V *ᵥ Pi.single i 1))]

/-! ### Eigenvectors -/

theorem eigvec_dot_self {D : Matrix ι ι ℝ} (hD : D.IsHermitian) (i : ι) :
    (hD.eigenvectorBasis i).ofLp ⬝ᵥ (hD.eigenvectorBasis i).ofLp = 1 := by
  have h1 : ‖hD.eigenvectorBasis i‖ = 1 := hD.eigenvectorBasis.orthonormal.1 i
  have h2 := vnorm_sq (hD.eigenvectorBasis i).ofLp
  rw [vnorm, WithLp.toLp_ofLp, h1] at h2
  linarith

theorem eigenvalue_ge {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (c : ℝ)
    (h : ∀ x : ι → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x)) (i : ι) : c ≤ hM.eigenvalues i := by
  have := h (hM.eigenvectorBasis i).ofLp
  rwa [hM.mulVec_eigenvectorBasis, dotProduct_smul, eigvec_dot_self, smul_eq_mul, mul_one,
    mul_one] at this

/-- **Symmetric Sylvester bound.** For symmetric `D` and `S₀, S₁ ⪰ I`,
`‖D‖ ≤ ‖S₁ D + D S₀‖ / 2`: at a unit eigenvector `v` of `D` with eigenvalue `δ`,
`vᵀ(S₁ D + D S₀)v = δ (vᵀS₁v + vᵀS₀v)` and `vᵀS_jv ≥ 1`. -/
theorem norm_le_half_of_sylvester {D S₀ S₁ : Matrix ι ι ℝ} (hD : Dᵀ = D)
    (h₀ : GeOne S₀) (h₁ : GeOne S₁) : ‖D‖ ≤ ‖S₁ * D + D * S₀‖ / 2 := by
  have hDh := isHermitian_of_transpose hD
  set E := S₁ * D + D * S₀ with hEdef
  have hev : ∀ i, |hDh.eigenvalues i| ≤ ‖E‖ / 2 := by
    intro i
    set v := (hDh.eigenvectorBasis i).ofLp with hvdef
    set δ := hDh.eigenvalues i with hδdef
    have hv : D *ᵥ v = δ • v := hDh.mulVec_eigenvectorBasis i
    have hvv : v ⬝ᵥ v = 1 := eigvec_dot_self hDh i
    have hE : v ⬝ᵥ (E *ᵥ v) = δ * (v ⬝ᵥ (S₁ *ᵥ v) + v ⬝ᵥ (S₀ *ᵥ v)) := by
      have e1 : v ⬝ᵥ (S₁ *ᵥ (D *ᵥ v)) = δ * (v ⬝ᵥ (S₁ *ᵥ v)) := by
        rw [hv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
      have e2 : v ⬝ᵥ (D *ᵥ (S₀ *ᵥ v)) = δ * (v ⬝ᵥ (S₀ *ᵥ v)) := by
        rw [dot_transpose D v (S₀ *ᵥ v), hD, hv, smul_dotProduct, smul_eq_mul]
      rw [hEdef, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_add, e1, e2]
      ring
    have ha := h₁ v
    have hb := h₀ v
    rw [hvv] at ha hb
    have hq := quad_le_opNorm E v
    rw [hvv, mul_one, hE, abs_mul] at hq
    have hab : 2 ≤ |v ⬝ᵥ (S₁ *ᵥ v) + v ⬝ᵥ (S₀ *ᵥ v)| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have := mul_le_mul_of_nonneg_left hab (abs_nonneg δ)
    linarith
  apply opNorm_le_of_quad hDh _ (by positivity)
  intro x
  rw [dot_mulVec_self hDh x x, dot_coords hDh x x, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (mul_self_nonneg (coords hDh x i))]
  exact mul_le_mul_of_nonneg_right (hev i) (mul_self_nonneg _)

/-! ### The Sylvester solution -/

/-- The candidate solution `U ((Uᵀ E U)_{ij}/(μ_i + μ_j)) Uᵀ` of `S X + X S = E` when
`S = U diag(μ) Uᵀ`. -/
noncomputable def sylvCore (U : Matrix ι ι ℝ) (μ : ι → ℝ) (E : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  U * Matrix.of (fun i j ↦ (Uᵀ * E * U) i j / (μ i + μ j)) * Uᵀ

theorem sylvCore_add (U : Matrix ι ι ℝ) (μ : ι → ℝ) (E F : Matrix ι ι ℝ) :
    sylvCore U μ (E + F) = sylvCore U μ E + sylvCore U μ F := by
  have h : Matrix.of (fun i j ↦ (Uᵀ * (E + F) * U) i j / (μ i + μ j)) =
      Matrix.of (fun i j ↦ (Uᵀ * E * U) i j / (μ i + μ j)) +
        Matrix.of (fun i j ↦ (Uᵀ * F * U) i j / (μ i + μ j)) := by
    ext i j
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Matrix.of_apply, add_div]
  rw [sylvCore, h, Matrix.mul_add, Matrix.add_mul]
  rfl

theorem sylvCore_smul (U : Matrix ι ι ℝ) (μ : ι → ℝ) (c : ℝ) (E : Matrix ι ι ℝ) :
    sylvCore U μ (c • E) = c • sylvCore U μ E := by
  have h : Matrix.of (fun i j ↦ (Uᵀ * (c • E) * U) i j / (μ i + μ j)) =
      c • Matrix.of (fun i j ↦ (Uᵀ * E * U) i j / (μ i + μ j)) := by
    ext i j
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      mul_div_assoc]
  rw [sylvCore, h, Matrix.mul_smul, Matrix.smul_mul]
  rfl

theorem sylvCore_spec (U : Matrix ι ι ℝ) (μ : ι → ℝ) (hU1 : Uᵀ * U = 1) (hU2 : U * Uᵀ = 1)
    (hμ : ∀ i j, μ i + μ j ≠ 0) (E : Matrix ι ι ℝ) :
    (U * diagonal μ * Uᵀ) * sylvCore U μ E + sylvCore U μ E * (U * diagonal μ * Uᵀ) = E := by
  set Y := Matrix.of (fun i j ↦ (Uᵀ * E * U) i j / (μ i + μ j)) with hY
  have hcore : diagonal μ * Y + Y * diagonal μ = Uᵀ * E * U := by
    ext i j
    rw [Matrix.add_apply, diagonal_mul, mul_diagonal, hY, Matrix.of_apply]
    field_simp [hμ i j]
  have h1 : (U * diagonal μ * Uᵀ) * (U * Y * Uᵀ) = U * (diagonal μ * Y) * Uᵀ := by
    calc (U * diagonal μ * Uᵀ) * (U * Y * Uᵀ) = U * diagonal μ * (Uᵀ * U) * Y * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal μ * Y) * Uᵀ := by
          rw [hU1, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  have h2 : (U * Y * Uᵀ) * (U * diagonal μ * Uᵀ) = U * (Y * diagonal μ) * Uᵀ := by
    calc (U * Y * Uᵀ) * (U * diagonal μ * Uᵀ) = U * Y * (Uᵀ * U) * diagonal μ * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Y * diagonal μ) * Uᵀ := by
          rw [hU1, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  rw [sylvCore, ← hY, h1, h2, ← Matrix.add_mul, ← Matrix.mul_add, hcore]
  calc U * (Uᵀ * E * U) * Uᵀ = (U * Uᵀ) * E * (U * Uᵀ) := by simp only [Matrix.mul_assoc]
    _ = E := by rw [hU2, Matrix.one_mul, Matrix.mul_one]

theorem sylvCore_transpose (U : Matrix ι ι ℝ) (μ : ι → ℝ) (E : Matrix ι ι ℝ) (hE : Eᵀ = E) :
    (sylvCore U μ E)ᵀ = sylvCore U μ E := by
  have hT : (Uᵀ * E * U)ᵀ = Uᵀ * E * U := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hE,
      Matrix.mul_assoc]
  have hY : (Matrix.of (fun i j ↦ (Uᵀ * E * U) i j / (μ i + μ j)))ᵀ =
      Matrix.of (fun i j ↦ (Uᵀ * E * U) i j / (μ i + μ j)) := by
    ext i j
    rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, add_comm (μ j)]
    congr 1
    rw [← Matrix.transpose_apply (Uᵀ * E * U) i j, hT]
  rw [sylvCore, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hY]
  exact (Matrix.mul_assoc _ _ _).symm

/-- The real orthogonal eigenvector matrix of a symmetric matrix. -/
noncomputable def eigU {S : Matrix ι ι ℝ} (hS : S.IsHermitian) : Matrix ι ι ℝ :=
  (hS.eigenvectorUnitary : Matrix ι ι ℝ)

theorem eigU_transpose_mul {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    (eigU hS)ᵀ * eigU hS = 1 := by
  have h := Unitary.coe_star_mul_self hS.eigenvectorUnitary
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h

theorem eigU_mul_transpose {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    eigU hS * (eigU hS)ᵀ = 1 := by
  have h := Unitary.coe_mul_star_self hS.eigenvectorUnitary
  rwa [Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at h

theorem eig_spectral {S : Matrix ι ι ℝ} (hS : S.IsHermitian) :
    S = eigU hS * diagonal hS.eigenvalues * (eigU hS)ᵀ := by
  have h := hS.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hid : (RCLike.ofReal ∘ hS.eigenvalues : ι → ℝ) = hS.eigenvalues := by
    funext i
    simp
  rw [hid] at h
  exact h

/-- **The Sylvester solution operator** `E ↦ X` with `S X + X S = E` (for symmetric `S`
with positive eigenvalues), as a linear map. -/
noncomputable def sylv (S : Matrix ι ι ℝ) : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
  if h : S.IsHermitian then
    { toFun := fun E ↦ sylvCore (eigU h) h.eigenvalues E
      map_add' := fun E F ↦ sylvCore_add _ _ E F
      map_smul' := fun c E ↦ sylvCore_smul _ _ c E }
  else 0

theorem sylv_apply {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (E : Matrix ι ι ℝ) :
    sylv S E = sylvCore (eigU hS) hS.eigenvalues E := by
  unfold sylv
  split
  · rfl
  · contradiction

theorem sylv_spec {S : Matrix ι ι ℝ} (hS : Sᵀ = S) (hg : GeOne S) (E : Matrix ι ι ℝ) :
    S * sylv S E + sylv S E * S = E := by
  have hSh := isHermitian_of_transpose hS
  have hμ : ∀ i j, hSh.eigenvalues i + hSh.eigenvalues j ≠ 0 := by
    intro i j
    have hi := eigenvalue_ge hSh 1 (fun x ↦ by rw [one_mul]; exact hg x) i
    have hj := eigenvalue_ge hSh 1 (fun x ↦ by rw [one_mul]; exact hg x) j
    linarith
  rw [sylv_apply hSh]
  have key := sylvCore_spec _ _ (eigU_transpose_mul hSh) (eigU_mul_transpose hSh) hμ E
  rw [← eig_spectral hSh] at key
  exact key

theorem sylv_transpose {S : Matrix ι ι ℝ} (hS : Sᵀ = S) {E : Matrix ι ι ℝ} (hE : Eᵀ = E) :
    (sylv S E)ᵀ = sylv S E := by
  rw [sylv_apply (isHermitian_of_transpose hS)]
  exact sylvCore_transpose _ _ E hE

theorem sylv_norm {S : Matrix ι ι ℝ} (hS : Sᵀ = S) (hg : GeOne S) {E : Matrix ι ι ℝ}
    (hE : Eᵀ = E) : ‖sylv S E‖ ≤ ‖E‖ / 2 := by
  have h := norm_le_half_of_sylvester (sylv_transpose hS hE) hg hg
  rwa [sylv_spec hS hg E] at h

/-! ### Square roots and the inverse square root -/

/-- The inverse principal square root `V^{-1/2}`; equal to `LMMWhitening.whitening` for the
relative covariance. -/
noncomputable def invSqrt (V : Matrix ι ι ℝ) : Matrix ι ι ℝ := (CFC.sqrt V)⁻¹

theorem sqrt_mul_sqrt {V : Matrix ι ι ℝ} (hV : V.PosSemidef) : CFC.sqrt V * CFC.sqrt V = V :=
  CFC.sqrt_mul_sqrt_self V hV.nonneg

theorem sqrt_transpose (V : Matrix ι ι ℝ) : (CFC.sqrt V)ᵀ = CFC.sqrt V := sqrt_symm V

theorem geOne_sqrt {V : Matrix ι ι ℝ} (hV : V.PosSemidef) (hg : GeOne V) :
    GeOne (CFC.sqrt V) := by
  intro x
  have hev : ∀ i, (1:ℝ) ≤ Real.sqrt (hV.isHermitian.eigenvalues i) := by
    intro i
    have := eigenvalue_ge hV.isHermitian 1 (fun y ↦ by rw [one_mul]; exact hg y) i
    rw [Real.one_le_sqrt]
    exact this
  have h := quad_cfc_ge hV.isHermitian Real.sqrt 1 hev x
  rw [one_mul, ← sqrt_eq_cfc hV] at h
  exact h

theorem invSqrt_mul_sqrt {V : Matrix ι ι ℝ} (hV : V.PosSemidef) (hg : GeOne V) :
    invSqrt V * CFC.sqrt V = 1 :=
  geOne_inv_mul (geOne_sqrt hV hg)

theorem sqrt_mul_invSqrt {V : Matrix ι ι ℝ} (hV : V.PosSemidef) (hg : GeOne V) :
    CFC.sqrt V * invSqrt V = 1 :=
  geOne_mul_inv (geOne_sqrt hV hg)

theorem invSqrt_norm {V : Matrix ι ι ℝ} (hV : V.PosSemidef) (hg : GeOne V) :
    ‖invSqrt V‖ ≤ 1 :=
  geOne_inv_norm (geOne_sqrt hV hg)

theorem invSqrt_transpose (V : Matrix ι ι ℝ) : (invSqrt V)ᵀ = invSqrt V := by
  rw [invSqrt, Matrix.transpose_nonsing_inv, sqrt_transpose]

/-- `V^{-1/2} V V^{-1/2} = I`. -/
theorem invSqrt_sandwich {V : Matrix ι ι ℝ} (hV : V.PosSemidef) (hg : GeOne V) :
    invSqrt V * V * invSqrt V = 1 := by
  calc invSqrt V * V * invSqrt V = invSqrt V * (CFC.sqrt V * CFC.sqrt V) * invSqrt V := by
        rw [sqrt_mul_sqrt hV]
    _ = (invSqrt V * CFC.sqrt V) * (CFC.sqrt V * invSqrt V) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [invSqrt_mul_sqrt hV hg, sqrt_mul_invSqrt hV hg, Matrix.one_mul]

theorem invSqrt_eq_whitening {κ : Type*} [Fintype κ] (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ) :
    LMMWhitening.whitening G Λ = invSqrt (LMMOracle.relativeCovariance G Λ) := rfl

/-- The derivative of `V ↦ V^{-1/2}` at `V`, `Δ ↦ −V^{-1/2} X V^{-1/2}` with
`V^{1/2} X + X V^{1/2} = Δ`. -/
noncomputable def dInvSqrt (V : Matrix ι ι ℝ) : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ where
  toFun Δ := -(invSqrt V * sylv (CFC.sqrt V) Δ * invSqrt V)
  map_add' Δ Δ' := by
    rw [map_add, Matrix.mul_add, Matrix.add_mul, neg_add]
  map_smul' c Δ := by
    rw [map_smul, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_neg]

theorem dInvSqrt_apply (V Δ : Matrix ι ι ℝ) :
    dInvSqrt V Δ = -(invSqrt V * sylv (CFC.sqrt V) Δ * invSqrt V) := rfl

theorem dInvSqrt_norm {V : Matrix ι ι ℝ} (hV : V.PosSemidef) (hg : GeOne V) {Δ : Matrix ι ι ℝ}
    (hΔ : Δᵀ = Δ) : ‖dInvSqrt V Δ‖ ≤ ‖Δ‖ / 2 := by
  rw [dInvSqrt_apply, norm_neg]
  have hW := invSqrt_norm hV hg
  have hX := sylv_norm (sqrt_transpose V) (geOne_sqrt hV hg) hΔ
  calc ‖invSqrt V * sylv (CFC.sqrt V) Δ * invSqrt V‖
      ≤ ‖invSqrt V‖ * ‖sylv (CFC.sqrt V) Δ‖ * ‖invSqrt V‖ := by
        refine (Matrix.l2_opNorm_mul _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ 1 * (‖Δ‖ / 2) * 1 := by gcongr
    _ = ‖Δ‖ / 2 := by ring

theorem norm_mul3_le (A B C : Matrix ι ι ℝ) : ‖A * B * C‖ ≤ ‖A‖ * ‖B‖ * ‖C‖ :=
  (Matrix.l2_opNorm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))

/-- **Second-order expansion of the inverse square root** on `{V ⪰ I}`, with the
Lipschitz bound. -/
theorem invSqrt_expansion {V₀ V₁ : Matrix ι ι ℝ} (hV₀ : V₀.PosSemidef) (hV₁ : V₁.PosSemidef)
    (g₀ : GeOne V₀) (g₁ : GeOne V₁) :
    ‖invSqrt V₁ - invSqrt V₀ - dInvSqrt V₀ (V₁ - V₀)‖ ≤ 3 / 8 * ‖V₁ - V₀‖ ^ 2 ∧
      ‖invSqrt V₁ - invSqrt V₀‖ ≤ ‖V₁ - V₀‖ / 2 := by
  set S₀ := CFC.sqrt V₀ with hS₀
  set S₁ := CFC.sqrt V₁ with hS₁
  set W₀ := invSqrt V₀ with hW₀
  set W₁ := invSqrt V₁ with hW₁
  set E := V₁ - V₀ with hE
  have gS₀ := geOne_sqrt hV₀ g₀
  have gS₁ := geOne_sqrt hV₁ g₁
  have hS₀S₀ : S₀ * S₀ = V₀ := sqrt_mul_sqrt hV₀
  have hS₁S₁ : S₁ * S₁ = V₁ := sqrt_mul_sqrt hV₁
  have hW₀S₀ : W₀ * S₀ = 1 := invSqrt_mul_sqrt hV₀ g₀
  have hS₀W₀ : S₀ * W₀ = 1 := sqrt_mul_invSqrt hV₀ g₀
  have hW₁S₁ : W₁ * S₁ = 1 := invSqrt_mul_sqrt hV₁ g₁
  have hnW₀ : ‖W₀‖ ≤ 1 := invSqrt_norm hV₀ g₀
  have hnW₁ : ‖W₁‖ ≤ 1 := invSqrt_norm hV₁ g₁
  have hET : Eᵀ = E := by
    rw [hE, Matrix.transpose_sub, transpose_of_isHermitian hV₀.isHermitian,
      transpose_of_isHermitian hV₁.isHermitian]
  /- `D = S₁ − S₀` solves `S₁ D + D S₀ = E`. -/
  set D := S₁ - S₀ with hD
  have hDT : Dᵀ = D := by rw [hD, Matrix.transpose_sub, hS₀, hS₁, sqrt_transpose, sqrt_transpose]
  have hDeq : S₁ * D + D * S₀ = E := by
    rw [hD, hE, Matrix.mul_sub, Matrix.sub_mul, hS₁S₁, hS₀S₀]
    abel
  have hDn : ‖D‖ ≤ ‖E‖ / 2 := by
    have := norm_le_half_of_sylvester hDT gS₀ gS₁
    rwa [hDeq] at this
  /- The linearization `X = sylv S₀ E` and the remainder `D − X`. -/
  set X := sylv S₀ E with hX
  have hXeq : S₀ * X + X * S₀ = E := sylv_spec (sqrt_transpose V₀) gS₀ E
  have hXT : Xᵀ = X := sylv_transpose (sqrt_transpose V₀) hET
  have hD'T : (D - X)ᵀ = D - X := by rw [Matrix.transpose_sub, hDT, hXT]
  have hD'eq : S₀ * (D - X) + (D - X) * S₀ = -(D * D) := by
    have h1 : S₀ * (D - X) + (D - X) * S₀ = (S₀ * D + D * S₀) - (S₀ * X + X * S₀) := by
      rw [Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [h1, hXeq, ← hDeq]
    have h2 : S₀ * D + D * S₀ - (S₁ * D + D * S₀) = (S₀ - S₁) * D := by
      rw [Matrix.sub_mul S₀ S₁ D]
      abel
    rw [h2, hD, ← neg_sub, Matrix.neg_mul]
  have hD'n : ‖D - X‖ ≤ ‖D‖ ^ 2 / 2 := by
    have h := norm_le_half_of_sylvester hD'T gS₀ gS₀
    rw [hD'eq, norm_neg] at h
    refine h.trans ?_
    have := Matrix.l2_opNorm_mul D D
    rw [sq]
    linarith
  /- `W₁ − W₀ = −W₁ D W₀`. -/
  have hdiff : W₁ - W₀ = -(W₁ * D * W₀) := by
    have h1 : W₁ * D * W₀ = W₁ * S₁ * W₀ - W₁ * S₀ * W₀ := by
      rw [hD, Matrix.mul_sub, Matrix.sub_mul]
    have h2 : W₁ * S₀ * W₀ = W₁ := by rw [Matrix.mul_assoc, hS₀W₀, Matrix.mul_one]
    rw [h1, h2, hW₁S₁, Matrix.one_mul, neg_sub]
  have hlin : dInvSqrt V₀ E = -(W₀ * X * W₀) := rfl
  have hkey : (W₀ - W₁) * D * W₀ = W₁ * D * W₀ * D * W₀ := by
    have h : W₀ - W₁ = W₁ * D * W₀ := by rw [← neg_sub, hdiff, neg_neg]
    rw [h]
  have hrem : W₁ - W₀ - dInvSqrt V₀ E = -(W₀ * (D - X) * W₀) + W₁ * D * W₀ * D * W₀ := by
    rw [hlin, hdiff, ← hkey]
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  refine ⟨?_, ?_⟩
  · rw [hrem]
    have hA : ‖W₀ * (D - X) * W₀‖ ≤ ‖D‖ ^ 2 / 2 := by
      calc ‖W₀ * (D - X) * W₀‖ ≤ ‖W₀‖ * ‖D - X‖ * ‖W₀‖ := norm_mul3_le _ _ _
        _ ≤ 1 * (‖D‖ ^ 2 / 2) * 1 := by gcongr
        _ = ‖D‖ ^ 2 / 2 := by ring
    have hB : ‖W₁ * D * W₀ * D * W₀‖ ≤ ‖D‖ ^ 2 := by
      have e : W₁ * D * W₀ * D * W₀ = (W₁ * D * W₀) * (D * W₀) := by
        simp only [Matrix.mul_assoc]
      rw [e]
      calc ‖(W₁ * D * W₀) * (D * W₀)‖ ≤ ‖W₁ * D * W₀‖ * ‖D * W₀‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖W₁‖ * ‖D‖ * ‖W₀‖) * (‖D‖ * ‖W₀‖) := by
            gcongr
            · exact norm_mul3_le _ _ _
            · exact Matrix.l2_opNorm_mul _ _
        _ ≤ (1 * ‖D‖ * 1) * (‖D‖ * 1) := by gcongr
        _ = ‖D‖ ^ 2 := by ring
    have hDsq : ‖D‖ ^ 2 ≤ (‖E‖ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hDn 2
    calc ‖-(W₀ * (D - X) * W₀) + W₁ * D * W₀ * D * W₀‖
        ≤ ‖W₀ * (D - X) * W₀‖ + ‖W₁ * D * W₀ * D * W₀‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_neg]
      _ ≤ ‖D‖ ^ 2 / 2 + ‖D‖ ^ 2 := add_le_add hA hB
      _ ≤ (‖E‖ / 2) ^ 2 / 2 + (‖E‖ / 2) ^ 2 := by linarith
      _ = 3 / 8 * ‖E‖ ^ 2 := by ring
  · rw [hdiff, norm_neg]
    calc ‖W₁ * D * W₀‖ ≤ ‖W₁‖ * ‖D‖ * ‖W₀‖ := norm_mul3_le _ _ _
      _ ≤ 1 * (‖E‖ / 2) * 1 := by gcongr
      _ = ‖E‖ / 2 := by ring

/-! ### The BLUP map `C V⁻¹` -/

theorem inv_sub_inv {V₀ V₁ : Matrix ι ι ℝ} (g₀ : GeOne V₀) (g₁ : GeOne V₁) :
    V₁⁻¹ - V₀⁻¹ = -(V₁⁻¹ * (V₁ - V₀) * V₀⁻¹) := by
  rw [Matrix.mul_sub, Matrix.sub_mul, geOne_inv_mul g₁, Matrix.one_mul, Matrix.mul_assoc,
    geOne_mul_inv g₀, Matrix.mul_one, neg_sub]

/-- **Exact first-order identity** `H₁ − H₀ = ΔC V₁⁻¹ − C₀ V₁⁻¹ ΔV V₀⁻¹`. -/
theorem blup_sub {C₀ C₁ V₀ V₁ : Matrix ι ι ℝ} (g₀ : GeOne V₀) (g₁ : GeOne V₁) :
    C₁ * V₁⁻¹ - C₀ * V₀⁻¹ = (C₁ - C₀) * V₁⁻¹ - C₀ * V₁⁻¹ * (V₁ - V₀) * V₀⁻¹ := by
  have h : C₀ * (V₁⁻¹ - V₀⁻¹) = -(C₀ * V₁⁻¹ * (V₁ - V₀) * V₀⁻¹) := by
    rw [inv_sub_inv g₀ g₁, Matrix.mul_neg]
    simp only [Matrix.mul_assoc]
  have h2 : C₁ * V₁⁻¹ - C₀ * V₀⁻¹ = (C₁ - C₀) * V₁⁻¹ + C₀ * (V₁⁻¹ - V₀⁻¹) := by
    rw [Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [h2, h, ← sub_eq_add_neg]

/-- **Exact second-order identity** for `θ ↦ C(θ) V(θ)⁻¹`:
`H₁ − H₀ − (ΔC V₀⁻¹ − C₀ V₀⁻¹ ΔV V₀⁻¹) = −ΔC V₁⁻¹ ΔV V₀⁻¹ + C₀ V₁⁻¹ ΔV V₀⁻¹ ΔV V₀⁻¹`. -/
theorem blup_second_order {C₀ C₁ V₀ V₁ : Matrix ι ι ℝ} (g₀ : GeOne V₀) (g₁ : GeOne V₁) :
    C₁ * V₁⁻¹ - C₀ * V₀⁻¹ - ((C₁ - C₀) * V₀⁻¹ - C₀ * V₀⁻¹ * (V₁ - V₀) * V₀⁻¹) =
      -((C₁ - C₀) * V₁⁻¹ * (V₁ - V₀) * V₀⁻¹) +
        C₀ * V₁⁻¹ * (V₁ - V₀) * V₀⁻¹ * (V₁ - V₀) * V₀⁻¹ := by
  have hinv := inv_sub_inv g₀ g₁
  have h1 : C₁ * V₁⁻¹ - C₀ * V₀⁻¹ - ((C₁ - C₀) * V₀⁻¹ - C₀ * V₀⁻¹ * (V₁ - V₀) * V₀⁻¹) =
      (C₁ - C₀) * (V₁⁻¹ - V₀⁻¹) - C₀ * (V₁⁻¹ - V₀⁻¹) * (V₁ - V₀) * V₀⁻¹ := by
    rw [blup_sub g₀ g₁]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [h1, hinv]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  abel

theorem blup_sub_norm {C₀ C₁ V₀ V₁ : Matrix ι ι ℝ} (g₀ : GeOne V₀) (g₁ : GeOne V₁) :
    ‖C₁ * V₁⁻¹ - C₀ * V₀⁻¹‖ ≤ ‖C₁ - C₀‖ + ‖C₀‖ * ‖V₁ - V₀‖ := by
  rw [blup_sub g₀ g₁]
  have hn₀ := geOne_inv_norm g₀
  have hn₁ := geOne_inv_norm g₁
  have h1 : ‖(C₁ - C₀) * V₁⁻¹‖ ≤ ‖C₁ - C₀‖ := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    calc ‖C₁ - C₀‖ * ‖V₁⁻¹‖ ≤ ‖C₁ - C₀‖ * 1 := by gcongr
      _ = _ := mul_one _
  have h2 : ‖C₀ * V₁⁻¹ * (V₁ - V₀) * V₀⁻¹‖ ≤ ‖C₀‖ * ‖V₁ - V₀‖ := by
    calc ‖C₀ * V₁⁻¹ * (V₁ - V₀) * V₀⁻¹‖ ≤ ‖C₀ * V₁⁻¹ * (V₁ - V₀)‖ * ‖V₀⁻¹‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ (‖C₀‖ * ‖V₁⁻¹‖ * ‖V₁ - V₀‖) * ‖V₀⁻¹‖ := by
          gcongr
          exact norm_mul3_le _ _ _
      _ ≤ (‖C₀‖ * 1 * ‖V₁ - V₀‖) * 1 := by gcongr
      _ = _ := by ring
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

theorem blup_second_order_norm {C₀ C₁ V₀ V₁ : Matrix ι ι ℝ} (g₀ : GeOne V₀) (g₁ : GeOne V₁) :
    ‖C₁ * V₁⁻¹ - C₀ * V₀⁻¹ - ((C₁ - C₀) * V₀⁻¹ - C₀ * V₀⁻¹ * (V₁ - V₀) * V₀⁻¹)‖ ≤
      ‖C₁ - C₀‖ * ‖V₁ - V₀‖ + ‖C₀‖ * ‖V₁ - V₀‖ ^ 2 := by
  rw [blup_second_order g₀ g₁]
  have hn₀ := geOne_inv_norm g₀
  have hn₁ := geOne_inv_norm g₁
  have h1 : ‖(C₁ - C₀) * V₁⁻¹ * (V₁ - V₀) * V₀⁻¹‖ ≤ ‖C₁ - C₀‖ * ‖V₁ - V₀‖ := by
    calc ‖(C₁ - C₀) * V₁⁻¹ * (V₁ - V₀) * V₀⁻¹‖ ≤ ‖(C₁ - C₀) * V₁⁻¹ * (V₁ - V₀)‖ * ‖V₀⁻¹‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ (‖C₁ - C₀‖ * ‖V₁⁻¹‖ * ‖V₁ - V₀‖) * ‖V₀⁻¹‖ := by
          gcongr
          exact norm_mul3_le _ _ _
      _ ≤ (‖C₁ - C₀‖ * 1 * ‖V₁ - V₀‖) * 1 := by gcongr
      _ = _ := by ring
  have h2 : ‖C₀ * V₁⁻¹ * (V₁ - V₀) * V₀⁻¹ * (V₁ - V₀) * V₀⁻¹‖ ≤ ‖C₀‖ * ‖V₁ - V₀‖ ^ 2 := by
    have e : C₀ * V₁⁻¹ * (V₁ - V₀) * V₀⁻¹ * (V₁ - V₀) * V₀⁻¹ =
        (C₀ * V₁⁻¹ * (V₁ - V₀)) * (V₀⁻¹ * (V₁ - V₀) * V₀⁻¹) := by
      simp only [Matrix.mul_assoc]
    rw [e]
    calc ‖(C₀ * V₁⁻¹ * (V₁ - V₀)) * (V₀⁻¹ * (V₁ - V₀) * V₀⁻¹)‖
        ≤ ‖C₀ * V₁⁻¹ * (V₁ - V₀)‖ * ‖V₀⁻¹ * (V₁ - V₀) * V₀⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖C₀‖ * ‖V₁⁻¹‖ * ‖V₁ - V₀‖) * (‖V₀⁻¹‖ * ‖V₁ - V₀‖ * ‖V₀⁻¹‖) := by
          gcongr <;> exact norm_mul3_le _ _ _
      _ ≤ (‖C₀‖ * 1 * ‖V₁ - V₀‖) * (1 * ‖V₁ - V₀‖ * 1) := by gcongr
      _ = _ := by ring
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  exact add_le_add h1 h2

/-! ### Operator norms and sums of squares -/

theorem sum_sq_mulVec_le {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    ∑ i, ((A *ᵥ x) i) ^ 2 ≤ ‖A‖ ^ 2 * ∑ i, (x i) ^ 2 := by
  have h := vnorm_mulVec_le A x
  have hsq := pow_le_pow_left₀ (vnorm_nonneg _) h 2
  rw [mul_pow, vnorm_sq, vnorm_sq] at hsq
  simpa only [dotProduct, sq] using hsq

theorem sum_sq_mulVec_le_of_norm_le {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) {c : ℝ} (hc : ‖A‖ ≤ c) (x : n → ℝ) :
    ∑ i, ((A *ᵥ x) i) ^ 2 ≤ c ^ 2 * ∑ i, (x i) ^ 2 := by
  refine (sum_sq_mulVec_le A x).trans ?_
  gcongr

/-- A sum-of-squares bound gives the operator-norm bound. -/
theorem norm_le_of_sum_sq {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : n → ℝ, ∑ i, ((A *ᵥ x) i) ^ 2 ≤ c ^ 2 * ∑ i, (x i) ^ 2) : ‖A‖ ≤ c := by
  apply opNorm_le_of_vnorm A c hc
  intro v
  apply le_of_sq_le_sq' (mul_nonneg hc (vnorm_nonneg v)) _ (vnorm_nonneg _)
  rw [mul_pow, vnorm_sq, vnorm_sq]
  simpa only [dotProduct, sq] using h v

/-- Transposition preserves the `L²` operator norm. -/
theorem opNorm_transpose {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

/-- A matrix with `S Sᵀ = V` has `‖S‖² ≤ ‖V‖`. -/
theorem norm_sq_le_of_mul_transpose {S V : Matrix ι ι ℝ} (hSV : S * Sᵀ = V) :
    ‖S‖ ^ 2 ≤ ‖V‖ := by
  have hT : ‖Sᵀ‖ ≤ Real.sqrt ‖V‖ := by
    apply opNorm_le_of_vnorm _ _ (Real.sqrt_nonneg _)
    intro v
    apply le_of_sq_le_sq' (mul_nonneg (Real.sqrt_nonneg _) (vnorm_nonneg v)) _ (vnorm_nonneg _)
    rw [mul_pow, Real.sq_sqrt (norm_nonneg _), vnorm_sq, vnorm_sq]
    have e : (Sᵀ *ᵥ v) ⬝ᵥ (Sᵀ *ᵥ v) = v ⬝ᵥ (V *ᵥ v) := by
      rw [← dot_transpose, Matrix.mulVec_mulVec, hSV]
    rw [e]
    exact (le_abs_self _).trans (quad_le_opNorm V v)
  rw [opNorm_transpose] at hT
  have := pow_le_pow_left₀ (norm_nonneg _) hT 2
  rwa [Real.sq_sqrt (norm_nonneg _)] at this

/-- Symmetric matrices bounded by a quadratic form. -/
theorem norm_le_of_quad_transpose {M : Matrix ι ι ℝ} (hM : Mᵀ = M) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : ι → ℝ, |x ⬝ᵥ (M *ᵥ x)| ≤ c * (x ⬝ᵥ x)) : ‖M‖ ≤ c :=
  opNorm_le_of_quad (isHermitian_of_transpose hM) c hc h

end MLREMLGeneralMatrix
end ResidualProcesses
