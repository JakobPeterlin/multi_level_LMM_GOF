import ResidualProcesses.MLREMLGeneralMatrix

/-! # General multi-level ML/REML: the linear covariance family

The covariance parameters enter the random-effect covariance linearly,
`Λ(θ) = Σ_k θ_k Λ_k` and `Λ_S(θ) = Σ_k θ_k Λ_{S,k}` (for the multi-level model
`Λ(θ)` is block diagonal with blocks `I ⊗ D_l(θ)`, see `MLREMLGeneralMultilevel`).
On top of the general mixed-model matrices of `LMMOracle` this gives

* `V(θ) = relativeCovariance G Λ(θ) = I + G Λ(θ) Gᵀ`, `C_S(θ) = contribution G Λ_S(θ)`,
  `H_S(θ) = predictor G Λ(θ) Λ_S(θ) = C_S(θ) V(θ)⁻¹`, `W(θ) = whitening G Λ(θ) = V(θ)^{-1/2}`;
* the derivative matrices `dV_k = G Λ_k Gᵀ`, `dC_k = G Λ_{S,k} Gᵀ`,
  `dH_k(θ) = dC_k V⁻¹ − C_S V⁻¹ dV_k V⁻¹` and `dW_k(θ) = dInvSqrt V(θ) dV_k`;
* the exact first- and second-order expansions of `θ ↦ H_S(θ)` and `θ ↦ W(θ)` on
  `Θ₊ = {θ : Λ(θ) ⪰ 0}`, with constants depending only on the bound `b` of the
  direction matrices and on the operator norm of `C_S(θ)`;
* the annihilation identities `P dV_k = 0`, `P C_S = 0`, `H_S V P = 0`, `dH_k V P = 0`
  for the residual projection `P = residualMatrix G` (the columns of `V Hᵀ` and of
  `V dH_kᵀ` lie in `col(G)`), which give condition (V2).
-/

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ResidualProcesses
namespace MLREMLGeneralFamily

open MLREMLGeneralMatrix LMMOracle GeneralProjection RootStability

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {K : ℕ}

/-- The linear random-effect covariance `Λ(θ) = Σ_k θ_k Λ_k`. -/
noncomputable def lam (L : Fin K → Matrix κ κ ℝ) (θ : Fin K → ℝ) : Matrix κ κ ℝ :=
  ∑ k, θ k • L k

/-- The covariance direction `∂_k V = G Λ_k Gᵀ`. -/
noncomputable def dV (G : Matrix ι κ ℝ) (L : Fin K → Matrix κ κ ℝ) (k : Fin K) : Matrix ι ι ℝ :=
  contribution G (L k)

/-- The derivative `∂_k H_S(θ) = ∂_k C_S V⁻¹ − C_S V⁻¹ ∂_k V V⁻¹` of the BLUP map. -/
noncomputable def dH (G : Matrix ι κ ℝ) (L LS : Fin K → Matrix κ κ ℝ) (θ : Fin K → ℝ)
    (k : Fin K) : Matrix ι ι ℝ :=
  contribution G (LS k) * (relativeCovariance G (lam L θ))⁻¹ -
    contribution G (lam LS θ) * (relativeCovariance G (lam L θ))⁻¹ * dV G L k *
      (relativeCovariance G (lam L θ))⁻¹

/-- The derivative `∂_k V(θ)^{-1/2}` of the whitening. -/
noncomputable def dW (G : Matrix ι κ ℝ) (L : Fin K → Matrix κ κ ℝ) (θ : Fin K → ℝ)
    (k : Fin K) : Matrix ι ι ℝ :=
  dInvSqrt (relativeCovariance G (lam L θ)) (dV G L k)

/-! ### Linearity -/

theorem lam_transpose (L : Fin K → Matrix κ κ ℝ) (hL : ∀ k, (L k)ᵀ = L k) (θ : Fin K → ℝ) :
    (lam L θ)ᵀ = lam L θ := by
  simp only [lam, Matrix.transpose_sum, Matrix.transpose_smul, hL]

theorem contribution_transpose (G : Matrix ι κ ℝ) {Λ : Matrix κ κ ℝ} (hΛ : Λᵀ = Λ) :
    (contribution G Λ)ᵀ = contribution G Λ := by
  simp only [contribution, Matrix.transpose_mul, Matrix.transpose_transpose, hΛ,
    Matrix.mul_assoc]

theorem relCov_transpose (G : Matrix ι κ ℝ) {Λ : Matrix κ κ ℝ} (hΛ : Λᵀ = Λ) :
    (relativeCovariance G Λ)ᵀ = relativeCovariance G Λ := by
  rw [relativeCovariance, Matrix.transpose_add, Matrix.transpose_one,
    contribution_transpose G hΛ]

theorem contribution_lam (G : Matrix ι κ ℝ) (L : Fin K → Matrix κ κ ℝ) (θ : Fin K → ℝ) :
    contribution G (lam L θ) = ∑ k, θ k • contribution G (L k) := by
  simp only [contribution, lam, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul]

theorem contribution_lam_sub (G : Matrix ι κ ℝ) (L : Fin K → Matrix κ κ ℝ)
    (θ₀ θ₁ : Fin K → ℝ) :
    contribution G (lam L θ₁) - contribution G (lam L θ₀) =
      ∑ k, (θ₁ k - θ₀ k) • contribution G (L k) := by
  rw [contribution_lam, contribution_lam, ← Finset.sum_sub_distrib]
  simp only [sub_smul]

theorem relCov_lam_sub (G : Matrix ι κ ℝ) (L : Fin K → Matrix κ κ ℝ) (θ₀ θ₁ : Fin K → ℝ) :
    relativeCovariance G (lam L θ₁) - relativeCovariance G (lam L θ₀) =
      ∑ k, (θ₁ k - θ₀ k) • dV G L k := by
  rw [relativeCovariance, relativeCovariance, add_sub_add_left_eq_sub, contribution_lam_sub]
  rfl

/-! ### `V ⪰ I` and inverses -/

theorem geOne_relCov (G : Matrix ι κ ℝ) {Λ : Matrix κ κ ℝ} (hΛ : Λ.PosSemidef) :
    GeOne (relativeCovariance G Λ) := by
  intro x
  have h := (contribution_posSemidef G Λ hΛ).dotProduct_mulVec_nonneg x
  rw [star_trivial] at h
  rw [relativeCovariance, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  linarith

theorem relCov_posSemidef (G : Matrix ι κ ℝ) {Λ : Matrix κ κ ℝ} (hΛ : Λ.PosSemidef) :
    (relativeCovariance G Λ).PosSemidef :=
  (relative_covariance_posDef G Λ hΛ).posSemidef

theorem norm_one_le : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 :=
  norm_le_of_sum_sq _ zero_le_one (fun x ↦ by simp)

/-! ### Operator-norm bounds -/

theorem norm_sum_smul_le {L : Fin K → Matrix ι ι ℝ} {b : ℝ} (hL : ∀ k, ‖L k‖ ≤ b)
    (γ : Fin K → ℝ) : ‖∑ k, γ k • L k‖ ≤ b * ∑ k, |γ k| := by
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun k _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm b]
  exact mul_le_mul_of_nonneg_left (hL k) (abs_nonneg _)

theorem norm_contribution_lam_le (G : Matrix ι κ ℝ) {L : Fin K → Matrix κ κ ℝ} {b : ℝ}
    (hL : ∀ k, ‖contribution G (L k)‖ ≤ b) (θ : Fin K → ℝ) :
    ‖contribution G (lam L θ)‖ ≤ b * ∑ k, |θ k| := by
  rw [contribution_lam]
  exact norm_sum_smul_le hL θ

theorem norm_relCov_le (G : Matrix ι κ ℝ) {L : Fin K → Matrix κ κ ℝ} {b : ℝ}
    (hL : ∀ k, ‖contribution G (L k)‖ ≤ b) (θ : Fin K → ℝ) :
    ‖relativeCovariance G (lam L θ)‖ ≤ 1 + b * ∑ k, |θ k| := by
  rw [relativeCovariance]
  exact (norm_add_le _ _).trans (add_le_add norm_one_le (norm_contribution_lam_le G hL θ))

theorem norm_relCov_sub_le (G : Matrix ι κ ℝ) {L : Fin K → Matrix κ κ ℝ} {b : ℝ}
    (hL : ∀ k, ‖contribution G (L k)‖ ≤ b) (θ₀ θ₁ : Fin K → ℝ) :
    ‖relativeCovariance G (lam L θ₁) - relativeCovariance G (lam L θ₀)‖ ≤
      b * ∑ k, |θ₁ k - θ₀ k| := by
  rw [relCov_lam_sub]
  exact norm_sum_smul_le hL _

theorem norm_contribution_sub_le (G : Matrix ι κ ℝ) {L : Fin K → Matrix κ κ ℝ} {b : ℝ}
    (hL : ∀ k, ‖contribution G (L k)‖ ≤ b) (θ₀ θ₁ : Fin K → ℝ) :
    ‖contribution G (lam L θ₁) - contribution G (lam L θ₀)‖ ≤ b * ∑ k, |θ₁ k - θ₀ k| := by
  rw [contribution_lam_sub]
  exact norm_sum_smul_le hL _

/-- `‖H_S(θ)‖ ≤ ‖C_S(θ)‖` on `Θ₊`. -/
theorem norm_predictor_le (G : Matrix ι κ ℝ) {Λ ΛS : Matrix κ κ ℝ} (hΛ : Λ.PosSemidef) :
    ‖predictor G Λ ΛS‖ ≤ ‖contribution G ΛS‖ := by
  rw [predictor]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  calc ‖contribution G ΛS‖ * ‖(relativeCovariance G Λ)⁻¹‖ ≤ ‖contribution G ΛS‖ * 1 := by
        gcongr
        exact geOne_inv_norm (geOne_relCov G hΛ)
    _ = _ := mul_one _

theorem norm_dH_le (G : Matrix ι κ ℝ) {L LS : Fin K → Matrix κ κ ℝ} {b : ℝ}
    (hL : ∀ k, ‖contribution G (L k)‖ ≤ b) (hLS : ∀ k, ‖contribution G (LS k)‖ ≤ b)
    {θ : Fin K → ℝ} (hθ : (lam L θ).PosSemidef) (k : Fin K) :
    ‖dH G L LS θ k‖ ≤ b + ‖contribution G (lam LS θ)‖ * b := by
  have hinv := geOne_inv_norm (geOne_relCov G hθ)
  rw [dH]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (Matrix.l2_opNorm_mul _ _).trans ?_
    calc ‖contribution G (LS k)‖ * ‖(relativeCovariance G (lam L θ))⁻¹‖ ≤ b * 1 := by
          gcongr
          · exact (norm_nonneg _).trans (hLS k)
          · exact hLS k
      _ = b := mul_one b
  · calc ‖contribution G (lam LS θ) * (relativeCovariance G (lam L θ))⁻¹ * dV G L k *
          (relativeCovariance G (lam L θ))⁻¹‖
        ≤ ‖contribution G (lam LS θ) * (relativeCovariance G (lam L θ))⁻¹ * dV G L k‖ *
            ‖(relativeCovariance G (lam L θ))⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖contribution G (lam LS θ)‖ * ‖(relativeCovariance G (lam L θ))⁻¹‖ * ‖dV G L k‖) *
            ‖(relativeCovariance G (lam L θ))⁻¹‖ := by
          gcongr
          exact norm_mul3_le _ _ _
      _ ≤ (‖contribution G (lam LS θ)‖ * 1 * b) * 1 := by
          have hdv : ‖dV G L k‖ ≤ b := hL k
          have hb : 0 ≤ b := (norm_nonneg _).trans (hL k)
          gcongr
      _ = _ := by ring

theorem dV_transpose (G : Matrix ι κ ℝ) {L : Fin K → Matrix κ κ ℝ} (hL : ∀ k, (L k)ᵀ = L k)
    (k : Fin K) : (dV G L k)ᵀ = dV G L k :=
  contribution_transpose G (hL k)

theorem norm_dW_le (G : Matrix ι κ ℝ) {L : Fin K → Matrix κ κ ℝ} (hLT : ∀ k, (L k)ᵀ = L k)
    {b : ℝ} (hL : ∀ k, ‖contribution G (L k)‖ ≤ b) {θ : Fin K → ℝ}
    (hθ : (lam L θ).PosSemidef) (k : Fin K) : ‖dW G L θ k‖ ≤ b / 2 := by
  refine (dInvSqrt_norm (relCov_posSemidef G hθ) (geOne_relCov G hθ)
    (dV_transpose G hLT k)).trans ?_
  have := hL k
  rw [dV]
  linarith

/-! ### Expansions -/

/-- The linear part of the BLUP expansion as a combination of the derivative matrices. -/
theorem sum_smul_dH (G : Matrix ι κ ℝ) (L LS : Fin K → Matrix κ κ ℝ) (θ₀ θ₁ : Fin K → ℝ) :
    ∑ k, (θ₁ k - θ₀ k) • dH G L LS θ₀ k =
      (contribution G (lam LS θ₁) - contribution G (lam LS θ₀)) *
          (relativeCovariance G (lam L θ₀))⁻¹ -
        contribution G (lam LS θ₀) * (relativeCovariance G (lam L θ₀))⁻¹ *
          (relativeCovariance G (lam L θ₁) - relativeCovariance G (lam L θ₀)) *
          (relativeCovariance G (lam L θ₀))⁻¹ := by
  rw [contribution_lam_sub, relCov_lam_sub]
  simp only [dH, smul_sub, Finset.sum_sub_distrib, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul]

/-- **Second-order expansion of the BLUP map** `θ ↦ H_S(θ)` on `Θ₊`, with the first-order
(Lipschitz) bound. -/
theorem predictor_expansion (G : Matrix ι κ ℝ) {L LS : Fin K → Matrix κ κ ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hL : ∀ k, ‖contribution G (L k)‖ ≤ b)
    (hLS : ∀ k, ‖contribution G (LS k)‖ ≤ b)
    {θ₀ θ₁ : Fin K → ℝ} (h₀ : (lam L θ₀).PosSemidef) (h₁ : (lam L θ₁).PosSemidef) :
    ‖predictor G (lam L θ₁) (lam LS θ₁) - predictor G (lam L θ₀) (lam LS θ₀) -
        ∑ k, (θ₁ k - θ₀ k) • dH G L LS θ₀ k‖ ≤
      (b * b + ‖contribution G (lam LS θ₀)‖ * b ^ 2) * (∑ k, |θ₁ k - θ₀ k|) ^ 2 ∧
    ‖predictor G (lam L θ₁) (lam LS θ₁) - predictor G (lam L θ₀) (lam LS θ₀)‖ ≤
      (b + ‖contribution G (lam LS θ₀)‖ * b) * ∑ k, |θ₁ k - θ₀ k| := by
  have g₀ := geOne_relCov G h₀
  have g₁ := geOne_relCov G h₁
  have hC := norm_contribution_sub_le G hLS θ₀ θ₁
  have hV := norm_relCov_sub_le G hL θ₀ θ₁
  set g := ∑ k, |θ₁ k - θ₀ k| with hg
  have hg0 : 0 ≤ g := Finset.sum_nonneg (fun k _ ↦ abs_nonneg _)
  have hbg : 0 ≤ b * g := mul_nonneg hb hg0
  refine ⟨?_, ?_⟩
  · rw [sum_smul_dH]
    refine (blup_second_order_norm g₀ g₁).trans ?_
    calc ‖contribution G (lam LS θ₁) - contribution G (lam LS θ₀)‖ *
          ‖relativeCovariance G (lam L θ₁) - relativeCovariance G (lam L θ₀)‖ +
        ‖contribution G (lam LS θ₀)‖ *
          ‖relativeCovariance G (lam L θ₁) - relativeCovariance G (lam L θ₀)‖ ^ 2
        ≤ (b * g) * (b * g) + ‖contribution G (lam LS θ₀)‖ * (b * g) ^ 2 := by
          gcongr
      _ = (b * b + ‖contribution G (lam LS θ₀)‖ * b ^ 2) * g ^ 2 := by ring
  · refine (blup_sub_norm g₀ g₁).trans ?_
    calc ‖contribution G (lam LS θ₁) - contribution G (lam LS θ₀)‖ +
          ‖contribution G (lam LS θ₀)‖ *
            ‖relativeCovariance G (lam L θ₁) - relativeCovariance G (lam L θ₀)‖
        ≤ b * g + ‖contribution G (lam LS θ₀)‖ * (b * g) := by gcongr
      _ = (b + ‖contribution G (lam LS θ₀)‖ * b) * g := by ring

/-! ### Annihilation by the residual projection: condition (V2) -/

theorem contribution_mul_residual (G : Matrix ι κ ℝ) {Λ : Matrix κ κ ℝ} (hΛ : Λᵀ = Λ) :
    contribution G Λ * residualMatrix G = 0 := by
  have h := congrArg Matrix.transpose (residual_covariance_annihilates G Λ)
  rwa [Matrix.transpose_mul, residual_matrix_symmetric, Matrix.transpose_zero,
    ← contribution, contribution_transpose G hΛ] at h

theorem residual_mul_contribution (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ) :
    residualMatrix G * contribution G Λ = 0 :=
  residual_covariance_annihilates G Λ

theorem relCov_mul_residual (G : Matrix ι κ ℝ) {Λ : Matrix κ κ ℝ} (hΛ : Λᵀ = Λ) :
    relativeCovariance G Λ * residualMatrix G = residualMatrix G := by
  rw [relativeCovariance, Matrix.add_mul, Matrix.one_mul, contribution_mul_residual G hΛ,
    add_zero]

theorem residual_mul_relCov (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ) :
    residualMatrix G * relativeCovariance G Λ = residualMatrix G := by
  rw [relativeCovariance, Matrix.mul_add, Matrix.mul_one, residual_mul_contribution, add_zero]

/-- `H_S V P = C_S P = 0`: the columns of `V H_Sᵀ = C_S` lie in `col(G)`. -/
theorem predictor_relCov_residual (G : Matrix ι κ ℝ) {Λ ΛS : Matrix κ κ ℝ}
    (hΛ : Λ.PosSemidef) (hΛS : ΛSᵀ = ΛS) :
    predictor G Λ ΛS * relativeCovariance G Λ * residualMatrix G = 0 := by
  rw [predictor, Matrix.mul_assoc (contribution G ΛS), geOne_inv_mul (geOne_relCov G hΛ),
    Matrix.mul_one, contribution_mul_residual G hΛS]

/-- `∂_k H_S V P = 0`: the columns of `V (∂_k H_S)ᵀ = ∂_k C_S − ∂_k V V⁻¹ C_S` lie in
`col(G)`. -/
theorem dH_relCov_residual (G : Matrix ι κ ℝ) {L LS : Fin K → Matrix κ κ ℝ}
    (hLT : ∀ k, (L k)ᵀ = L k) (hLST : ∀ k, (LS k)ᵀ = LS k) {θ : Fin K → ℝ}
    (hθ : (lam L θ).PosSemidef) (k : Fin K) :
    dH G L LS θ k * relativeCovariance G (lam L θ) * residualMatrix G = 0 := by
  have hinv := geOne_inv_mul (geOne_relCov G hθ)
  rw [dH, Matrix.sub_mul, Matrix.sub_mul]
  have e1 : contribution G (LS k) * (relativeCovariance G (lam L θ))⁻¹ *
      relativeCovariance G (lam L θ) * residualMatrix G = 0 := by
    rw [Matrix.mul_assoc (contribution G (LS k)), hinv, Matrix.mul_one,
      contribution_mul_residual G (hLST k)]
  have e2 : contribution G (lam LS θ) * (relativeCovariance G (lam L θ))⁻¹ * dV G L k *
      (relativeCovariance G (lam L θ))⁻¹ * relativeCovariance G (lam L θ) *
      residualMatrix G = 0 := by
    have : contribution G (lam LS θ) * (relativeCovariance G (lam L θ))⁻¹ * dV G L k *
        (relativeCovariance G (lam L θ))⁻¹ * relativeCovariance G (lam L θ) *
        residualMatrix G = contribution G (lam LS θ) * (relativeCovariance G (lam L θ))⁻¹ *
        (dV G L k * residualMatrix G) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (relativeCovariance G (lam L θ))⁻¹ (relativeCovariance G (lam L θ)),
        hinv, Matrix.one_mul]
    rw [this, dV, contribution_mul_residual G (hLT k), Matrix.mul_zero]
  rw [e1, e2, sub_zero]

/-! ### The whitening expansion -/

theorem sum_smul_dW (G : Matrix ι κ ℝ) (L : Fin K → Matrix κ κ ℝ) (θ₀ θ₁ : Fin K → ℝ) :
    ∑ k, (θ₁ k - θ₀ k) • dW G L θ₀ k =
      dInvSqrt (relativeCovariance G (lam L θ₀))
        (relativeCovariance G (lam L θ₁) - relativeCovariance G (lam L θ₀)) := by
  rw [relCov_lam_sub, map_sum]
  simp only [map_smul, dW]

/-- The whitening remainder `σ̂⁻¹W₁ − σ⁻¹W₀ − (σ̂−σ)(−σ⁻²W₀) − Σ_k (θ̂_k−θ_k) σ⁻¹ ∂_kW`. -/
noncomputable def whiteningRemainder (G : Matrix ι κ ℝ) (L : Fin K → Matrix κ κ ℝ)
    (σ σh : ℝ) (θ₀ θ₁ : Fin K → ℝ) : Matrix ι ι ℝ :=
  σh⁻¹ • LMMWhitening.whitening G (lam L θ₁) - σ⁻¹ • LMMWhitening.whitening G (lam L θ₀) -
    ((σh - σ) • (-(σ ^ 2)⁻¹ • LMMWhitening.whitening G (lam L θ₀)) +
      ∑ k, (θ₁ k - θ₀ k) • (σ⁻¹ • dW G L θ₀ k))

theorem whiteningRemainder_eq (G : Matrix ι κ ℝ) (L : Fin K → Matrix κ κ ℝ) (σ σh : ℝ)
    (hσ : σ ≠ 0) (hσh : σh ≠ 0) (θ₀ θ₁ : Fin K → ℝ) :
    whiteningRemainder G L σ σh θ₀ θ₁ =
      ((σh - σ) ^ 2 / (σ ^ 2 * σh)) • LMMWhitening.whitening G (lam L θ₀) +
      (σh⁻¹ - σ⁻¹) • (LMMWhitening.whitening G (lam L θ₁) -
        LMMWhitening.whitening G (lam L θ₀)) +
      σ⁻¹ • (LMMWhitening.whitening G (lam L θ₁) - LMMWhitening.whitening G (lam L θ₀) -
        dInvSqrt (relativeCovariance G (lam L θ₀))
          (relativeCovariance G (lam L θ₁) - relativeCovariance G (lam L θ₀))) := by
  rw [whiteningRemainder, ← sum_smul_dW]
  set W₀ := LMMWhitening.whitening G (lam L θ₀)
  set W₁ := LMMWhitening.whitening G (lam L θ₁)
  set T := ∑ k, (θ₁ k - θ₀ k) • dW G L θ₀ k
  have hT : ∑ k, (θ₁ k - θ₀ k) • (σ⁻¹ • dW G L θ₀ k) = σ⁻¹ • T := by
    simp only [T, Finset.smul_sum, smul_smul, mul_comm]
  rw [hT]
  have hc : (σh - σ) ^ 2 / (σ ^ 2 * σh) = σh⁻¹ - σ⁻¹ + (σh - σ) * (σ ^ 2)⁻¹ := by
    field_simp
    ring
  rw [hc]
  simp only [smul_sub, add_smul, sub_smul, smul_smul]
  module

/-- **Whitening expansion, good event**: for `σ̂ ≥ σ/2` the remainder is
`O((σ̂−σ)² + ‖θ̂−θ‖₁²)` in operator norm. -/
theorem whiteningRemainder_norm_le (G : Matrix ι κ ℝ) {L : Fin K → Matrix κ κ ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hL : ∀ k, ‖contribution G (L k)‖ ≤ b)
    {θ₀ θ₁ : Fin K → ℝ} (h₀ : (lam L θ₀).PosSemidef) (h₁ : (lam L θ₁).PosSemidef)
    {σ σh : ℝ} (hσ : 0 < σ) (hσh : σ / 2 ≤ σh) :
    ‖whiteningRemainder G L σ σh θ₀ θ₁‖ ≤
      (2 / σ ^ 3 + b / (2 * σ ^ 2) + 3 * b ^ 2 / (8 * σ)) *
        ((σh - σ) ^ 2 + (∑ k, |θ₁ k - θ₀ k|) ^ 2) := by
  have hσh0 : 0 < σh := by linarith
  rw [whiteningRemainder_eq G L σ σh hσ.ne' hσh0.ne']
  set W₀ := LMMWhitening.whitening G (lam L θ₀)
  set W₁ := LMMWhitening.whitening G (lam L θ₁)
  set V₀ := relativeCovariance G (lam L θ₀)
  set V₁ := relativeCovariance G (lam L θ₁)
  set g := ∑ k, |θ₁ k - θ₀ k| with hg
  set a := σh - σ with ha
  have hg0 : 0 ≤ g := Finset.sum_nonneg (fun k _ ↦ abs_nonneg _)
  have hE : ‖V₁ - V₀‖ ≤ b * g := norm_relCov_sub_le G hL θ₀ θ₁
  obtain ⟨hexp, hlip⟩ := invSqrt_expansion (relCov_posSemidef G h₀) (relCov_posSemidef G h₁)
    (geOne_relCov G h₀) (geOne_relCov G h₁)
  have hW₀ : ‖W₀‖ ≤ 1 := invSqrt_norm (relCov_posSemidef G h₀) (geOne_relCov G h₀)
  have hlip' : ‖W₁ - W₀‖ ≤ b * g / 2 := by
    refine hlip.trans ?_
    linarith
  have hexp' : ‖W₁ - W₀ - dInvSqrt V₀ (V₁ - V₀)‖ ≤ 3 / 8 * (b * g) ^ 2 := by
    refine hexp.trans ?_
    gcongr
  have h1 : |a ^ 2 / (σ ^ 2 * σh)| ≤ 2 * a ^ 2 / σ ^ 3 := by
    rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    have : σ ^ 3 ≤ 2 * (σ ^ 2 * σh) := by nlinarith
    nlinarith [sq_nonneg a]
  have h2 : |σh⁻¹ - σ⁻¹| ≤ 2 * |a| / σ ^ 2 := by
    have e : σh⁻¹ - σ⁻¹ = -(a / (σ * σh)) := by
      rw [ha]
      field_simp
      ring
    rw [e, abs_neg, abs_div, abs_of_pos (by positivity : 0 < σ * σh),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : σ ^ 2 ≤ 2 * (σ * σh) := by nlinarith
    nlinarith [abs_nonneg a]
  have hag : |a| * g ≤ (a ^ 2 + g ^ 2) / 2 := by
    nlinarith [sq_nonneg (|a| - g), sq_abs a]
  calc ‖(a ^ 2 / (σ ^ 2 * σh)) • W₀ + (σh⁻¹ - σ⁻¹) • (W₁ - W₀) +
        σ⁻¹ • (W₁ - W₀ - dInvSqrt V₀ (V₁ - V₀))‖
      ≤ |a ^ 2 / (σ ^ 2 * σh)| * ‖W₀‖ + |σh⁻¹ - σ⁻¹| * ‖W₁ - W₀‖ +
          |σ⁻¹| * ‖W₁ - W₀ - dInvSqrt V₀ (V₁ - V₀)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (le_of_eq (norm_smul _ _)) (le_of_eq (norm_smul _ _))))
          (le_of_eq (norm_smul _ _)))
    _ ≤ (2 * a ^ 2 / σ ^ 3) * 1 + (2 * |a| / σ ^ 2) * (b * g / 2) +
          σ⁻¹ * (3 / 8 * (b * g) ^ 2) := by
        rw [abs_inv, abs_of_pos hσ]
        gcongr
    _ = 2 / σ ^ 3 * a ^ 2 + b / σ ^ 2 * (|a| * g) + 3 * b ^ 2 / (8 * σ) * g ^ 2 := by
        field_simp
    _ ≤ 2 / σ ^ 3 * a ^ 2 + b / σ ^ 2 * ((a ^ 2 + g ^ 2) / 2) +
          3 * b ^ 2 / (8 * σ) * g ^ 2 := by gcongr
    _ ≤ (2 / σ ^ 3 + b / (2 * σ ^ 2) + 3 * b ^ 2 / (8 * σ)) * (a ^ 2 + g ^ 2) := by
        have h3 : 0 ≤ 2 / σ ^ 3 * g ^ 2 := by positivity
        have h4 : 0 ≤ 3 * b ^ 2 / (8 * σ) * a ^ 2 := by positivity
        have e : b / σ ^ 2 * ((a ^ 2 + g ^ 2) / 2) = b / (2 * σ ^ 2) * (a ^ 2 + g ^ 2) := by
          field_simp
        rw [e]
        nlinarith

/-- **Whitening expansion, crude bound** valid for every `σ̂`. -/
theorem whiteningRemainder_norm_crude (G : Matrix ι κ ℝ) {L : Fin K → Matrix κ κ ℝ}
    (hLT : ∀ k, (L k)ᵀ = L k) {b : ℝ} (hL : ∀ k, ‖contribution G (L k)‖ ≤ b)
    {θ₀ θ₁ : Fin K → ℝ} (h₀ : (lam L θ₀).PosSemidef) (h₁ : (lam L θ₁).PosSemidef)
    {σ σh : ℝ} (hσ : 0 < σ) :
    ‖whiteningRemainder G L σ σh θ₀ θ₁‖ ≤
      |σh⁻¹| + σ⁻¹ + |σh - σ| / σ ^ 2 + b / (2 * σ) * ∑ k, |θ₁ k - θ₀ k| := by
  have hW₀ : ‖LMMWhitening.whitening G (lam L θ₀)‖ ≤ 1 :=
    invSqrt_norm (relCov_posSemidef G h₀) (geOne_relCov G h₀)
  have hW₁ : ‖LMMWhitening.whitening G (lam L θ₁)‖ ≤ 1 :=
    invSqrt_norm (relCov_posSemidef G h₁) (geOne_relCov G h₁)
  have hdW : ∀ k, ‖dW G L θ₀ k‖ ≤ b / 2 := norm_dW_le G hLT hL h₀
  rw [whiteningRemainder]
  have hsum : ‖∑ k, (θ₁ k - θ₀ k) • (σ⁻¹ • dW G L θ₀ k)‖ ≤
      b / (2 * σ) * ∑ k, |θ₁ k - θ₀ k| := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ ↦ ?_)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hσ]
    calc |θ₁ k - θ₀ k| * (σ⁻¹ * ‖dW G L θ₀ k‖) ≤ |θ₁ k - θ₀ k| * (σ⁻¹ * (b / 2)) := by
          gcongr
          exact hdW k
      _ = b / (2 * σ) * |θ₁ k - θ₀ k| := by
          field_simp
  have hM0 : ‖(σh - σ) • (-(σ ^ 2)⁻¹ • LMMWhitening.whitening G (lam L θ₀))‖ ≤
      |σh - σ| / σ ^ 2 := by
    rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
      abs_of_pos (by positivity : (0:ℝ) < σ ^ 2)]
    calc |σh - σ| * ((σ ^ 2)⁻¹ * ‖LMMWhitening.whitening G (lam L θ₀)‖)
        ≤ |σh - σ| * ((σ ^ 2)⁻¹ * 1) := by gcongr
      _ = |σh - σ| / σ ^ 2 := by field_simp
  have hA : ‖σh⁻¹ • LMMWhitening.whitening G (lam L θ₁)‖ ≤ |σh⁻¹| := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |σh⁻¹| * ‖LMMWhitening.whitening G (lam L θ₁)‖ ≤ |σh⁻¹| * 1 := by gcongr
      _ = |σh⁻¹| := mul_one _
  have hB : ‖σ⁻¹ • LMMWhitening.whitening G (lam L θ₀)‖ ≤ σ⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hσ]
    calc σ⁻¹ * ‖LMMWhitening.whitening G (lam L θ₀)‖ ≤ σ⁻¹ * 1 := by gcongr
      _ = σ⁻¹ := mul_one _
  refine (norm_sub_le _ _).trans ?_
  refine le_trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hA hB))
    ((norm_add_le _ _).trans (add_le_add hM0 hsum))) (le_of_eq ?_)
  ring

end MLREMLGeneralFamily
end ResidualProcesses
