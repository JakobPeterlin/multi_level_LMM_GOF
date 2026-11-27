import ResidualProcesses.MLREMLGeneralReplacement

/-! # General multi-level ML/REML under condition (B)

Proposition `prop:ml-reml`(b), and the `λ = ∞`, `O_S` case of part (a), for the linear
covariance family. Condition (B) ("finite-dimensional BLUP map") is: deterministic
matrices `A_{n,1}, …, A_{n,K_H}` with `col(V_n A_{n,k}ᵀ) ⊂ col(Z_n)` (written
`P V A_kᵀ = 0`), operator norms bounded by `a` and maximal row `ℓ₁`-norms bounded by `a₁`,
and coefficient functions `φ_{n,k}` with `H_S(θ') = Σ_k φ_{n,k}(θ') A_{n,k}`; it is used at
`θ' = θ` and `θ' = θ̂` (both in `Θ₊`), together with the bound `|φ_{n,k}(θ̂)| ≤ φ̄`.

* `blup_V123`: (V1)–(V3) for `O_S` with `u_k = A_k e`, `γ_k = φ_k(θ̂) − φ_k(θ)` and the exact
  remainder `r = −Σ_k γ_k A_k X d`.
* `blup_V1'V2'`: the exact affine representation (V1′) with `κ = 1/4`,
  `ζ = (d, (γ_k)_k, (φ_k(θ̂) d)_k)` and rows `w_i = (x_i, ((A_k e)_i)_k, (−(A_k X)_{i·})_k)`,
  using the Gaussian maximum bound `max_{i,k}|(A_k e)_i| = O_p(n^{1/4})`, and (V2′).
* `blup_E3_smooth`, `blup_E3_indicator` (under (D_{1/4})), `blup_E4_smooth`,
  `blup_E4_indicator`: (E3), (E4) for `O_S`.
* `whitened_E4_smooth_of_expansion`, `whitened_E4_indicator_of_expansion`: for `F`, (E4)
  whenever the whitening expansion holds with the conditions of
  `covariance-replacement`(b).
* `projected_E3_indicator_of_B`, `projected_E4_indicator_of_B`: part (a) for `λ = ∞` and
  `O_S`: under (B) with Lipschitz coefficients, `√n(θ̂ − θ) = O_p(1)` and (D_{1/4}).
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ResidualProcesses
namespace MLREMLGeneralBLUP

open StochasticBounds RandomLMMKernels MLREMLGeneralMatrix MLREMLGeneralFamily
open MLREMLGeneralProbability MLREMLGeneralConditions MLREMLGeneralReplacement
open LMMOracle GeneralProjection

variable {Ω I : Type*} [MeasurableSpace Ω]

/-! ### Helpers -/

theorem sum_smul_mulVec {n K : ℕ} (c : Fin K → ℝ) (A : Fin K → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : (∑ k, c k • A k) *ᵥ x = ∑ k, c k • (A k *ᵥ x) := by
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]

/-- `A V P = 0` from `P V Aᵀ = 0` (symmetric `P`, `V`). -/
theorem A_relCov_residual {n J : ℕ} (G : Matrix (Fin n) (Fin J) ℝ) {Λ : Matrix (Fin J) (Fin J) ℝ}
    (hΛ : Λᵀ = Λ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : residualMatrix G * relativeCovariance G Λ * Aᵀ = 0) :
    A * relativeCovariance G Λ * residualMatrix G = 0 := by
  have h := congrArg Matrix.transpose hA
  rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    residual_matrix_symmetric, relCov_transpose G hΛ, Matrix.transpose_zero,
    ← Matrix.mul_assoc] at h

/-- Entries of `A X` are bounded by the row `ℓ₁`-norm of `A` times the entry bound of `X`. -/
theorem abs_mul_apply_le {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a₁ : ℝ)
    (hA : ∀ i, ∑ l, |A i l| ≤ a₁) (X : Matrix (Fin n) (Fin p) ℝ) (CX : ℝ)
    (hX : ∀ i j, |X i j| ≤ CX) (i : Fin n) (j : Fin p) : |(A * X) i j| ≤ a₁ * |CX| := by
  rw [Matrix.mul_apply]
  calc |∑ l, A i l * X l j| ≤ ∑ l, |A i l * X l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, |A i l| * |CX| := by
        refine Finset.sum_le_sum (fun l _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((hX l j).trans (le_abs_self _)) (abs_nonneg _)
    _ = (∑ l, |A i l|) * |CX| := by rw [Finset.sum_mul]
    _ ≤ a₁ * |CX| := mul_le_mul_of_nonneg_right (hA i) (abs_nonneg _)

/-- The stacked independence for directions of the form `A_k e`: the data
`(y^{O_S}, (A_k e)_k)` are independent of the projected marks `P S ξ` when
`H_S(θ) V P = 0` and `A_k V P = 0`. -/
theorem stacked_indep (P : Measure Ω) [IsProbabilityMeasure P] {n J KH p : ℕ}
    (G : Matrix (Fin n) (Fin J) ℝ) (Λ ΛS : Matrix (Fin J) (Fin J) ℝ)
    (hΛ : Λ.PosSemidef) (hΛS : ΛSᵀ = ΛS) (X : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ)
    (σ : ℝ) (ξ : Ω → Fin n → ℝ) (hξm : Measurable ξ) (hξ : P.map ξ = standardNormalLaw (Fin n))
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S * Sᵀ = relativeCovariance G Λ)
    (A : Fin KH → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ k, A k * relativeCovariance G Λ * residualMatrix G = 0) :
    IndepFun (fun ω ↦ (X *ᵥ β + predictor G Λ ΛS *ᵥ (σ • (S *ᵥ ξ ω)),
        fun k ↦ A k *ᵥ (σ • (S *ᵥ ξ ω))))
      (fun ω ↦ (residualMatrix G * S) *ᵥ ξ ω) P := by
  set Γ := residualMatrix G * S with hΓ
  have hΓT : Γᵀ = Sᵀ * residualMatrix G := by
    rw [hΓ, Matrix.transpose_mul, residual_matrix_symmetric]
  let Ast : Matrix (Fin n ⊕ (Fin KH × Fin n)) (Fin n) ℝ :=
    Matrix.fromRows (predictor G Λ ΛS * S)
      (Matrix.of (fun (ki : Fin KH × Fin n) (j : Fin n) ↦ (A ki.1 * S) ki.2 j))
  have hAB : Ast * Γᵀ = 0 := by
    have h1 : predictor G Λ ΛS * S * Γᵀ = 0 := by
      rw [hΓT, Matrix.mul_assoc, ← Matrix.mul_assoc S, hS, ← Matrix.mul_assoc]
      exact predictor_relCov_residual G hΛ hΛS
    have h2 : ∀ k, A k * S * Γᵀ = 0 := by
      intro k
      rw [hΓT, Matrix.mul_assoc, ← Matrix.mul_assoc S, hS, ← Matrix.mul_assoc]
      exact hA k
    simp only [Ast]
    rw [Matrix.fromRows_mul, h1, stack_mul (fun k ↦ A k * S) Γᵀ]
    have h3 : (Matrix.of (fun (ki : Fin KH × Fin n) (j : Fin n) ↦ (A ki.1 * S * Γᵀ) ki.2 j)) =
        0 := by
      ext ki j
      rw [Matrix.of_apply, h2, Matrix.zero_apply, Matrix.zero_apply]
    rw [h3, Matrix.fromRows_zero]
  have hP := linear_images_indep P ξ hξm hξ Ast Γ hAB
  let φ : (Fin n ⊕ (Fin KH × Fin n) → ℝ) → (Fin n → ℝ) × (Fin KH → Fin n → ℝ) :=
    fun c ↦ (X *ᵥ β + σ • (fun i ↦ c (Sum.inl i)), fun k i ↦ σ * c (Sum.inr (k, i)))
  have hφ : Measurable φ := by
    apply Measurable.prodMk
    · exact measurable_const.add
        ((Measurable.of_eval (fun i ↦ measurable_pi_apply (Sum.inl i))).const_smul σ)
    · exact Measurable.of_eval (fun k ↦ Measurable.of_eval (fun i ↦
        measurable_const.mul (measurable_pi_apply (Sum.inr (k, i)))))
  have hcomp := hP.comp hφ measurable_id
  have heq : (φ ∘ fun ω ↦ Ast *ᵥ ξ ω) = fun ω ↦ (X *ᵥ β + predictor G Λ ΛS *ᵥ (σ • (S *ᵥ ξ ω)),
      fun k ↦ A k *ᵥ (σ • (S *ᵥ ξ ω))) := by
    funext ω
    simp only [Function.comp, φ, Ast, Matrix.fromRows_mulVec, Sum.elim_inl, Sum.elim_inr]
    refine Prod.ext ?_ ?_
    · simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    · funext k i
      show σ * ((Matrix.of (fun (ki : Fin KH × Fin n) (j : Fin n) ↦
        (A ki.1 * S) ki.2 j)) *ᵥ ξ ω) (k, i) = (A k *ᵥ (σ • (S *ᵥ ξ ω))) i
      rw [stack_mulVec (fun k ↦ A k * S) (ξ ω) k i]
      simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul]
  rw [heq, Function.id_comp] at hcomp
  exact hcomp

/-! ### (V1)–(V3) under (B) -/

/-- **(V1)–(V3) for `O_S` under (B)** (Proposition `prop:ml-reml`(b)): the exact expansion
`ŷ^{O_S} − y^{O_S} = (I − H_S(θ)) X d + Σ_k γ_k A_k e − (Σ_k γ_k A_k) X d`,
`γ_k = φ_k(θ̂) − φ_k(θ)`. No rate for `θ̂` itself is used. -/
theorem blup_V123
    (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (J : ℕ → ℕ) (K p KH : ℕ)
    (G : (m : ℕ) → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (L LS : (m : ℕ) → Fin K → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (hLT : ∀ m k, (L m k)ᵀ = L m k) (hLST : ∀ m k, (LS m k)ᵀ = LS m k)
    (b : ℝ) (hb : 0 ≤ b)
    (hLb : ∀ m k, ‖contribution (G m) (L m k)‖ ≤ b)
    (hLSb : ∀ m k, ‖contribution (G m) (LS m k)‖ ≤ b)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (θ : Fin K → ℝ) (hθ : ∀ m, (lam (L m) θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (G m) (lam (L m) θ))
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (θhat : (m : ℕ) → Ω → Fin K → ℝ)
    -- condition (B)
    (A : (m : ℕ) → Fin KH → Matrix (Fin (N m)) (Fin (N m)) ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hAop : ∀ m k, ‖A m k‖ ≤ a)
    (hAcol : ∀ m k,
      residualMatrix (G m) * relativeCovariance (G m) (lam (L m) θ) * (A m k)ᵀ = 0)
    (φ : (m : ℕ) → Fin KH → (Fin K → ℝ) → ℝ)
    (hrep0 : ∀ m, predictor (G m) (lam (L m) θ) (lam (LS m) θ) = ∑ k, φ m k θ • A m k)
    (hrep1 : ∀ m ω, predictor (G m) (lam (L m) (θhat m ω)) (lam (LS m) (θhat m ω)) =
      ∑ k, φ m k (θhat m ω) • A m k)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hφr : Bounded (fun _ ↦ P)
      (fun m ω ↦ Real.sqrt (N m : ℝ) • (fun k ↦ φ m k (θhat m ω) - φ m k θ))) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let y := fun m ω ↦ X m *ᵥ β + e m ω
    let d := fun m ω ↦ βhat m ω - β
    let yO := fun m ω ↦ X m *ᵥ β + predictor (G m) (lam (L m) θ) (lam (LS m) θ) *ᵥ e m ω
    let yhatO := fun m ω ↦ X m *ᵥ βhat m ω +
      predictor (G m) (lam (L m) (θhat m ω)) (lam (LS m) (θhat m ω)) *ᵥ
        (y m ω - X m *ᵥ βhat m ω)
    let ebar := fun m ω ↦ σ⁻¹ • (residualMatrix (G m) *ᵥ (e m ω - X m *ᵥ d m ω))
    ∃ (M : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CM : ℝ)
      (γ : (m : ℕ) → Ω → Fin KH → ℝ) (u : (m : ℕ) → Ω → Fin KH → Fin (N m) → ℝ)
      (r : (m : ℕ) → Ω → Fin (N m) → ℝ)
      (Γ : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
      (BX : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CB : ℝ),
      -- (V1)
      (∀ m ω, yhatO m ω = yO m ω + M m *ᵥ d m ω + ∑ k, γ m ω k • u m ω k + r m ω) ∧
      (∀ m ω k, γ m ω k = φ m k (θhat m ω) - φ m k θ) ∧ (∀ m ω k, u m ω k = A m k *ᵥ e m ω) ∧
      0 ≤ CM ∧
      (∀ m (v : Fin p → ℝ), ∑ i, ((M m *ᵥ v) i) ^ 2 ≤ CM ^ 2 * (N m : ℝ) * ∑ j, (v j) ^ 2) ∧
      Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • γ m ω) ∧
      Bounded (fun _ ↦ P) (fun m ω (k : Fin KH) ↦ (N m : ℝ)⁻¹ * ∑ i, (u m ω k i) ^ 2) ∧
      Small (fun _ ↦ P) (fun m ω ↦ Real.sqrt (∑ i, (r m ω i) ^ 2)) ∧
      -- (V2)
      (∀ m ω, ebar m ω = Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω) ∧
      (∀ m (x : Fin (N m) → ℝ), ((Γ m)ᵀ *ᵥ x) ⬝ᵥ ((Γ m)ᵀ *ᵥ x) ≤ x ⬝ᵥ x) ∧
      (∀ m, Measurable (yO m)) ∧ (∀ m, Measurable (u m)) ∧
      (∀ m, IndepFun (fun ω ↦ (yO m ω, u m ω)) (fun ω ↦ Γ m *ᵥ ξ m ω) P) ∧
      -- (V3)
      0 ≤ CB ∧
      (∀ m (v : Fin p → ℝ), ∑ i, ((BX m *ᵥ v) i) ^ 2 ≤ CB ^ 2 * (N m : ℝ) * ∑ j, (v j) ^ 2) := by
  intro e y d yO yhatO ebar
  obtain ⟨hΓ, hmarks, hy, -, hBX⟩ :=
    projected_marks P N J K p G L LS hLT hLST X CX hX β σ hσ θ hθ ξ hξm hξ S hS
  set cθ : ℝ := ∑ k, |θ k| with hcθ
  have hcθ0 : 0 ≤ cθ := Finset.sum_nonneg (fun k _ ↦ abs_nonneg _)
  set cbar : ℝ := b * cθ with hcbar
  have hcbar0 : 0 ≤ cbar := mul_nonneg hb hcθ0
  set vbar : ℝ := 1 + b * cθ with hvbar
  have hSn : ∀ m, ‖S m‖ ≤ Real.sqrt vbar := (relCov_norm_bounded G L b hLb θ S hS).2
  have hH0 : ∀ m, ‖predictor (G m) (lam (L m) θ) (lam (LS m) θ)‖ ≤ cbar := fun m ↦
    (norm_predictor_le (G m) (hθ m)).trans (norm_contribution_lam_le (G m) (hLSb m) θ)
  have he : ∀ m, Measurable (e m) := fun m ↦
    ((OrderingReplacementIndicator.mulVec_measurable (S m)).comp (hξm m)).const_smul σ
  refine ⟨fun m ↦ (1 - predictor (G m) (lam (L m) θ) (lam (LS m) θ)) * X m,
    (1 + cbar) * (|CX| * Real.sqrt p),
    fun m ω k ↦ φ m k (θhat m ω) - φ m k θ, fun m ω k ↦ A m k *ᵥ e m ω,
    fun m ω ↦ -((∑ k, (φ m k (θhat m ω) - φ m k θ) • A m k) *ᵥ (X m *ᵥ d m ω)),
    fun m ↦ residualMatrix (G m) * S m, fun m ↦ σ⁻¹ • (residualMatrix (G m) * X m),
    σ⁻¹ * (|CX| * Real.sqrt p), ?_, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, by positivity, ?_, hφr,
    ?_, ?_, fun m ω ↦ hmarks m ω (d m ω), hΓ, hy, ?_, ?_, by positivity, hBX⟩
  · /- The exact perturbation identity. -/
    intro m ω
    have hv : y m ω - X m *ᵥ βhat m ω = e m ω - X m *ᵥ d m ω := by
      simp only [y, d, Matrix.mulVec_sub]
      abel
    have hXb : X m *ᵥ βhat m ω = X m *ᵥ β + X m *ᵥ d m ω := by
      simp only [d, Matrix.mulVec_sub]
      abel
    show X m *ᵥ βhat m ω + predictor (G m) (lam (L m) (θhat m ω)) (lam (LS m) (θhat m ω)) *ᵥ
        (y m ω - X m *ᵥ βhat m ω) =
      X m *ᵥ β + predictor (G m) (lam (L m) θ) (lam (LS m) θ) *ᵥ e m ω +
        ((1 - predictor (G m) (lam (L m) θ) (lam (LS m) θ)) * X m) *ᵥ d m ω +
        ∑ k, (φ m k (θhat m ω) - φ m k θ) • (A m k *ᵥ e m ω) +
        -((∑ k, (φ m k (θhat m ω) - φ m k θ) • A m k) *ᵥ (X m *ᵥ d m ω))
    rw [hv, hXb, hrep1 m ω, hrep0 m]
    simp only [Matrix.mulVec_sub, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.one_mulVec,
      sum_smul_mulVec, sub_smul, Finset.sum_sub_distrib]
    abel
  · /- The bound on `M`. -/
    intro m v
    have hn : ‖1 - predictor (G m) (lam (L m) θ) (lam (LS m) θ)‖ ≤ 1 + cbar :=
      (norm_sub_le _ _).trans (add_le_add MLREMLGeneralFamily.norm_one_le (hH0 m))
    have := mat_design_sum_sq_le _ hn (X m) CX (hX m) v
    simpa only [mul_assoc] using this
  · /- `n^{-1/2} ‖A_k e‖ = O_p(1)`. -/
    have hξb := RandomInterceptVerification.inv_sum_sq_bounded P N hN ξ hξm hξ
    refine OrderingReplacementSmooth.bounded_of_norm_le _ _ _
      (OrderingReplacementSmooth.bounded_const_mul _ _ hξb (σ ^ 2 * (a * Real.sqrt vbar) ^ 2))
      (fun m ω ↦ ?_)
    have h0 : 0 ≤ (N m : ℝ)⁻¹ * ∑ i, (ξ m ω i) ^ 2 := by positivity
    rw [Real.norm_eq_abs (σ ^ 2 * (a * Real.sqrt vbar) ^ 2 * _), abs_of_nonneg (by positivity)]
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    have hk : ∑ i, ((A m k *ᵥ e m ω) i) ^ 2 ≤
        σ ^ 2 * (a * Real.sqrt vbar) ^ 2 * ∑ i, (ξ m ω i) ^ 2 := by
      have e1 : A m k *ᵥ e m ω = σ • ((A m k * S m) *ᵥ ξ m ω) := by
        simp only [e, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      have hnorm : ‖A m k * S m‖ ≤ a * Real.sqrt vbar :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (hAop m k) (hSn m) (norm_nonneg _) ha)
      rw [e1, RandomInterceptInstance.sum_sq_smul, mul_assoc]
      gcongr
      exact sum_sq_mulVec_le_of_norm_le _ hnorm _
    have hk0 : 0 ≤ (N m : ℝ)⁻¹ * ∑ i, ((A m k *ᵥ e m ω) i) ^ 2 := by positivity
    rw [Real.norm_of_nonneg hk0]
    calc (N m : ℝ)⁻¹ * ∑ i, ((A m k *ᵥ e m ω) i) ^ 2
        ≤ (N m : ℝ)⁻¹ * (σ ^ 2 * (a * Real.sqrt vbar) ^ 2 * ∑ i, (ξ m ω i) ^ 2) := by gcongr
      _ = σ ^ 2 * (a * Real.sqrt vbar) ^ 2 * ((N m : ℝ)⁻¹ * ∑ i, (ξ m ω i) ^ 2) := by ring
  · /- `‖r‖ = O_p(n^{-1/2})`. -/
    have hgb := bounded_sqrt_sum_abs P N (fun m ω k ↦ φ m k (θhat m ω) - φ m k θ) hφr
    set Y : ℕ → Ω → ℝ := fun m ω ↦
      a * (|CX| * p) * ((Real.sqrt (N m : ℝ) * ∑ k, |φ m k (θhat m ω) - φ m k θ|) *
          ‖Real.sqrt (N m : ℝ) • (βhat m ω - β)‖) with hY
    have hYb : Bounded (fun _ ↦ P) Y :=
      OrderingReplacementSmooth.bounded_const_mul _ _
        (OrderingReplacementSmooth.bounded_mul _ _ _ hgb
          (OrderingReplacementSmooth.bounded_norm _ _ hd)) _
    have hsn : Small (fun _ ↦ P) (fun m (_ : Ω) ↦ (Real.sqrt (N m : ℝ))⁻¹) :=
      OrderingReplacementSmooth.small_of_tendsto_zero _ _
        (OrderingReplacementSmooth.tendsto_inv_sqrt N hN)
    refine OrderingReplacementSmooth.small_of_norm_le_eventually _ _ _
      (small_mul_bounded _ _ _ hsn hYb) ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with m hmpos ω
    have hn : (0 : ℝ) < N m := by exact_mod_cast hmpos
    have hsq : 0 < Real.sqrt (N m : ℝ) := Real.sqrt_pos.mpr hn
    set g := ∑ k, |φ m k (θhat m ω) - φ m k θ| with hg
    have hg0 : 0 ≤ g := Finset.sum_nonneg (fun k _ ↦ abs_nonneg _)
    have hsumA : ‖∑ k, (φ m k (θhat m ω) - φ m k θ) • A m k‖ ≤ a * g :=
      norm_sum_smul_le (hAop m) _
    have hXd := design_l2_le (X m) CX (hX m) (d m ω)
    have hr : CovarianceReplacement.l2
        (-((∑ k, (φ m k (θhat m ω) - φ m k θ) • A m k) *ᵥ (X m *ᵥ d m ω))) ≤
        a * g * (|CX| * p * Real.sqrt (N m : ℝ) * ‖d m ω‖) := by
      rw [l2_neg]
      refine (l2_mulVec_le_opNorm _ _).trans ?_
      exact mul_le_mul hsumA hXd (CovarianceReplacement.l2_nonneg _) (by positivity)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), ← CovarianceReplacement.l2_eq_sqrt]
    have hd' : ‖Real.sqrt (N m : ℝ) • (βhat m ω - β)‖ = Real.sqrt (N m : ℝ) * ‖d m ω‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine hr.trans ?_
    rw [Real.norm_eq_abs]
    refine le_trans (le_of_eq ?_) (le_abs_self _)
    simp only [hY]
    rw [hd', ← hg]
    field_simp
  · /- Measurability of the directions. -/
    intro m
    exact Measurable.of_eval (fun k ↦ (OrderingReplacementIndicator.mulVec_measurable _).comp
      (he m))
  · /- (V2): independence. -/
    intro m
    exact stacked_indep P (G m) (lam (L m) θ) (lam (LS m) θ) (hθ m)
      (lam_transpose (LS m) (hLST m) θ) (X m) β σ (ξ m) (hξm m) (hξ m) (S m) (hS m) (A m)
      (fun k ↦ A_relCov_residual (G m) (lam_transpose (L m) (hLT m) θ) (A m k) (hAcol m k))

/-! ### (V1′)–(V2′) under (B) -/

/-- The exact affine form of one coordinate of the BLUP perturbation. -/
theorem affine_dot {n p KH : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (A : Fin KH → Matrix (Fin n) (Fin n) ℝ) (ev : Fin n → ℝ) (dv : Fin p → ℝ)
    (φh φ0 : Fin KH → ℝ) (i : Fin n) :
    (Sum.elim (fun j ↦ X i j) (Sum.elim (fun k ↦ (A k *ᵥ ev) i)
        (fun kj : Fin KH × Fin p ↦ -((A kj.1 * X) i kj.2))) ⬝ᵥ
      Sum.elim dv (Sum.elim (fun k ↦ φh k - φ0 k) (fun kj : Fin KH × Fin p ↦ φh kj.1 * dv kj.2))) =
    (X *ᵥ dv) i + ((∑ k, φh k • A k) *ᵥ ev) i - ((∑ k, φh k • A k) *ᵥ (X *ᵥ dv)) i -
      ((∑ k, φ0 k • A k) *ᵥ ev) i := by
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type,
    sum_smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ k, ∑ j, -((A k * X) i j) * (φh k * dv j) = -(φh k * (A k *ᵥ (X *ᵥ dv)) i) := by
    intro k
    rw [Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun j _ ↦ by ring)
  have h2 : ∑ k, (A k *ᵥ ev) i * (φh k - φ0 k) =
      ∑ k, φh k * (A k *ᵥ ev) i - ∑ k, φ0 k * (A k *ᵥ ev) i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun k _ ↦ by ring)
  have h3 : ∑ j, X i j * dv j = (X *ᵥ dv) i := rfl
  simp only [h1, Finset.sum_neg_distrib, h2, h3]
  ring

/-- **(V1′)–(V2′) for `O_S` under (B)** with `κ = 1/4` (Proposition `prop:ml-reml`(b)): the
exact affine representation `ŷ^{O_S} = y^{O_S} + W ζ`, `√n ζ = O_p(1)`,
`n^{-1/4} max_{i,j}|W_{ij}| = O_p(1)` (Gaussian maximum bound for the rows `(A_k e)_i`), and
the independence of `(y^{O_S}, W)` and the projected marks. -/
theorem blup_V1'V2'
    (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (J : ℕ → ℕ) (K p KH : ℕ)
    (G : (m : ℕ) → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (L LS : (m : ℕ) → Fin K → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (hLT : ∀ m k, (L m k)ᵀ = L m k) (hLST : ∀ m k, (LS m k)ᵀ = LS m k)
    (b : ℝ) (hLb : ∀ m k, ‖contribution (G m) (L m k)‖ ≤ b)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (θ : Fin K → ℝ) (hθ : ∀ m, (lam (L m) θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (G m) (lam (L m) θ))
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (θhat : (m : ℕ) → Ω → Fin K → ℝ)
    -- condition (B)
    (A : (m : ℕ) → Fin KH → Matrix (Fin (N m)) (Fin (N m)) ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hAop : ∀ m k, ‖A m k‖ ≤ a) (a₁ : ℝ) (ha₁ : 0 ≤ a₁)
    (hArow : ∀ m k i, ∑ j, |A m k i j| ≤ a₁)
    (hAcol : ∀ m k,
      residualMatrix (G m) * relativeCovariance (G m) (lam (L m) θ) * (A m k)ᵀ = 0)
    (φ : (m : ℕ) → Fin KH → (Fin K → ℝ) → ℝ) (φbar : ℝ)
    (hφb : ∀ m ω k, |φ m k (θhat m ω)| ≤ φbar)
    (hrep0 : ∀ m, predictor (G m) (lam (L m) θ) (lam (LS m) θ) = ∑ k, φ m k θ • A m k)
    (hrep1 : ∀ m ω, predictor (G m) (lam (L m) (θhat m ω)) (lam (LS m) (θhat m ω)) =
      ∑ k, φ m k (θhat m ω) • A m k)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hφr : Bounded (fun _ ↦ P)
      (fun m ω ↦ Real.sqrt (N m : ℝ) • (fun k ↦ φ m k (θhat m ω) - φ m k θ))) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let y := fun m ω ↦ X m *ᵥ β + e m ω
    let d := fun m ω ↦ βhat m ω - β
    let yO := fun m ω ↦ X m *ᵥ β + predictor (G m) (lam (L m) θ) (lam (LS m) θ) *ᵥ e m ω
    let yhatO := fun m ω ↦ X m *ᵥ βhat m ω +
      predictor (G m) (lam (L m) (θhat m ω)) (lam (LS m) (θhat m ω)) *ᵥ
        (y m ω - X m *ᵥ βhat m ω)
    let ζ : (m : ℕ) → Ω → Fin p ⊕ Fin KH ⊕ (Fin KH × Fin p) → ℝ := fun m ω ↦
      Sum.elim (d m ω) (Sum.elim (fun k ↦ φ m k (θhat m ω) - φ m k θ)
        (fun kj ↦ φ m kj.1 (θhat m ω) * d m ω kj.2))
    let Wr : (m : ℕ) → Ω → Fin (N m) → Fin p ⊕ Fin KH ⊕ (Fin KH × Fin p) → ℝ := fun m ω i ↦
      Sum.elim (fun j ↦ X m i j) (Sum.elim (fun k ↦ (A m k *ᵥ e m ω) i)
        (fun kj ↦ -((A m kj.1 * X m) i kj.2)))
    (∀ m ω, yhatO m ω = yO m ω + fun i ↦ Wr m ω i ⬝ᵥ ζ m ω) ∧
    Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • ζ m ω) ∧
    Bounded (fun _ ↦ P) (fun m ω ↦ ((N m : ℝ) ^ ((1:ℝ) / 4))⁻¹ * ‖Wr m ω‖) ∧
    (∀ m, Measurable (Wr m)) ∧
    (∀ m, IndepFun (fun ω ↦ (yO m ω, Wr m ω))
      (fun ω ↦ (residualMatrix (G m) * S m) *ᵥ ξ m ω) P) := by
  intro e y d yO yhatO ζ Wr
  set cθ : ℝ := ∑ k, |θ k| with hcθ
  set vbar : ℝ := 1 + b * cθ with hvbar
  have hSn : ∀ m, ‖S m‖ ≤ Real.sqrt vbar := (relCov_norm_bounded G L b hLb θ S hS).2
  have he : ∀ m, Measurable (e m) := fun m ↦
    ((OrderingReplacementIndicator.mulVec_measurable (S m)).comp (hξm m)).const_smul σ
  have hX' : ∀ m i j, |X m i j| ≤ |CX| := fun m i j ↦ (hX m i j).trans (le_abs_self _)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · /- The exact affine representation. -/
    intro m ω
    funext i
    have hv : y m ω - X m *ᵥ βhat m ω = e m ω - X m *ᵥ d m ω := by
      simp only [y, d, Matrix.mulVec_sub]
      abel
    have hXb : X m *ᵥ βhat m ω = X m *ᵥ β + X m *ᵥ d m ω := by
      simp only [d, Matrix.mulVec_sub]
      abel
    show (X m *ᵥ βhat m ω + predictor (G m) (lam (L m) (θhat m ω)) (lam (LS m) (θhat m ω)) *ᵥ
        (y m ω - X m *ᵥ βhat m ω)) i =
      (X m *ᵥ β + predictor (G m) (lam (L m) θ) (lam (LS m) θ) *ᵥ e m ω) i +
        Wr m ω i ⬝ᵥ ζ m ω
    have hdot := affine_dot (X m) (A m) (e m ω) (d m ω) (fun k ↦ φ m k (θhat m ω))
      (fun k ↦ φ m k θ) i
    have hW : Wr m ω i ⬝ᵥ ζ m ω = (X m *ᵥ d m ω) i +
        ((∑ k, φ m k (θhat m ω) • A m k) *ᵥ e m ω) i -
        ((∑ k, φ m k (θhat m ω) • A m k) *ᵥ (X m *ᵥ d m ω)) i -
        ((∑ k, φ m k θ • A m k) *ᵥ e m ω) i := hdot
    rw [hW, hv, hXb, hrep1 m ω, hrep0 m]
    simp only [Pi.add_apply, Matrix.mulVec_sub, Pi.sub_apply]
    ring
  · /- `√n ζ = O_p(1)`. -/
    have hB : Bounded (fun _ ↦ P) (fun m ω ↦ ‖Real.sqrt (N m : ℝ) • (βhat m ω - β)‖ +
        ‖Real.sqrt (N m : ℝ) • (fun k ↦ φ m k (θhat m ω) - φ m k θ)‖ +
        |φbar| * ‖Real.sqrt (N m : ℝ) • (βhat m ω - β)‖) :=
      bounded_add _ _ _ (bounded_add _ _ _ (OrderingReplacementSmooth.bounded_norm _ _ hd)
        (OrderingReplacementSmooth.bounded_norm _ _ hφr))
        (OrderingReplacementSmooth.bounded_const_mul _ _
          (OrderingReplacementSmooth.bounded_norm _ _ hd) _)
    refine OrderingReplacementSmooth.bounded_of_norm_le _ _ _ hB (fun m ω ↦ ?_)
    have h0 : 0 ≤ ‖Real.sqrt (N m : ℝ) • (βhat m ω - β)‖ +
        ‖Real.sqrt (N m : ℝ) • (fun k ↦ φ m k (θhat m ω) - φ m k θ)‖ +
        |φbar| * ‖Real.sqrt (N m : ℝ) • (βhat m ω - β)‖ := by positivity
    rw [Real.norm_of_nonneg h0, pi_norm_le_iff_of_nonneg h0]
    have hdj : ∀ j, ‖Real.sqrt (N m : ℝ) * d m ω j‖ ≤ ‖Real.sqrt (N m : ℝ) • (βhat m ω - β)‖ :=
      fun j ↦ norm_le_pi_norm (Real.sqrt (N m : ℝ) • (βhat m ω - β)) j
    have hγk : ∀ k, ‖Real.sqrt (N m : ℝ) * (φ m k (θhat m ω) - φ m k θ)‖ ≤
        ‖Real.sqrt (N m : ℝ) • (fun k ↦ φ m k (θhat m ω) - φ m k θ)‖ :=
      fun k ↦ norm_le_pi_norm (Real.sqrt (N m : ℝ) • (fun k ↦ φ m k (θhat m ω) - φ m k θ)) k
    have hn1 := norm_nonneg (Real.sqrt (N m : ℝ) • (βhat m ω - β))
    have hn2 := norm_nonneg (Real.sqrt (N m : ℝ) • (fun k ↦ φ m k (θhat m ω) - φ m k θ))
    have hn3 : 0 ≤ |φbar| * ‖Real.sqrt (N m : ℝ) • (βhat m ω - β)‖ := by positivity
    intro dd
    rcases dd with j | k | ⟨k, j⟩
    · simp only [ζ, Pi.smul_apply, Sum.elim_inl, smul_eq_mul]
      have := hdj j
      linarith
    · simp only [ζ, Pi.smul_apply, Sum.elim_inr, Sum.elim_inl, smul_eq_mul]
      have := hγk k
      linarith
    · simp only [ζ, Pi.smul_apply, Sum.elim_inr, smul_eq_mul]
      have h1 : ‖Real.sqrt (N m : ℝ) * (φ m k (θhat m ω) * d m ω j)‖ ≤
          |φbar| * ‖Real.sqrt (N m : ℝ) • (βhat m ω - β)‖ := by
        rw [show Real.sqrt (N m : ℝ) * (φ m k (θhat m ω) * d m ω j) =
          φ m k (θhat m ω) * (Real.sqrt (N m : ℝ) * d m ω j) by ring, norm_mul,
          Real.norm_eq_abs (φ m k (θhat m ω))]
        exact mul_le_mul ((hφb m ω k).trans (le_abs_self _)) (hdj j) (norm_nonneg _)
          (abs_nonneg _)
      linarith
  · /- `n^{-1/4} max |W_ij| = O_p(1)`. -/
    have hq : ∀ k, Bounded (fun _ ↦ P) (fun m ω ↦
        ((N m : ℝ) ^ ((1:ℝ) / 4))⁻¹ * ‖(A m k * S m) *ᵥ ξ m ω‖) :=
      fun k ↦ quarter_max_mulVec_bounded P N hN ξ hξm hξ (fun m ↦ A m k * S m)
        (a * Real.sqrt vbar + 1) (by positivity) (fun m ↦ (Matrix.l2_opNorm_mul _ _).trans
          ((mul_le_mul (hAop m k) (hSn m) (norm_nonneg _) ha).trans (le_add_of_nonneg_right
            zero_le_one)))
    have hsumq := OrderingReplacementSmooth.bounded_sum (fun _ ↦ P) Finset.univ _
      (fun k _ ↦ hq k)
    have hconst : Bounded (fun _ ↦ P) (fun m (_ : Ω) ↦
        ((N m : ℝ) ^ ((1:ℝ) / 4))⁻¹ * (|CX| + a₁ * |CX|)) := by
      apply small_bounded
      apply OrderingReplacementSmooth.small_of_tendsto_zero
      have := (OrderingReplacementSmooth.tendsto_inv_quarter N hN).mul_const (|CX| + a₁ * |CX|)
      rwa [zero_mul] at this
    refine OrderingReplacementSmooth.bounded_of_norm_le _ _ _
      (bounded_add _ _ _ hconst (OrderingReplacementSmooth.bounded_const_mul _ _ hsumq σ))
      (fun m ω ↦ ?_)
    have hq0 : 0 ≤ ((N m : ℝ) ^ ((1:ℝ) / 4))⁻¹ := by positivity
    have hWle : ‖Wr m ω‖ ≤ (|CX| + a₁ * |CX|) + σ * ∑ k, ‖(A m k * S m) *ᵥ ξ m ω‖ := by
      have hs0 : 0 ≤ ∑ k, ‖(A m k * S m) *ᵥ ξ m ω‖ :=
        Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)
      have hB0 : 0 ≤ (|CX| + a₁ * |CX|) + σ * ∑ k, ‖(A m k * S m) *ᵥ ξ m ω‖ := by positivity
      refine (pi_norm_le_iff_of_nonneg hB0).2 (fun i ↦
        (pi_norm_le_iff_of_nonneg hB0).2 (fun dd ↦ ?_))
      have hσs : 0 ≤ σ * ∑ k, ‖(A m k * S m) *ᵥ ξ m ω‖ := by positivity
      have haX : 0 ≤ a₁ * |CX| := by positivity
      have hCX0 : 0 ≤ |CX| := abs_nonneg _
      rcases dd with j | k | ⟨k, j⟩
      · simp only [Wr, Sum.elim_inl, Real.norm_eq_abs]
        linarith [hX' m i j]
      · simp only [Wr, Sum.elim_inr, Sum.elim_inl, Real.norm_eq_abs]
        have h1 : (A m k *ᵥ e m ω) i = σ * (((A m k * S m) *ᵥ ξ m ω) i) := by
          simp only [e, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul]
        have h2 : |((A m k * S m) *ᵥ ξ m ω) i| ≤ ∑ k', ‖(A m k' * S m) *ᵥ ξ m ω‖ := by
          rw [← Real.norm_eq_abs]
          exact (norm_le_pi_norm _ i).trans (Finset.single_le_sum
            (f := fun k' ↦ ‖(A m k' * S m) *ᵥ ξ m ω‖) (fun _ _ ↦ norm_nonneg _)
            (Finset.mem_univ k))
        rw [h1, abs_mul, abs_of_pos hσ]
        have := mul_le_mul_of_nonneg_left h2 hσ.le
        linarith
      · simp only [Wr, Sum.elim_inr, Real.norm_eq_abs, abs_neg]
        have := abs_mul_apply_le (A m k) a₁ (hArow m k) (X m) CX (hX m) i j
        linarith
    rw [Real.norm_of_nonneg (mul_nonneg hq0 (norm_nonneg _))]
    have hR0 : 0 ≤ ((N m : ℝ) ^ ((1:ℝ) / 4))⁻¹ * (|CX| + a₁ * |CX|) +
        σ * ∑ k, ((N m : ℝ) ^ ((1:ℝ) / 4))⁻¹ * ‖(A m k * S m) *ᵥ ξ m ω‖ := by positivity
    rw [Real.norm_of_nonneg hR0]
    calc ((N m : ℝ) ^ ((1:ℝ) / 4))⁻¹ * ‖Wr m ω‖
        ≤ ((N m : ℝ) ^ ((1:ℝ) / 4))⁻¹ *
            ((|CX| + a₁ * |CX|) + σ * ∑ k, ‖(A m k * S m) *ᵥ ξ m ω‖) :=
          mul_le_mul_of_nonneg_left hWle hq0
      _ = ((N m : ℝ) ^ ((1:ℝ) / 4))⁻¹ * (|CX| + a₁ * |CX|) +
            σ * ∑ k, ((N m : ℝ) ^ ((1:ℝ) / 4))⁻¹ * ‖(A m k * S m) *ᵥ ξ m ω‖ := by
          rw [mul_add]
          congr 1
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun k _ ↦ by ring)
  · /- Measurability. -/
    intro m
    refine Measurable.of_eval (fun i ↦ Measurable.of_eval (fun dd ↦ ?_))
    rcases dd with j | k | kj
    · exact measurable_const
    · exact (measurable_pi_apply i).comp ((OrderingReplacementIndicator.mulVec_measurable _).comp
        (he m))
    · exact measurable_const
  · /- (V2′). -/
    intro m
    have h := stacked_indep P (G m) (lam (L m) θ) (lam (LS m) θ) (hθ m)
      (lam_transpose (LS m) (hLST m) θ) (X m) β σ (ξ m) (hξm m) (hξ m) (S m) (hS m) (A m)
      (fun k ↦ A_relCov_residual (G m) (lam_transpose (L m) (hLT m) θ) (A m k) (hAcol m k))
    let Ψ : (Fin (N m) → ℝ) × (Fin KH → Fin (N m) → ℝ) →
        (Fin (N m) → ℝ) × (Fin (N m) → Fin p ⊕ Fin KH ⊕ (Fin KH × Fin p) → ℝ) :=
      fun q ↦ (q.1, fun i ↦ Sum.elim (fun j ↦ X m i j) (Sum.elim (fun k ↦ q.2 k i)
        (fun kj ↦ -((A m kj.1 * X m) i kj.2))))
    have hΨ : Measurable Ψ := by
      apply Measurable.prodMk measurable_fst
      refine Measurable.of_eval (fun i ↦ Measurable.of_eval (fun dd ↦ ?_))
      rcases dd with j | k | kj
      · exact measurable_const
      · exact (measurable_pi_apply i).comp ((measurable_pi_apply k).comp measurable_snd)
      · exact measurable_const
    have hcomp := h.comp hΨ measurable_id
    exact hcomp

/-! ### (E3) and (E4) for `O_S` under (B) -/

/-- **(E3) for every `O_S` process under (B), smooth weights** (`prop:ml-reml`(b), finite
`λ`). -/
theorem blup_E3_smooth
    (P : Measure Ω) [IsProbabilityMeasure P] (t : I → ℝ) (lw : ℝ) (hlw : 0 < lw)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (J : ℕ → ℕ) (K p KH : ℕ)
    (G : (m : ℕ) → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (L LS : (m : ℕ) → Fin K → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (hLT : ∀ m k, (L m k)ᵀ = L m k) (hLST : ∀ m k, (LS m k)ᵀ = LS m k)
    (b : ℝ) (hb : 0 ≤ b)
    (hLb : ∀ m k, ‖contribution (G m) (L m k)‖ ≤ b)
    (hLSb : ∀ m k, ‖contribution (G m) (LS m k)‖ ≤ b)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (θ : Fin K → ℝ) (hθ : ∀ m, (lam (L m) θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (G m) (lam (L m) θ))
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (θhat : (m : ℕ) → Ω → Fin K → ℝ)
    (A : (m : ℕ) → Fin KH → Matrix (Fin (N m)) (Fin (N m)) ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hAop : ∀ m k, ‖A m k‖ ≤ a)
    (hAcol : ∀ m k,
      residualMatrix (G m) * relativeCovariance (G m) (lam (L m) θ) * (A m k)ᵀ = 0)
    (φ : (m : ℕ) → Fin KH → (Fin K → ℝ) → ℝ)
    (hrep0 : ∀ m, predictor (G m) (lam (L m) θ) (lam (LS m) θ) = ∑ k, φ m k θ • A m k)
    (hrep1 : ∀ m ω, predictor (G m) (lam (L m) (θhat m ω)) (lam (LS m) (θhat m ω)) =
      ∑ k, φ m k (θhat m ω) • A m k)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hφr : Bounded (fun _ ↦ P)
      (fun m ω ↦ Real.sqrt (N m : ℝ) • (fun k ↦ φ m k (θhat m ω) - φ m k θ))) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let y := fun m ω ↦ X m *ᵥ β + e m ω
    let d := fun m ω ↦ βhat m ω - β
    let yO := fun m ω ↦ X m *ᵥ β + predictor (G m) (lam (L m) θ) (lam (LS m) θ) *ᵥ e m ω
    let yhatO := fun m ω ↦ X m *ᵥ βhat m ω +
      predictor (G m) (lam (L m) (θhat m ω)) (lam (LS m) (θhat m ω)) *ᵥ
        (y m ω - X m *ᵥ βhat m ω)
    let ebar := fun m ω ↦ σ⁻¹ • (residualMatrix (G m) *ᵥ (e m ω - X m *ᵥ d m ω))
    Small (fun _ ↦ P) (fun m ω ↦
      SmoothMatrices.path (QuinticSmoothing.weight lw hlw) t (yhatO m ω) (ebar m ω) -
      SmoothMatrices.path (QuinticSmoothing.weight lw hlw) t (yO m ω) (ebar m ω)) := by
  intro e y d yO yhatO ebar
  obtain ⟨M, CM, γ, u, r, Γ, BX, CB, hid, -, -, hCM, hM, hγ, hu2, hr, hebar, hΓ, hy, hu, hind,
    hCB, hBX⟩ := blup_V123 P N hN J K p KH G L LS hLT hLST b hb hLb hLSb X CX hX β σ hσ θ hθ
      ξ hξm hξ S hS βhat θhat A a ha hAop hAcol φ hrep0 hrep1 hd hφr
  have key := OrderingReplacementSmooth.ordering_replacement_smooth P t lw hlw N hN p KH ξ hξm
    hξ Γ hΓ yO hy u hu hind d γ r M CM hCM hM BX CB hCB hBX hd hγ hu2 hr
  have hfun : (fun m ω ↦
      SmoothMatrices.path (QuinticSmoothing.weight lw hlw) t (yhatO m ω) (ebar m ω) -
      SmoothMatrices.path (QuinticSmoothing.weight lw hlw) t (yO m ω) (ebar m ω)) =
      (fun m ω ↦ SmoothMatrices.path (QuinticSmoothing.weight lw hlw) t
        (yO m ω + M m *ᵥ d m ω + ∑ k, γ m ω k • u m ω k + r m ω)
        (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω) -
      SmoothMatrices.path (QuinticSmoothing.weight lw hlw) t (yO m ω)
        (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω)) := by
    funext m ω
    have h1 : yhatO m ω = yO m ω + M m *ᵥ d m ω + ∑ k, γ m ω k • u m ω k + r m ω := hid m ω
    have h2 : ebar m ω = Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω := hebar m ω
    rw [h1, h2]
  rw [hfun]
  exact key

/-- **(E3) for every `O_S` process under (B), indicator weights** (`prop:ml-reml`(b),
`λ = ∞`), under the band condition (D_{1/4}) for `y^{O_S}` (in probability). -/
theorem blup_E3_indicator
    (P : Measure Ω) [IsProbabilityMeasure P] (t : I → ℝ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (J : ℕ → ℕ) (K p KH : ℕ)
    (G : (m : ℕ) → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (L LS : (m : ℕ) → Fin K → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (hLT : ∀ m k, (L m k)ᵀ = L m k) (hLST : ∀ m k, (LS m k)ᵀ = LS m k)
    (b : ℝ) (hLb : ∀ m k, ‖contribution (G m) (L m k)‖ ≤ b)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (θ : Fin K → ℝ) (hθ : ∀ m, (lam (L m) θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (G m) (lam (L m) θ))
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (θhat : (m : ℕ) → Ω → Fin K → ℝ)
    (A : (m : ℕ) → Fin KH → Matrix (Fin (N m)) (Fin (N m)) ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hAop : ∀ m k, ‖A m k‖ ≤ a) (a₁ : ℝ) (ha₁ : 0 ≤ a₁)
    (hArow : ∀ m k i, ∑ j, |A m k i j| ≤ a₁)
    (hAcol : ∀ m k,
      residualMatrix (G m) * relativeCovariance (G m) (lam (L m) θ) * (A m k)ᵀ = 0)
    (φ : (m : ℕ) → Fin KH → (Fin K → ℝ) → ℝ) (φbar : ℝ)
    (hφb : ∀ m ω k, |φ m k (θhat m ω)| ≤ φbar)
    (hrep0 : ∀ m, predictor (G m) (lam (L m) θ) (lam (LS m) θ) = ∑ k, φ m k θ • A m k)
    (hrep1 : ∀ m ω, predictor (G m) (lam (L m) (θhat m ω)) (lam (LS m) (θhat m ω)) =
      ∑ k, φ m k (θhat m ω) • A m k)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hφr : Bounded (fun _ ↦ P)
      (fun m ω ↦ Real.sqrt (N m : ℝ) • (fun k ↦ φ m k (θhat m ω) - φ m k θ)))
    (hband : ∀ c' : ℝ, 0 < c' → ∃ C : ℝ, Tendsto (fun m ↦ P {ω | ∃ s : ℝ,
        C * (N m : ℝ) ^ ((3:ℝ)/4) <
          ((Finset.univ.filter (fun i ↦
            |(X m *ᵥ β + predictor (G m) (lam (L m) θ) (lam (LS m) θ) *ᵥ
              (σ • (S m *ᵥ ξ m ω))) i - s| ≤ c' * (N m : ℝ) ^ (-(1:ℝ)/4))).card : ℝ)})
        atTop (𝓝 0)) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let y := fun m ω ↦ X m *ᵥ β + e m ω
    let d := fun m ω ↦ βhat m ω - β
    let yO := fun m ω ↦ X m *ᵥ β + predictor (G m) (lam (L m) θ) (lam (LS m) θ) *ᵥ e m ω
    let yhatO := fun m ω ↦ X m *ᵥ βhat m ω +
      predictor (G m) (lam (L m) (θhat m ω)) (lam (LS m) (θhat m ω)) *ᵥ
        (y m ω - X m *ᵥ βhat m ω)
    let ebar := fun m ω ↦ σ⁻¹ • (residualMatrix (G m) *ᵥ (e m ω - X m *ᵥ d m ω))
    Small (fun _ ↦ P) (fun m ω ↦
      LMMGlobalOracle.oraclePath t (yhatO m ω) (ebar m ω) -
      LMMGlobalOracle.oraclePath t (yO m ω) (ebar m ω)) := by
  intro e y d yO yhatO ebar
  obtain ⟨hid, hζ, hWmax, hWm, hind⟩ := blup_V1'V2' P N hN J K p KH G L LS hLT hLST b hLb X CX hX
    β σ hσ θ hθ ξ hξm hξ S hS βhat θhat A a ha hAop a₁ ha₁ hArow hAcol φ φbar hφb hrep0 hrep1 hd
    hφr
  obtain ⟨hΓ, hmarks, hy, -, hBX⟩ :=
    projected_marks P N J K p G L LS hLT hLST X CX hX β σ hσ θ hθ ξ hξm hξ S hS
  have hband' : ∀ c' : ℝ, 0 < c' → ∃ C : ℝ, Tendsto (fun m ↦ P {ω | ∃ s : ℝ,
      C * (N m : ℝ) ^ ((1:ℝ)/2 + 1/4) <
        ((Finset.univ.filter (fun i ↦ |yO m ω i - s| ≤
          c' * (N m : ℝ) ^ ((1/4 : ℝ) - (1:ℝ)/2))).card : ℝ)}) atTop (𝓝 0) := by
    intro c' hc'
    obtain ⟨C, hC⟩ := hband c' hc'
    refine ⟨C, ?_⟩
    have e1 : (1:ℝ)/2 + 1/4 = (3:ℝ)/4 := by norm_num
    have e2 : (1/4 : ℝ) - (1:ℝ)/2 = -(1:ℝ)/4 := by norm_num
    rw [e1, e2]
    exact hC
  have key := OrderingReplacementAffine.ordering_replacement_indicator_affine P t N hN p (1/4 : ℝ)
    (by norm_num) (by norm_num) ξ hξm hξ (fun m ↦ residualMatrix (G m) * S m) hΓ yO hy _ hWm hind
    _ hζ hWmax hband' d hd (fun m ↦ σ⁻¹ • (residualMatrix (G m) * X m)) _ (by positivity) hBX
  have hfun : (fun m ω ↦ LMMGlobalOracle.oraclePath t (yhatO m ω) (ebar m ω) -
      LMMGlobalOracle.oraclePath t (yO m ω) (ebar m ω)) =
      (fun m ω ↦ LMMGlobalOracle.oraclePath t
        (yO m ω + fun i ↦ (fun (i : Fin (N m)) ↦
          (Sum.elim (fun j ↦ X m i j) (Sum.elim (fun k ↦ (A m k *ᵥ e m ω) i)
            (fun kj : Fin KH × Fin p ↦ -((A m kj.1 * X m) i kj.2))))) i ⬝ᵥ
          Sum.elim (d m ω) (Sum.elim (fun k ↦ φ m k (θhat m ω) - φ m k θ)
            (fun kj : Fin KH × Fin p ↦ φ m kj.1 (θhat m ω) * d m ω kj.2)))
        ((residualMatrix (G m) * S m) *ᵥ ξ m ω -
          (σ⁻¹ • (residualMatrix (G m) * X m)) *ᵥ d m ω) -
      LMMGlobalOracle.oraclePath t (yO m ω)
        ((residualMatrix (G m) * S m) *ᵥ ξ m ω -
          (σ⁻¹ • (residualMatrix (G m) * X m)) *ᵥ d m ω)) := by
    funext m ω
    rw [show yhatO m ω = _ from hid m ω, show ebar m ω = _ from hmarks m ω (d m ω)]
  rw [hfun]
  exact key

/-- **(E4) for every `O_S` process under (B), smooth weights** (`prop:ml-reml`(b)). -/
theorem blup_E4_smooth
    (P : Measure Ω) [IsProbabilityMeasure P] (t : I → ℝ) (lw : ℝ) (hlw : 0 < lw)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (J : ℕ → ℕ) (K p KH : ℕ)
    (G : (m : ℕ) → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (L LS : (m : ℕ) → Fin K → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (hLT : ∀ m k, (L m k)ᵀ = L m k) (hLST : ∀ m k, (LS m k)ᵀ = LS m k)
    (b : ℝ) (hb : 0 ≤ b)
    (hLb : ∀ m k, ‖contribution (G m) (L m k)‖ ≤ b)
    (hLSb : ∀ m k, ‖contribution (G m) (LS m k)‖ ≤ b)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (θ : Fin K → ℝ) (hθ : ∀ m, (lam (L m) θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (G m) (lam (L m) θ))
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (σhat : ℕ → Ω → ℝ) (θhat : (m : ℕ) → Ω → Fin K → ℝ)
    (A : (m : ℕ) → Fin KH → Matrix (Fin (N m)) (Fin (N m)) ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hAop : ∀ m k, ‖A m k‖ ≤ a)
    (hAcol : ∀ m k,
      residualMatrix (G m) * relativeCovariance (G m) (lam (L m) θ) * (A m k)ᵀ = 0)
    (φ : (m : ℕ) → Fin KH → (Fin K → ℝ) → ℝ)
    (hrep0 : ∀ m, predictor (G m) (lam (L m) θ) (lam (LS m) θ) = ∑ k, φ m k θ • A m k)
    (hrep1 : ∀ m ω, predictor (G m) (lam (L m) (θhat m ω)) (lam (LS m) (θhat m ω)) =
      ∑ k, φ m k (θhat m ω) • A m k)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hσr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * (σhat m ω - σ)))
    (hφr : Bounded (fun _ ↦ P)
      (fun m ω ↦ Real.sqrt (N m : ℝ) • (fun k ↦ φ m k (θhat m ω) - φ m k θ))) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let y := fun m ω ↦ X m *ᵥ β + e m ω
    let d := fun m ω ↦ βhat m ω - β
    let yhatO := fun m ω ↦ X m *ᵥ βhat m ω +
      predictor (G m) (lam (L m) (θhat m ω)) (lam (LS m) (θhat m ω)) *ᵥ
        (y m ω - X m *ᵥ βhat m ω)
    Small (fun _ ↦ P) (fun m ω ↦ SmoothMatrices.path (QuinticSmoothing.weight lw hlw) t
      (yhatO m ω) (((σhat m ω)⁻¹ • residualMatrix (G m) - σ⁻¹ • residualMatrix (G m)) *ᵥ
        (e m ω - X m *ᵥ d m ω))) := by
  intro e y d yhatO
  have hE3 := blup_E3_smooth P t lw hlw N hN J K p KH G L LS hLT hLST b hb hLb hLSb X CX hX β σ
    hσ θ hθ ξ hξm hξ S hS βhat θhat A a ha hAop hAcol φ hrep0 hrep1 hd hφr
  exact projected_E4_smooth_of_E3 P (QuinticSmoothing.weight lw hlw) t N hN J K p G L LS hLT hLST
    X CX hX β σ hσ θ hθ ξ hξm hξ S hS βhat σhat yhatO hd hσr hE3

/-- **(E4) for every `O_S` process under (B), indicator weights** (`prop:ml-reml`(b),
`λ = ∞`, under (D_{1/4})). -/
theorem blup_E4_indicator
    (P : Measure Ω) [IsProbabilityMeasure P] (t : I → ℝ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (J : ℕ → ℕ) (K p KH : ℕ)
    (G : (m : ℕ) → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (L LS : (m : ℕ) → Fin K → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (hLT : ∀ m k, (L m k)ᵀ = L m k) (hLST : ∀ m k, (LS m k)ᵀ = LS m k)
    (b : ℝ) (hLb : ∀ m k, ‖contribution (G m) (L m k)‖ ≤ b)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (θ : Fin K → ℝ) (hθ : ∀ m, (lam (L m) θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (G m) (lam (L m) θ))
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (σhat : ℕ → Ω → ℝ) (θhat : (m : ℕ) → Ω → Fin K → ℝ)
    (A : (m : ℕ) → Fin KH → Matrix (Fin (N m)) (Fin (N m)) ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hAop : ∀ m k, ‖A m k‖ ≤ a) (a₁ : ℝ) (ha₁ : 0 ≤ a₁)
    (hArow : ∀ m k i, ∑ j, |A m k i j| ≤ a₁)
    (hAcol : ∀ m k,
      residualMatrix (G m) * relativeCovariance (G m) (lam (L m) θ) * (A m k)ᵀ = 0)
    (φ : (m : ℕ) → Fin KH → (Fin K → ℝ) → ℝ) (φbar : ℝ)
    (hφb : ∀ m ω k, |φ m k (θhat m ω)| ≤ φbar)
    (hrep0 : ∀ m, predictor (G m) (lam (L m) θ) (lam (LS m) θ) = ∑ k, φ m k θ • A m k)
    (hrep1 : ∀ m ω, predictor (G m) (lam (L m) (θhat m ω)) (lam (LS m) (θhat m ω)) =
      ∑ k, φ m k (θhat m ω) • A m k)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hσr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * (σhat m ω - σ)))
    (hφr : Bounded (fun _ ↦ P)
      (fun m ω ↦ Real.sqrt (N m : ℝ) • (fun k ↦ φ m k (θhat m ω) - φ m k θ)))
    (hband : ∀ c' : ℝ, 0 < c' → ∃ C : ℝ, Tendsto (fun m ↦ P {ω | ∃ s : ℝ,
        C * (N m : ℝ) ^ ((3:ℝ)/4) <
          ((Finset.univ.filter (fun i ↦
            |(X m *ᵥ β + predictor (G m) (lam (L m) θ) (lam (LS m) θ) *ᵥ
              (σ • (S m *ᵥ ξ m ω))) i - s| ≤ c' * (N m : ℝ) ^ (-(1:ℝ)/4))).card : ℝ)})
        atTop (𝓝 0)) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let y := fun m ω ↦ X m *ᵥ β + e m ω
    let d := fun m ω ↦ βhat m ω - β
    let yhatO := fun m ω ↦ X m *ᵥ βhat m ω +
      predictor (G m) (lam (L m) (θhat m ω)) (lam (LS m) (θhat m ω)) *ᵥ
        (y m ω - X m *ᵥ βhat m ω)
    Small (fun _ ↦ P) (fun m ω ↦ LMMGlobalOracle.oraclePath t
      (yhatO m ω) (((σhat m ω)⁻¹ • residualMatrix (G m) - σ⁻¹ • residualMatrix (G m)) *ᵥ
        (e m ω - X m *ᵥ d m ω))) := by
  intro e y d yhatO
  have hE3 := blup_E3_indicator P t N hN J K p KH G L LS hLT hLST b hLb X CX hX β σ hσ θ hθ ξ hξm
    hξ S hS βhat θhat A a ha hAop a₁ ha₁ hArow hAcol φ φbar hφb hrep0 hrep1 hd hφr hband
  exact projected_E4_indicator_of_E3 P t N hN J K p G L LS hLT hLST X CX hX β σ hσ θ hθ ξ hξm hξ
    S hS βhat σhat yhatO hd hσr hE3

/-! ### The `F` process in part (b) -/

/-- **(E4) for `F`, smooth weights, from the whitening expansion** (`prop:ml-reml`(b)): whenever
`σ̂⁻¹ V(θ̂)^{-1/2} − σ⁻¹ V(θ)^{-1/2} = Σ_k γ'_k M'_k + R_n` with the conditions of
Theorem `covariance-replacement`(b). -/
theorem whitened_E4_smooth_of_expansion
    (P : Measure Ω) [IsProbabilityMeasure P]
    (w : SmoothWeights.Weight) (Lw : ℝ) (hLw : 0 ≤ Lw) (hw : ∀ x y, |w x - w y| ≤ Lw * |x - y|)
    (t : I → ℝ) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (J : ℕ → ℕ) (K p K' : ℕ)
    (G : (m : ℕ) → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (L : (m : ℕ) → Fin K → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (θ : Fin K → ℝ)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (σhat : ℕ → Ω → ℝ) (θhat : (m : ℕ) → Ω → Fin K → ℝ)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (γ' : (m : ℕ) → Ω → Fin K' → ℝ)
    (M' : (m : ℕ) → Fin K' → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (Rn : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (N m)) ℝ) (C CMX : ℝ) (ρ : ℕ → Ω → ℝ)
    (hexp : ∀ m ω, (σhat m ω)⁻¹ • LMMWhitening.whitening (G m) (lam (L m) (θhat m ω)) -
      σ⁻¹ • LMMWhitening.whitening (G m) (lam (L m) θ) = ∑ k, γ' m ω k • M' m k + Rn m ω)
    (hγ' : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • γ' m ω))
    (hC : 0 ≤ C)
    (hMS : ∀ m k (x : Fin (N m) → ℝ),
      ∑ i, (((M' m k * S m) *ᵥ x) i) ^ 2 ≤ C ^ 2 * ∑ i, (x i) ^ 2)
    (hCMX : 0 ≤ CMX)
    (hMX : ∀ m k (v : Fin p → ℝ),
      ∑ i, (((M' m k * X m) *ᵥ v) i) ^ 2 ≤ CMX ^ 2 * (N m : ℝ) * ∑ j, (v j) ^ 2)
    (hρ : ∀ m ω (x : Fin (N m) → ℝ),
      ∑ i, (((Rn m ω * S m) *ᵥ x) i) ^ 2 ≤ (ρ m ω) ^ 2 * ∑ i, (x i) ^ 2)
    (hρX : ∀ m ω (v : Fin p → ℝ),
      ∑ i, (((Rn m ω * X m) *ᵥ v) i) ^ 2 ≤ (ρ m ω) ^ 2 * (N m : ℝ) * ∑ j, (v j) ^ 2)
    (hρS : Small (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * ρ m ω)) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let d := fun m ω ↦ βhat m ω - β
    let W := fun m (θ' : Fin K → ℝ) ↦ LMMWhitening.whitening (G m) (lam (L m) θ')
    Small (fun _ ↦ P) (fun m ω ↦ SmoothMatrices.path w t (X m *ᵥ βhat m ω)
      (((σhat m ω)⁻¹ • W m (θhat m ω) - σ⁻¹ • W m θ) *ᵥ (e m ω - X m *ᵥ d m ω))) := by
  intro e d W
  have key := CovarianceReplacement.covariance_replacement_smooth P w Lw hLw hw t N hN p K'
    ξ hξm hξ σ S (fun m ↦ X m *ᵥ β) X CX hX d hd γ' hγ' M' C hC hMS CMX hCMX hMX Rn ρ hρ hρX hρS
  have hfun : (fun m ω ↦ SmoothMatrices.path w t (X m *ᵥ βhat m ω)
      (((σhat m ω)⁻¹ • W m (θhat m ω) - σ⁻¹ • W m θ) *ᵥ (e m ω - X m *ᵥ d m ω))) =
      (fun m ω ↦ SmoothMatrices.path w t (X m *ᵥ β + X m *ᵥ d m ω)
      ((∑ k, γ' m ω k • M' m k + Rn m ω) *ᵥ (σ • (S m *ᵥ ξ m ω) - X m *ᵥ d m ω))) := by
    funext m ω
    have h1 : X m *ᵥ βhat m ω = X m *ᵥ β + X m *ᵥ d m ω := by
      simp only [d, Matrix.mulVec_sub]
      abel
    rw [h1, hexp m ω]
  rw [hfun]
  exact key

/-- **(E4) for `F`, indicator weights, from the whitening expansion** (`prop:ml-reml`(b),
`λ = ∞`, under (D_{1/2})). -/
theorem whitened_E4_indicator_of_expansion
    (P : Measure Ω) [IsProbabilityMeasure P]
    (t : I → ℝ) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (J : ℕ → ℕ) (K p K' : ℕ)
    (G : (m : ℕ) → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (L : (m : ℕ) → Fin K → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (θ : Fin K → ℝ)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (σhat : ℕ → Ω → ℝ) (θhat : (m : ℕ) → Ω → Fin K → ℝ)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (γ' : (m : ℕ) → Ω → Fin K' → ℝ)
    (M' : (m : ℕ) → Fin K' → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (Rn : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (N m)) ℝ) (C CMX : ℝ) (ρ : ℕ → Ω → ℝ)
    (hexp : ∀ m ω, (σhat m ω)⁻¹ • LMMWhitening.whitening (G m) (lam (L m) (θhat m ω)) -
      σ⁻¹ • LMMWhitening.whitening (G m) (lam (L m) θ) = ∑ k, γ' m ω k • M' m k + Rn m ω)
    (hγ' : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • γ' m ω))
    (hC : 0 ≤ C)
    (hMS : ∀ m k (x : Fin (N m) → ℝ),
      ∑ i, (((M' m k * S m) *ᵥ x) i) ^ 2 ≤ C ^ 2 * ∑ i, (x i) ^ 2)
    (hCMX : 0 ≤ CMX)
    (hMX : ∀ m k (v : Fin p → ℝ),
      ∑ i, (((M' m k * X m) *ᵥ v) i) ^ 2 ≤ CMX ^ 2 * (N m : ℝ) * ∑ j, (v j) ^ 2)
    (hρ : ∀ m ω (x : Fin (N m) → ℝ),
      ∑ i, (((Rn m ω * S m) *ᵥ x) i) ^ 2 ≤ (ρ m ω) ^ 2 * ∑ i, (x i) ^ 2)
    (hρX : ∀ m ω (v : Fin p → ℝ),
      ∑ i, (((Rn m ω * X m) *ᵥ v) i) ^ 2 ≤ (ρ m ω) ^ 2 * (N m : ℝ) * ∑ j, (v j) ^ 2)
    (hρS : Small (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * ρ m ω))
    (hband : ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ᶠ m in atTop, ∀ s : ℝ,
      ((Finset.univ.filter (fun i ↦ |(X m *ᵥ β) i - s| ≤ c / Real.sqrt (N m : ℝ))).card : ℝ) ≤
        C * Real.sqrt (N m : ℝ)) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let d := fun m ω ↦ βhat m ω - β
    let W := fun m (θ' : Fin K → ℝ) ↦ LMMWhitening.whitening (G m) (lam (L m) θ')
    Small (fun _ ↦ P) (fun m ω ↦ LMMGlobalOracle.oraclePath t (X m *ᵥ βhat m ω)
      (((σhat m ω)⁻¹ • W m (θhat m ω) - σ⁻¹ • W m θ) *ᵥ (e m ω - X m *ᵥ d m ω))) := by
  intro e d W
  have key := CovarianceReplacement.covariance_replacement_indicator P t N hN p K'
    ξ hξm hξ σ S (fun m ↦ X m *ᵥ β) X CX hX d hd γ' hγ' M' C hC hMS CMX hCMX hMX Rn ρ hρ hρX
    hρS hband
  have hfun : (fun m ω ↦ LMMGlobalOracle.oraclePath t (X m *ᵥ βhat m ω)
      (((σhat m ω)⁻¹ • W m (θhat m ω) - σ⁻¹ • W m θ) *ᵥ (e m ω - X m *ᵥ d m ω))) =
      (fun m ω ↦ LMMGlobalOracle.oraclePath t (X m *ᵥ β + X m *ᵥ d m ω)
      ((∑ k, γ' m ω k • M' m k + Rn m ω) *ᵥ (σ • (S m *ᵥ ξ m ω) - X m *ᵥ d m ω))) := by
    funext m ω
    have h1 : X m *ᵥ βhat m ω = X m *ᵥ β + X m *ᵥ d m ω := by
      simp only [d, Matrix.mulVec_sub]
      abel
    rw [h1, hexp m ω]
  rw [hfun]
  exact key

/-! ### Part (a), `λ = ∞`, `O_S`: (B) with Lipschitz coefficients -/

/-- Lipschitz coefficients and `√n(θ̂ − θ) = O_p(1)` give `√n(φ(θ̂) − φ(θ)) = O_p(1)`. -/
theorem coefficient_rate (P : Measure Ω) (N : ℕ → ℕ) {K KH : ℕ}
    (φ : (m : ℕ) → Fin KH → (Fin K → ℝ) → ℝ) (θ : Fin K → ℝ) (θhat : (m : ℕ) → Ω → Fin K → ℝ)
    (Lφ : ℝ) (hφL : ∀ m ω k, |φ m k (θhat m ω) - φ m k θ| ≤ Lφ * ∑ j, |θhat m ω j - θ j|)
    (hθr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (θhat m ω - θ))) :
    Bounded (fun _ ↦ P)
      (fun m ω ↦ Real.sqrt (N m : ℝ) • (fun k ↦ φ m k (θhat m ω) - φ m k θ)) := by
  have hgb := bounded_sqrt_sum_abs P N (fun m ω k ↦ θhat m ω k - θ k) hθr
  refine OrderingReplacementSmooth.bounded_of_norm_le _ _ _
    (OrderingReplacementSmooth.bounded_const_mul _ _ hgb |Lφ|) (fun m ω ↦ ?_)
  have h0 : 0 ≤ |Lφ| * (Real.sqrt (N m : ℝ) * ∑ k, |θhat m ω k - θ k|) :=
    mul_nonneg (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)))
  rw [Real.norm_of_nonneg h0, pi_norm_le_iff_of_nonneg h0]
  intro k
  rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (N m : ℝ) * |φ m k (θhat m ω) - φ m k θ|
      ≤ Real.sqrt (N m : ℝ) * (Lφ * ∑ j, |θhat m ω j - θ j|) :=
        mul_le_mul_of_nonneg_left (hφL m ω k) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (N m : ℝ) * (|Lφ| * ∑ j, |θhat m ω j - θ j|) := by
        gcongr
        exact le_abs_self _
    _ = |Lφ| * (Real.sqrt (N m : ℝ) * ∑ k, |θhat m ω k - θ k|) := by ring

/-- **(E3) for `O_S`, `λ = ∞`, in part (a)**: under (B) with Lipschitz coefficients,
`√n(θ̂ − θ) = O_p(1)` and (D_{1/4}) for `y^{O_S}`. -/
theorem projected_E3_indicator_of_B
    (P : Measure Ω) [IsProbabilityMeasure P] (t : I → ℝ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (J : ℕ → ℕ) (K p KH : ℕ)
    (G : (m : ℕ) → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (L LS : (m : ℕ) → Fin K → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (hLT : ∀ m k, (L m k)ᵀ = L m k) (hLST : ∀ m k, (LS m k)ᵀ = LS m k)
    (b : ℝ) (hLb : ∀ m k, ‖contribution (G m) (L m k)‖ ≤ b)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (θ : Fin K → ℝ) (hθ : ∀ m, (lam (L m) θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (G m) (lam (L m) θ))
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (θhat : (m : ℕ) → Ω → Fin K → ℝ)
    (A : (m : ℕ) → Fin KH → Matrix (Fin (N m)) (Fin (N m)) ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hAop : ∀ m k, ‖A m k‖ ≤ a) (a₁ : ℝ) (ha₁ : 0 ≤ a₁)
    (hArow : ∀ m k i, ∑ j, |A m k i j| ≤ a₁)
    (hAcol : ∀ m k,
      residualMatrix (G m) * relativeCovariance (G m) (lam (L m) θ) * (A m k)ᵀ = 0)
    (φ : (m : ℕ) → Fin KH → (Fin K → ℝ) → ℝ) (φbar Lφ : ℝ)
    (hφb : ∀ m ω k, |φ m k (θhat m ω)| ≤ φbar)
    (hφL : ∀ m ω k, |φ m k (θhat m ω) - φ m k θ| ≤ Lφ * ∑ j, |θhat m ω j - θ j|)
    (hrep0 : ∀ m, predictor (G m) (lam (L m) θ) (lam (LS m) θ) = ∑ k, φ m k θ • A m k)
    (hrep1 : ∀ m ω, predictor (G m) (lam (L m) (θhat m ω)) (lam (LS m) (θhat m ω)) =
      ∑ k, φ m k (θhat m ω) • A m k)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hθr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (θhat m ω - θ)))
    (hband : ∀ c' : ℝ, 0 < c' → ∃ C : ℝ, Tendsto (fun m ↦ P {ω | ∃ s : ℝ,
        C * (N m : ℝ) ^ ((3:ℝ)/4) <
          ((Finset.univ.filter (fun i ↦
            |(X m *ᵥ β + predictor (G m) (lam (L m) θ) (lam (LS m) θ) *ᵥ
              (σ • (S m *ᵥ ξ m ω))) i - s| ≤ c' * (N m : ℝ) ^ (-(1:ℝ)/4))).card : ℝ)})
        atTop (𝓝 0)) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let y := fun m ω ↦ X m *ᵥ β + e m ω
    let d := fun m ω ↦ βhat m ω - β
    let yO := fun m ω ↦ X m *ᵥ β + predictor (G m) (lam (L m) θ) (lam (LS m) θ) *ᵥ e m ω
    let yhatO := fun m ω ↦ X m *ᵥ βhat m ω +
      predictor (G m) (lam (L m) (θhat m ω)) (lam (LS m) (θhat m ω)) *ᵥ
        (y m ω - X m *ᵥ βhat m ω)
    let ebar := fun m ω ↦ σ⁻¹ • (residualMatrix (G m) *ᵥ (e m ω - X m *ᵥ d m ω))
    Small (fun _ ↦ P) (fun m ω ↦
      LMMGlobalOracle.oraclePath t (yhatO m ω) (ebar m ω) -
      LMMGlobalOracle.oraclePath t (yO m ω) (ebar m ω)) :=
  blup_E3_indicator P t N hN J K p KH G L LS hLT hLST b hLb X CX hX β σ hσ θ hθ ξ hξm hξ S hS
    βhat θhat A a ha hAop a₁ ha₁ hArow hAcol φ φbar hφb hrep0 hrep1 hd
    (coefficient_rate P N φ θ θhat Lφ hφL hθr) hband

/-- **(E4) for `O_S`, `λ = ∞`, in part (a)**: under (B) with Lipschitz coefficients,
`√n(θ̂ − θ) = O_p(1)`, `√n(σ̂ − σ) = O_p(1)` and (D_{1/4}) for `y^{O_S}`. -/
theorem projected_E4_indicator_of_B
    (P : Measure Ω) [IsProbabilityMeasure P] (t : I → ℝ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (J : ℕ → ℕ) (K p KH : ℕ)
    (G : (m : ℕ) → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (L LS : (m : ℕ) → Fin K → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (hLT : ∀ m k, (L m k)ᵀ = L m k) (hLST : ∀ m k, (LS m k)ᵀ = LS m k)
    (b : ℝ) (hLb : ∀ m k, ‖contribution (G m) (L m k)‖ ≤ b)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (θ : Fin K → ℝ) (hθ : ∀ m, (lam (L m) θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (G m) (lam (L m) θ))
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (σhat : ℕ → Ω → ℝ) (θhat : (m : ℕ) → Ω → Fin K → ℝ)
    (A : (m : ℕ) → Fin KH → Matrix (Fin (N m)) (Fin (N m)) ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hAop : ∀ m k, ‖A m k‖ ≤ a) (a₁ : ℝ) (ha₁ : 0 ≤ a₁)
    (hArow : ∀ m k i, ∑ j, |A m k i j| ≤ a₁)
    (hAcol : ∀ m k,
      residualMatrix (G m) * relativeCovariance (G m) (lam (L m) θ) * (A m k)ᵀ = 0)
    (φ : (m : ℕ) → Fin KH → (Fin K → ℝ) → ℝ) (φbar Lφ : ℝ)
    (hφb : ∀ m ω k, |φ m k (θhat m ω)| ≤ φbar)
    (hφL : ∀ m ω k, |φ m k (θhat m ω) - φ m k θ| ≤ Lφ * ∑ j, |θhat m ω j - θ j|)
    (hrep0 : ∀ m, predictor (G m) (lam (L m) θ) (lam (LS m) θ) = ∑ k, φ m k θ • A m k)
    (hrep1 : ∀ m ω, predictor (G m) (lam (L m) (θhat m ω)) (lam (LS m) (θhat m ω)) =
      ∑ k, φ m k (θhat m ω) • A m k)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hσr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * (σhat m ω - σ)))
    (hθr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (θhat m ω - θ)))
    (hband : ∀ c' : ℝ, 0 < c' → ∃ C : ℝ, Tendsto (fun m ↦ P {ω | ∃ s : ℝ,
        C * (N m : ℝ) ^ ((3:ℝ)/4) <
          ((Finset.univ.filter (fun i ↦
            |(X m *ᵥ β + predictor (G m) (lam (L m) θ) (lam (LS m) θ) *ᵥ
              (σ • (S m *ᵥ ξ m ω))) i - s| ≤ c' * (N m : ℝ) ^ (-(1:ℝ)/4))).card : ℝ)})
        atTop (𝓝 0)) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let y := fun m ω ↦ X m *ᵥ β + e m ω
    let d := fun m ω ↦ βhat m ω - β
    let yhatO := fun m ω ↦ X m *ᵥ βhat m ω +
      predictor (G m) (lam (L m) (θhat m ω)) (lam (LS m) (θhat m ω)) *ᵥ
        (y m ω - X m *ᵥ βhat m ω)
    Small (fun _ ↦ P) (fun m ω ↦ LMMGlobalOracle.oraclePath t
      (yhatO m ω) (((σhat m ω)⁻¹ • residualMatrix (G m) - σ⁻¹ • residualMatrix (G m)) *ᵥ
        (e m ω - X m *ᵥ d m ω))) :=
  blup_E4_indicator P t N hN J K p KH G L LS hLT hLST b hLb X CX hX β σ hσ θ hθ ξ hξm hξ S hS
    βhat σhat θhat A a ha hAop a₁ ha₁ hArow hAcol φ φbar hφb hrep0 hrep1 hd hσr
    (coefficient_rate P N φ θ θhat Lφ hφL hθr) hband

end MLREMLGeneralBLUP
end ResidualProcesses
