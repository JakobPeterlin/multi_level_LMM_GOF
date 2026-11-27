import ResidualProcesses.MLREMLGeneralProbability

/-! # General multi-level ML/REML: conditions (V1)–(V3) and the whitening expansion

Proposition `prop:ml-reml`(a), verification part, for the linear covariance family of
`MLREMLGeneralFamily` (`Λ(θ) = Σ_k θ_k Λ_k`, `Λ_S(θ) = Σ_k θ_k Λ_{S,k}`, the directions
`G Λ_k Gᵀ`, `G Λ_{S,k} Gᵀ` bounded in operator norm by `b`), with bounded covariates
`|X_ij| ≤ C_X`, the model in conditional-residual form `e = σ S ξ`, `S Sᵀ = V(θ)`,
`ξ ~ N(0, I_n)`, estimates with `Λ(θ̂) ⪰ 0`, and root-`n` rates for `β̂`, `θ̂` (and `σ̂`).

* `projected_V123`: (V1)–(V3) for every `O_S` process with `K = dim θ`,
  `M = (I − H_S(θ)) X`, `γ_k = θ̂_k − θ_k`, `u_k = ∂_k H_S(θ) e`, an explicit remainder `r`
  with `‖r‖ = O_p(n^{-1/2})`, marks `Γ ξ` with `Γ = P S`, and `B_X = σ⁻¹ P X`.
* `whitened_V123`: (V1)–(V3) for the `F` process with `M = X`, `K = 0`, `Γ = V^{-1/2} S`,
  `B_X = σ⁻¹ V^{-1/2} X`.
* `relCov_norm_bounded`: `‖V(θ)‖_op` is bounded uniformly in `n`.
* `whitening_expansion_conditions`: the whitening expansion
  `σ̂⁻¹ V(θ̂)^{-1/2} − σ⁻¹ V(θ)^{-1/2} = Σ_{k<1+dim θ} γ'_k M'_k + R_n` with
  `γ' = (σ̂ − σ, θ̂ − θ)`, deterministic `M'_0 = −σ⁻² V^{-1/2}`, `M'_{k+1} = σ⁻¹ ∂_k V^{-1/2}`
  bounded in operator norm, `‖R_n‖_op = O_p(n⁻¹)`, in the exact hypothesis form of
  `CovarianceReplacement.covariance_replacement_smooth` / `_indicator` / `_generic`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ResidualProcesses
namespace MLREMLGeneralConditions

open StochasticBounds RandomLMMKernels MLREMLGeneralMatrix MLREMLGeneralFamily
open MLREMLGeneralProbability LMMOracle GeneralProjection CovarianceReplacement

/-! ### Euclidean-norm helpers -/

section Helpers

theorem l2_mulVec_le_opNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) :
    l2 (A *ᵥ x) ≤ ‖A‖ * l2 x :=
  RootStability.vnorm_mulVec_le A x

theorem l2_neg {n : ℕ} (x : Fin n → ℝ) : l2 (-x) = l2 x := by
  rw [show -x = (-1 : ℝ) • x by simp, l2_smul, abs_neg, abs_one, one_mul]

theorem l2_sq_eq {n : ℕ} (x : Fin n → ℝ) : l2 x ^ 2 = ∑ i, (x i) ^ 2 := l2_sq x

/-- `‖X v‖₂ ≤ |C_X| p √n ‖v‖_∞` for a design with entries bounded by `C_X`. -/
theorem design_l2_le {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (CX : ℝ)
    (hX : ∀ i j, |X i j| ≤ CX) (v : Fin p → ℝ) :
    l2 (X *ᵥ v) ≤ |CX| * p * Real.sqrt n * ‖v‖ := by
  have hX' : ∀ i j, |X i j| ≤ |CX| := fun i j ↦ (hX i j).trans (le_abs_self _)
  have h1 : l2 (X *ᵥ v) ≤ (|CX| * Real.sqrt p * Real.sqrt n) * l2 v := by
    apply l2_le_of_sq_le _ v _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    exact RandomInterceptVerification.design_sum_sq_le X |CX| hX' v
  have h2 : l2 v ≤ Real.sqrt p * ‖v‖ := l2_le_sqrt_mul_sup v
  calc l2 (X *ᵥ v) ≤ (|CX| * Real.sqrt p * Real.sqrt n) * (Real.sqrt p * ‖v‖) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = |CX| * (Real.sqrt p * Real.sqrt p) * Real.sqrt n * ‖v‖ := by ring
    _ = |CX| * p * Real.sqrt n * ‖v‖ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]

theorem design_sum_sq_le' {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (CX : ℝ)
    (hX : ∀ i j, |X i j| ≤ CX) (v : Fin p → ℝ) :
    ∑ i, ((X *ᵥ v) i) ^ 2 ≤ (|CX| * Real.sqrt p) ^ 2 * (n : ℝ) * ∑ j, (v j) ^ 2 := by
  have hX' : ∀ i j, |X i j| ≤ |CX| := fun i j ↦ (hX i j).trans (le_abs_self _)
  have := RandomInterceptVerification.design_sum_sq_le X |CX| hX' v
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact this

/-- `n^{-1/2}‖A X‖_op ≤ c |C_X| √p` in sum-of-squares form, for `‖A‖_op ≤ c`. -/
theorem mat_design_sum_sq_le {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {c : ℝ}
    (hA : ‖A‖ ≤ c) (X : Matrix (Fin n) (Fin p) ℝ) (CX : ℝ) (hX : ∀ i j, |X i j| ≤ CX)
    (v : Fin p → ℝ) :
    ∑ i, (((A * X) *ᵥ v) i) ^ 2 ≤ (c * (|CX| * Real.sqrt p)) ^ 2 * (n : ℝ) * ∑ j, (v j) ^ 2 := by
  rw [← Matrix.mulVec_mulVec]
  calc ∑ i, ((A *ᵥ (X *ᵥ v)) i) ^ 2 ≤ c ^ 2 * ∑ i, ((X *ᵥ v) i) ^ 2 :=
        sum_sq_mulVec_le_of_norm_le A hA _
    _ ≤ c ^ 2 * ((|CX| * Real.sqrt p) ^ 2 * (n : ℝ) * ∑ j, (v j) ^ 2) := by
        gcongr
        exact design_sum_sq_le' X CX hX v
    _ = _ := by ring

theorem sum_abs_le_card_mul_norm {K : ℕ} (v : Fin K → ℝ) : ∑ k, |v k| ≤ K * ‖v‖ := by
  calc ∑ k, |v k| ≤ ∑ _k : Fin K, ‖v‖ := by
        refine Finset.sum_le_sum (fun k _ ↦ ?_)
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm v k
    _ = K * ‖v‖ := by simp

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `√n Σ_k |γ_k| = O_p(1)` from `√n γ = O_p(1)`. -/
theorem bounded_sqrt_sum_abs (P : Measure Ω) (N : ℕ → ℕ) {K : ℕ}
    (γ : (m : ℕ) → Ω → Fin K → ℝ)
    (hγ : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • γ m ω)) :
    Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * ∑ k, |γ m ω k|) := by
  refine OrderingReplacementSmooth.bounded_of_norm_le _ _ _
    (OrderingReplacementSmooth.bounded_const_mul _ _
      (OrderingReplacementSmooth.bounded_norm _ _ hγ) (K : ℝ)) (fun m ω ↦ ?_)
  have h0 : 0 ≤ Real.sqrt (N m : ℝ) * ∑ k, |γ m ω k| :=
    mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _))
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (by positivity), Finset.mul_sum]
  calc ∑ k, Real.sqrt (N m : ℝ) * |γ m ω k| = ∑ k, |(Real.sqrt (N m : ℝ) • γ m ω) k| := by
        refine Finset.sum_congr rfl (fun k _ ↦ ?_)
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ K * ‖Real.sqrt (N m : ℝ) • γ m ω‖ := sum_abs_le_card_mul_norm _

/-- Matrices stacked over an index:
`(of fun (k,i) j ↦ B_k i j) * C = of fun (k,i) j ↦ (B_k C) i j`. -/
theorem stack_mul {n K : ℕ} (B : Fin K → Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.of (fun (ki : Fin K × Fin n) (j : Fin n) ↦ B ki.1 ki.2 j)) * C =
      Matrix.of (fun (ki : Fin K × Fin n) (j : Fin n) ↦ (B ki.1 * C) ki.2 j) := by
  ext ki j
  simp only [Matrix.mul_apply, Matrix.of_apply]

theorem stack_mulVec {n K : ℕ} (B : Fin K → Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (k : Fin K) (i : Fin n) :
    ((Matrix.of (fun (ki : Fin K × Fin n) (j : Fin n) ↦ B ki.1 ki.2 j)) *ᵥ x) (k, i) =
      (B k *ᵥ x) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]

end Helpers

/-! ### Common bounds -/

section Bounds

variable {n J K : ℕ}

theorem sqrt_factor_norm_le {S V : Matrix (Fin n) (Fin n) ℝ} (hSV : S * Sᵀ = V) {v : ℝ}
    (hV : ‖V‖ ≤ v) : ‖S‖ ≤ Real.sqrt v := by
  have h := norm_sq_le_of_mul_transpose hSV
  rw [← Real.sqrt_sq (norm_nonneg S)]
  exact Real.sqrt_le_sqrt (h.trans hV)

/-- The contraction property of the projected marks `Γ = P S`: `Γ Γᵀ = P V P = P`. -/
theorem projected_contraction (G : Matrix (Fin n) (Fin J) ℝ) {Λ : Matrix (Fin J) (Fin J) ℝ}
    (hΛ : Λᵀ = Λ) (S : Matrix (Fin n) (Fin n) ℝ) (hSV : S * Sᵀ = relativeCovariance G Λ)
    (x : Fin n → ℝ) :
    ((residualMatrix G * S)ᵀ *ᵥ x) ⬝ᵥ ((residualMatrix G * S)ᵀ *ᵥ x) ≤ x ⬝ᵥ x := by
  set z := residualMatrix G *ᵥ x with hz
  have h1 : (residualMatrix G * S)ᵀ *ᵥ x = Sᵀ *ᵥ z := by
    rw [Matrix.transpose_mul, residual_matrix_symmetric, ← Matrix.mulVec_mulVec]
  have e1 : (Sᵀ *ᵥ z) ⬝ᵥ (Sᵀ *ᵥ z) = z ⬝ᵥ (relativeCovariance G Λ *ᵥ z) := by
    rw [← RootStability.dot_transpose, Matrix.mulVec_mulVec, hSV]
  have e2 : relativeCovariance G Λ *ᵥ z = z := by
    rw [hz, Matrix.mulVec_mulVec, relCov_mul_residual G hΛ]
  rw [h1, e1, e2, hz]
  have := RandomInterceptVerification.residual_sum_sq_le G x
  simpa only [dotProduct, sq] using this

/-- The contraction property of the whitened marks `Γ = V^{-1/2} S`: `Γ Γᵀ = I`. -/
theorem whitened_contraction (G : Matrix (Fin n) (Fin J) ℝ) {Λ : Matrix (Fin J) (Fin J) ℝ}
    (hΛ : Λ.PosSemidef) (S : Matrix (Fin n) (Fin n) ℝ) (hSV : S * Sᵀ = relativeCovariance G Λ)
    (x : Fin n → ℝ) :
    ((LMMWhitening.whitening G Λ * S)ᵀ *ᵥ x) ⬝ᵥ ((LMMWhitening.whitening G Λ * S)ᵀ *ᵥ x) ≤
      x ⬝ᵥ x := by
  set W := LMMWhitening.whitening G Λ with hW
  have hWT : Wᵀ = W := invSqrt_transpose _
  have h1 : (W * S)ᵀ *ᵥ x = Sᵀ *ᵥ (W *ᵥ x) := by
    rw [Matrix.transpose_mul, hWT, ← Matrix.mulVec_mulVec]
  have hsand : W * relativeCovariance G Λ * W = 1 :=
    invSqrt_sandwich (relCov_posSemidef G hΛ) (geOne_relCov G hΛ)
  have e1 : (Sᵀ *ᵥ (W *ᵥ x)) ⬝ᵥ (Sᵀ *ᵥ (W *ᵥ x)) =
      (W *ᵥ x) ⬝ᵥ (relativeCovariance G Λ *ᵥ (W *ᵥ x)) := by
    rw [← RootStability.dot_transpose, Matrix.mulVec_mulVec, hSV]
  have e2 : (W *ᵥ x) ⬝ᵥ (relativeCovariance G Λ *ᵥ (W *ᵥ x)) =
      x ⬝ᵥ ((W * relativeCovariance G Λ * W) *ᵥ x) := by
    have e := RootStability.dot_transpose Wᵀ x (relativeCovariance G Λ *ᵥ (W *ᵥ x))
    rw [Matrix.transpose_transpose] at e
    rw [← e, hWT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [h1, e1, e2, hsand, Matrix.one_mulVec]

end Bounds

/-! ### (V1)–(V3) for the `O_S` processes -/

section Projected

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **(V1)–(V3) for every `O_S` process** (Proposition `prop:ml-reml`(a), `K = dim θ`).
The fitted-value perturbation is
`ŷ^{O_S} − y^{O_S} = (I − H_S(θ)) X d + Σ_k (θ̂_k − θ_k) ∂_k H_S(θ) e + r` with
`‖r‖ = O_p(n^{-1/2})`; the data `(y^{O_S}, ∂_k H_S(θ) e)` are independent of the
projected marks `P S ξ`; and the normalized design `σ⁻¹ P X` is bounded. -/
theorem projected_V123
    (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (J : ℕ → ℕ) (K p : ℕ)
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
    (hθhat : ∀ m ω, (lam (L m) (θhat m ω)).PosSemidef)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hθr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (θhat m ω - θ))) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let y := fun m ω ↦ X m *ᵥ β + e m ω
    let d := fun m ω ↦ βhat m ω - β
    let yO := fun m ω ↦ X m *ᵥ β + predictor (G m) (lam (L m) θ) (lam (LS m) θ) *ᵥ e m ω
    let yhatO := fun m ω ↦ X m *ᵥ βhat m ω +
      predictor (G m) (lam (L m) (θhat m ω)) (lam (LS m) (θhat m ω)) *ᵥ
        (y m ω - X m *ᵥ βhat m ω)
    let ebar := fun m ω ↦ σ⁻¹ • (residualMatrix (G m) *ᵥ (e m ω - X m *ᵥ d m ω))
    ∃ (M : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CM : ℝ)
      (γ : (m : ℕ) → Ω → Fin K → ℝ) (u : (m : ℕ) → Ω → Fin K → Fin (N m) → ℝ)
      (r : (m : ℕ) → Ω → Fin (N m) → ℝ)
      (Γ : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
      (BX : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CB : ℝ),
      -- (V1)
      (∀ m ω, yhatO m ω = yO m ω + M m *ᵥ d m ω + ∑ k, γ m ω k • u m ω k + r m ω) ∧
      0 ≤ CM ∧
      (∀ m (v : Fin p → ℝ), ∑ i, ((M m *ᵥ v) i) ^ 2 ≤ CM ^ 2 * (N m : ℝ) * ∑ j, (v j) ^ 2) ∧
      Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • γ m ω) ∧
      Bounded (fun _ ↦ P) (fun m ω (k : Fin K) ↦ (N m : ℝ)⁻¹ * ∑ i, (u m ω k i) ^ 2) ∧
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
  /- Constants. -/
  set cθ : ℝ := ∑ k, |θ k| with hcθ
  have hcθ0 : 0 ≤ cθ := Finset.sum_nonneg (fun k _ ↦ abs_nonneg _)
  set cbar : ℝ := b * cθ with hcbar
  have hcbar0 : 0 ≤ cbar := mul_nonneg hb hcθ0
  set vbar : ℝ := 1 + b * cθ with hvbar
  have hvbar0 : 0 ≤ vbar := by positivity
  set cH1 : ℝ := b + cbar * b with hcH1
  set cH2 : ℝ := b * b + cbar * b ^ 2 with hcH2
  have hcH10 : 0 ≤ cH1 := by positivity
  have hcH20 : 0 ≤ cH2 := by positivity
  set H := fun m (θ' : Fin K → ℝ) ↦ predictor (G m) (lam (L m) θ') (lam (LS m) θ') with hHdef
  set dHm := fun m k ↦ dH (G m) (L m) (LS m) θ k with hdHm
  have hC0 : ∀ m, ‖contribution (G m) (lam (LS m) θ)‖ ≤ cbar :=
    fun m ↦ norm_contribution_lam_le (G m) (hLSb m) θ
  have hV0 : ∀ m, ‖relativeCovariance (G m) (lam (L m) θ)‖ ≤ vbar :=
    fun m ↦ norm_relCov_le (G m) (hLb m) θ
  have hH0 : ∀ m, ‖H m θ‖ ≤ cbar := fun m ↦ (norm_predictor_le (G m) (hθ m)).trans (hC0 m)
  have hSn : ∀ m, ‖S m‖ ≤ Real.sqrt vbar := fun m ↦ sqrt_factor_norm_le (hS m) (hV0 m)
  have hdH : ∀ m k, ‖dHm m k‖ ≤ cH1 := by
    intro m k
    refine (norm_dH_le (G m) (hLb m) (hLSb m) (hθ m) k).trans ?_
    rw [hcH1]
    gcongr
    exact hC0 m
  have hPT : ∀ m, (residualMatrix (G m))ᵀ = residualMatrix (G m) :=
    fun m ↦ residual_matrix_symmetric (G m)
  /- Measurability. -/
  have he : ∀ m, Measurable (e m) := fun m ↦
    ((OrderingReplacementIndicator.mulVec_measurable (S m)).comp (hξm m)).const_smul σ
  /- The data. -/
  refine ⟨fun m ↦ (1 - H m θ) * X m, (1 + cbar) * (|CX| * Real.sqrt p),
    fun m ω k ↦ θhat m ω k - θ k, fun m ω k ↦ dHm m k *ᵥ e m ω,
    fun m ω ↦ -((H m (θhat m ω) - H m θ) *ᵥ (X m *ᵥ d m ω)) +
      ((H m (θhat m ω) - H m θ - ∑ k, (θhat m ω k - θ k) • dHm m k) *ᵥ e m ω),
    fun m ↦ residualMatrix (G m) * S m, fun m ↦ σ⁻¹ • (residualMatrix (G m) * X m),
    σ⁻¹ * (|CX| * Real.sqrt p), ?_, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by positivity, ?_⟩
  · /- The perturbation identity. -/
    intro m ω
    have hv : y m ω - X m *ᵥ βhat m ω = e m ω - X m *ᵥ d m ω := by
      simp only [y, d, Matrix.mulVec_sub]
      abel
    have hXb : X m *ᵥ βhat m ω = X m *ᵥ β + X m *ᵥ d m ω := by
      simp only [d, Matrix.mulVec_sub]
      abel
    have hsum : ∑ k, (θhat m ω k - θ k) • (dHm m k *ᵥ e m ω) =
        (∑ k, (θhat m ω k - θ k) • dHm m k) *ᵥ e m ω := by
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
    show X m *ᵥ βhat m ω + H m (θhat m ω) *ᵥ (y m ω - X m *ᵥ βhat m ω) =
      X m *ᵥ β + H m θ *ᵥ e m ω + ((1 - H m θ) * X m) *ᵥ d m ω +
        ∑ k, (θhat m ω k - θ k) • (dHm m k *ᵥ e m ω) +
        (-((H m (θhat m ω) - H m θ) *ᵥ (X m *ᵥ d m ω)) +
          ((H m (θhat m ω) - H m θ - ∑ k, (θhat m ω k - θ k) • dHm m k) *ᵥ e m ω))
    rw [hv, hsum, hXb]
    simp only [Matrix.mulVec_sub, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    abel
  · /- The bound on `M`. -/
    intro m v
    have hn : ‖1 - H m θ‖ ≤ 1 + cbar :=
      (norm_sub_le _ _).trans (add_le_add MLREMLGeneralFamily.norm_one_le (hH0 m))
    have := mat_design_sum_sq_le (1 - H m θ) hn (X m) CX (hX m) v
    simpa only [mul_assoc] using this
  · /- `√n γ = O_p(1)`. -/
    exact hθr
  · /- `n^{-1/2} ‖u_k‖ = O_p(1)`. -/
    have hξb := RandomInterceptVerification.inv_sum_sq_bounded P N hN ξ hξm hξ
    refine OrderingReplacementSmooth.bounded_of_norm_le _ _ _
      (OrderingReplacementSmooth.bounded_const_mul _ _ hξb (σ ^ 2 * (cH1 * Real.sqrt vbar) ^ 2))
      (fun m ω ↦ ?_)
    have h0 : 0 ≤ (N m : ℝ)⁻¹ * ∑ i, (ξ m ω i) ^ 2 := by positivity
    rw [Real.norm_eq_abs (σ ^ 2 * (cH1 * Real.sqrt vbar) ^ 2 * _), abs_of_nonneg (by positivity)]
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    have hk : ∑ i, ((dHm m k *ᵥ e m ω) i) ^ 2 ≤
        σ ^ 2 * (cH1 * Real.sqrt vbar) ^ 2 * ∑ i, (ξ m ω i) ^ 2 := by
      have e1 : dHm m k *ᵥ e m ω = σ • ((dHm m k * S m) *ᵥ ξ m ω) := by
        simp only [e, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      have hnorm : ‖dHm m k * S m‖ ≤ cH1 * Real.sqrt vbar :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (hdH m k) (hSn m) (norm_nonneg _) hcH10)
      rw [e1, RandomInterceptInstance.sum_sq_smul, mul_assoc]
      gcongr
      exact sum_sq_mulVec_le_of_norm_le _ hnorm _
    have hk0 : 0 ≤ (N m : ℝ)⁻¹ * ∑ i, ((dHm m k *ᵥ e m ω) i) ^ 2 := by positivity
    rw [Real.norm_of_nonneg hk0]
    calc (N m : ℝ)⁻¹ * ∑ i, ((dHm m k *ᵥ e m ω) i) ^ 2
        ≤ (N m : ℝ)⁻¹ * (σ ^ 2 * (cH1 * Real.sqrt vbar) ^ 2 * ∑ i, (ξ m ω i) ^ 2) := by gcongr
      _ = σ ^ 2 * (cH1 * Real.sqrt vbar) ^ 2 * ((N m : ℝ)⁻¹ * ∑ i, (ξ m ω i) ^ 2) := by ring
  · /- `‖r‖ = O_p(n^{-1/2})`. -/
    have hξl := markov_l2_bounded P N ξ hξm hξ
    have hgb := bounded_sqrt_sum_abs P N (fun m ω k ↦ θhat m ω k - θ k) hθr
    set Y : ℕ → Ω → ℝ := fun m ω ↦
      cH1 * (|CX| * p) * ((Real.sqrt (N m : ℝ) * ∑ k, |θhat m ω k - θ k|) *
          ‖Real.sqrt (N m : ℝ) • (βhat m ω - β)‖) +
        cH2 * σ * Real.sqrt vbar * ((Real.sqrt (N m : ℝ) * ∑ k, |θhat m ω k - θ k|) ^ 2 *
          ((Real.sqrt (N m : ℝ))⁻¹ * l2 (ξ m ω))) with hY
    have hYb : Bounded (fun _ ↦ P) Y := by
      apply bounded_add
      · exact OrderingReplacementSmooth.bounded_const_mul _ _
          (OrderingReplacementSmooth.bounded_mul _ _ _ hgb
            (OrderingReplacementSmooth.bounded_norm _ _ hd)) _
      · apply OrderingReplacementSmooth.bounded_const_mul _ _
        apply OrderingReplacementSmooth.bounded_mul _ _ _ _ hξl
        simpa only [sq] using OrderingReplacementSmooth.bounded_mul _ _ _ hgb hgb
    have hsn : Small (fun _ ↦ P) (fun m (_ : Ω) ↦ (Real.sqrt (N m : ℝ))⁻¹) :=
      OrderingReplacementSmooth.small_of_tendsto_zero _ _
        (OrderingReplacementSmooth.tendsto_inv_sqrt N hN)
    refine OrderingReplacementSmooth.small_of_norm_le_eventually _ _ _
      (small_mul_bounded _ _ _ hsn hYb) ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with m hmpos ω
    have hn : (0 : ℝ) < N m := by exact_mod_cast hmpos
    have hsq : 0 < Real.sqrt (N m : ℝ) := Real.sqrt_pos.mpr hn
    set g := ∑ k, |θhat m ω k - θ k| with hg
    have hg0 : 0 ≤ g := Finset.sum_nonneg (fun k _ ↦ abs_nonneg _)
    obtain ⟨hrem, hlip⟩ := predictor_expansion (G m) hb (hLb m) (hLSb m) (hθ m) (hθhat m ω)
    have hrem' : ‖H m (θhat m ω) - H m θ - ∑ k, (θhat m ω k - θ k) • dHm m k‖ ≤ cH2 * g ^ 2 := by
      refine hrem.trans ?_
      rw [hcH2]
      gcongr
      exact hC0 m
    have hlip' : ‖H m (θhat m ω) - H m θ‖ ≤ cH1 * g := by
      refine hlip.trans ?_
      rw [hcH1]
      gcongr
      exact hC0 m
    have hXd := design_l2_le (X m) CX (hX m) (d m ω)
    have hel : l2 (e m ω) ≤ σ * Real.sqrt vbar * l2 (ξ m ω) := by
      simp only [e]
      rw [l2_smul, abs_of_pos hσ, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((l2_mulVec_le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hSn m) (l2_nonneg _)))
        hσ.le
    have hr : l2 (-((H m (θhat m ω) - H m θ) *ᵥ (X m *ᵥ d m ω)) +
        ((H m (θhat m ω) - H m θ - ∑ k, (θhat m ω k - θ k) • dHm m k) *ᵥ e m ω)) ≤
        cH1 * g * (|CX| * p * Real.sqrt (N m : ℝ) * ‖d m ω‖) +
          cH2 * g ^ 2 * (σ * Real.sqrt vbar * l2 (ξ m ω)) := by
      refine (l2_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [l2_neg]
        refine (l2_mulVec_le_opNorm _ _).trans ?_
        exact mul_le_mul hlip' hXd (l2_nonneg _) (by positivity)
      · refine (l2_mulVec_le_opNorm _ _).trans ?_
        exact mul_le_mul hrem' hel (l2_nonneg _) (by positivity)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), ← l2_eq_sqrt]
    have hd' : ‖Real.sqrt (N m : ℝ) • (βhat m ω - β)‖ = Real.sqrt (N m : ℝ) * ‖d m ω‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine hr.trans ?_
    rw [Real.norm_eq_abs]
    refine le_trans (le_of_eq ?_) (le_abs_self _)
    simp only [hY]
    rw [hd', ← hg]
    field_simp
  · /- The mark identity. -/
    intro m ω
    simp only [ebar, e, d, Matrix.mulVec_sub, smul_sub, Matrix.mulVec_smul, smul_smul,
      inv_mul_cancel₀ hσ.ne', one_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  · /- The contraction. -/
    intro m x
    exact projected_contraction (G m) (lam_transpose (L m) (hLT m) θ) (S m) (hS m) x
  · /- Measurability of the oracle fitted values. -/
    intro m
    exact measurable_const.add ((OrderingReplacementIndicator.mulVec_measurable _).comp (he m))
  · /- Measurability of the directions. -/
    intro m
    exact Measurable.of_eval (fun k ↦ (OrderingReplacementIndicator.mulVec_measurable _).comp
      (he m))
  · /- (V2): independence. -/
    intro m
    set Γm := residualMatrix (G m) * S m with hΓm
    let A : Matrix (Fin (N m) ⊕ (Fin K × Fin (N m))) (Fin (N m)) ℝ :=
      Matrix.fromRows (H m θ * S m)
        (Matrix.of (fun (ki : Fin K × Fin (N m)) (j : Fin (N m)) ↦ (dHm m ki.1 * S m) ki.2 j))
    have hAB : A * Γmᵀ = 0 := by
      have hΓT : Γmᵀ = (S m)ᵀ * residualMatrix (G m) := by
        rw [hΓm, Matrix.transpose_mul, hPT]
      have h1 : H m θ * S m * Γmᵀ = 0 := by
        rw [hΓT, Matrix.mul_assoc, ← Matrix.mul_assoc (S m), hS m, ← Matrix.mul_assoc]
        exact predictor_relCov_residual (G m) (hθ m) (lam_transpose (LS m) (hLST m) θ)
      have h2 : ∀ k, dHm m k * S m * Γmᵀ = 0 := by
        intro k
        rw [hΓT, Matrix.mul_assoc, ← Matrix.mul_assoc (S m), hS m, ← Matrix.mul_assoc]
        exact dH_relCov_residual (G m) (hLT m) (hLST m) (hθ m) k
      simp only [A]
      rw [Matrix.fromRows_mul, h1,
        stack_mul (fun k ↦ dHm m k * S m) Γmᵀ]
      have h3 : (Matrix.of (fun (ki : Fin K × Fin (N m)) (j : Fin (N m)) ↦
          (dHm m ki.1 * S m * Γmᵀ) ki.2 j)) = 0 := by
        ext ki j
        rw [Matrix.of_apply, h2, Matrix.zero_apply, Matrix.zero_apply]
      rw [h3, Matrix.fromRows_zero]
    have hP := linear_images_indep P (ξ m) (hξm m) (hξ m) A Γm hAB
    let φ : (Fin (N m) ⊕ (Fin K × Fin (N m)) → ℝ) →
        (Fin (N m) → ℝ) × (Fin K → Fin (N m) → ℝ) :=
      fun a ↦ (X m *ᵥ β + σ • (fun i ↦ a (Sum.inl i)), fun k i ↦ σ * a (Sum.inr (k, i)))
    have hφ : Measurable φ := by
      apply Measurable.prodMk
      · exact measurable_const.add
          ((Measurable.of_eval (fun i ↦ measurable_pi_apply (Sum.inl i))).const_smul σ)
      · exact Measurable.of_eval (fun k ↦ Measurable.of_eval (fun i ↦
          measurable_const.mul (measurable_pi_apply (Sum.inr (k, i)))))
    have hcomp := hP.comp hφ measurable_id
    have heq : (φ ∘ fun ω ↦ A *ᵥ ξ m ω) = fun ω ↦ (yO m ω, fun k ↦ dHm m k *ᵥ e m ω) := by
      funext ω
      simp only [Function.comp, φ, A, Matrix.fromRows_mulVec, Sum.elim_inl, Sum.elim_inr]
      refine Prod.ext ?_ ?_
      · simp only [yO, e, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        rfl
      · funext k i
        show σ * ((Matrix.of (fun (ki : Fin K × Fin (N m)) (j : Fin (N m)) ↦
          (dHm m ki.1 * S m) ki.2 j)) *ᵥ ξ m ω) (k, i) = (dHm m k *ᵥ e m ω) i
        rw [stack_mulVec (fun k ↦ dHm m k * S m) (ξ m ω) k i]
        simp only [e, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul]
    rw [heq, Function.id_comp] at hcomp
    exact hcomp
  · /- (V3). -/
    intro m v
    rw [Matrix.smul_mulVec, RandomInterceptInstance.sum_sq_smul, ← Matrix.mulVec_mulVec]
    calc (σ⁻¹) ^ 2 * ∑ i, ((residualMatrix (G m) *ᵥ (X m *ᵥ v)) i) ^ 2
        ≤ (σ⁻¹) ^ 2 * ∑ i, ((X m *ᵥ v) i) ^ 2 :=
          mul_le_mul_of_nonneg_left (RandomInterceptVerification.residual_sum_sq_le _ _)
            (sq_nonneg _)
      _ ≤ (σ⁻¹) ^ 2 * ((|CX| * Real.sqrt p) ^ 2 * (N m : ℝ) * ∑ j, (v j) ^ 2) := by
          gcongr
          exact design_sum_sq_le' (X m) CX (hX m) v
      _ = (σ⁻¹ * (|CX| * Real.sqrt p)) ^ 2 * (N m : ℝ) * ∑ j, (v j) ^ 2 := by ring

end Projected

/-! ### (V1)–(V3) for the `F` process and the bounded covariance -/

section Whitened

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **`‖V(θ)‖_op` is bounded uniformly in `n`**, and so is any factor `S` with `S Sᵀ = V`. -/
theorem relCov_norm_bounded {N J : ℕ → ℕ} {K : ℕ}
    (G : (m : ℕ) → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (L : (m : ℕ) → Fin K → Matrix (Fin (J m)) (Fin (J m)) ℝ) (b : ℝ)
    (hLb : ∀ m k, ‖contribution (G m) (L m k)‖ ≤ b) (θ : Fin K → ℝ)
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (G m) (lam (L m) θ)) :
    (∀ m, ‖relativeCovariance (G m) (lam (L m) θ)‖ ≤ 1 + b * ∑ k, |θ k|) ∧
      ∀ m, ‖S m‖ ≤ Real.sqrt (1 + b * ∑ k, |θ k|) :=
  ⟨fun m ↦ norm_relCov_le (G m) (hLb m) θ,
    fun m ↦ sqrt_factor_norm_le (hS m) (norm_relCov_le (G m) (hLb m) θ)⟩

/-- **(V1)–(V3) for the `F` process** (Proposition `prop:ml-reml`(a), `K = 0`): `ŷ^F = y^F + X d`
(so `M = X`, no directions and no remainder), the whitened marks are `Γ ξ` with
`Γ = V^{-1/2} S` (`Γ Γᵀ = I`), the deterministic data are trivially independent of the
marks, and `σ⁻¹ V^{-1/2} X` is a normalized design. -/
theorem whitened_V123
    (P : Measure Ω) [IsProbabilityMeasure P]
    (N J : ℕ → ℕ) (K p : ℕ)
    (G : (m : ℕ) → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (L : (m : ℕ) → Fin K → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (θ : Fin K → ℝ) (hθ : ∀ m, (lam (L m) θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (G m) (lam (L m) θ))
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let d := fun m ω ↦ βhat m ω - β
    let yF := fun m (_ : Ω) ↦ X m *ᵥ β
    let yhatF := fun m ω ↦ X m *ᵥ βhat m ω
    let ebar := fun m ω ↦ σ⁻¹ • (LMMWhitening.whitening (G m) (lam (L m) θ) *ᵥ
      (e m ω - X m *ᵥ d m ω))
    ∃ (Γ : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
      (BX : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CM CB : ℝ),
      -- (V1)
      (∀ m ω, yhatF m ω = yF m ω + X m *ᵥ d m ω) ∧
      0 ≤ CM ∧
      (∀ m (v : Fin p → ℝ), ∑ i, ((X m *ᵥ v) i) ^ 2 ≤ CM ^ 2 * (N m : ℝ) * ∑ j, (v j) ^ 2) ∧
      -- (V2)
      (∀ m ω, ebar m ω = Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω) ∧
      (∀ m (x : Fin (N m) → ℝ), ((Γ m)ᵀ *ᵥ x) ⬝ᵥ ((Γ m)ᵀ *ᵥ x) ≤ x ⬝ᵥ x) ∧
      (∀ m, Measurable (yF m)) ∧
      (∀ m, IndepFun (yF m) (fun ω ↦ Γ m *ᵥ ξ m ω) P) ∧
      -- (V3)
      0 ≤ CB ∧
      (∀ m (v : Fin p → ℝ), ∑ i, ((BX m *ᵥ v) i) ^ 2 ≤ CB ^ 2 * (N m : ℝ) * ∑ j, (v j) ^ 2) := by
  intro e d yF yhatF ebar
  set W := fun m ↦ LMMWhitening.whitening (G m) (lam (L m) θ) with hWdef
  have hWn : ∀ m, ‖W m‖ ≤ 1 := fun m ↦
    invSqrt_norm (relCov_posSemidef (G m) (hθ m)) (geOne_relCov (G m) (hθ m))
  refine ⟨fun m ↦ W m * S m, fun m ↦ σ⁻¹ • (W m * X m), |CX| * Real.sqrt p,
    σ⁻¹ * (1 * (|CX| * Real.sqrt p)), ?_, by positivity, ?_, ?_, ?_, ?_, ?_, by positivity, ?_⟩
  · intro m ω
    simp only [yhatF, yF, d, Matrix.mulVec_sub]
    abel
  · intro m v
    exact design_sum_sq_le' (X m) CX (hX m) v
  · intro m ω
    simp only [ebar, e, d, W, Matrix.mulVec_sub, smul_sub, Matrix.mulVec_smul, smul_smul,
      inv_mul_cancel₀ hσ.ne', one_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  · intro m x
    exact whitened_contraction (G m) (hθ m) (S m) (hS m) x
  · intro m
    exact measurable_const
  · intro m
    exact indepFun_const_left _ _
  · intro m v
    rw [Matrix.smul_mulVec, RandomInterceptInstance.sum_sq_smul]
    calc (σ⁻¹) ^ 2 * ∑ i, (((W m * X m) *ᵥ v) i) ^ 2
        ≤ (σ⁻¹) ^ 2 * ((1 * (|CX| * Real.sqrt p)) ^ 2 * (N m : ℝ) * ∑ j, (v j) ^ 2) := by
          gcongr
          exact mat_design_sum_sq_le (W m) (hWn m) (X m) CX (hX m) v
      _ = (σ⁻¹ * (1 * (|CX| * Real.sqrt p))) ^ 2 * (N m : ℝ) * ∑ j, (v j) ^ 2 := by ring

end Whitened

/-! ### The whitening expansion -/

section Expansion

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A sequence that vanishes off events of vanishing probability is `o_p(1)`. -/
theorem small_of_zero_off {X : ℕ → Ω → ℝ} (P : Measure Ω) (A : ℕ → Set Ω)
    (hA : Tendsto (fun m ↦ P (A m)) atTop (𝓝 0)) (hX : ∀ m ω, ω ∉ A m → X m ω = 0) :
    Small (fun _ ↦ P) X := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA (fun _ ↦ zero_le)
    (fun m ↦ measure_mono ?_)
  intro ω hω
  by_contra hn
  have h0 := hX m ω hn
  simp only [Set.mem_ofPred_eq, h0, norm_zero] at hω
  exact absurd hω (not_lt.mpr hε.le)

/-- **The whitening expansion** (Proposition `prop:ml-reml`(a), `K′ = 1 + dim θ`):
`σ̂⁻¹ V(θ̂)^{-1/2} − σ⁻¹ V(θ)^{-1/2} = Σ_k γ'_k M'_k + R_n` with `γ' = (σ̂ − σ, θ̂ − θ)`,
`M'_0 = −σ⁻² V(θ)^{-1/2}`, `M'_{k+1} = σ⁻¹ ∂_k V(θ)^{-1/2}` (deterministic, bounded in operator
norm), `√n γ' = O_p(1)` and `n ‖R_n‖_op = O_p(1)`; together with the trace-form
hypotheses of `CovarianceReplacement.covariance_replacement_smooth` for the factor `S` and
the design `X`. -/
theorem whitening_expansion_conditions
    (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (J : ℕ → ℕ) (K p : ℕ)
    (G : (m : ℕ) → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (L : (m : ℕ) → Fin K → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (hLT : ∀ m k, (L m k)ᵀ = L m k)
    (b : ℝ) (hb : 0 ≤ b) (hLb : ∀ m k, ‖contribution (G m) (L m k)‖ ≤ b)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (σ : ℝ) (hσ : 0 < σ)
    (θ : Fin K → ℝ) (hθ : ∀ m, (lam (L m) θ).PosSemidef)
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (G m) (lam (L m) θ))
    (σhat : ℕ → Ω → ℝ) (θhat : (m : ℕ) → Ω → Fin K → ℝ)
    (hθhat : ∀ m ω, (lam (L m) (θhat m ω)).PosSemidef)
    (hσr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * (σhat m ω - σ)))
    (hθr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (θhat m ω - θ))) :
    let W := fun m (θ' : Fin K → ℝ) ↦ LMMWhitening.whitening (G m) (lam (L m) θ')
    ∃ (γ' : (m : ℕ) → Ω → Fin (K + 1) → ℝ)
      (M' : (m : ℕ) → Fin (K + 1) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
      (Rn : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (N m)) ℝ) (C₀ C CMX : ℝ) (ρ : ℕ → Ω → ℝ),
      -- the expansion and its terms
      (∀ m ω, (σhat m ω)⁻¹ • W m (θhat m ω) - σ⁻¹ • W m θ =
        ∑ k, γ' m ω k • M' m k + Rn m ω) ∧
      (∀ m ω, γ' m ω 0 = σhat m ω - σ) ∧ (∀ m ω k, γ' m ω k.succ = θhat m ω k - θ k) ∧
      (∀ m, M' m 0 = -(σ ^ 2)⁻¹ • W m θ) ∧
      (∀ m k, M' m k.succ = σ⁻¹ • dW (G m) (L m) θ k) ∧
      Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • γ' m ω) ∧
      0 ≤ C₀ ∧ (∀ m k, ‖M' m k‖ ≤ C₀) ∧
      Bounded (fun _ ↦ P) (fun m ω ↦ (N m : ℝ) * ‖Rn m ω‖) ∧
      -- the hypothesis form of `CovarianceReplacement.covariance_replacement_*`
      0 ≤ C ∧
      (∀ m k (x : Fin (N m) → ℝ),
        ∑ i, (((M' m k * S m) *ᵥ x) i) ^ 2 ≤ C ^ 2 * ∑ i, (x i) ^ 2) ∧
      0 ≤ CMX ∧
      (∀ m k (v : Fin p → ℝ),
        ∑ i, (((M' m k * X m) *ᵥ v) i) ^ 2 ≤ CMX ^ 2 * (N m : ℝ) * ∑ j, (v j) ^ 2) ∧
      (∀ m ω (x : Fin (N m) → ℝ),
        ∑ i, (((Rn m ω * S m) *ᵥ x) i) ^ 2 ≤ (ρ m ω) ^ 2 * ∑ i, (x i) ^ 2) ∧
      (∀ m ω (v : Fin p → ℝ),
        ∑ i, (((Rn m ω * X m) *ᵥ v) i) ^ 2 ≤ (ρ m ω) ^ 2 * (N m : ℝ) * ∑ j, (v j) ^ 2) ∧
      Small (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * ρ m ω) := by
  intro W
  /- Constants. -/
  set cθ : ℝ := ∑ k, |θ k| with hcθ
  have hcθ0 : 0 ≤ cθ := Finset.sum_nonneg (fun k _ ↦ abs_nonneg _)
  set vbar : ℝ := 1 + b * cθ with hvbar
  set sV : ℝ := Real.sqrt vbar with hsV
  have hsV0 : 0 ≤ sV := Real.sqrt_nonneg _
  have hSn : ∀ m, ‖S m‖ ≤ sV := (relCov_norm_bounded G L b hLb θ S hS).2
  set C₀ : ℝ := (σ ^ 2)⁻¹ + σ⁻¹ * (b / 2) with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  set Cst : ℝ := 2 / σ ^ 3 + b / (2 * σ ^ 2) + 3 * b ^ 2 / (8 * σ) with hCst
  have hCst0 : 0 ≤ Cst := by positivity
  set cX : ℝ := |CX| * Real.sqrt p with hcX
  have hcX0 : 0 ≤ cX := by positivity
  /- The expansion data. -/
  set γ' : (m : ℕ) → Ω → Fin (K + 1) → ℝ :=
    fun m ω ↦ Fin.cons (σhat m ω - σ) (fun k ↦ θhat m ω k - θ k) with hγ'
  set M' : (m : ℕ) → Fin (K + 1) → Matrix (Fin (N m)) (Fin (N m)) ℝ :=
    fun m ↦ Fin.cons (-(σ ^ 2)⁻¹ • W m θ) (fun k ↦ σ⁻¹ • dW (G m) (L m) θ k) with hM'
  set Rn : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (N m)) ℝ :=
    fun m ω ↦ whiteningRemainder (G m) (L m) σ (σhat m ω) θ (θhat m ω) with hRn
  set g : ℕ → Ω → ℝ := fun m ω ↦ ∑ k, |θhat m ω k - θ k| with hg
  have hg0 : ∀ m ω, 0 ≤ g m ω := fun m ω ↦ Finset.sum_nonneg (fun k _ ↦ abs_nonneg _)
  set ρbad : ℕ → Ω → ℝ := fun m ω ↦
    |(σhat m ω)⁻¹| + σ⁻¹ + |σhat m ω - σ| / σ ^ 2 + b / (2 * σ) * g m ω with hρbad
  have hρbad0 : ∀ m ω, 0 ≤ ρbad m ω := fun m ω ↦ by
    have := hg0 m ω
    simp only [ρbad]
    positivity
  set ρ₀ : ℕ → Ω → ℝ := fun m ω ↦ Cst * ((σhat m ω - σ) ^ 2 + (g m ω) ^ 2) +
    (if σ / 2 ≤ σhat m ω then 0 else ρbad m ω) with hρ₀
  have hρ₀0 : ∀ m ω, 0 ≤ ρ₀ m ω := by
    intro m ω
    simp only [ρ₀]
    have := hρbad0 m ω
    split_ifs <;> positivity
  have hRn : ∀ m ω, ‖Rn m ω‖ ≤ ρ₀ m ω := by
    intro m ω
    by_cases hgood : σ / 2 ≤ σhat m ω
    · simp only [ρ₀, hgood, ↓reduceIte, add_zero]
      exact whiteningRemainder_norm_le (G m) hb (hLb m) (hθ m) (hθhat m ω) hσ hgood
    · simp only [ρ₀, hgood, ↓reduceIte]
      have h1 := whiteningRemainder_norm_crude (G m) (hLT m) (hLb m) (hθ m) (hθhat m ω)
        (σh := σhat m ω) hσ
      have h2 : 0 ≤ Cst * ((σhat m ω - σ) ^ 2 + (g m ω) ^ 2) := by positivity
      simp only [ρbad] at h2 ⊢
      linarith
  have hM'n : ∀ m k, ‖M' m k‖ ≤ C₀ := by
    intro m k
    refine Fin.cases ?_ (fun k ↦ ?_) k
    · simp only [M', Fin.cons_zero]
      rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_inv,
        abs_of_pos (by positivity : (0:ℝ) < σ ^ 2)]
      have hW : ‖W m θ‖ ≤ 1 :=
        invSqrt_norm (relCov_posSemidef (G m) (hθ m)) (geOne_relCov (G m) (hθ m))
      calc (σ ^ 2)⁻¹ * ‖W m θ‖ ≤ (σ ^ 2)⁻¹ * 1 := by gcongr
        _ ≤ C₀ := by
            rw [mul_one, hC₀]
            have : 0 ≤ σ⁻¹ * (b / 2) := by positivity
            linarith
    · simp only [M', Fin.cons_succ]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hσ]
      calc σ⁻¹ * ‖dW (G m) (L m) θ k‖ ≤ σ⁻¹ * (b / 2) := by
            gcongr
            exact norm_dW_le (G m) (hLT m) (hLb m) (hθ m) k
        _ ≤ C₀ := by
            rw [hC₀]
            have : 0 ≤ (σ ^ 2)⁻¹ := by positivity
            linarith
  /- Probabilistic pieces. -/
  have hsn : Small (fun _ ↦ P) (fun m (_ : Ω) ↦ (Real.sqrt (N m : ℝ))⁻¹) :=
    OrderingReplacementSmooth.small_of_tendsto_zero _ _
      (OrderingReplacementSmooth.tendsto_inv_sqrt N hN)
  have hgb := bounded_sqrt_sum_abs P N (fun m ω k ↦ θhat m ω k - θ k) hθr
  have hdiff : Small (fun _ ↦ P) (fun m ω ↦ σhat m ω - σ) := by
    refine OrderingReplacementSmooth.small_of_norm_le_eventually _ _ _
      (small_mul_bounded _ _ _ hsn hσr) ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with m hmpos ω
    have hs : Real.sqrt (N m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hmpos)).ne'
    rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  have hbadP : Tendsto (fun m ↦ P {ω | ¬ σ / 2 ≤ σhat m ω}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hdiff (σ / 2) (by positivity)) (fun _ ↦ zero_le) (fun m ↦ measure_mono ?_)
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_le] at hω ⊢
    rw [Real.norm_eq_abs, abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  have hquad : Bounded (fun _ ↦ P) (fun m ω ↦ Cst *
      ((Real.sqrt (N m : ℝ) * (σhat m ω - σ)) * (Real.sqrt (N m : ℝ) * (σhat m ω - σ)) +
        (Real.sqrt (N m : ℝ) * g m ω) * (Real.sqrt (N m : ℝ) * g m ω))) :=
    OrderingReplacementSmooth.bounded_const_mul _ _ (bounded_add _ _ _
      (OrderingReplacementSmooth.bounded_mul _ _ _ hσr hσr)
      (OrderingReplacementSmooth.bounded_mul _ _ _ hgb hgb)) Cst
  have hquad_eq : ∀ m ω, (N m : ℝ) * (Cst * ((σhat m ω - σ) ^ 2 + (g m ω) ^ 2)) =
      Cst * ((Real.sqrt (N m : ℝ) * (σhat m ω - σ)) * (Real.sqrt (N m : ℝ) * (σhat m ω - σ)) +
        (Real.sqrt (N m : ℝ) * g m ω) * (Real.sqrt (N m : ℝ) * g m ω)) := by
    intro m ω
    have hsq : Real.sqrt (N m : ℝ) * Real.sqrt (N m : ℝ) = N m :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    linear_combination (Cst * ((σhat m ω - σ) ^ 2 + (g m ω) ^ 2)) * hsq.symm
  /- `√n ρ₀ → 0` and `n ρ₀ = O_p(1)`. -/
  have hρ₀S : Small (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * ρ₀ m ω) := by
    have hG : Small (fun _ ↦ P) (fun m ω ↦
        Real.sqrt (N m : ℝ) * (Cst * ((σhat m ω - σ) ^ 2 + (g m ω) ^ 2))) := by
      refine small_of_norm_le _ _ _ (small_mul_bounded _ _ _ hsn hquad) (fun m ω ↦ ?_)
      apply le_of_eq
      congr 1
      rw [← hquad_eq]
      have key : ∀ (s n x : ℝ), s ≠ 0 → s * s = n → s * x = s⁻¹ * (n * x) := by
        intro s n x hs hsn
        rw [← hsn]
        field_simp
      rcases Nat.eq_zero_or_pos (N m) with h0 | hpos
      · simp [h0]
      · exact key _ _ _ (Real.sqrt_pos.mpr (by exact_mod_cast hpos)).ne'
          (Real.mul_self_sqrt (Nat.cast_nonneg _))
    have hbad : Small (fun _ ↦ P) (fun m ω ↦
        Real.sqrt (N m : ℝ) * (if σ / 2 ≤ σhat m ω then 0 else ρbad m ω)) :=
      small_of_zero_off P (fun m ↦ {ω | ¬ σ / 2 ≤ σhat m ω}) hbadP (fun m ω hω ↦ by
        simp only [Set.mem_ofPred_eq, not_not] at hω
        simp only [hω, ↓reduceIte, mul_zero])
    have heq : (fun m ω ↦ Real.sqrt (N m : ℝ) * ρ₀ m ω) = fun m ω ↦
        Real.sqrt (N m : ℝ) * (Cst * ((σhat m ω - σ) ^ 2 + (g m ω) ^ 2)) +
          Real.sqrt (N m : ℝ) * (if σ / 2 ≤ σhat m ω then 0 else ρbad m ω) := by
      funext m ω
      exact mul_add _ _ _
    rw [heq]
    exact small_add _ _ _ hG hbad
  have hnρ₀ : Bounded (fun _ ↦ P) (fun m ω ↦ (N m : ℝ) * ρ₀ m ω) := by
    have hbad : Small (fun _ ↦ P) (fun m ω ↦
        (N m : ℝ) * (if σ / 2 ≤ σhat m ω then 0 else ρbad m ω)) :=
      small_of_zero_off P (fun m ↦ {ω | ¬ σ / 2 ≤ σhat m ω}) hbadP (fun m ω hω ↦ by
        simp only [Set.mem_ofPred_eq, not_not] at hω
        simp only [hω, ↓reduceIte, mul_zero])
    have heq : (fun m ω ↦ (N m : ℝ) * ρ₀ m ω) = fun m ω ↦
        Cst * ((Real.sqrt (N m : ℝ) * (σhat m ω - σ)) * (Real.sqrt (N m : ℝ) * (σhat m ω - σ)) +
          (Real.sqrt (N m : ℝ) * g m ω) * (Real.sqrt (N m : ℝ) * g m ω)) +
          (N m : ℝ) * (if σ / 2 ≤ σhat m ω then 0 else ρbad m ω) := by
      funext m ω
      rw [← hquad_eq]
      exact mul_add _ _ _
    rw [heq]
    exact bounded_add _ _ _ hquad (small_bounded _ _ hbad)
  /- Assemble. -/
  set ρ : ℕ → Ω → ℝ := fun m ω ↦ (sV + cX) * ρ₀ m ω with hρ
  refine ⟨γ', M', Rn, C₀, C₀ * sV, C₀ * cX, ρ, ?_, fun m ω ↦ rfl, fun m ω k ↦ rfl,
    fun m ↦ rfl, fun m k ↦ rfl, ?_, hC₀0, hM'n, ?_, by positivity, ?_, by positivity, ?_, ?_,
    ?_, ?_⟩
  · /- The identity. -/
    intro m ω
    have hsum : ∑ k, γ' m ω k • M' m k = (σhat m ω - σ) • (-(σ ^ 2)⁻¹ • W m θ) +
        ∑ k, (θhat m ω k - θ k) • (σ⁻¹ • dW (G m) (L m) θ k) := by
      rw [Fin.sum_univ_succ]
      simp only [γ', M', Fin.cons_zero, Fin.cons_succ]
    rw [hsum]
    simp only [Rn, whiteningRemainder]
    abel
  · /- `√n γ' = O_p(1)`. -/
    have hB : Bounded (fun _ ↦ P) (fun m ω ↦
        ‖Real.sqrt (N m : ℝ) * (σhat m ω - σ)‖ + ‖Real.sqrt (N m : ℝ) • (θhat m ω - θ)‖) :=
      bounded_add _ _ _ (OrderingReplacementSmooth.bounded_norm _ _ hσr)
        (OrderingReplacementSmooth.bounded_norm _ _ hθr)
    refine OrderingReplacementSmooth.bounded_of_norm_le _ _ _ hB (fun m ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    refine Fin.cases ?_ (fun k ↦ ?_) k
    · simp only [γ', Pi.smul_apply, Fin.cons_zero, smul_eq_mul]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · simp only [γ', Pi.smul_apply, Fin.cons_succ, smul_eq_mul]
      have := norm_le_pi_norm (Real.sqrt (N m : ℝ) • (θhat m ω - θ)) k
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this
      exact this.trans (le_add_of_nonneg_left (norm_nonneg _))
  · /- `n ‖R_n‖ = O_p(1)`. -/
    refine OrderingReplacementSmooth.bounded_of_norm_le _ _ _ hnρ₀ (fun m ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (hρ₀0 m ω))]
    exact mul_le_mul_of_nonneg_left (hRn m ω) (Nat.cast_nonneg _)
  · /- `‖M'_k S‖ ≤ C₀ sV`. -/
    intro m k x
    exact sum_sq_mulVec_le_of_norm_le _ ((Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (hM'n m k) (hSn m) (norm_nonneg _) hC₀0)) x
  · /- `n^{-1/2} ‖M'_k X‖ ≤ C₀ c_X`. -/
    intro m k v
    exact mat_design_sum_sq_le (M' m k) (hM'n m k) (X m) CX (hX m) v
  · /- `‖R_n S‖ ≤ ρ`. -/
    intro m ω x
    refine sum_sq_mulVec_le_of_norm_le _ ((Matrix.l2_opNorm_mul _ _).trans ?_) x
    calc ‖Rn m ω‖ * ‖S m‖ ≤ ρ₀ m ω * sV := mul_le_mul (hRn m ω) (hSn m) (norm_nonneg _)
          (hρ₀0 m ω)
      _ ≤ ρ m ω := by
          simp only [ρ]
          nlinarith [hρ₀0 m ω]
  · /- `n^{-1/2} ‖R_n X‖ ≤ ρ`. -/
    intro m ω v
    have h := mat_design_sum_sq_le (Rn m ω) (hRn m ω) (X m) CX (hX m) v
    refine h.trans ?_
    gcongr
    rw [← hcX]
    simp only [ρ]
    nlinarith [hρ₀0 m ω]
  · /- `√n ρ → 0`. -/
    have h := small_const_mul (fun _ ↦ P) _ hρ₀S (sV + cX)
    refine small_of_norm_le _ _ _ h (fun m ω ↦ le_of_eq ?_)
    simp only [ρ]
    congr 1
    ring

end Expansion

end MLREMLGeneralConditions
end ResidualProcesses
