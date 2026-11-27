import ResidualProcesses.MeanFunction

/-! **Proposition `prop:mean-function`** (sections/si-detection.tex; main-text
`prop:mean-main`, sections/detection.tex): the clauses whose formal proof
existed only as separate theorems, assembled.

Setting of `ResidualProcesses.MeanFunction` (a fixed design): the response is
`y = μ + Ω^{1/2} ξ` with `ξ ∼ N(0, I)`; the marks are `σ⁻¹ B (y − Xβ)` and the
ordering values are `Xβ + J (y − Xβ)`.  For the projected processes `O_S` of
the paper, `B = residualMatrix G` (the projection `R` off the span of the
design `G`), `J = predictor G Λ ΛS` (the matrix `H_S = C_S V⁻¹`, with
`C_S = G ΛS Gᵀ` symmetric) and, under the model, `Ω = τ² V` with
`V = relativeCovariance G Λ = I + G Λ Gᵀ`.

Assembled here:
* part (b): under the model, with the true parameters as pseudo-true
  parameters, the mean function vanishes identically, for indicator weights
  (`null_mean_function_indicator`) and for the quintic weight at every scale
  (`null_mean_function_quintic`); `part_b` collects the whole printed part;
* the printed sign `κ_i(t) = −E σ_λ'(y_i − t) ≥ 0` at a finite scale
  (`kappa_nonneg`), with the printed form of the formula
  (`mean_function_quintic_kappa`);
* the printed clause "terms with `s_i = 0` have `γ_i = 0`"
  (`markCovariance_eq_zero_of_condVariance_eq_zero`). -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped NNReal ENNReal BigOperators Real MatrixOrder

namespace P0.AssembledMean

open ResidualProcesses ResidualProcesses.MeanFunction ResidualProcesses.RandomLMMKernels
  ResidualProcesses.GeneralProjection ResidualProcesses.LMMOracle
  ResidualProcesses.GaussianMatrixLaws ResidualProcesses.QuinticSmoothing

variable {n : ℕ} {κ κ' : Type*} [Fintype κ] [Fintype κ'] [DecidableEq κ']

/-! ### Part (b): the null model -/

omit [DecidableEq κ'] in
/-- The model covariance `τ² V`, `V = I + G Λ Gᵀ`, is nonnegative definite
(from `LMMOracle.relative_covariance_posDef`). -/
theorem model_covariance_posSemidef (G : Matrix (Fin n) κ' ℝ) (Λ : Matrix κ' κ' ℝ)
    (hΛ : Λ.PosSemidef) (τ : ℝ) : (τ^2 • relativeCovariance G Λ).PosSemidef :=
  (relative_covariance_posDef G Λ hΛ).posSemidef.smul (sq_nonneg τ)

/-- **Proposition `prop:mean-function`(b), indicator weights
(`prop:mean-main`(b)).**  Under the model (`μ = Xβ`, `Ω = τ² V`), with the true
parameters as pseudo-true parameters (`J = H_S` is formed with the same `Λ`),
the mean function of the projected process `O_S` with indicator weights
vanishes at every threshold `t`, for every `S` (every symmetric `ΛS`).  The
pseudo-true scale `σ` is arbitrary.

Combines `MeanFunction.mean_function_indicator` (the formula) with
`MeanFunction.null_bias_zero` (`w = 0`) and `MeanFunction.null_covariance_zero`
(`γ_i = 0`). -/
theorem null_mean_function_indicator (G : Matrix (Fin n) κ' ℝ) (Λ ΛS : Matrix κ' κ' ℝ)
    (hΛ : Λ.PosSemidef) (hΛS : ΛS.transpose = ΛS) (Ω : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) κ ℝ) (β : κ → ℝ) (μ : Fin n → ℝ) (σ τ : ℝ)
    (hμ : μ = X *ᵥ β) (hΩ : Ω = τ^2 • relativeCovariance G Λ) (t : ℝ) :
    meanFunction (fun x ↦ threshold x 0) (residualMatrix G) (predictor G Λ ΛS) Ω X β μ σ t
      = 0 := by
  have hpsd : Ω.PosSemidef := hΩ ▸ model_covariance_posSemidef G Λ hΛ τ
  rw [mean_function_indicator _ _ _ _ _ _ _ hpsd, null_bias_zero _ X β μ σ hμ]
  simp only [Pi.zero_apply, zero_mul, zero_sub,
    null_covariance_zero Ω σ G Λ ΛS hΛ hΛS τ hΩ, neg_zero, Finset.sum_const_zero, zero_div]

/-- **Proposition `prop:mean-function`(b), quintic weight at every scale
(`prop:mean-main`(b)).**  Under the model (`μ = Xβ`, `Ω = τ² V`), with the true
parameters as pseudo-true parameters, the mean function of the projected
process `O_S` with the quintic weight `σ_λ` vanishes at every threshold `t`,
for every scale `λ` and every `S`.

Combines `MeanFunction.mean_function_quintic` (the formula) with
`MeanFunction.null_bias_zero` (`w = 0`) and `MeanFunction.null_covariance_zero`
(`γ_i = 0`). -/
theorem null_mean_function_quintic (G : Matrix (Fin n) κ' ℝ) (Λ ΛS : Matrix κ' κ' ℝ)
    (hΛ : Λ.PosSemidef) (hΛS : ΛS.transpose = ΛS) (Ω : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) κ ℝ) (β : κ → ℝ) (μ : Fin n → ℝ) (σ τ : ℝ)
    (hμ : μ = X *ᵥ β) (hΩ : Ω = τ^2 • relativeCovariance G Λ) (lam t : ℝ) :
    meanFunction (sigma lam) (residualMatrix G) (predictor G Λ ΛS) Ω X β μ σ t = 0 := by
  have hpsd : Ω.PosSemidef := hΩ ▸ model_covariance_posSemidef G Λ hΛ τ
  rw [mean_function_quintic _ _ _ _ _ _ _ hpsd, null_bias_zero _ X β μ σ hμ]
  simp only [Pi.zero_apply, zero_mul, zero_add,
    null_covariance_zero Ω σ G Λ ΛS hΛ hΛS τ hΩ, Finset.sum_const_zero, zero_div]

/-- **Proposition `prop:mean-function`(b), the whole printed part.**  Under the
model, with the true parameters as pseudo-true parameters: `w = 0`, `γ_i = 0`
for every `i` and every `S`, and `m ≡ 0`, for indicator weights and for the
quintic weight at every scale.

Combines `MeanFunction.null_bias_zero`, `MeanFunction.null_covariance_zero`,
`null_mean_function_indicator` and `null_mean_function_quintic`. -/
theorem part_b (G : Matrix (Fin n) κ' ℝ) (Λ ΛS : Matrix κ' κ' ℝ)
    (hΛ : Λ.PosSemidef) (hΛS : ΛS.transpose = ΛS) (Ω : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) κ ℝ) (β : κ → ℝ) (μ : Fin n → ℝ) (σ τ : ℝ)
    (hμ : μ = X *ᵥ β) (hΩ : Ω = τ^2 • relativeCovariance G Λ) :
    bias (residualMatrix G) X β μ σ = 0 ∧
    (∀ i, markCovariance (residualMatrix G) (predictor G Λ ΛS) Ω σ i = 0) ∧
    (∀ t, meanFunction (fun x ↦ threshold x 0) (residualMatrix G) (predictor G Λ ΛS)
      Ω X β μ σ t = 0) ∧
    (∀ lam t, meanFunction (sigma lam) (residualMatrix G) (predictor G Λ ΛS)
      Ω X β μ σ t = 0) :=
  ⟨null_bias_zero _ X β μ σ hμ,
    fun i ↦ null_covariance_zero Ω σ G Λ ΛS hΛ hΛS τ hΩ i,
    fun t ↦ null_mean_function_indicator G Λ ΛS hΛ hΛS Ω X β μ σ τ hμ hΩ t,
    fun lam t ↦ null_mean_function_quintic G Λ ΛS hΛ hΛS Ω X β μ σ τ hμ hΩ lam t⟩

/-! ### The sign of `κ` at a finite scale -/

section Kappa

variable (B J Ω : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) κ ℝ) (β : κ → ℝ)
  (μ : Fin n → ℝ) (σ : ℝ)

/-- The printed `κ_i(t) = −E σ_λ'(y*_i − t)` for the quintic weight at scale
`λ`, with `σ_λ'` the derivative of `σ_λ`. -/
noncomputable def kappa (lam t : ℝ) (i : Fin n) : ℝ :=
  -∫ ξ, deriv (sigma lam) (fitted J Ω X β μ ξ i - t) ∂standardNormalLaw (Fin n)

/-- The derivative of the quintic weight `σ_λ(x) = base(λ x)`. -/
theorem deriv_sigma (lam x : ℝ) : deriv (sigma lam) x = lam * baseFirst (lam * x) :=
  (sigma_hasDerivAt lam x).deriv

/-- The derivative of the quintic profile is nonpositive everywhere (from the
pointwise sign `QuinticSmoothing.first_nonpos` on the transition interval). -/
theorem baseFirst_nonpos (x : ℝ) : baseFirst x ≤ 0 := by
  unfold baseFirst SmoothSplice.splice
  split_ifs
  · exact le_rfl
  · exact first_nonpos x
  · exact le_rfl

/-- **Proposition `prop:mean-function`, the printed sign `κ_{n,i}(t) ≥ 0` for
finite `λ`.**  For the quintic weight at a scale `λ ≥ 0`,
`κ_i(t) = −E σ_λ'(y*_i − t) ≥ 0` for every observation and threshold.

Combines `MeanFunction.sigma_hasDerivAt` (the derivative of the weight) with
`QuinticSmoothing.first_nonpos` (its sign). -/
theorem kappa_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) (i : Fin n) :
    0 ≤ kappa J Ω X β μ lam t i := by
  have h : ∀ ξ : Fin n → ℝ, deriv (sigma lam) (fitted J Ω X β μ ξ i - t) ≤ 0 := by
    intro ξ
    rw [deriv_sigma]
    exact mul_nonpos_of_nonneg_of_nonpos hlam (baseFirst_nonpos _)
  unfold kappa
  exact neg_nonneg.mpr (integral_nonpos h)

/-- **Proposition `prop:mean-function`, formula (eq:mean-function-formula) for
the quintic weight in its printed form**:
`m(t) = n⁻¹ ∑ᵢ {wᵢ E σ_λ(y*_i − t) − γᵢ κᵢ(t)}` with
`κᵢ(t) = −E σ_λ'(y*_i − t)`, which is nonnegative by `kappa_nonneg`.

Restates `MeanFunction.mean_function_quintic` with `deriv_sigma`. -/
theorem mean_function_quintic_kappa (hΩ : Ω.PosSemidef) (lam t : ℝ) :
    meanFunction (sigma lam) B J Ω X β μ σ t =
      (∑ i, (bias B X β μ σ i *
          ∫ ξ, sigma lam (fitted J Ω X β μ ξ i - t) ∂standardNormalLaw (Fin n)
        - markCovariance B J Ω σ i * kappa J Ω X β μ lam t i)) / n := by
  rw [mean_function_quintic B J Ω X β μ σ hΩ lam t]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [kappa, deriv_sigma]
  ring

/-! ### Degenerate ordering values -/

/-- **Proposition `prop:mean-function`, the printed clause "terms with
`s_{n,i} = 0` have `γ^a_{n,i} = 0`".**  If the ordering value `y*_i` has
variance `s²_i = (J Ω Jᵀ)_{ii} = 0`, its covariance with the mark,
`γ_i = σ⁻¹ (B Ω Jᵀ)_{ii}`, vanishes, for every `B`.

Combines `MeanFunction.bRow_dot_bRow` (the variance is the squared length of
the row `(J Ω^{1/2})_i`) with `MeanFunction.aRow_dot_bRow` (the covariance is
the inner product of that row with the row of the mark). -/
theorem markCovariance_eq_zero_of_condVariance_eq_zero (hΩ : Ω.PosSemidef) (i : Fin n)
    (hs : condVariance J Ω i = 0) : markCovariance B J Ω σ i = 0 := by
  have hb : bRow J Ω i = 0 :=
    dotProduct_self_eq_zero.mp ((bRow_dot_bRow J Ω hΩ i).trans hs)
  rw [← aRow_dot_bRow B J Ω hΩ σ i, hb, dotProduct_zero]

end Kappa

end P0.AssembledMean
