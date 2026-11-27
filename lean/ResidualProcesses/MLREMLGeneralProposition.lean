import ResidualProcesses.MLREMLGeneralMultilevel

/-! # Proposition `prop:ml-reml` for the multi-level model

Proposition "ML and REML with bounded group sizes" (`prop:ml-reml`) stated for the
multi-level model of `MLREMLGeneralMultilevel` (`V(θ) = I + Σ_l Z_l (I ⊗ D_l(θ)) Z_lᵀ`,
`θ` the free entries of the `D_l`), with bounded covariates `|X_ij| ≤ C_X`,
`sup_n max_l ‖Z_{n,l}‖_op ≤ z`, estimates with `D̂_l ⪰ 0`, and root-`n` rates for `β̂` and `σ̂`;
the model in conditional-residual form `e = σ S ξ`, `S Sᵀ = V(θ)`, `ξ ~ N(0, I_n)`.  Each
statement is the corresponding linear-family theorem applied through
`MultilevelDesign.family_conditions`.

Part (a) (`√n(θ̂ − θ) = O_p(1)`):
* `ml_reml_a_projected_V123`, `ml_reml_a_whitened_V123`: (V1)–(V3) for `O_S` (`K = dim θ`) and
  `F` (`K = 0`);
* `ml_reml_a_covariance_bounded`: `‖V_n(θ)‖_op ≤ 1 + z² Σ_{l,k}‖E_{l,k}‖ Σ_k |θ_k|`;
* `ml_reml_a_whitening_expansion`: the whitening expansion with `K′ = 1 + dim θ`;
* `ml_reml_a_projected_smooth`, `ml_reml_a_whitened_smooth`: (E3) and (E4), finite `λ`;
* `ml_reml_a_whitened_indicator`: (E3) and (E4) for `F`, `λ = ∞`, under (D_{1/2});
* `ml_reml_a_projected_indicator`: (E3) and (E4) for `O_S`, `λ = ∞`, under (B) and (D_{1/4}).

Part (b) ((B) with `√n(φ(θ̂) − φ(θ)) = O_p(1)`, no rate for `θ̂`):
* `ml_reml_b_projected_V123`, `ml_reml_b_projected_V1'V2'`;
* `ml_reml_b_projected_smooth`, `ml_reml_b_projected_indicator` (under (D_{1/4}));
* for `F`, (E3) for every `λ` is `ml_reml_a_whitened_smooth`/`_indicator` (no `θ̂` enters) and
  (E4) under the whitening expansion is `MLREMLGeneralBLUP.whitened_E4_smooth_of_expansion` /
  `whitened_E4_indicator_of_expansion` with `G = D.G`, `L = D.L`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ResidualProcesses
namespace MLREMLGeneralProposition

open StochasticBounds RandomLMMKernels MLREMLGeneralMatrix MLREMLGeneralFamily
open MLREMLGeneralConditions MLREMLGeneralReplacement MLREMLGeneralBLUP
open MLREMLGeneralMultilevel LMMOracle GeneralProjection

variable {Ω I : Type*} [MeasurableSpace Ω]

/-- **`prop:ml-reml`(a): (V1)–(V3) for every `O_S` process**, `K = dim θ`. -/
theorem ml_reml_a_projected_V123
    {Lv : Type*} [Fintype Lv] [DecidableEq Lv] {Q : Lv → Type*}
    [∀ l, Fintype (Q l)] [∀ l, DecidableEq (Q l)] {K p : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (D : MultilevelDesign N Lv Q K) (z : ℝ) (hZ : ∀ m l, ‖D.Z m l‖ ≤ z)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ) (θ : Fin K → ℝ) (hθ : ∀ l, (D.Dθ l θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (D.G m) (lam (D.L m) θ))
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (σhat : ℕ → Ω → ℝ) (θhat : (m : ℕ) → Ω → Fin K → ℝ)
    (hθhat : ∀ m ω l, (D.Dθ l (θhat m ω)).PosSemidef)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hσr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * (σhat m ω - σ)))
    (hθr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (θhat m ω - θ)))
    (Sl : Finset Lv) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let y := fun m ω ↦ X m *ᵥ β + e m ω
    let d := fun m ω ↦ βhat m ω - β
    let yO := fun m ω ↦ X m *ᵥ β +
      predictor (D.G m) (lam (D.L m) θ) (lam (D.LS Sl m) θ) *ᵥ e m ω
    let yhatO := fun m ω ↦ X m *ᵥ βhat m ω +
      predictor (D.G m) (lam (D.L m) (θhat m ω)) (lam (D.LS Sl m) (θhat m ω)) *ᵥ
        (y m ω - X m *ᵥ βhat m ω)
    let ebar := fun m ω ↦ σ⁻¹ • (residualMatrix (D.G m) *ᵥ (e m ω - X m *ᵥ d m ω))
    ∃ (M : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CM : ℝ)
      (γ : (m : ℕ) → Ω → Fin K → ℝ) (u : (m : ℕ) → Ω → Fin K → Fin (N m) → ℝ)
      (r : (m : ℕ) → Ω → Fin (N m) → ℝ)
      (Γ : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
      (BX : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CB : ℝ),
      (∀ m ω, yhatO m ω = yO m ω + M m *ᵥ d m ω + ∑ k, γ m ω k • u m ω k + r m ω) ∧
      0 ≤ CM ∧
      (∀ m (v : Fin p → ℝ), ∑ i, ((M m *ᵥ v) i) ^ 2 ≤ CM ^ 2 * (N m : ℝ) * ∑ j, (v j) ^ 2) ∧
      Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • γ m ω) ∧
      Bounded (fun _ ↦ P) (fun m ω (k : Fin K) ↦ (N m : ℝ)⁻¹ * ∑ i, (u m ω k i) ^ 2) ∧
      Small (fun _ ↦ P) (fun m ω ↦ Real.sqrt (∑ i, (r m ω i) ^ 2)) ∧
      (∀ m ω, ebar m ω = Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω) ∧
      (∀ m (x : Fin (N m) → ℝ), ((Γ m)ᵀ *ᵥ x) ⬝ᵥ ((Γ m)ᵀ *ᵥ x) ≤ x ⬝ᵥ x) ∧
      (∀ m, Measurable (yO m)) ∧ (∀ m, Measurable (u m)) ∧
      (∀ m, IndepFun (fun ω ↦ (yO m ω, u m ω)) (fun ω ↦ Γ m *ᵥ ξ m ω) P) ∧
      0 ≤ CB ∧
      (∀ m (v : Fin p → ℝ), ∑ i, ((BX m *ᵥ v) i) ^ 2 ≤ CB ^ 2 * (N m : ℝ) * ∑ j, (v j) ^ 2) := by
  obtain ⟨hLT, hLST, hb, hLb, hLSb, hpsd⟩ := D.family_conditions Sl z hZ
  have hθ' : ∀ m, (lam (D.L m) θ).PosSemidef := fun m ↦ hpsd m θ hθ
  have hθhat' : ∀ m ω, (lam (D.L m) (θhat m ω)).PosSemidef := fun m ω ↦ hpsd m _ (hθhat m ω)
  exact projected_V123 P N hN D.J K p D.G D.L (D.LS Sl) hLT hLST _ hb hLb hLSb X CX hX β σ hσ θ hθ'
    ξ hξm hξ S hS βhat θhat hθhat' hd hθr

/-- **`prop:ml-reml`(a): (V1)–(V3) for the `F` process**, `K = 0`. -/
theorem ml_reml_a_whitened_V123
    {Lv : Type*} [Fintype Lv] [DecidableEq Lv] {Q : Lv → Type*}
    [∀ l, Fintype (Q l)] [∀ l, DecidableEq (Q l)] {K p : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (D : MultilevelDesign N Lv Q K) (z : ℝ) (hZ : ∀ m l, ‖D.Z m l‖ ≤ z)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ) (θ : Fin K → ℝ) (hθ : ∀ l, (D.Dθ l θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (D.G m) (lam (D.L m) θ))
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (σhat : ℕ → Ω → ℝ) (θhat : (m : ℕ) → Ω → Fin K → ℝ)
    (hθhat : ∀ m ω l, (D.Dθ l (θhat m ω)).PosSemidef)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hσr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * (σhat m ω - σ))) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let d := fun m ω ↦ βhat m ω - β
    let Wh := fun m (θ' : Fin K → ℝ) ↦ LMMWhitening.whitening (D.G m) (lam (D.L m) θ')
    let ebar := fun m ω ↦ σ⁻¹ • (Wh m θ *ᵥ (e m ω - X m *ᵥ d m ω))
    ∃ (Γ : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
      (BX : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CM CB : ℝ),
      (∀ m ω, X m *ᵥ βhat m ω = X m *ᵥ β + X m *ᵥ d m ω) ∧
      0 ≤ CM ∧
      (∀ m (v : Fin p → ℝ), ∑ i, ((X m *ᵥ v) i) ^ 2 ≤ CM ^ 2 * (N m : ℝ) * ∑ j, (v j) ^ 2) ∧
      (∀ m ω, ebar m ω = Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω) ∧
      (∀ m (x : Fin (N m) → ℝ), ((Γ m)ᵀ *ᵥ x) ⬝ᵥ ((Γ m)ᵀ *ᵥ x) ≤ x ⬝ᵥ x) ∧
      (∀ m, Measurable (fun (_ : Ω) ↦ X m *ᵥ β)) ∧
      (∀ m, IndepFun (fun (_ : Ω) ↦ X m *ᵥ β) (fun ω ↦ Γ m *ᵥ ξ m ω) P) ∧
      0 ≤ CB ∧
      (∀ m (v : Fin p → ℝ), ∑ i, ((BX m *ᵥ v) i) ^ 2 ≤ CB ^ 2 * (N m : ℝ) * ∑ j, (v j) ^ 2) := by
  obtain ⟨-, -, -, -, -, hpsd⟩ := D.family_conditions ∅ z hZ
  exact whitened_V123 P N D.J K p D.G D.L X CX hX β σ hσ θ (fun m ↦ hpsd m θ hθ) ξ S hS βhat

/-- **`prop:ml-reml`(a): `‖V_n(θ)‖_op` is bounded uniformly in `n`** (and so is `‖S‖_op`). -/
theorem ml_reml_a_covariance_bounded
    {Lv : Type*} [Fintype Lv] [DecidableEq Lv] {Q : Lv → Type*}
    [∀ l, Fintype (Q l)] [∀ l, DecidableEq (Q l)] {K p : ℕ}
    {N : ℕ → ℕ} (D : MultilevelDesign N Lv Q K) (z : ℝ) (hZ : ∀ m l, ‖D.Z m l‖ ≤ z)
    (θ : Fin K → ℝ) (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (D.G m) (lam (D.L m) θ)) :
    (∀ m, ‖relativeCovariance (D.G m) (lam (D.L m) θ)‖ ≤ 1 + z ^ 2 * D.ebound * ∑ k, |θ k|) ∧
      ∀ m, ‖S m‖ ≤ Real.sqrt (1 + z ^ 2 * D.ebound * ∑ k, |θ k|) := by
  obtain ⟨-, -, -, hLb, -, -⟩ := D.family_conditions ∅ z hZ
  exact relCov_norm_bounded D.G D.L _ hLb θ S hS

/-- **`prop:ml-reml`(a): the whitening expansion** with `K′ = 1 + dim θ`, `γ' = (σ̂ − σ, θ̂ − θ)`,
deterministic `M'_0 = −σ⁻² V^{-1/2}`, `M'_{k+1} = σ⁻¹ ∂_k V^{-1/2}` bounded in operator norm,
`n ‖R_n‖_op = O_p(1)`, and the hypotheses of `covariance_replacement_smooth`/`_indicator`. -/
theorem ml_reml_a_whitening_expansion
    {Lv : Type*} [Fintype Lv] [DecidableEq Lv] {Q : Lv → Type*}
    [∀ l, Fintype (Q l)] [∀ l, DecidableEq (Q l)] {K p : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (D : MultilevelDesign N Lv Q K) (z : ℝ) (hZ : ∀ m l, ‖D.Z m l‖ ≤ z)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ) (θ : Fin K → ℝ) (hθ : ∀ l, (D.Dθ l θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (D.G m) (lam (D.L m) θ))
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (σhat : ℕ → Ω → ℝ) (θhat : (m : ℕ) → Ω → Fin K → ℝ)
    (hθhat : ∀ m ω l, (D.Dθ l (θhat m ω)).PosSemidef)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hσr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * (σhat m ω - σ)))
    (hθr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (θhat m ω - θ))) :
    let W := fun m (θ' : Fin K → ℝ) ↦ LMMWhitening.whitening (D.G m) (lam (D.L m) θ')
    ∃ (γ' : (m : ℕ) → Ω → Fin (K + 1) → ℝ)
      (M' : (m : ℕ) → Fin (K + 1) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
      (Rn : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (N m)) ℝ) (C₀ C CMX : ℝ) (ρ : ℕ → Ω → ℝ),
      (∀ m ω, (σhat m ω)⁻¹ • W m (θhat m ω) - σ⁻¹ • W m θ =
        ∑ k, γ' m ω k • M' m k + Rn m ω) ∧
      (∀ m ω, γ' m ω 0 = σhat m ω - σ) ∧ (∀ m ω k, γ' m ω k.succ = θhat m ω k - θ k) ∧
      (∀ m, M' m 0 = -(σ ^ 2)⁻¹ • W m θ) ∧
      (∀ m k, M' m k.succ = σ⁻¹ • dW (D.G m) (D.L m) θ k) ∧
      Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • γ' m ω) ∧
      0 ≤ C₀ ∧ (∀ m k, ‖M' m k‖ ≤ C₀) ∧
      Bounded (fun _ ↦ P) (fun m ω ↦ (N m : ℝ) * ‖Rn m ω‖) ∧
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
  obtain ⟨hLT, -, hb, hLb, -, hpsd⟩ := D.family_conditions ∅ z hZ
  exact whitening_expansion_conditions P N hN D.J K p D.G D.L hLT _ hb hLb X CX hX σ hσ θ
    (fun m ↦ hpsd m θ hθ) S hS σhat θhat (fun m ω ↦ hpsd m _ (hθhat m ω)) hσr hθr

/-- **`prop:ml-reml`(a): (E3) and (E4) for every `O_S` process, every finite `λ`.** -/
theorem ml_reml_a_projected_smooth
    {Lv : Type*} [Fintype Lv] [DecidableEq Lv] {Q : Lv → Type*}
    [∀ l, Fintype (Q l)] [∀ l, DecidableEq (Q l)] {K p : ℕ}
    (t : I → ℝ) (lw : ℝ) (hlw : 0 < lw)
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (D : MultilevelDesign N Lv Q K) (z : ℝ) (hZ : ∀ m l, ‖D.Z m l‖ ≤ z)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ) (θ : Fin K → ℝ) (hθ : ∀ l, (D.Dθ l θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (D.G m) (lam (D.L m) θ))
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (σhat : ℕ → Ω → ℝ) (θhat : (m : ℕ) → Ω → Fin K → ℝ)
    (hθhat : ∀ m ω l, (D.Dθ l (θhat m ω)).PosSemidef)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hσr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * (σhat m ω - σ)))
    (hθr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (θhat m ω - θ)))
    (Sl : Finset Lv) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let y := fun m ω ↦ X m *ᵥ β + e m ω
    let d := fun m ω ↦ βhat m ω - β
    let yO := fun m ω ↦ X m *ᵥ β +
      predictor (D.G m) (lam (D.L m) θ) (lam (D.LS Sl m) θ) *ᵥ e m ω
    let yhatO := fun m ω ↦ X m *ᵥ βhat m ω +
      predictor (D.G m) (lam (D.L m) (θhat m ω)) (lam (D.LS Sl m) (θhat m ω)) *ᵥ
        (y m ω - X m *ᵥ βhat m ω)
    let ebar := fun m ω ↦ σ⁻¹ • (residualMatrix (D.G m) *ᵥ (e m ω - X m *ᵥ d m ω))
    let w := QuinticSmoothing.weight lw hlw
    Small (fun _ ↦ P) (fun m ω ↦ SmoothMatrices.path w t (yhatO m ω) (ebar m ω) -
      SmoothMatrices.path w t (yO m ω) (ebar m ω)) ∧
    Small (fun _ ↦ P) (fun m ω ↦ SmoothMatrices.path w t (yhatO m ω)
      (((σhat m ω)⁻¹ • residualMatrix (D.G m) - σ⁻¹ • residualMatrix (D.G m)) *ᵥ
        (e m ω - X m *ᵥ d m ω))) := by
  obtain ⟨hLT, hLST, hb, hLb, hLSb, hpsd⟩ := D.family_conditions Sl z hZ
  have hθ' : ∀ m, (lam (D.L m) θ).PosSemidef := fun m ↦ hpsd m θ hθ
  have hθhat' : ∀ m ω, (lam (D.L m) (θhat m ω)).PosSemidef := fun m ω ↦ hpsd m _ (hθhat m ω)
  exact ⟨projected_E3_smooth P t lw hlw N hN D.J K p D.G D.L (D.LS Sl) hLT hLST _ hb hLb hLSb X CX
    hX β σ hσ θ hθ' ξ hξm hξ S hS βhat θhat hθhat' hd hθr,
    projected_E4_smooth P t lw hlw N hN D.J K p D.G D.L (D.LS Sl) hLT hLST _ hb hLb hLSb X CX hX β
      σ hσ θ hθ' ξ hξm hξ S hS βhat σhat θhat hθhat' hd hσr hθr⟩

/-- **`prop:ml-reml`(a): (E3) and (E4) for the `F` process, every finite `λ`.** -/
theorem ml_reml_a_whitened_smooth
    {Lv : Type*} [Fintype Lv] [DecidableEq Lv] {Q : Lv → Type*}
    [∀ l, Fintype (Q l)] [∀ l, DecidableEq (Q l)] {K p : ℕ}
    (t : I → ℝ) (lw : ℝ) (hlw : 0 < lw)
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (D : MultilevelDesign N Lv Q K) (z : ℝ) (hZ : ∀ m l, ‖D.Z m l‖ ≤ z)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ) (θ : Fin K → ℝ) (hθ : ∀ l, (D.Dθ l θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (D.G m) (lam (D.L m) θ))
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (σhat : ℕ → Ω → ℝ) (θhat : (m : ℕ) → Ω → Fin K → ℝ)
    (hθhat : ∀ m ω l, (D.Dθ l (θhat m ω)).PosSemidef)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hσr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * (σhat m ω - σ)))
    (hθr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (θhat m ω - θ))) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let d := fun m ω ↦ βhat m ω - β
    let Wh := fun m (θ' : Fin K → ℝ) ↦ LMMWhitening.whitening (D.G m) (lam (D.L m) θ')
    let ebar := fun m ω ↦ σ⁻¹ • (Wh m θ *ᵥ (e m ω - X m *ᵥ d m ω))
    let w := QuinticSmoothing.weight lw hlw
    Small (fun _ ↦ P) (fun m ω ↦ SmoothMatrices.path w t (X m *ᵥ βhat m ω) (ebar m ω) -
      SmoothMatrices.path w t (X m *ᵥ β) (ebar m ω)) ∧
    Small (fun _ ↦ P) (fun m ω ↦ SmoothMatrices.path w t (X m *ᵥ βhat m ω)
      (((σhat m ω)⁻¹ • Wh m (θhat m ω) - σ⁻¹ • Wh m θ) *ᵥ (e m ω - X m *ᵥ d m ω))) := by
  obtain ⟨hLT, -, hb, hLb, -, hpsd⟩ := D.family_conditions ∅ z hZ
  exact ⟨whitened_E3_smooth P t lw hlw N hN D.J K p D.G D.L X CX hX β σ hσ θ (fun m ↦ hpsd m θ hθ)
    ξ hξm hξ S hS βhat hd,
    whitened_E4_smooth P (QuinticSmoothing.weight lw hlw) (15 * lw / 8) (by positivity)
      (fun x y ↦ TextFacts.abs_sigma_sub_le lw hlw.le x y) t N hN D.J K p D.G D.L hLT _ hb hLb X
      CX hX β σ hσ θ (fun m ↦ hpsd m θ hθ) ξ hξm hξ S hS βhat σhat θhat
      (fun m ω ↦ hpsd m _ (hθhat m ω)) hd hσr hθr⟩

/-- **`prop:ml-reml`(a): (E3) and (E4) for the `F` process, `λ = ∞`, under (D_{1/2}).** -/
theorem ml_reml_a_whitened_indicator
    {Lv : Type*} [Fintype Lv] [DecidableEq Lv] {Q : Lv → Type*}
    [∀ l, Fintype (Q l)] [∀ l, DecidableEq (Q l)] {K p : ℕ}
    (t : I → ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (D : MultilevelDesign N Lv Q K) (z : ℝ) (hZ : ∀ m l, ‖D.Z m l‖ ≤ z)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ) (θ : Fin K → ℝ) (hθ : ∀ l, (D.Dθ l θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (D.G m) (lam (D.L m) θ))
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (σhat : ℕ → Ω → ℝ) (θhat : (m : ℕ) → Ω → Fin K → ℝ)
    (hθhat : ∀ m ω l, (D.Dθ l (θhat m ω)).PosSemidef)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hσr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * (σhat m ω - σ)))
    (hθr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (θhat m ω - θ)))
    (hband : ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ᶠ m in atTop, ∀ s : ℝ,
      ((Finset.univ.filter (fun i ↦ |(X m *ᵥ β) i - s| ≤ c / Real.sqrt (N m : ℝ))).card : ℝ) ≤
        C * Real.sqrt (N m : ℝ)) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let d := fun m ω ↦ βhat m ω - β
    let Wh := fun m (θ' : Fin K → ℝ) ↦ LMMWhitening.whitening (D.G m) (lam (D.L m) θ')
    let ebar := fun m ω ↦ σ⁻¹ • (Wh m θ *ᵥ (e m ω - X m *ᵥ d m ω))
    Small (fun _ ↦ P) (fun m ω ↦ LMMGlobalOracle.oraclePath t (X m *ᵥ βhat m ω) (ebar m ω) -
      LMMGlobalOracle.oraclePath t (X m *ᵥ β) (ebar m ω)) ∧
    Small (fun _ ↦ P) (fun m ω ↦ LMMGlobalOracle.oraclePath t (X m *ᵥ βhat m ω)
      (((σhat m ω)⁻¹ • Wh m (θhat m ω) - σ⁻¹ • Wh m θ) *ᵥ (e m ω - X m *ᵥ d m ω))) := by
  obtain ⟨hLT, -, hb, hLb, -, hpsd⟩ := D.family_conditions ∅ z hZ
  exact ⟨whitened_E3_indicator P t N hN D.J K p D.G D.L X CX hX β σ hσ θ (fun m ↦ hpsd m θ hθ) ξ
    hξm hξ S hS βhat hd hband,
    whitened_E4_indicator P t N hN D.J K p D.G D.L hLT _ hb hLb X CX hX β σ hσ θ
      (fun m ↦ hpsd m θ hθ) ξ hξm hξ S hS βhat σhat θhat (fun m ω ↦ hpsd m _ (hθhat m ω)) hd hσr
      hθr hband⟩

/-- **`prop:ml-reml`(a): (E3) and (E4) for `O_S`, `λ = ∞`, under (B) and (D_{1/4})**: the
Lipschitz property in (B) and `√n(θ̂ − θ) = O_p(1)` give the root-`n` rate of the coefficients. -/
theorem ml_reml_a_projected_indicator
    {Lv : Type*} [Fintype Lv] [DecidableEq Lv] {Q : Lv → Type*}
    [∀ l, Fintype (Q l)] [∀ l, DecidableEq (Q l)] {K p KH : ℕ}
    (t : I → ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (D : MultilevelDesign N Lv Q K) (z : ℝ) (hZ : ∀ m l, ‖D.Z m l‖ ≤ z)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ) (θ : Fin K → ℝ) (hθ : ∀ l, (D.Dθ l θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (D.G m) (lam (D.L m) θ))
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (σhat : ℕ → Ω → ℝ) (θhat : (m : ℕ) → Ω → Fin K → ℝ)
    (hθhat : ∀ m ω l, (D.Dθ l (θhat m ω)).PosSemidef)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hσr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * (σhat m ω - σ)))
    (hθr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (θhat m ω - θ)))
    (Sl : Finset Lv)
    -- condition (B)
    (Ab : (m : ℕ) → Fin KH → Matrix (Fin (N m)) (Fin (N m)) ℝ) (a a₁ : ℝ) (ha : 0 ≤ a)
    (ha₁ : 0 ≤ a₁) (hAop : ∀ m k, ‖Ab m k‖ ≤ a) (hArow : ∀ m k i, ∑ j, |Ab m k i j| ≤ a₁)
    (hAcol : ∀ m k,
      residualMatrix (D.G m) * relativeCovariance (D.G m) (lam (D.L m) θ) * (Ab m k)ᵀ = 0)
    (φ : (m : ℕ) → Fin KH → (Fin K → ℝ) → ℝ) (φbar : ℝ)
    (hBrep : ∀ m (θ' : Fin K → ℝ), (∀ l, (D.Dθ l θ').PosSemidef) →
      predictor (D.G m) (lam (D.L m) θ') (lam (D.LS Sl m) θ') = ∑ k, φ m k θ' • Ab m k)
    (hBbdd : ∀ m k (θ' : Fin K → ℝ), (∀ l, (D.Dθ l θ').PosSemidef) → |φ m k θ'| ≤ φbar)
    (Lφ : ℝ) (hBlip : ∀ m k (θ₁ θ₂ : Fin K → ℝ), (∀ l, (D.Dθ l θ₁).PosSemidef) →
      (∀ l, (D.Dθ l θ₂).PosSemidef) → |φ m k θ₁ - φ m k θ₂| ≤ Lφ * ∑ j, |θ₁ j - θ₂ j|)
    (hband : ∀ c' : ℝ, 0 < c' → ∃ C : ℝ, Tendsto (fun m ↦ P {ω | ∃ s : ℝ,
        C * (N m : ℝ) ^ ((3:ℝ)/4) <
          ((Finset.univ.filter (fun i ↦
            |(X m *ᵥ β + predictor (D.G m) (lam (D.L m) θ) (lam (D.LS Sl m) θ) *ᵥ
              (σ • (S m *ᵥ ξ m ω))) i - s| ≤ c' * (N m : ℝ) ^ (-(1:ℝ)/4))).card : ℝ)})
        atTop (𝓝 0)) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let y := fun m ω ↦ X m *ᵥ β + e m ω
    let d := fun m ω ↦ βhat m ω - β
    let yO := fun m ω ↦ X m *ᵥ β +
      predictor (D.G m) (lam (D.L m) θ) (lam (D.LS Sl m) θ) *ᵥ e m ω
    let yhatO := fun m ω ↦ X m *ᵥ βhat m ω +
      predictor (D.G m) (lam (D.L m) (θhat m ω)) (lam (D.LS Sl m) (θhat m ω)) *ᵥ
        (y m ω - X m *ᵥ βhat m ω)
    let ebar := fun m ω ↦ σ⁻¹ • (residualMatrix (D.G m) *ᵥ (e m ω - X m *ᵥ d m ω))
    Small (fun _ ↦ P) (fun m ω ↦ LMMGlobalOracle.oraclePath t (yhatO m ω) (ebar m ω) -
      LMMGlobalOracle.oraclePath t (yO m ω) (ebar m ω)) ∧
    Small (fun _ ↦ P) (fun m ω ↦ LMMGlobalOracle.oraclePath t (yhatO m ω)
      (((σhat m ω)⁻¹ • residualMatrix (D.G m) - σ⁻¹ • residualMatrix (D.G m)) *ᵥ
        (e m ω - X m *ᵥ d m ω))) := by
  obtain ⟨hLT, hLST, hb, hLb, hLSb, hpsd⟩ := D.family_conditions Sl z hZ
  have hθ' : ∀ m, (lam (D.L m) θ).PosSemidef := fun m ↦ hpsd m θ hθ
  have hθhat' : ∀ m ω, (lam (D.L m) (θhat m ω)).PosSemidef := fun m ω ↦ hpsd m _ (hθhat m ω)
  exact ⟨projected_E3_indicator_of_B P t N hN D.J K p KH D.G D.L (D.LS Sl) hLT hLST _ hLb X CX hX β
    σ hσ θ hθ' ξ hξm hξ S hS βhat θhat Ab a ha hAop a₁ ha₁ hArow hAcol φ φbar Lφ
    (fun m ω k ↦ hBbdd m k _ (hθhat m ω)) (fun m ω k ↦ hBlip m k _ _ (hθhat m ω) hθ)
    (fun m ↦ hBrep m θ hθ) (fun m ω ↦ hBrep m _ (hθhat m ω)) hd hθr hband,
    projected_E4_indicator_of_B P t N hN D.J K p KH D.G D.L (D.LS Sl) hLT hLST _ hLb X CX hX β σ hσ
      θ hθ' ξ hξm hξ S hS βhat σhat θhat Ab a ha hAop a₁ ha₁ hArow hAcol φ φbar Lφ
      (fun m ω k ↦ hBbdd m k _ (hθhat m ω)) (fun m ω k ↦ hBlip m k _ _ (hθhat m ω) hθ)
      (fun m ↦ hBrep m θ hθ) (fun m ω ↦ hBrep m _ (hθhat m ω)) hd hσr hθr hband⟩

/-- **`prop:ml-reml`(b): (V1)–(V3) for every `O_S` process under (B)**, with
`γ_k = φ_k(θ̂) − φ_k(θ)`, `u_k = A_k e`; no rate for `θ̂` itself. -/
theorem ml_reml_b_projected_V123
    {Lv : Type*} [Fintype Lv] [DecidableEq Lv] {Q : Lv → Type*}
    [∀ l, Fintype (Q l)] [∀ l, DecidableEq (Q l)] {K p KH : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (D : MultilevelDesign N Lv Q K) (z : ℝ) (hZ : ∀ m l, ‖D.Z m l‖ ≤ z)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ) (θ : Fin K → ℝ) (hθ : ∀ l, (D.Dθ l θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (D.G m) (lam (D.L m) θ))
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (σhat : ℕ → Ω → ℝ) (θhat : (m : ℕ) → Ω → Fin K → ℝ)
    (hθhat : ∀ m ω l, (D.Dθ l (θhat m ω)).PosSemidef)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hσr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * (σhat m ω - σ)))
    (Sl : Finset Lv)
    -- condition (B)
    (Ab : (m : ℕ) → Fin KH → Matrix (Fin (N m)) (Fin (N m)) ℝ) (a a₁ : ℝ) (ha : 0 ≤ a)
    (ha₁ : 0 ≤ a₁) (hAop : ∀ m k, ‖Ab m k‖ ≤ a) (hArow : ∀ m k i, ∑ j, |Ab m k i j| ≤ a₁)
    (hAcol : ∀ m k,
      residualMatrix (D.G m) * relativeCovariance (D.G m) (lam (D.L m) θ) * (Ab m k)ᵀ = 0)
    (φ : (m : ℕ) → Fin KH → (Fin K → ℝ) → ℝ) (φbar : ℝ)
    (hBrep : ∀ m (θ' : Fin K → ℝ), (∀ l, (D.Dθ l θ').PosSemidef) →
      predictor (D.G m) (lam (D.L m) θ') (lam (D.LS Sl m) θ') = ∑ k, φ m k θ' • Ab m k)
    (hBbdd : ∀ m k (θ' : Fin K → ℝ), (∀ l, (D.Dθ l θ').PosSemidef) → |φ m k θ'| ≤ φbar)
    (hφr : Bounded (fun _ ↦ P)
      (fun m ω ↦ Real.sqrt (N m : ℝ) • (fun k ↦ φ m k (θhat m ω) - φ m k θ))) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let y := fun m ω ↦ X m *ᵥ β + e m ω
    let d := fun m ω ↦ βhat m ω - β
    let yO := fun m ω ↦ X m *ᵥ β +
      predictor (D.G m) (lam (D.L m) θ) (lam (D.LS Sl m) θ) *ᵥ e m ω
    let yhatO := fun m ω ↦ X m *ᵥ βhat m ω +
      predictor (D.G m) (lam (D.L m) (θhat m ω)) (lam (D.LS Sl m) (θhat m ω)) *ᵥ
        (y m ω - X m *ᵥ βhat m ω)
    let ebar := fun m ω ↦ σ⁻¹ • (residualMatrix (D.G m) *ᵥ (e m ω - X m *ᵥ d m ω))
    ∃ (M : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CM : ℝ)
      (γ : (m : ℕ) → Ω → Fin KH → ℝ) (u : (m : ℕ) → Ω → Fin KH → Fin (N m) → ℝ)
      (r : (m : ℕ) → Ω → Fin (N m) → ℝ)
      (Γ : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
      (BX : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CB : ℝ),
      (∀ m ω, yhatO m ω = yO m ω + M m *ᵥ d m ω + ∑ k, γ m ω k • u m ω k + r m ω) ∧
      (∀ m ω k, γ m ω k = φ m k (θhat m ω) - φ m k θ) ∧ (∀ m ω k, u m ω k = Ab m k *ᵥ e m ω) ∧
      0 ≤ CM ∧
      (∀ m (v : Fin p → ℝ), ∑ i, ((M m *ᵥ v) i) ^ 2 ≤ CM ^ 2 * (N m : ℝ) * ∑ j, (v j) ^ 2) ∧
      Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • γ m ω) ∧
      Bounded (fun _ ↦ P) (fun m ω (k : Fin KH) ↦ (N m : ℝ)⁻¹ * ∑ i, (u m ω k i) ^ 2) ∧
      Small (fun _ ↦ P) (fun m ω ↦ Real.sqrt (∑ i, (r m ω i) ^ 2)) ∧
      (∀ m ω, ebar m ω = Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω) ∧
      (∀ m (x : Fin (N m) → ℝ), ((Γ m)ᵀ *ᵥ x) ⬝ᵥ ((Γ m)ᵀ *ᵥ x) ≤ x ⬝ᵥ x) ∧
      (∀ m, Measurable (yO m)) ∧ (∀ m, Measurable (u m)) ∧
      (∀ m, IndepFun (fun ω ↦ (yO m ω, u m ω)) (fun ω ↦ Γ m *ᵥ ξ m ω) P) ∧
      0 ≤ CB ∧
      (∀ m (v : Fin p → ℝ), ∑ i, ((BX m *ᵥ v) i) ^ 2 ≤ CB ^ 2 * (N m : ℝ) * ∑ j, (v j) ^ 2) := by
  obtain ⟨hLT, hLST, hb, hLb, hLSb, hpsd⟩ := D.family_conditions Sl z hZ
  have hθ' : ∀ m, (lam (D.L m) θ).PosSemidef := fun m ↦ hpsd m θ hθ
  have hθhat' : ∀ m ω, (lam (D.L m) (θhat m ω)).PosSemidef := fun m ω ↦ hpsd m _ (hθhat m ω)
  exact blup_V123 P N hN D.J K p KH D.G D.L (D.LS Sl) hLT hLST _ hb hLb hLSb X CX hX β σ hσ θ hθ' ξ
    hξm hξ S hS βhat θhat Ab a ha hAop hAcol φ (fun m ↦ hBrep m θ hθ)
    (fun m ω ↦ hBrep m _ (hθhat m ω)) hd hφr

/-- **`prop:ml-reml`(b): (V1′)–(V2′) for every `O_S` process under (B)**, `κ = 1/4`. -/
theorem ml_reml_b_projected_V1'V2'
    {Lv : Type*} [Fintype Lv] [DecidableEq Lv] {Q : Lv → Type*}
    [∀ l, Fintype (Q l)] [∀ l, DecidableEq (Q l)] {K p KH : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (D : MultilevelDesign N Lv Q K) (z : ℝ) (hZ : ∀ m l, ‖D.Z m l‖ ≤ z)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ) (θ : Fin K → ℝ) (hθ : ∀ l, (D.Dθ l θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (D.G m) (lam (D.L m) θ))
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (σhat : ℕ → Ω → ℝ) (θhat : (m : ℕ) → Ω → Fin K → ℝ)
    (hθhat : ∀ m ω l, (D.Dθ l (θhat m ω)).PosSemidef)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hσr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * (σhat m ω - σ)))
    (Sl : Finset Lv)
    -- condition (B)
    (Ab : (m : ℕ) → Fin KH → Matrix (Fin (N m)) (Fin (N m)) ℝ) (a a₁ : ℝ) (ha : 0 ≤ a)
    (ha₁ : 0 ≤ a₁) (hAop : ∀ m k, ‖Ab m k‖ ≤ a) (hArow : ∀ m k i, ∑ j, |Ab m k i j| ≤ a₁)
    (hAcol : ∀ m k,
      residualMatrix (D.G m) * relativeCovariance (D.G m) (lam (D.L m) θ) * (Ab m k)ᵀ = 0)
    (φ : (m : ℕ) → Fin KH → (Fin K → ℝ) → ℝ) (φbar : ℝ)
    (hBrep : ∀ m (θ' : Fin K → ℝ), (∀ l, (D.Dθ l θ').PosSemidef) →
      predictor (D.G m) (lam (D.L m) θ') (lam (D.LS Sl m) θ') = ∑ k, φ m k θ' • Ab m k)
    (hBbdd : ∀ m k (θ' : Fin K → ℝ), (∀ l, (D.Dθ l θ').PosSemidef) → |φ m k θ'| ≤ φbar)
    (hφr : Bounded (fun _ ↦ P)
      (fun m ω ↦ Real.sqrt (N m : ℝ) • (fun k ↦ φ m k (θhat m ω) - φ m k θ))) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let y := fun m ω ↦ X m *ᵥ β + e m ω
    let d := fun m ω ↦ βhat m ω - β
    let yO := fun m ω ↦ X m *ᵥ β +
      predictor (D.G m) (lam (D.L m) θ) (lam (D.LS Sl m) θ) *ᵥ e m ω
    let yhatO := fun m ω ↦ X m *ᵥ βhat m ω +
      predictor (D.G m) (lam (D.L m) (θhat m ω)) (lam (D.LS Sl m) (θhat m ω)) *ᵥ
        (y m ω - X m *ᵥ βhat m ω)
    let ebar := fun m ω ↦ σ⁻¹ • (residualMatrix (D.G m) *ᵥ (e m ω - X m *ᵥ d m ω))
    let ζ : (m : ℕ) → Ω → Fin p ⊕ Fin KH ⊕ (Fin KH × Fin p) → ℝ := fun m ω ↦
      Sum.elim (d m ω) (Sum.elim (fun k ↦ φ m k (θhat m ω) - φ m k θ)
        (fun kj ↦ φ m kj.1 (θhat m ω) * d m ω kj.2))
    let Wr : (m : ℕ) → Ω → Fin (N m) → Fin p ⊕ Fin KH ⊕ (Fin KH × Fin p) → ℝ := fun m ω i ↦
      Sum.elim (fun j ↦ X m i j) (Sum.elim (fun k ↦ (Ab m k *ᵥ e m ω) i)
        (fun kj ↦ -((Ab m kj.1 * X m) i kj.2)))
    (∀ m ω, yhatO m ω = yO m ω + fun i ↦ Wr m ω i ⬝ᵥ ζ m ω) ∧
    Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • ζ m ω) ∧
    Bounded (fun _ ↦ P) (fun m ω ↦ ((N m : ℝ) ^ ((1:ℝ) / 4))⁻¹ * ‖Wr m ω‖) ∧
    (∀ m, Measurable (Wr m)) ∧
    (∀ m, IndepFun (fun ω ↦ (yO m ω, Wr m ω))
      (fun ω ↦ (residualMatrix (D.G m) * S m) *ᵥ ξ m ω) P) := by
  obtain ⟨hLT, hLST, hb, hLb, hLSb, hpsd⟩ := D.family_conditions Sl z hZ
  have hθ' : ∀ m, (lam (D.L m) θ).PosSemidef := fun m ↦ hpsd m θ hθ
  have hθhat' : ∀ m ω, (lam (D.L m) (θhat m ω)).PosSemidef := fun m ω ↦ hpsd m _ (hθhat m ω)
  exact blup_V1'V2' P N hN D.J K p KH D.G D.L (D.LS Sl) hLT hLST _ hLb X CX hX β σ hσ θ hθ' ξ hξm
    hξ S hS βhat θhat Ab a ha hAop a₁ ha₁ hArow hAcol φ φbar (fun m ω k ↦ hBbdd m k _ (hθhat m ω))
    (fun m ↦ hBrep m θ hθ) (fun m ω ↦ hBrep m _ (hθhat m ω)) hd hφr

/-- **`prop:ml-reml`(b): (E3) and (E4) for every `O_S` process under (B), every finite `λ`.** -/
theorem ml_reml_b_projected_smooth
    {Lv : Type*} [Fintype Lv] [DecidableEq Lv] {Q : Lv → Type*}
    [∀ l, Fintype (Q l)] [∀ l, DecidableEq (Q l)] {K p KH : ℕ}
    (t : I → ℝ) (lw : ℝ) (hlw : 0 < lw)
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (D : MultilevelDesign N Lv Q K) (z : ℝ) (hZ : ∀ m l, ‖D.Z m l‖ ≤ z)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ) (θ : Fin K → ℝ) (hθ : ∀ l, (D.Dθ l θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (D.G m) (lam (D.L m) θ))
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (σhat : ℕ → Ω → ℝ) (θhat : (m : ℕ) → Ω → Fin K → ℝ)
    (hθhat : ∀ m ω l, (D.Dθ l (θhat m ω)).PosSemidef)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hσr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * (σhat m ω - σ)))
    (Sl : Finset Lv)
    -- condition (B)
    (Ab : (m : ℕ) → Fin KH → Matrix (Fin (N m)) (Fin (N m)) ℝ) (a a₁ : ℝ) (ha : 0 ≤ a)
    (ha₁ : 0 ≤ a₁) (hAop : ∀ m k, ‖Ab m k‖ ≤ a) (hArow : ∀ m k i, ∑ j, |Ab m k i j| ≤ a₁)
    (hAcol : ∀ m k,
      residualMatrix (D.G m) * relativeCovariance (D.G m) (lam (D.L m) θ) * (Ab m k)ᵀ = 0)
    (φ : (m : ℕ) → Fin KH → (Fin K → ℝ) → ℝ) (φbar : ℝ)
    (hBrep : ∀ m (θ' : Fin K → ℝ), (∀ l, (D.Dθ l θ').PosSemidef) →
      predictor (D.G m) (lam (D.L m) θ') (lam (D.LS Sl m) θ') = ∑ k, φ m k θ' • Ab m k)
    (hBbdd : ∀ m k (θ' : Fin K → ℝ), (∀ l, (D.Dθ l θ').PosSemidef) → |φ m k θ'| ≤ φbar)
    (hφr : Bounded (fun _ ↦ P)
      (fun m ω ↦ Real.sqrt (N m : ℝ) • (fun k ↦ φ m k (θhat m ω) - φ m k θ))) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let y := fun m ω ↦ X m *ᵥ β + e m ω
    let d := fun m ω ↦ βhat m ω - β
    let yO := fun m ω ↦ X m *ᵥ β +
      predictor (D.G m) (lam (D.L m) θ) (lam (D.LS Sl m) θ) *ᵥ e m ω
    let yhatO := fun m ω ↦ X m *ᵥ βhat m ω +
      predictor (D.G m) (lam (D.L m) (θhat m ω)) (lam (D.LS Sl m) (θhat m ω)) *ᵥ
        (y m ω - X m *ᵥ βhat m ω)
    let ebar := fun m ω ↦ σ⁻¹ • (residualMatrix (D.G m) *ᵥ (e m ω - X m *ᵥ d m ω))
    let w := QuinticSmoothing.weight lw hlw
    Small (fun _ ↦ P) (fun m ω ↦ SmoothMatrices.path w t (yhatO m ω) (ebar m ω) -
      SmoothMatrices.path w t (yO m ω) (ebar m ω)) ∧
    Small (fun _ ↦ P) (fun m ω ↦ SmoothMatrices.path w t (yhatO m ω)
      (((σhat m ω)⁻¹ • residualMatrix (D.G m) - σ⁻¹ • residualMatrix (D.G m)) *ᵥ
        (e m ω - X m *ᵥ d m ω))) := by
  obtain ⟨hLT, hLST, hb, hLb, hLSb, hpsd⟩ := D.family_conditions Sl z hZ
  have hθ' : ∀ m, (lam (D.L m) θ).PosSemidef := fun m ↦ hpsd m θ hθ
  have hθhat' : ∀ m ω, (lam (D.L m) (θhat m ω)).PosSemidef := fun m ω ↦ hpsd m _ (hθhat m ω)
  exact ⟨blup_E3_smooth P t lw hlw N hN D.J K p KH D.G D.L (D.LS Sl) hLT hLST _ hb hLb hLSb X CX hX
    β σ hσ θ hθ' ξ hξm hξ S hS βhat θhat Ab a ha hAop hAcol φ (fun m ↦ hBrep m θ hθ)
    (fun m ω ↦ hBrep m _ (hθhat m ω)) hd hφr,
    blup_E4_smooth P t lw hlw N hN D.J K p KH D.G D.L (D.LS Sl) hLT hLST _ hb hLb hLSb X CX hX β σ
      hσ
      θ hθ' ξ hξm hξ S hS βhat σhat θhat Ab a ha hAop hAcol φ (fun m ↦ hBrep m θ hθ)
      (fun m ω ↦ hBrep m _ (hθhat m ω)) hd hσr hφr⟩

/-- **`prop:ml-reml`(b): (E3) and (E4) for every `O_S` process under (B), `λ = ∞`, under
(D_{1/4}).** -/
theorem ml_reml_b_projected_indicator
    {Lv : Type*} [Fintype Lv] [DecidableEq Lv] {Q : Lv → Type*}
    [∀ l, Fintype (Q l)] [∀ l, DecidableEq (Q l)] {K p KH : ℕ}
    (t : I → ℝ)
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (D : MultilevelDesign N Lv Q K) (z : ℝ) (hZ : ∀ m l, ‖D.Z m l‖ ≤ z)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ) (θ : Fin K → ℝ) (hθ : ∀ l, (D.Dθ l θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (D.G m) (lam (D.L m) θ))
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (σhat : ℕ → Ω → ℝ) (θhat : (m : ℕ) → Ω → Fin K → ℝ)
    (hθhat : ∀ m ω l, (D.Dθ l (θhat m ω)).PosSemidef)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hσr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * (σhat m ω - σ)))
    (Sl : Finset Lv)
    -- condition (B)
    (Ab : (m : ℕ) → Fin KH → Matrix (Fin (N m)) (Fin (N m)) ℝ) (a a₁ : ℝ) (ha : 0 ≤ a)
    (ha₁ : 0 ≤ a₁) (hAop : ∀ m k, ‖Ab m k‖ ≤ a) (hArow : ∀ m k i, ∑ j, |Ab m k i j| ≤ a₁)
    (hAcol : ∀ m k,
      residualMatrix (D.G m) * relativeCovariance (D.G m) (lam (D.L m) θ) * (Ab m k)ᵀ = 0)
    (φ : (m : ℕ) → Fin KH → (Fin K → ℝ) → ℝ) (φbar : ℝ)
    (hBrep : ∀ m (θ' : Fin K → ℝ), (∀ l, (D.Dθ l θ').PosSemidef) →
      predictor (D.G m) (lam (D.L m) θ') (lam (D.LS Sl m) θ') = ∑ k, φ m k θ' • Ab m k)
    (hBbdd : ∀ m k (θ' : Fin K → ℝ), (∀ l, (D.Dθ l θ').PosSemidef) → |φ m k θ'| ≤ φbar)
    (hφr : Bounded (fun _ ↦ P)
      (fun m ω ↦ Real.sqrt (N m : ℝ) • (fun k ↦ φ m k (θhat m ω) - φ m k θ)))
    (hband : ∀ c' : ℝ, 0 < c' → ∃ C : ℝ, Tendsto (fun m ↦ P {ω | ∃ s : ℝ,
        C * (N m : ℝ) ^ ((3:ℝ)/4) <
          ((Finset.univ.filter (fun i ↦
            |(X m *ᵥ β + predictor (D.G m) (lam (D.L m) θ) (lam (D.LS Sl m) θ) *ᵥ
              (σ • (S m *ᵥ ξ m ω))) i - s| ≤ c' * (N m : ℝ) ^ (-(1:ℝ)/4))).card : ℝ)})
        atTop (𝓝 0)) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let y := fun m ω ↦ X m *ᵥ β + e m ω
    let d := fun m ω ↦ βhat m ω - β
    let yO := fun m ω ↦ X m *ᵥ β +
      predictor (D.G m) (lam (D.L m) θ) (lam (D.LS Sl m) θ) *ᵥ e m ω
    let yhatO := fun m ω ↦ X m *ᵥ βhat m ω +
      predictor (D.G m) (lam (D.L m) (θhat m ω)) (lam (D.LS Sl m) (θhat m ω)) *ᵥ
        (y m ω - X m *ᵥ βhat m ω)
    let ebar := fun m ω ↦ σ⁻¹ • (residualMatrix (D.G m) *ᵥ (e m ω - X m *ᵥ d m ω))
    Small (fun _ ↦ P) (fun m ω ↦ LMMGlobalOracle.oraclePath t (yhatO m ω) (ebar m ω) -
      LMMGlobalOracle.oraclePath t (yO m ω) (ebar m ω)) ∧
    Small (fun _ ↦ P) (fun m ω ↦ LMMGlobalOracle.oraclePath t (yhatO m ω)
      (((σhat m ω)⁻¹ • residualMatrix (D.G m) - σ⁻¹ • residualMatrix (D.G m)) *ᵥ
        (e m ω - X m *ᵥ d m ω))) := by
  obtain ⟨hLT, hLST, hb, hLb, hLSb, hpsd⟩ := D.family_conditions Sl z hZ
  have hθ' : ∀ m, (lam (D.L m) θ).PosSemidef := fun m ↦ hpsd m θ hθ
  have hθhat' : ∀ m ω, (lam (D.L m) (θhat m ω)).PosSemidef := fun m ω ↦ hpsd m _ (hθhat m ω)
  exact ⟨blup_E3_indicator P t N hN D.J K p KH D.G D.L (D.LS Sl) hLT hLST _ hLb X CX hX β σ hσ θ
    hθ' ξ hξm hξ S hS βhat θhat Ab a ha hAop a₁ ha₁ hArow hAcol φ φbar
    (fun m ω k ↦ hBbdd m k _ (hθhat m ω)) (fun m ↦ hBrep m θ hθ)
    (fun m ω ↦ hBrep m _ (hθhat m ω)) hd hφr hband,
    blup_E4_indicator P t N hN D.J K p KH D.G D.L (D.LS Sl) hLT hLST _ hLb X CX hX β σ hσ θ hθ' ξ
      hξm hξ S hS βhat σhat θhat Ab a ha hAop a₁ ha₁ hArow hAcol φ φbar
      (fun m ω k ↦ hBbdd m k _ (hθhat m ω)) (fun m ↦ hBrep m θ hθ)
      (fun m ω ↦ hBrep m _ (hθhat m ω)) hd hσr hφr hband⟩

end MLREMLGeneralProposition
end ResidualProcesses
