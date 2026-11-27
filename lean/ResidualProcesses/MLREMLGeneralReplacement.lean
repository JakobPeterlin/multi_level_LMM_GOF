import ResidualProcesses.MLREMLGeneralConditions

/-! # General multi-level ML/REML: consequences (E3) and (E4)

Proposition `prop:ml-reml`(a), consequences, for the linear covariance family:

* `projected_E3_smooth`, `whitened_E3_smooth`: (E3) for every `O_S` and for `F`, every finite
  `λ`, from (V1)–(V3) and `OrderingReplacementSmooth.ordering_replacement_smooth`.
* `whitened_E3_indicator`: (E3) for `F`, `λ = ∞`, under (D_{1/2}) for `y^F = Xβ`, from
  `OrderingReplacementAffine.ordering_replacement_indicator_affine` with `W = X`, `ζ = d`,
  `κ = 0`.
* `whitened_E4_smooth`, `whitened_E4_indicator`: (E4) for `F` (finite `λ`, any Lipschitz
  weight; `λ = ∞` under (D_{1/2})) from the whitening expansion and
  `CovarianceReplacement.covariance_replacement_smooth` / `_indicator`.
* `projected_marks`: the parts of (V2)–(V3) for `O_S` that do not involve `θ̂`.
* `projected_E4_smooth_of_E3`, `projected_E4_indicator_of_E3`: Theorem
  `covariance-replacement`(a): for `O_S`, (E3) and `σ̂ →_p σ` give (E4).
* `projected_E4_smooth`: (E4) for every `O_S`, finite `λ`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ResidualProcesses
namespace MLREMLGeneralReplacement

open StochasticBounds RandomLMMKernels MLREMLGeneralMatrix MLREMLGeneralFamily
open MLREMLGeneralProbability MLREMLGeneralConditions LMMOracle GeneralProjection

variable {Ω I : Type*} [MeasurableSpace Ω]

/-! ### Scale consistency -/

theorem small_of_root_n (P : Measure Ω) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (a : ℕ → Ω → ℝ) (ha : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * a m ω)) :
    Small (fun _ ↦ P) a := by
  have hsn : Small (fun _ ↦ P) (fun m (_ : Ω) ↦ (Real.sqrt (N m : ℝ))⁻¹) :=
    OrderingReplacementSmooth.small_of_tendsto_zero _ _
      (OrderingReplacementSmooth.tendsto_inv_sqrt N hN)
  refine OrderingReplacementSmooth.small_of_norm_le_eventually _ _ _
    (small_mul_bounded _ _ _ hsn ha) ?_
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with m hmpos ω
  have hs : Real.sqrt (N m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hmpos)).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]

/-- `σ̂ →_p σ > 0` gives `σ/σ̂ − 1 →_p 0`. -/
theorem scale_ratio_small (P : Measure Ω) (σ : ℝ) (hσ : 0 < σ) (σhat : ℕ → Ω → ℝ)
    (h : Small (fun _ ↦ P) (fun m ω ↦ σhat m ω - σ)) :
    Small (fun _ ↦ P) (fun m ω ↦ σ / σhat m ω - 1) := by
  intro ε hε
  set δ : ℝ := min (σ / 2) (ε * σ / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h δ hδ0)
    (fun _ ↦ zero_le) (fun m ↦ measure_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hcon
  rw [not_lt] at hcon
  have h1 : |σhat m ω - σ| ≤ σ / 2 := by
    rw [← Real.norm_eq_abs]
    exact hcon.trans (min_le_left _ _)
  have h2 : |σhat m ω - σ| ≤ ε * σ / 2 := by
    rw [← Real.norm_eq_abs]
    exact hcon.trans (min_le_right _ _)
  have hpos : σ / 2 ≤ σhat m ω := by
    have := neg_abs_le (σhat m ω - σ)
    linarith
  have hσh : 0 < σhat m ω := by linarith
  have e : σ / σhat m ω - 1 = -(σhat m ω - σ) / σhat m ω := by
    field_simp
    ring
  rw [Real.norm_eq_abs, e, abs_div, abs_neg, abs_of_pos hσh, lt_div_iff₀ hσh] at hω
  nlinarith

/-! ### The band condition (D_{1/2}) for deterministic fitted values -/

set_option linter.unusedVariables false in
/-- The deterministic band condition (D_{1/2}) implies the probabilistic form used by the
affine ordering-replacement theorem with `κ = 0`. -/
theorem band_half_prob (P : Measure Ω) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (U : (m : ℕ) → Fin (N m) → ℝ)
    (hband : ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ᶠ m in atTop, ∀ s : ℝ,
      ((Finset.univ.filter (fun i ↦ |U m i - s| ≤ c / Real.sqrt (N m : ℝ))).card : ℝ) ≤
        C * Real.sqrt (N m : ℝ)) :
    ∀ c : ℝ, 0 < c → ∃ C : ℝ, Tendsto (fun m ↦ P {ω : Ω | ∃ s : ℝ,
        C * (N m : ℝ) ^ ((1:ℝ)/2 + 0) <
          ((Finset.univ.filter (fun i ↦ |U m i - s| ≤ c * (N m : ℝ) ^ ((0:ℝ) - (1:ℝ)/2))).card :
            ℝ)}) atTop (𝓝 0) := by
  intro c hc
  obtain ⟨C, hC⟩ := hband c hc
  refine ⟨C, ?_⟩
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [hC, hN.eventually (eventually_gt_atTop 0)] with m hm hpos
  have hn : (0:ℝ) < N m := by exact_mod_cast hpos
  have e1 : (N m : ℝ) ^ ((1:ℝ)/2 + 0) = Real.sqrt (N m : ℝ) := by
    rw [add_zero, Real.sqrt_eq_rpow]
  have e2 : c * (N m : ℝ) ^ ((0:ℝ) - (1:ℝ)/2) = c / Real.sqrt (N m : ℝ) := by
    rw [zero_sub, Real.rpow_neg hn.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have hempty : {ω : Ω | ∃ s : ℝ, C * (N m : ℝ) ^ ((1:ℝ)/2 + 0) <
      ((Finset.univ.filter (fun i ↦ |U m i - s| ≤ c * (N m : ℝ) ^ ((0:ℝ) - (1:ℝ)/2))).card :
        ℝ)} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
    intro s
    rw [e1, e2]
    exact hm s
  rw [hempty, measure_empty]

/-! ### (E3) -/

/-- **(E3) for every `O_S` process, smooth weights** (`prop:ml-reml`(a), finite `λ`). -/
theorem projected_E3_smooth
    (P : Measure Ω) [IsProbabilityMeasure P] (t : I → ℝ) (lw : ℝ) (hlw : 0 < lw)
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
    Small (fun _ ↦ P) (fun m ω ↦
      SmoothMatrices.path (QuinticSmoothing.weight lw hlw) t (yhatO m ω) (ebar m ω) -
      SmoothMatrices.path (QuinticSmoothing.weight lw hlw) t (yO m ω) (ebar m ω)) := by
  intro e y d yO yhatO ebar
  obtain ⟨M, CM, γ, u, r, Γ, BX, CB, hid, hCM, hM, hγ, hu2, hr, hebar, hΓ, hy, hu, hind,
    hCB, hBX⟩ := projected_V123 P N hN J K p G L LS hLT hLST b hb hLb hLSb X CX hX β σ hσ θ hθ
      ξ hξm hξ S hS βhat θhat hθhat hd hθr
  have key := OrderingReplacementSmooth.ordering_replacement_smooth P t lw hlw N hN p K ξ hξm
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

/-- **(E3) for the `F` process, smooth weights** (`prop:ml-reml`(a), finite `λ`). -/
theorem whitened_E3_smooth
    (P : Measure Ω) [IsProbabilityMeasure P] (t : I → ℝ) (lw : ℝ) (hlw : 0 < lw)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (J : ℕ → ℕ) (K p : ℕ)
    (G : (m : ℕ) → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (L : (m : ℕ) → Fin K → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (θ : Fin K → ℝ) (hθ : ∀ m, (lam (L m) θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (G m) (lam (L m) θ))
    (βhat : (m : ℕ) → Ω → Fin p → ℝ)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β))) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let d := fun m ω ↦ βhat m ω - β
    let ebar := fun m ω ↦ σ⁻¹ • (LMMWhitening.whitening (G m) (lam (L m) θ) *ᵥ
      (e m ω - X m *ᵥ d m ω))
    Small (fun _ ↦ P) (fun m ω ↦
      SmoothMatrices.path (QuinticSmoothing.weight lw hlw) t (X m *ᵥ βhat m ω) (ebar m ω) -
      SmoothMatrices.path (QuinticSmoothing.weight lw hlw) t (X m *ᵥ β) (ebar m ω)) := by
  intro e d ebar
  obtain ⟨Γ, BX, CM, CB, hid, hCM, hM, hebar, hΓ, hy, hind, hCB, hBX⟩ :=
    whitened_V123 P N J K p G L X CX hX β σ hσ θ hθ ξ S hS βhat
  let u : (m : ℕ) → Ω → Fin 0 → Fin (N m) → ℝ := fun _ _ k ↦ Fin.elim0 k
  let γ : (m : ℕ) → Ω → Fin 0 → ℝ := fun _ _ k ↦ Fin.elim0 k
  have hind' : ∀ m, IndepFun (fun ω ↦ (X m *ᵥ β, u m ω)) (fun ω ↦ Γ m *ᵥ ξ m ω) P :=
    fun m ↦ indepFun_const_left (X m *ᵥ β, (fun k ↦ Fin.elim0 k : Fin 0 → Fin (N m) → ℝ)) _
  have hγ : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • γ m ω) := by
    refine OrderingReplacementSmooth.bounded_of_norm_le _ _ _
      (OrderingReplacementSmooth.bounded_const _ 0) (fun m ω ↦ ?_)
    rw [norm_zero]
    exact le_of_eq (norm_eq_zero.mpr (funext (fun k ↦ Fin.elim0 k)))
  have hu2 : Bounded (fun _ ↦ P)
      (fun m ω (k : Fin 0) ↦ (N m : ℝ)⁻¹ * ∑ i, (u m ω k i) ^ 2) := by
    refine OrderingReplacementSmooth.bounded_of_norm_le _ _ _
      (OrderingReplacementSmooth.bounded_const _ 0) (fun m ω ↦ ?_)
    rw [norm_zero]
    exact le_of_eq (norm_eq_zero.mpr (funext (fun k ↦ Fin.elim0 k)))
  have hr : Small (fun _ ↦ P) (fun m (_ : Ω) ↦ Real.sqrt (∑ i, ((0 : Fin (N m) → ℝ) i) ^ 2)) := by
    refine OrderingReplacementSmooth.small_of_norm_le_eventually _ _ _
      (OrderingReplacementSmooth.small_zero (E := ℝ) _) (Eventually.of_forall (fun m ω ↦ ?_))
    simp
  have key := OrderingReplacementSmooth.ordering_replacement_smooth P t lw hlw N hN p 0 ξ hξm
    hξ Γ hΓ (fun m _ ↦ X m *ᵥ β) (fun m ↦ measurable_const) u (fun m ↦ measurable_const) hind'
    d γ (fun m _ ↦ 0) X CM hCM hM BX CB hCB hBX hd hγ hu2 hr
  have hfun : (fun m ω ↦
      SmoothMatrices.path (QuinticSmoothing.weight lw hlw) t (X m *ᵥ βhat m ω) (ebar m ω) -
      SmoothMatrices.path (QuinticSmoothing.weight lw hlw) t (X m *ᵥ β) (ebar m ω)) =
      (fun m ω ↦ SmoothMatrices.path (QuinticSmoothing.weight lw hlw) t
        (X m *ᵥ β + X m *ᵥ d m ω + ∑ k, γ m ω k • u m ω k + (0 : Fin (N m) → ℝ))
        (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω) -
      SmoothMatrices.path (QuinticSmoothing.weight lw hlw) t (X m *ᵥ β)
        (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω)) := by
    funext m ω
    have h1 : X m *ᵥ βhat m ω = X m *ᵥ β + X m *ᵥ d m ω := hid m ω
    have h2 : ebar m ω = Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω := hebar m ω
    rw [h1, h2, Finset.univ_eq_empty, Finset.sum_empty, add_zero, add_zero]
  rw [hfun]
  exact key

/-- **(E3) for the `F` process, indicator weights** (`prop:ml-reml`(a), `λ = ∞`), under the
band condition (D_{1/2}) for `y^F = Xβ`: the affine ordering-replacement theorem with
`W = X`, `ζ = d`, `κ = 0`. -/
theorem whitened_E3_indicator
    (P : Measure Ω) [IsProbabilityMeasure P] (t : I → ℝ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (J : ℕ → ℕ) (K p : ℕ)
    (G : (m : ℕ) → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (L : (m : ℕ) → Fin K → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (θ : Fin K → ℝ) (hθ : ∀ m, (lam (L m) θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (G m) (lam (L m) θ))
    (βhat : (m : ℕ) → Ω → Fin p → ℝ)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hband : ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ᶠ m in atTop, ∀ s : ℝ,
      ((Finset.univ.filter (fun i ↦ |(X m *ᵥ β) i - s| ≤ c / Real.sqrt (N m : ℝ))).card : ℝ) ≤
        C * Real.sqrt (N m : ℝ)) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let d := fun m ω ↦ βhat m ω - β
    let ebar := fun m ω ↦ σ⁻¹ • (LMMWhitening.whitening (G m) (lam (L m) θ) *ᵥ
      (e m ω - X m *ᵥ d m ω))
    Small (fun _ ↦ P) (fun m ω ↦
      LMMGlobalOracle.oraclePath t (X m *ᵥ βhat m ω) (ebar m ω) -
      LMMGlobalOracle.oraclePath t (X m *ᵥ β) (ebar m ω)) := by
  intro e d ebar
  obtain ⟨Γ, BX, CM, CB, hid, hCM, hM, hebar, hΓ, hy, hind, hCB, hBX⟩ :=
    whitened_V123 P N J K p G L X CX hX β σ hσ θ hθ ξ S hS βhat
  have hind' : ∀ m, IndepFun (fun ω ↦ (X m *ᵥ β, fun i j ↦ X m i j))
      (fun ω ↦ Γ m *ᵥ ξ m ω) P := fun m ↦ indepFun_const_left _ _
  have hWmax : Bounded (fun _ ↦ P) (fun m (_ : Ω) ↦
      ((N m : ℝ) ^ (0:ℝ))⁻¹ * ‖(fun i j ↦ X m i j : Fin (N m) → Fin p → ℝ)‖) := by
    refine OrderingReplacementSmooth.bounded_of_norm_le _ _ _
      (OrderingReplacementSmooth.bounded_const _ |CX|) (fun m ω ↦ ?_)
    rw [Real.rpow_zero, inv_one, one_mul, norm_norm, Real.norm_eq_abs, abs_abs]
    refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i ↦
      (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun j ↦ ?_))
    rw [Real.norm_eq_abs]
    exact (hX m i j).trans (le_abs_self _)
  have key := OrderingReplacementAffine.ordering_replacement_indicator_affine P t N hN p 0
    le_rfl (by norm_num) ξ hξm hξ Γ hΓ (fun m _ ↦ X m *ᵥ β) (fun m ↦ measurable_const)
    (fun m _ i j ↦ X m i j) (fun m ↦ measurable_const) hind' d hd hWmax
    (band_half_prob P N hN (fun m ↦ X m *ᵥ β) hband) d hd BX CB hCB hBX
  have hfun : (fun m ω ↦
      LMMGlobalOracle.oraclePath t (X m *ᵥ βhat m ω) (ebar m ω) -
      LMMGlobalOracle.oraclePath t (X m *ᵥ β) (ebar m ω)) =
      (fun m ω ↦ LMMGlobalOracle.oraclePath t
        (X m *ᵥ β + (fun i ↦ (fun j ↦ X m i j) ⬝ᵥ d m ω)) (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω) -
      LMMGlobalOracle.oraclePath t (X m *ᵥ β) (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω)) := by
    funext m ω
    have h1 : X m *ᵥ βhat m ω = X m *ᵥ β + X m *ᵥ d m ω := hid m ω
    have h2 : ebar m ω = Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω := hebar m ω
    rw [h1, h2]
    rfl
  rw [hfun]
  exact key

/-! ### (E4) for the `F` process -/

/-- **(E4) for the `F` process, smooth (Lipschitz) weights** (`prop:ml-reml`(a), finite `λ`). -/
theorem whitened_E4_smooth
    (P : Measure Ω) [IsProbabilityMeasure P]
    (w : SmoothWeights.Weight) (Lw : ℝ) (hLw : 0 ≤ Lw) (hw : ∀ x y, |w x - w y| ≤ Lw * |x - y|)
    (t : I → ℝ) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (J : ℕ → ℕ) (K p : ℕ)
    (G : (m : ℕ) → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (L : (m : ℕ) → Fin K → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (hLT : ∀ m k, (L m k)ᵀ = L m k)
    (b : ℝ) (hb : 0 ≤ b) (hLb : ∀ m k, ‖contribution (G m) (L m k)‖ ≤ b)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (θ : Fin K → ℝ) (hθ : ∀ m, (lam (L m) θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (G m) (lam (L m) θ))
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (σhat : ℕ → Ω → ℝ) (θhat : (m : ℕ) → Ω → Fin K → ℝ)
    (hθhat : ∀ m ω, (lam (L m) (θhat m ω)).PosSemidef)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hσr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * (σhat m ω - σ)))
    (hθr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (θhat m ω - θ))) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let d := fun m ω ↦ βhat m ω - β
    let W := fun m (θ' : Fin K → ℝ) ↦ LMMWhitening.whitening (G m) (lam (L m) θ')
    Small (fun _ ↦ P) (fun m ω ↦ SmoothMatrices.path w t (X m *ᵥ βhat m ω)
      (((σhat m ω)⁻¹ • W m (θhat m ω) - σ⁻¹ • W m θ) *ᵥ (e m ω - X m *ᵥ d m ω))) := by
  intro e d W
  obtain ⟨γ', M', Rn, C₀, C, CMX, ρ, hid, -, -, -, -, hγ', -, -, -, hC, hMS, hCMX, hMX, hρ, hρX,
    hρS⟩ := whitening_expansion_conditions P N hN J K p G L hLT b hb hLb X CX hX σ hσ θ hθ S hS
      σhat θhat hθhat hσr hθr
  have key := CovarianceReplacement.covariance_replacement_smooth P w Lw hLw hw t N hN p (K + 1)
    ξ hξm hξ σ S (fun m ↦ X m *ᵥ β) X CX hX d hd γ' hγ' M' C hC hMS CMX hCMX hMX Rn ρ hρ hρX hρS
  have hfun : (fun m ω ↦ SmoothMatrices.path w t (X m *ᵥ βhat m ω)
      (((σhat m ω)⁻¹ • W m (θhat m ω) - σ⁻¹ • W m θ) *ᵥ (e m ω - X m *ᵥ d m ω))) =
      (fun m ω ↦ SmoothMatrices.path w t (X m *ᵥ β + X m *ᵥ d m ω)
      ((∑ k, γ' m ω k • M' m k + Rn m ω) *ᵥ (σ • (S m *ᵥ ξ m ω) - X m *ᵥ d m ω))) := by
    funext m ω
    have h1 : X m *ᵥ βhat m ω = X m *ᵥ β + X m *ᵥ d m ω := by
      simp only [d, Matrix.mulVec_sub]
      abel
    have h2 : (σhat m ω)⁻¹ • W m (θhat m ω) - σ⁻¹ • W m θ = ∑ k, γ' m ω k • M' m k + Rn m ω :=
      hid m ω
    rw [h1, h2]
  rw [hfun]
  exact key

/-- **(E4) for the `F` process, indicator weights** (`prop:ml-reml`(a), `λ = ∞`), under the
band condition (D_{1/2}) for `y^F = Xβ`. -/
theorem whitened_E4_indicator
    (P : Measure Ω) [IsProbabilityMeasure P]
    (t : I → ℝ) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (J : ℕ → ℕ) (K p : ℕ)
    (G : (m : ℕ) → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (L : (m : ℕ) → Fin K → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (hLT : ∀ m k, (L m k)ᵀ = L m k)
    (b : ℝ) (hb : 0 ≤ b) (hLb : ∀ m k, ‖contribution (G m) (L m k)‖ ≤ b)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (θ : Fin K → ℝ) (hθ : ∀ m, (lam (L m) θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (G m) (lam (L m) θ))
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (σhat : ℕ → Ω → ℝ) (θhat : (m : ℕ) → Ω → Fin K → ℝ)
    (hθhat : ∀ m ω, (lam (L m) (θhat m ω)).PosSemidef)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hσr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * (σhat m ω - σ)))
    (hθr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (θhat m ω - θ)))
    (hband : ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ᶠ m in atTop, ∀ s : ℝ,
      ((Finset.univ.filter (fun i ↦ |(X m *ᵥ β) i - s| ≤ c / Real.sqrt (N m : ℝ))).card : ℝ) ≤
        C * Real.sqrt (N m : ℝ)) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let d := fun m ω ↦ βhat m ω - β
    let W := fun m (θ' : Fin K → ℝ) ↦ LMMWhitening.whitening (G m) (lam (L m) θ')
    Small (fun _ ↦ P) (fun m ω ↦ LMMGlobalOracle.oraclePath t (X m *ᵥ βhat m ω)
      (((σhat m ω)⁻¹ • W m (θhat m ω) - σ⁻¹ • W m θ) *ᵥ (e m ω - X m *ᵥ d m ω))) := by
  intro e d W
  obtain ⟨γ', M', Rn, C₀, C, CMX, ρ, hid, -, -, -, -, hγ', -, -, -, hC, hMS, hCMX, hMX, hρ, hρX,
    hρS⟩ := whitening_expansion_conditions P N hN J K p G L hLT b hb hLb X CX hX σ hσ θ hθ S hS
      σhat θhat hθhat hσr hθr
  have key := CovarianceReplacement.covariance_replacement_indicator P t N hN p (K + 1)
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
    have h2 : (σhat m ω)⁻¹ • W m (θhat m ω) - σ⁻¹ • W m θ = ∑ k, γ' m ω k • M' m k + Rn m ω :=
      hid m ω
    rw [h1, h2]
  rw [hfun]
  exact key

/-! ### (E4) for the `O_S` processes: Theorem `covariance-replacement`(a) -/

/-- **The parts of (V2)–(V3) for `O_S` that do not involve `θ̂`**: the projected marks
`Γ ξ`, `Γ = P S`, form a contraction, the adjusted marks are `Γ ξ − σ⁻¹ P X d`, the oracle
fitted values `y^{O_S}` are measurable and independent of the marks, and `σ⁻¹ P X` is a
normalized design. -/
theorem projected_marks
    (P : Measure Ω) [IsProbabilityMeasure P]
    (N J : ℕ → ℕ) (K p : ℕ)
    (G : (m : ℕ) → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (L LS : (m : ℕ) → Fin K → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (hLT : ∀ m k, (L m k)ᵀ = L m k) (hLST : ∀ m k, (LS m k)ᵀ = LS m k)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (θ : Fin K → ℝ) (hθ : ∀ m, (lam (L m) θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (G m) (lam (L m) θ)) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let yO := fun m ω ↦ X m *ᵥ β + predictor (G m) (lam (L m) θ) (lam (LS m) θ) *ᵥ e m ω
    let Γ := fun m ↦ residualMatrix (G m) * S m
    let BX := fun m ↦ σ⁻¹ • (residualMatrix (G m) * X m)
    (∀ m (x : Fin (N m) → ℝ), ((Γ m)ᵀ *ᵥ x) ⬝ᵥ ((Γ m)ᵀ *ᵥ x) ≤ x ⬝ᵥ x) ∧
    (∀ m ω (dv : Fin p → ℝ), σ⁻¹ • (residualMatrix (G m) *ᵥ (e m ω - X m *ᵥ dv)) =
      Γ m *ᵥ ξ m ω - BX m *ᵥ dv) ∧
    (∀ m, Measurable (yO m)) ∧
    (∀ m, IndepFun (yO m) (fun ω ↦ Γ m *ᵥ ξ m ω) P) ∧
    (∀ m (v : Fin p → ℝ), ∑ i, ((BX m *ᵥ v) i) ^ 2 ≤
      (σ⁻¹ * (|CX| * Real.sqrt p)) ^ 2 * (N m : ℝ) * ∑ j, (v j) ^ 2) := by
  intro e yO Γ BX
  have he : ∀ m, Measurable (e m) := fun m ↦
    ((OrderingReplacementIndicator.mulVec_measurable (S m)).comp (hξm m)).const_smul σ
  refine ⟨fun m x ↦ projected_contraction (G m) (lam_transpose (L m) (hLT m) θ) (S m) (hS m) x,
    ?_, fun m ↦ measurable_const.add ((OrderingReplacementIndicator.mulVec_measurable _).comp
      (he m)), ?_, ?_⟩
  · intro m ω dv
    simp only [e, Γ, BX, Matrix.mulVec_sub, smul_sub, Matrix.mulVec_smul, smul_smul,
      inv_mul_cancel₀ hσ.ne', one_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  · intro m
    have hAB : (predictor (G m) (lam (L m) θ) (lam (LS m) θ) * S m) * (Γ m)ᵀ = 0 := by
      simp only [Γ]
      rw [Matrix.transpose_mul, residual_matrix_symmetric, Matrix.mul_assoc,
        ← Matrix.mul_assoc (S m), hS m, ← Matrix.mul_assoc]
      exact predictor_relCov_residual (G m) (hθ m) (lam_transpose (LS m) (hLST m) θ)
    have hP := linear_images_indep P (ξ m) (hξm m) (hξ m) _ (Γ m) hAB
    have hφ : Measurable (fun a : Fin (N m) → ℝ ↦ X m *ᵥ β + σ • a) :=
      measurable_const.add (measurable_id.const_smul σ)
    have hcomp := hP.comp hφ measurable_id
    have heq : ((fun a : Fin (N m) → ℝ ↦ X m *ᵥ β + σ • a) ∘
        fun ω ↦ (predictor (G m) (lam (L m) θ) (lam (LS m) θ) * S m) *ᵥ ξ m ω) = yO m := by
      funext ω
      simp only [Function.comp, yO, e, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    rw [heq, Function.id_comp] at hcomp
    exact hcomp
  · intro m v
    rw [Matrix.smul_mulVec, RandomInterceptInstance.sum_sq_smul, ← Matrix.mulVec_mulVec]
    calc (σ⁻¹) ^ 2 * ∑ i, ((residualMatrix (G m) *ᵥ (X m *ᵥ v)) i) ^ 2
        ≤ (σ⁻¹) ^ 2 * ∑ i, ((X m *ᵥ v) i) ^ 2 :=
          mul_le_mul_of_nonneg_left (RandomInterceptVerification.residual_sum_sq_le _ _)
            (sq_nonneg _)
      _ ≤ (σ⁻¹) ^ 2 * ((|CX| * Real.sqrt p) ^ 2 * (N m : ℝ) * ∑ j, (v j) ^ 2) := by
          gcongr
          exact design_sum_sq_le' (X m) CX (hX m) v
      _ = (σ⁻¹ * (|CX| * Real.sqrt p)) ^ 2 * (N m : ℝ) * ∑ j, (v j) ^ 2 := by ring

/-- **Theorem `covariance-replacement`(a) for `O_S`, smooth weights**: (E3) and
`√n(σ̂ − σ) = O_p(1)` give (E4). -/
theorem projected_E4_smooth_of_E3
    (P : Measure Ω) [IsProbabilityMeasure P] (w : SmoothWeights.Weight) (t : I → ℝ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (J : ℕ → ℕ) (K p : ℕ)
    (G : (m : ℕ) → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (L LS : (m : ℕ) → Fin K → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (hLT : ∀ m k, (L m k)ᵀ = L m k) (hLST : ∀ m k, (LS m k)ᵀ = LS m k)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (θ : Fin K → ℝ) (hθ : ∀ m, (lam (L m) θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (G m) (lam (L m) θ))
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (σhat : ℕ → Ω → ℝ)
    (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hσr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * (σhat m ω - σ))) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let d := fun m ω ↦ βhat m ω - β
    let yO := fun m ω ↦ X m *ᵥ β + predictor (G m) (lam (L m) θ) (lam (LS m) θ) *ᵥ e m ω
    let ebar := fun m ω ↦ σ⁻¹ • (residualMatrix (G m) *ᵥ (e m ω - X m *ᵥ d m ω))
    Small (fun _ ↦ P) (fun m ω ↦ SmoothMatrices.path w t (uhat m ω) (ebar m ω) -
      SmoothMatrices.path w t (yO m ω) (ebar m ω)) →
    Small (fun _ ↦ P) (fun m ω ↦ SmoothMatrices.path w t (uhat m ω)
      (((σhat m ω)⁻¹ • residualMatrix (G m) - σ⁻¹ • residualMatrix (G m)) *ᵥ
        (e m ω - X m *ᵥ d m ω))) := by
  intro e d yO ebar hE3
  obtain ⟨hΓ, hmarks, hy, hind, hBX⟩ :=
    projected_marks P N J K p G L LS hLT hLST X CX hX β σ hσ θ hθ ξ hξm hξ S hS
  set Γ := fun m ↦ residualMatrix (G m) * S m with hΓdef
  set BX := fun m ↦ σ⁻¹ • (residualMatrix (G m) * X m) with hBXdef
  have hscale := scale_ratio_small P σ hσ σhat (small_of_root_n P N hN _ hσr)
  have hW := oracle_smooth_bounded_indep P w t N hN ξ hξm hξ Γ hΓ yO hy hind
  have hebar : ∀ m ω, ebar m ω = Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω := fun m ω ↦ hmarks m ω (d m ω)
  have hord : Small (fun _ ↦ P) (fun m ω ↦
      SmoothMatrices.path w t (uhat m ω) (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω) -
      SmoothMatrices.path w t (yO m ω) (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω)) := by
    have hfun : (fun m ω ↦
        SmoothMatrices.path w t (uhat m ω) (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω) -
        SmoothMatrices.path w t (yO m ω) (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω)) =
        (fun m ω ↦ SmoothMatrices.path w t (uhat m ω) (ebar m ω) -
          SmoothMatrices.path w t (yO m ω) (ebar m ω)) := by
      funext m ω
      rw [hebar m ω]
    rw [hfun]
    exact hE3
  have hbdd := CovarianceReplacement.fitted_true_scale_bounded_smooth P w t N p yO uhat
    (fun m ω ↦ Γ m *ᵥ ξ m ω) BX _ (by positivity) hBX d hd hW hord
  have hbdd' : Bounded (fun _ ↦ P) (fun m ω ↦ SmoothMatrices.path w t (uhat m ω)
      (σ⁻¹ • (residualMatrix (G m) *ᵥ (e m ω - X m *ᵥ d m ω)))) := by
    have hfun : (fun m ω ↦ SmoothMatrices.path w t (uhat m ω)
        (σ⁻¹ • (residualMatrix (G m) *ᵥ (e m ω - X m *ᵥ d m ω)))) =
        (fun m ω ↦ SmoothMatrices.path w t (uhat m ω) (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω)) := by
      funext m ω
      rw [hmarks m ω (d m ω)]
    rw [hfun]
    exact hbdd
  exact CovarianceReplacement.scale_replacement_smooth P w t N σ hσ.ne' σhat hscale
    (fun m _ ↦ residualMatrix (G m)) uhat (fun m ω ↦ e m ω - X m *ᵥ d m ω) hbdd'

/-- **Theorem `covariance-replacement`(a) for `O_S`, indicator weights**: (E3) and
`√n(σ̂ − σ) = O_p(1)` give (E4). -/
theorem projected_E4_indicator_of_E3
    (P : Measure Ω) [IsProbabilityMeasure P] (t : I → ℝ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (J : ℕ → ℕ) (K p : ℕ)
    (G : (m : ℕ) → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (L LS : (m : ℕ) → Fin K → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (hLT : ∀ m k, (L m k)ᵀ = L m k) (hLST : ∀ m k, (LS m k)ᵀ = LS m k)
    (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (θ : Fin K → ℝ) (hθ : ∀ m, (lam (L m) θ).PosSemidef)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hS : ∀ m, S m * (S m)ᵀ = relativeCovariance (G m) (lam (L m) θ))
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (σhat : ℕ → Ω → ℝ)
    (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hσr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * (σhat m ω - σ))) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let d := fun m ω ↦ βhat m ω - β
    let yO := fun m ω ↦ X m *ᵥ β + predictor (G m) (lam (L m) θ) (lam (LS m) θ) *ᵥ e m ω
    let ebar := fun m ω ↦ σ⁻¹ • (residualMatrix (G m) *ᵥ (e m ω - X m *ᵥ d m ω))
    Small (fun _ ↦ P) (fun m ω ↦ LMMGlobalOracle.oraclePath t (uhat m ω) (ebar m ω) -
      LMMGlobalOracle.oraclePath t (yO m ω) (ebar m ω)) →
    Small (fun _ ↦ P) (fun m ω ↦ LMMGlobalOracle.oraclePath t (uhat m ω)
      (((σhat m ω)⁻¹ • residualMatrix (G m) - σ⁻¹ • residualMatrix (G m)) *ᵥ
        (e m ω - X m *ᵥ d m ω))) := by
  intro e d yO ebar hE3
  obtain ⟨hΓ, hmarks, hy, hind, hBX⟩ :=
    projected_marks P N J K p G L LS hLT hLST X CX hX β σ hσ θ hθ ξ hξm hξ S hS
  set Γ := fun m ↦ residualMatrix (G m) * S m with hΓdef
  set BX := fun m ↦ σ⁻¹ • (residualMatrix (G m) * X m) with hBXdef
  have hscale := scale_ratio_small P σ hσ σhat (small_of_root_n P N hN _ hσr)
  have hW := oracle_indicator_bounded_indep P t N ξ hξm hξ Γ hΓ yO hy hind
  have hebar : ∀ m ω, ebar m ω = Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω := fun m ω ↦ hmarks m ω (d m ω)
  have hord : Small (fun _ ↦ P) (fun m ω ↦
      LMMGlobalOracle.oraclePath t (uhat m ω) (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω) -
      LMMGlobalOracle.oraclePath t (yO m ω) (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω)) := by
    have hfun : (fun m ω ↦
        LMMGlobalOracle.oraclePath t (uhat m ω) (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω) -
        LMMGlobalOracle.oraclePath t (yO m ω) (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω)) =
        (fun m ω ↦ LMMGlobalOracle.oraclePath t (uhat m ω) (ebar m ω) -
          LMMGlobalOracle.oraclePath t (yO m ω) (ebar m ω)) := by
      funext m ω
      rw [hebar m ω]
    rw [hfun]
    exact hE3
  have hbdd := CovarianceReplacement.fitted_true_scale_bounded_indicator P t N p yO uhat
    (fun m ω ↦ Γ m *ᵥ ξ m ω) BX _ (by positivity) hBX d hd hW hord
  have hbdd' : Bounded (fun _ ↦ P) (fun m ω ↦ LMMGlobalOracle.oraclePath t (uhat m ω)
      (σ⁻¹ • (residualMatrix (G m) *ᵥ (e m ω - X m *ᵥ d m ω)))) := by
    have hfun : (fun m ω ↦ LMMGlobalOracle.oraclePath t (uhat m ω)
        (σ⁻¹ • (residualMatrix (G m) *ᵥ (e m ω - X m *ᵥ d m ω)))) =
        (fun m ω ↦ LMMGlobalOracle.oraclePath t (uhat m ω) (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω)) := by
      funext m ω
      rw [hmarks m ω (d m ω)]
    rw [hfun]
    exact hbdd
  exact CovarianceReplacement.scale_replacement_indicator P t N σ hσ.ne' σhat hscale
    (fun m _ ↦ residualMatrix (G m)) uhat (fun m ω ↦ e m ω - X m *ᵥ d m ω) hbdd'

/-- **(E4) for every `O_S` process, smooth weights** (`prop:ml-reml`(a), finite `λ`). -/
theorem projected_E4_smooth
    (P : Measure Ω) [IsProbabilityMeasure P] (t : I → ℝ) (lw : ℝ) (hlw : 0 < lw)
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
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (σhat : ℕ → Ω → ℝ) (θhat : (m : ℕ) → Ω → Fin K → ℝ)
    (hθhat : ∀ m ω, (lam (L m) (θhat m ω)).PosSemidef)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hσr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * (σhat m ω - σ)))
    (hθr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (θhat m ω - θ))) :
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
  have hE3 := projected_E3_smooth P t lw hlw N hN J K p G L LS hLT hLST b hb hLb hLSb X CX hX β σ
    hσ θ hθ ξ hξm hξ S hS βhat θhat hθhat hd hθr
  exact projected_E4_smooth_of_E3 P (QuinticSmoothing.weight lw hlw) t N hN J K p G L LS hLT hLST
    X CX hX β σ hσ θ hθ ξ hξm hξ S hS βhat σhat yhatO hd hσr hE3

end MLREMLGeneralReplacement
end ResidualProcesses
