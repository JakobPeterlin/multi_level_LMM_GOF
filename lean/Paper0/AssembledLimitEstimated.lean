import Paper0.PrimaryScale
import ResidualProcesses.MatrixMeasurability

/-! **Supplementary Theorem `thm:estimated`** (sections/si-shared-limits.tex) in the printed
normalisation `N_n` of conditions (E1) and (E2) (sections/si-shared-conditions.tex).

The base theorems `ResidualProcesses.EstimatedProcesses.estimated_projected_indicator` and
`estimated_whitened_indicator` have the root-`n` form built in: the fixed-effect error enters as
`rootError = √n • d̂` and the coefficient function through the marks
`coefficientMarks B Xd σ = (σ√n)⁻¹ B Xd`, with a design matrix `Xd` that may depend only on the
design.  The printed conditions instead use a design-measurable symmetric positive definite
`p × p` matrix `N_n`:

* (E1) `σ⁻¹ N_n δ_n = T_n + o_p(1)`, `δ_n = β̂ − β`;
* (E2) `A_n(t) = n^{-1/2} N_n⁻¹ Xᵀ Bᵀ Σ(t)` converges uniformly to `A`, jointly with `W_n`, `T_n`;
* residuals `y − X β̂ = e − X δ_n` in the fitted process and in (E3), (E4).

The theorems below are stated with exactly these printed objects.  They are instances of the
base theorems with the inputs

  `Xd := √n • (X (σ N_n⁻¹))`,   `d̂ := (√n)⁻¹ • ((σ⁻¹ N_n) δ_n)`,

for which `P0.PrimaryScale.normalisation` (with `M = σ⁻¹ N_n`, `M⁻¹ = σ N_n⁻¹`) gives
`Xd d̂ = X δ_n`, `√n d̂ = σ⁻¹ N_n δ_n` and `coefficientMarks B Xd σ = (B X N_n⁻¹)_{·j}`; by the
symmetry of `N_n` the last is the printed `A_n` (`(N_n⁻¹ Xᵀ Bᵀ)_{j·}`).  Unlike convention 9(a) of
`PROOF_MAP.md` (`Xd = √n X N_n⁻¹`), the factor `σ` is absorbed into `Xd`, so the formal (E1),
(E2) are the printed ones exactly, not up to the factors `σ`, `σ⁻¹`.

Typing inputs beyond the base theorems: `0 < n` for every sample size (the printed index `n` is a
sample size) and `σ ≠ 0` at every design value (the printed (M2) has a fixed `σ > 0`; the base
theorems only need it almost surely). -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal NNReal MatrixOrder Real Matrix.Norms.L2Operator

namespace P0.AssembledLimitEstimated

open ResidualProcesses BoundedProcesses PrimaryCorrection LMMGlobalOracle LMMIndicatorOracle
  LMMOracle GeneralProjection LMMWhitening LMMWhitenedIndicators SecondaryProcesses LMMFiniteLaws
  LMMFiniteIndicators MixedGaussianConstruction RandomLMMOracle RandomLMMWhitening
  GaussianMatrixTransforms StochasticBounds ProjectionMeasurability EstimatedProcesses

section Algebra

variable {n : ℕ} {q : Type*} [Fintype q] [DecidableEq q]

/-- The three pointwise identities behind the `N_n` form: `P0.PrimaryScale.normalisation` with
`M = σ⁻¹ N`, `M⁻¹ = σ N⁻¹`, and the symmetry of `N`. -/
theorem normalised_inputs (hn : 0 < n) (X : Matrix (Fin n) q ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (Nm : Matrix q q ℝ) (hN : Nm.PosDef) (σ : ℝ) (hσ : σ ≠ 0) (δ : q → ℝ) :
    (Real.sqrt n • (X * (σ • Nm⁻¹))) *ᵥ ((Real.sqrt n)⁻¹ • ((σ⁻¹ • Nm) *ᵥ δ)) = X *ᵥ δ ∧
      Real.sqrt n • ((Real.sqrt n)⁻¹ • ((σ⁻¹ • Nm) *ᵥ δ)) = σ⁻¹ • (Nm *ᵥ δ) ∧
      ∀ j, coefficientMarks B (Real.sqrt n • (X * (σ • Nm⁻¹))) σ j =
        fun i ↦ (Nm⁻¹ * Xᵀ * Bᵀ) j i := by
  have hdet : IsUnit Nm.det := (hN.det_pos.ne').isUnit
  have hinv : (σ • Nm⁻¹) * (σ⁻¹ • Nm) = 1 := by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hσ, nonsing_inv_mul _ hdet, one_smul]
  obtain ⟨h1, h2, h3⟩ := PrimaryScale.normalisation X B (σ⁻¹ • Nm) (σ • Nm⁻¹) hinv δ σ hn
  refine ⟨h1, ?_, ?_⟩
  · rw [h2, Matrix.smul_mulVec]
  · intro j
    funext i
    rw [h3 j i]
    have hsym : Nm⁻¹ᵀ = Nm⁻¹ := by
      rw [transpose_nonsing_inv]
      congr 1
      have := hN.isHermitian
      rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    have ht : (B * X * Nm⁻¹)ᵀ = Nm⁻¹ * Xᵀ * Bᵀ := by
      rw [transpose_mul, transpose_mul, hsym, Matrix.mul_assoc]
    have hentry : (Nm⁻¹ * Xᵀ * Bᵀ) j i = (B * X * Nm⁻¹) i j := by
      rw [← ht, transpose_apply]
    rw [hentry, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hσ,
      one_mul]

theorem normalised_design_measurable {E : Type*} [MeasurableSpace E] (c : ℝ)
    (X : E → Matrix (Fin n) q ℝ) (Nm : E → Matrix q q ℝ) (σ : E → ℝ)
    (hX : Measurable X) (hN : Measurable Nm) (hσ : Measurable σ) :
    Measurable (fun e ↦ c • (X e * (σ e • (Nm e)⁻¹))) := by
  have hNi : Measurable (fun e ↦ (Nm e)⁻¹) := MatrixMeasurability.measurable_inverse Nm hN
  have hS : Measurable (fun e ↦ σ e • (Nm e)⁻¹) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro k
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact hσ.mul ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hNi))
  have hM := MatrixMeasurability.measurable_matrix_mul X _ hX hS
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro k
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hM)).const_mul c

/-- **The fitted normalisation `N̂_n` of (S1), (S3), (S4) (`thm:secondary`), printed default.**
`P0.NormalisedSecondary` states the secondary theorems for `S# = M_n √n(β̂# − β̂)` and
`Â_j = Σ_k (M_n⁻¹)_{kj} Â_root,k` with an arbitrary invertible `M_n`.  For a symmetric positive
definite (data-measurable) `N̂` and `M_n = (σ̂√n)⁻¹ N̂`, `M_n⁻¹ = σ̂√n N̂⁻¹`: these are the printed
`S# = σ̂⁻¹ N̂ (β̂# − β̂)` and `Â_j(t) = n^{-1/2} (N̂⁻¹ Xᵀ B̂ᵀ Σ(t))_j`, the latter for every
mark-linear path construction `L` (indicator or smooth paths). -/
theorem secondary_default_normalisation {I : Type*} (hn : 0 < n) (B : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) q ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (β : q → ℝ) (σh : ℝ)
    (hσ : σh ≠ 0) (Nh : Matrix q q ℝ) (hN : Nh.PosDef)
    (L : (Fin n → ℝ) →ₗ[ℝ] BoundedPath I) (ξ : Fin n → ℝ) :
    ((σh*Real.sqrt n) • Nh⁻¹)*((σh*Real.sqrt n)⁻¹ • Nh) = 1 ∧
      ((σh*Real.sqrt n)⁻¹ • Nh) *ᵥ rootScore X V β σh ξ =
        σh⁻¹ • (Nh *ᵥ (reestimate X V β σh ξ-β)) ∧
      ∀ j, ∑ k, ((σh*Real.sqrt n) • Nh⁻¹) k j • L (coefficientMarks B X σh k) =
        L (fun i ↦ (Nh⁻¹ * Xᵀ * Bᵀ) j i) := by
  have hdet : IsUnit Nh.det := (hN.det_pos.ne').isUnit
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  have hc : σh*Real.sqrt n ≠ 0 := mul_ne_zero hσ hs
  refine ⟨?_, ?_, ?_⟩
  · rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, nonsing_inv_mul _ hdet, one_smul]
  · unfold rootScore
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
    congr 1
    field_simp
  · intro j
    have hsym : Nh⁻¹ᵀ = Nh⁻¹ := by
      rw [transpose_nonsing_inv]
      congr 1
      have := hN.isHermitian
      rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    have hentry : ∀ i, (Nh⁻¹ * Xᵀ * Bᵀ) j i = (B * X * Nh⁻¹) i j := by
      intro i
      have ht : (B * X * Nh⁻¹)ᵀ = Nh⁻¹ * Xᵀ * Bᵀ := by
        rw [transpose_mul, transpose_mul, hsym, Matrix.mul_assoc]
      rw [← ht, transpose_apply]
    simp_rw [← map_smul, ← map_sum]
    congr 1
    funext i
    rw [hentry i, Matrix.mul_apply, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro k _
    simp only [coefficientMarks, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp

end Algebra

/-- **Theorem `thm:estimated` in the printed `N_n` form, `O_S` indicator processes, global (O3).**
Hypotheses: (M1)–(M2) (`hmodel`, with `σ ≠ 0` everywhere as in the printed model), (O2), (O3),
(E1) `σ⁻¹ N_n δ_n = T_n + o_p(1)`, (E2) with the printed coefficient function
`A_n(t) = n^{-1/2} N_n⁻¹ Xᵀ Rᵀ Σ(t)` and the joint limit `(𝔾, T, A)` (a tight measurable
triple, convention 6), (E3), (E4), where `N_n` is a design-measurable symmetric positive
definite matrix and the residuals are `e − X δ_n`.  Conclusion: the expansion
`Ŵ = W − Aᵀ T_n + o_p(1)` and the outer weak limit `𝔾 − Aᵀ T` with a tight measurable version.

The instance of `ResidualProcesses.EstimatedProcesses.estimated_projected_indicator` with
`Xd = √n X (σ N_n⁻¹)`, `d̂ = (√n)⁻¹ (σ⁻¹ N_n) δ_n`; the identities are
`P0.PrimaryScale.normalisation` (via `normalised_inputs`). -/
theorem estimated_projected_indicator_N
    {Ω I Ω' q : Type*} {E : ℕ → Type*} [MeasurableSpace Ω] [∀ m, MeasurableSpace (E m)]
    [MeasurableSpace Ω'] [PseudoMetricSpace I] [Nonempty I] [DecidableEq I]
    [Fintype q] [DecidableEq q]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    [MeasurableSpace (q → BoundedPath I)] [BorelSpace (q → BoundedPath I)]
    (htot : TotallyBounded (Set.univ : Set I)) (t : I → ℝ) (N J : ℕ → ℕ) (hN : ∀ m, 0 < N m)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (R : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (hmD : ∀ m, Measurable (D m)) (hmR : ∀ m, Measurable (R m))
    (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Λ ΛS : (m : ℕ) → E m → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σ : (m : ℕ) → E m → ℝ) (μ : (m : ℕ) → E m → Fin (N m) → ℝ)
    (hG : ∀ m, Measurable (G m)) (hΛ : ∀ m, Measurable (Λ m))
    (hΛS : ∀ m, Measurable (ΛS m)) (hσ : ∀ m, Measurable (σ m))
    (hμ : ∀ m, Measurable (μ m)) (hσne : ∀ m e, σ m e ≠ 0)
    (hmodel : ∀ m, ∀ᵐ e ∂P.map (D m), (Λ m e).PosSemidef ∧
      (ΛS m e).transpose = ΛS m e ∧ σ m e ≠ 0 ∧
      HasGaussianLaw id (condDistrib (R m) (D m) P e) ∧
      (∀ i, (∫ r : Fin (N m) → ℝ, r i ∂condDistrib (R m) (D m) P e) = 0) ∧
      covarianceMatrix id (condDistrib (R m) (D m) P e) =
        (σ m e)^2 • relativeCovariance (G m e) (Λ m e))
    (K : Ω → I → I → ℝ) (hK : ∀ s v, Measurable (fun ω ↦ K ω s v))
    (hposK : ∀ S : Finset I, ∀ᵐ ω ∂P, (finiteCovariance (K ω) S).PosSemidef)
    (ζ : ℕ → Ω → ℝ)
    (X : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ) (hX : ∀ m, Measurable (X m))
    (Nn : (m : ℕ) → E m → Matrix q q ℝ) (hNn : ∀ m, Measurable (Nn m))
    (hNpd : ∀ m e, (Nn m e).PosDef)
    (δ : (m : ℕ) → Ω → q → ℝ) (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (T : ℕ → Ω → q → ℝ) (hTm : ∀ m, Measurable (T m))
    (A : Ω → q → BoundedPath I) (hA : Measurable A) (htA : IsTightMeasureSet {P.map A})
    (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (Gl : Ω' → BoundedPath I) (Alim : Ω' → q → BoundedPath I) (Tlim : Ω' → q → ℝ)
    (hGl : Measurable Gl) (hAlim : Measurable Alim) (hTlim : Measurable Tlim)
    (htGl : IsTightMeasureSet {Q'.map Gl}) (htAlim : IsTightMeasureSet {Q'.map Alim}) :
    let U := fun m ω ↦ μ m (D m ω)+predictor (G m (D m ω)) (Λ m (D m ω))
      (ΛS m (D m ω)) *ᵥ R m ω
    let Z := fun m ω ↦ ((σ m (D m ω))⁻¹ • residualMatrix (G m (D m ω))) *ᵥ R m ω
    let W := fun m ω ↦ oraclePath t (U m ω) (Z m ω)
    let Bm := fun m ω ↦ residualMatrix (G m (D m ω))
    let rhat := fun m ω ↦ R m ω-X m (D m ω) *ᵥ δ m ω
    let ebar := fun m ω ↦ (σ m (D m ω))⁻¹ • (Bm m ω *ᵥ rhat m ω)
    let fitted := fun m ω ↦ oraclePath t (uhat m ω) ((σhat m ω)⁻¹ • (Bm m ω *ᵥ rhat m ω))
    let An := fun m ω j ↦ oraclePath t (U m ω)
      (fun i ↦ ((Nn m (D m ω))⁻¹ * (X m (D m ω))ᵀ * (Bm m ω)ᵀ) j i)
    let Rord := fun m ω ↦ oraclePath t (uhat m ω) (ebar m ω)-oraclePath t (U m ω) (ebar m ω)
    let Rcov := fun m ω ↦ oraclePath t (uhat m ω)
      (((σhat m ω)⁻¹ • Bm m ω-(σ m (D m ω))⁻¹ • Bm m ω) *ᵥ rhat m ω)
    let Dn := fun m ω ↦ (σ m (D m ω))⁻¹ • (Nn m (D m ω) *ᵥ δ m ω)
    -- (O2)
    (∀ S : Finset I, TendstoInMeasure P
      (fun m ω ↦ weightedCovariance (G m (D m ω)) (indicatorWeights (U m ω) (fun s : S ↦ t s.val)))
      atTop (fun ω ↦ finiteCovariance (K ω) S)) →
    -- (O3)
    (∀ m, ∀ᵐ ω ∂P, ∀ s v, (canonicalMetric (G m (D m ω)) (U m ω) (t s) (t v))^2 ≤
      (dist s v)^2+ζ m ω) →
    (∀ r : ℝ, 0 < r → Tendsto (fun m ↦ P {ω | r < ζ m ω}) atTop (𝓝 0)) →
    -- (E1)
    TendstoInDistribution T atTop Tlim (fun _ ↦ P) Q' →
    Small (fun _ ↦ P) (fun m ω ↦ Dn m ω-T m ω) →
    -- (E2)
    Small (fun _ ↦ P) (fun m ω ↦ An m ω-A ω) →
    (∀ S : Finset I, TendstoInDistribution
      (fun m ω ↦ ((fun s : S ↦ W m ω s.val), T m ω, (fun (s : S) j ↦ An m ω j s.val))) atTop
      (fun ω ↦ ((fun s : S ↦ Gl ω s.val), Tlim ω, (fun (s : S) j ↦ Alim ω j s.val)))
      (fun _ ↦ P) Q') →
    -- (E3) and (E4)
    Small (fun _ ↦ P) Rord → Small (fun _ ↦ P) Rcov →
    ∃ Y : Ω' → BoundedPath I,
      Measurable Y ∧ IsTightMeasureSet {Q'.map Y} ∧
      Y =ᵐ[Q'] (fun ω ↦ Gl ω-correction (Alim ω) (Tlim ω)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto
        (fun m ↦ P {ω | ε < dist (fitted m ω) (W m ω-correction (A ω) (T m ω))}) atTop (𝓝 0)) ∧
      ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
        Tendsto (fun m ↦ OuterWeakConvergence.boundedUpperMean P (fitted m) f) atTop
          (𝓝 (∫ ω, f (Y ω) ∂Q')) := by
  intro U Z W Bm rhat ebar fitted An Rord Rcov Dn hconv hcmp hζ hT hroot hAn hjoint hord hcov
  obtain ⟨Xd, hXd_def⟩ : ∃ Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ,
      Xd = fun m e ↦ Real.sqrt (N m) • (X m e * (σ m e • (Nn m e)⁻¹)) := ⟨_, rfl⟩
  obtain ⟨dh, hdh_def⟩ : ∃ dh : (m : ℕ) → Ω → q → ℝ,
      dh = fun m ω ↦ (Real.sqrt (N m))⁻¹ • (((σ m (D m ω))⁻¹ • Nn m (D m ω)) *ᵥ δ m ω) :=
    ⟨_, rfl⟩
  have hXd : ∀ m, Measurable (Xd m) := fun m ↦ by
    rw [hXd_def]
    exact normalised_design_measurable _ (X m) (Nn m) (σ m) (hX m) (hNn m) (hσ m)
  have h1 : ∀ m ω, Xd m (D m ω) *ᵥ dh m ω = X m (D m ω) *ᵥ δ m ω := fun m ω ↦ by
    rw [hXd_def, hdh_def]
    exact (normalised_inputs (hN m) (X m (D m ω)) (residualMatrix (G m (D m ω)))
      (Nn m (D m ω)) (hNpd m _) (σ m (D m ω)) (hσne m _) (δ m ω)).1
  have h2 : ∀ m ω, Real.sqrt (N m) • dh m ω = (σ m (D m ω))⁻¹ • (Nn m (D m ω) *ᵥ δ m ω) :=
    fun m ω ↦ by
      rw [hdh_def]
      exact (normalised_inputs (hN m) (X m (D m ω)) (residualMatrix (G m (D m ω)))
        (Nn m (D m ω)) (hNpd m _) (σ m (D m ω)) (hσne m _) (δ m ω)).2.1
  have h3 : ∀ m e j, coefficientMarks (residualMatrix (G m e)) (Xd m e) (σ m e) j =
      fun i ↦ ((Nn m e)⁻¹ * (X m e)ᵀ * (residualMatrix (G m e))ᵀ) j i := fun m e j ↦ by
    rw [hXd_def]
    exact (normalised_inputs (hN m) (X m e) (residualMatrix (G m e)) (Nn m e) (hNpd m e)
      (σ m e) (hσne m e) 0).2.2 j
  have base := estimated_projected_indicator htot t N J P D R hmD hmR G Λ ΛS σ μ hG hΛ hΛS hσ hμ
    hmodel K hK hposK ζ Xd hXd dh σhat uhat T hTm A hA htA Q' Gl Alim Tlim hGl hAlim hTlim
    htGl htAlim
  simp only [h1, h2, h3] at base
  exact base hconv hcmp hζ hT hroot hAn hjoint hord hcov

/-- **Theorem `thm:estimated` in the printed `N_n` form, fixed-part process `F` (indicator
weights, global (O3)).**  As `estimated_projected_indicator_N`, with `B = V^{-1/2}`
(`whitening G Λ`) in the oracle marks and in `A_n(t) = n^{-1/2} N_n⁻¹ Xᵀ Bᵀ Σ(t)`, and the
fitted transformation `V̂^{-1/2}` (`whitening G Λ̂`) in the primary process and (E4).

The instance of `ResidualProcesses.EstimatedProcesses.estimated_whitened_indicator` with
`Xd = √n X (σ N_n⁻¹)`, `d̂ = (√n)⁻¹ (σ⁻¹ N_n) δ_n`, through `P0.PrimaryScale.normalisation`. -/
theorem estimated_whitened_indicator_N
    {Ω I Ω' q : Type*} {E : ℕ → Type*} [MeasurableSpace Ω] [∀ m, MeasurableSpace (E m)]
    [MeasurableSpace Ω'] [PseudoMetricSpace I] [Nonempty I] [DecidableEq I]
    [Fintype q] [DecidableEq q]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    [MeasurableSpace (q → BoundedPath I)] [BorelSpace (q → BoundedPath I)]
    (htot : TotallyBounded (Set.univ : Set I)) (t : I → ℝ) (N J : ℕ → ℕ) (hN : ∀ m, 0 < N m)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (R : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (hmD : ∀ m, Measurable (D m)) (hmR : ∀ m, Measurable (R m))
    (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Λ : (m : ℕ) → E m → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σ : (m : ℕ) → E m → ℝ) (μ : (m : ℕ) → E m → Fin (N m) → ℝ)
    (hG : ∀ m, Measurable (G m)) (hΛ : ∀ m, Measurable (Λ m))
    (hσ : ∀ m, Measurable (σ m)) (hμ : ∀ m, Measurable (μ m)) (hσne : ∀ m e, σ m e ≠ 0)
    (hmodel : ∀ m, ∀ᵐ e ∂P.map (D m), (Λ m e).PosSemidef ∧ σ m e ≠ 0 ∧
      HasGaussianLaw id (condDistrib (R m) (D m) P e) ∧
      (∀ i, (∫ r : Fin (N m) → ℝ, r i ∂condDistrib (R m) (D m) P e) = 0) ∧
      covarianceMatrix id (condDistrib (R m) (D m) P e) =
        (σ m e)^2 • relativeCovariance (G m e) (Λ m e))
    (K : Ω → I → I → ℝ) (hK : ∀ s v, Measurable (fun ω ↦ K ω s v))
    (hposK : ∀ S : Finset I, ∀ᵐ ω ∂P, (finiteCovariance (K ω) S).PosSemidef)
    (ζ : ℕ → Ω → ℝ)
    (X : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ) (hX : ∀ m, Measurable (X m))
    (Nn : (m : ℕ) → E m → Matrix q q ℝ) (hNn : ∀ m, Measurable (Nn m))
    (hNpd : ∀ m e, (Nn m e).PosDef)
    (δ : (m : ℕ) → Ω → q → ℝ) (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (T : ℕ → Ω → q → ℝ) (hTm : ∀ m, Measurable (T m))
    (A : Ω → q → BoundedPath I) (hA : Measurable A) (htA : IsTightMeasureSet {P.map A})
    (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (Gl : Ω' → BoundedPath I) (Alim : Ω' → q → BoundedPath I) (Tlim : Ω' → q → ℝ)
    (hGl : Measurable Gl) (hAlim : Measurable Alim) (hTlim : Measurable Tlim)
    (htGl : IsTightMeasureSet {Q'.map Gl}) (htAlim : IsTightMeasureSet {Q'.map Alim}) :
    let U := fun m ω ↦ μ m (D m ω)
    let Z := fun m ω ↦ ((σ m (D m ω))⁻¹ • whitening (G m (D m ω)) (Λ m (D m ω))) *ᵥ R m ω
    let W := fun m ω ↦ oraclePath t (U m ω) (Z m ω)
    let Bm := fun m ω ↦ whitening (G m (D m ω)) (Λ m (D m ω))
    let Bh := fun m ω ↦ whitening (G m (D m ω)) (Λhat m ω)
    let rhat := fun m ω ↦ R m ω-X m (D m ω) *ᵥ δ m ω
    let ebar := fun m ω ↦ (σ m (D m ω))⁻¹ • (Bm m ω *ᵥ rhat m ω)
    let fitted := fun m ω ↦ oraclePath t (uhat m ω) ((σhat m ω)⁻¹ • (Bh m ω *ᵥ rhat m ω))
    let An := fun m ω j ↦ oraclePath t (U m ω)
      (fun i ↦ ((Nn m (D m ω))⁻¹ * (X m (D m ω))ᵀ * (Bm m ω)ᵀ) j i)
    let Rord := fun m ω ↦ oraclePath t (uhat m ω) (ebar m ω)-oraclePath t (U m ω) (ebar m ω)
    let Rcov := fun m ω ↦ oraclePath t (uhat m ω)
      (((σhat m ω)⁻¹ • Bh m ω-(σ m (D m ω))⁻¹ • Bm m ω) *ᵥ rhat m ω)
    let Dn := fun m ω ↦ (σ m (D m ω))⁻¹ • (Nn m (D m ω) *ᵥ δ m ω)
    -- (O2)
    (∀ S : Finset I, TendstoInMeasure P
      (fun m ω ↦ let A := indicatorWeights (U m ω) (fun s : S ↦ t s.val); A*A.transpose)
      atTop (fun ω ↦ finiteCovariance (K ω) S)) →
    -- (O3)
    (∀ m, ∀ᵐ ω ∂P, ∀ s v, (whitenedMetric (U m ω) (t s) (t v))^2 ≤ (dist s v)^2+ζ m ω) →
    (∀ r : ℝ, 0 < r → Tendsto (fun m ↦ P {ω | r < ζ m ω}) atTop (𝓝 0)) →
    -- (E1)
    TendstoInDistribution T atTop Tlim (fun _ ↦ P) Q' →
    Small (fun _ ↦ P) (fun m ω ↦ Dn m ω-T m ω) →
    -- (E2)
    Small (fun _ ↦ P) (fun m ω ↦ An m ω-A ω) →
    (∀ S : Finset I, TendstoInDistribution
      (fun m ω ↦ ((fun s : S ↦ W m ω s.val), T m ω, (fun (s : S) j ↦ An m ω j s.val))) atTop
      (fun ω ↦ ((fun s : S ↦ Gl ω s.val), Tlim ω, (fun (s : S) j ↦ Alim ω j s.val)))
      (fun _ ↦ P) Q') →
    -- (E3) and (E4)
    Small (fun _ ↦ P) Rord → Small (fun _ ↦ P) Rcov →
    ∃ Y : Ω' → BoundedPath I,
      Measurable Y ∧ IsTightMeasureSet {Q'.map Y} ∧
      Y =ᵐ[Q'] (fun ω ↦ Gl ω-correction (Alim ω) (Tlim ω)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto
        (fun m ↦ P {ω | ε < dist (fitted m ω) (W m ω-correction (A ω) (T m ω))}) atTop (𝓝 0)) ∧
      ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
        Tendsto (fun m ↦ OuterWeakConvergence.boundedUpperMean P (fitted m) f) atTop
          (𝓝 (∫ ω, f (Y ω) ∂Q')) := by
  intro U Z W Bm Bh rhat ebar fitted An Rord Rcov Dn hconv hcmp hζ hT hroot hAn hjoint hord hcov
  obtain ⟨Xd, hXd_def⟩ : ∃ Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ,
      Xd = fun m e ↦ Real.sqrt (N m) • (X m e * (σ m e • (Nn m e)⁻¹)) := ⟨_, rfl⟩
  obtain ⟨dh, hdh_def⟩ : ∃ dh : (m : ℕ) → Ω → q → ℝ,
      dh = fun m ω ↦ (Real.sqrt (N m))⁻¹ • (((σ m (D m ω))⁻¹ • Nn m (D m ω)) *ᵥ δ m ω) :=
    ⟨_, rfl⟩
  have hXd : ∀ m, Measurable (Xd m) := fun m ↦ by
    rw [hXd_def]
    exact normalised_design_measurable _ (X m) (Nn m) (σ m) (hX m) (hNn m) (hσ m)
  have h1 : ∀ m ω, Xd m (D m ω) *ᵥ dh m ω = X m (D m ω) *ᵥ δ m ω := fun m ω ↦ by
    rw [hXd_def, hdh_def]
    exact (normalised_inputs (hN m) (X m (D m ω)) (whitening (G m (D m ω)) (Λ m (D m ω)))
      (Nn m (D m ω)) (hNpd m _) (σ m (D m ω)) (hσne m _) (δ m ω)).1
  have h2 : ∀ m ω, Real.sqrt (N m) • dh m ω = (σ m (D m ω))⁻¹ • (Nn m (D m ω) *ᵥ δ m ω) :=
    fun m ω ↦ by
      rw [hdh_def]
      exact (normalised_inputs (hN m) (X m (D m ω)) (whitening (G m (D m ω)) (Λ m (D m ω)))
        (Nn m (D m ω)) (hNpd m _) (σ m (D m ω)) (hσne m _) (δ m ω)).2.1
  have h3 : ∀ m e j, coefficientMarks (whitening (G m e) (Λ m e)) (Xd m e) (σ m e) j =
      fun i ↦ ((Nn m e)⁻¹ * (X m e)ᵀ * (whitening (G m e) (Λ m e))ᵀ) j i := fun m e j ↦ by
    rw [hXd_def]
    exact (normalised_inputs (hN m) (X m e) (whitening (G m e) (Λ m e)) (Nn m e) (hNpd m e)
      (σ m e) (hσne m e) 0).2.2 j
  have base := estimated_whitened_indicator htot t N J P D R hmD hmR G Λ σ μ hG hΛ hσ hμ
    hmodel K hK hposK ζ Xd hXd dh σhat uhat Λhat T hTm A hA htA Q' Gl Alim Tlim hGl hAlim hTlim
    htGl htAlim
  simp only [h1, h2, h3] at base
  exact base hconv hcmp hζ hT hroot hAn hjoint hord hcov

end P0.AssembledLimitEstimated
