import ResidualProcesses.ScaleConvolutionLemma
import ResidualProcesses.SecondaryProcesses

/-! **Lemma `lem:relative-scale`, secondary conclusion for the `O_S` process**, in the
project's formalisation of the secondary process (`SecondaryProcesses`): the regenerated
marks are `e# = σ̂⁻¹ Q {σ̂ V̂^{1/2} ξ − X(β̂# − β̂)}` with the residual projection `Q` of the
random-effect design and the fitted relative covariance `V̂ = I + G Λ̂ Gᵀ`.  On the
feasible event `{σ̂ > 0, Λ̂ ⪰ 0}` (condition (S0)) the leading mark matrix `Q V̂^{1/2}` is a
contraction (its Gram matrix is the projection `Q`), so the abstract theorem
`ScaleConvolutionModel.secondary_relative_scale` applies with (P0) and (S1). -/

open MeasureTheory ProbabilityTheory Filter Topology Set Finset Matrix
open scoped ENNReal MatrixOrder

namespace ResidualProcesses
namespace ScaleConvolutionSecondary

open ScaleConvolutionModel ScaleConvolutionRelative StochasticBounds OrderingReplacementSmooth
open SecondaryProcesses LMMOracle GeneralProjection RandomLMMKernels QuinticSmoothing

/-- A symmetric idempotent matrix does not increase the quadratic form. -/
theorem projection_quadratic_le {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hs : Q.transpose = Q)
    (hi : Q * Q = Q) (x : Fin n → ℝ) : x ⬝ᵥ (Q *ᵥ x) ≤ x ⬝ᵥ x := by
  have h1 : (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) = x ⬝ᵥ (Q *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, mulVec_mulVec, hi]
    exact dotProduct_comm _ _
  have h2 : 0 ≤ (x - Q *ᵥ x) ⬝ᵥ (x - Q *ᵥ x) := by
    simp only [dotProduct, Pi.sub_apply]
    exact Finset.sum_nonneg (fun i _ ↦ mul_self_nonneg _)
  have h3 : (x - Q *ᵥ x) ⬝ᵥ (x - Q *ᵥ x) =
      x ⬝ᵥ x - x ⬝ᵥ (Q *ᵥ x) - (Q *ᵥ x) ⬝ᵥ x + (Q *ᵥ x) ⬝ᵥ (Q *ᵥ x) := by
    simp only [sub_dotProduct, dotProduct_sub]
    ring
  rw [h3, h1, dotProduct_comm (Q *ᵥ x) x] at h2
  linarith

/-- **The leading `O_S` secondary mark matrix is a contraction** on the feasible event. -/
theorem leading_contraction {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin n) κ ℝ) (Λ : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (x : Fin n → ℝ) :
    ((residualMatrix G * CFC.sqrt (relativeCovariance G Λ)).transpose *ᵥ x) ⬝ᵥ
      ((residualMatrix G * CFC.sqrt (relativeCovariance G Λ)).transpose *ᵥ x) ≤ x ⬝ᵥ x := by
  set V := relativeCovariance G Λ with hV
  set Q := residualMatrix G with hQ
  set M := Q * CFC.sqrt V with hM
  have hVpsd : V.PosSemidef := (relative_covariance_posDef G Λ hΛ).posSemidef
  have hGram : M * M.transpose = Q := by
    have hs := GaussianMatrixLaws.sqrt_gram V hVpsd
    have hQV : Q * V * Q.transpose = Q := by
      simpa only [hV, hQ, relativeCovariance, contribution] using residual_relative_covariance G Λ
    rw [hM, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt V), hs,
      ← Matrix.mul_assoc, hQV]
  have heq : (M.transpose *ᵥ x) ⬝ᵥ (M.transpose *ᵥ x) = x ⬝ᵥ (Q *ᵥ x) := by
    rw [← hGram, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
      Matrix.transpose_transpose, dotProduct_comm]
  rw [heq]
  exact projection_quadratic_le Q (residual_matrix_symmetric G) (residual_matrix_idempotent G) x

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The regenerated marks split into the leading Gaussian marks and the fixed-effect
correction (for `σ̂ ≠ 0`). -/
theorem secondary_marks_split {n : ℕ} {q : Type*} [Fintype q] [DecidableEq q] (B : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) q ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (β : q → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (ξ : Fin n → ℝ) :
    (B * CFC.sqrt V) *ᵥ ξ - secondaryMarks B X V β σ ξ =
      (σ⁻¹ • (B * X)) *ᵥ (reestimate X V β σ ξ - β) := by
  simp only [secondaryMarks, pseudoResidual, mulVec_sub, mulVec_smul, smul_sub, smul_smul,
    inv_mul_cancel₀ hσ, one_smul, ← mulVec_mulVec, Matrix.smul_mulVec]
  abel

/-- (S1) in the project's form (conditional tightness of `T#` and conditional
negligibility of `√n(β̂# − β̂) − T#`) gives conditional tightness of `‖√n(β̂# − β̂)‖`. -/
theorem root_score_tight {q : Type*} [Fintype q] (P : Measure Ω) (N : ℕ → ℕ)
    (Ssharp Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (hS1t : ∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω | ENNReal.ofReal η <
      standardNormalLaw (Fin (N m)) {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0))
    (hS1l : ∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω | ENNReal.ofReal η <
      standardNormalLaw (Fin (N m)) {ξ | ε < ‖Ssharp m ω ξ - Tsharp m ω ξ‖}}) atTop (𝓝 0)) :
    ∀ η : ℝ, 0 < η → ∃ R : ℝ, Tendsto (fun m ↦ P {ω | ENNReal.ofReal η <
      standardNormalLaw (Fin (N m)) {ξ | R < ‖Ssharp m ω ξ‖}}) atTop (𝓝 0) := by
  intro η hη
  obtain ⟨M, hM⟩ := hS1t (η/2) (by positivity)
  refine ⟨M + 1, ?_⟩
  have hl := hS1l 1 (η/2) one_pos (by positivity)
  have hsum := hM.add hl
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    (fun m ↦ (measure_mono ?_).trans (measure_union_le _ _))
  intro ω hω
  by_contra hcon
  simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hcon hω
  obtain ⟨h1, h2⟩ := hcon
  have hsub : {ξ | M + 1 < ‖Ssharp m ω ξ‖} ⊆
      {ξ | M < ‖Tsharp m ω ξ‖} ∪ {ξ | 1 < ‖Ssharp m ω ξ - Tsharp m ω ξ‖} := by
    intro ξ hξ
    by_contra hc
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hc hξ
    have := norm_le_norm_add_norm_sub' (Ssharp m ω ξ) (Tsharp m ω ξ)
    linarith [hc.1, hc.2]
  have hle := (measure_mono hsub).trans (measure_union_le (μ := standardNormalLaw (Fin (N m)))
    {ξ | M < ‖Tsharp m ω ξ‖} {ξ | 1 < ‖Ssharp m ω ξ - Tsharp m ω ξ‖})
  have h3 := hle.trans (add_le_add h1 h2)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at h3
  exact absurd hω (not_lt.mpr h3)

/-- **Lemma `lem:relative-scale`, secondary conclusion for the `O_S` process.**  Under
(S0) (feasible fitted covariance with probability tending to one), (P0)
(`σ̂⁻¹ n^{-1/2} ‖Q X‖_op = O_p(1)`, written as a bound with a factor `κ` bounded in
probability) and (S1) (in the project's form), and `λ_n → λ_0 > 0` in probability, the
secondary process with the fitted ordering and regenerated marks satisfies
`sup_t |Ŵ#_{λ_n} − Ŵ#_{λ_0}| = o_{p,#}(1)` in outer probability. -/
theorem secondary_relative_scale_OS {κt q : Type*} [Fintype κt] [DecidableEq κt] [Fintype q]
    [DecidableEq q]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ)
    (G : (m : ℕ) → Ω → Matrix (Fin (N m)) κt ℝ) (Λhat : (m : ℕ) → Ω → Matrix κt κt ℝ)
    (σhat : ℕ → Ω → ℝ) (βhat : (m : ℕ) → Ω → q → ℝ)
    (Xd : (m : ℕ) → Ω → Matrix (Fin (N m)) q ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (hS0 : Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0))
    (κ0 : ℕ → Ω → ℝ) (hκ0 : Bounded (fun _ ↦ P) κ0)
    (hP0 : ∀ m ω (w : q → ℝ), l2 (((σhat m ω)⁻¹ • (residualMatrix (G m ω) * Xd m ω)) *ᵥ w) ≤
      |κ0 m ω| * (Real.sqrt (N m : ℝ) * ‖w‖))
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (hS1t : ∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω | ENNReal.ofReal η <
      standardNormalLaw (Fin (N m)) {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0))
    (hS1l : ∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω | ENNReal.ofReal η <
      standardNormalLaw (Fin (N m)) {ξ | ε < ‖rootScore (Xd m ω)
        (relativeCovariance (G m ω) (Λhat m ω)) (βhat m ω) (σhat m ω) ξ - Tsharp m ω ξ‖}})
        atTop (𝓝 0))
    (lam : ℕ → Ω → ℝ) {lam0 : ℝ} (hlam0 : 0 < lam0) (hpos : ∀ m ω, 0 < lam m ω)
    (hlam : Small (fun _ ↦ P) (fun m ω ↦ lam m ω - lam0)) :
    let esharp := fun m ω ξ ↦ secondaryMarks (residualMatrix (G m ω)) (Xd m ω)
      (relativeCovariance (G m ω) (Λhat m ω)) (βhat m ω) (σhat m ω) ξ
    ∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω | ENNReal.ofReal η <
      standardNormalLaw (Fin (N m)) {ξ | ∃ t,
        ε < |SmoothWeights.process (weight (lam m ω) (hpos m ω)) (uhat m ω) (esharp m ω ξ) t -
            SmoothWeights.process (weight lam0 hlam0) (uhat m ω) (esharp m ω ξ) t|}}) atTop
        (𝓝 0) := by
  intro esharp
  set Γh : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (N m)) ℝ :=
    fun m ω ↦ residualMatrix (G m ω) * CFC.sqrt (relativeCovariance (G m ω) (Λhat m ω)) with hΓh
  set Feas : (m : ℕ) → Set Ω := fun m ↦ {ω | 0 < σhat m ω ∧ (Λhat m ω).PosSemidef} with hFeas
  have htight := root_score_tight P N (fun m ω ξ ↦ rootScore (Xd m ω)
    (relativeCovariance (G m ω) (Λhat m ω)) (βhat m ω) (σhat m ω) ξ) Tsharp hS1t hS1l
  have h := secondary_relative_scale P N uhat Γh Feas
    (by simpa only [hFeas, compl_ofPred] using hS0)
    (fun m ω hω x ↦ leading_contraction (G m ω) (Λhat m ω) hω.2 x)
    (fun m ω ξ ↦ Γh m ω *ᵥ ξ - esharp m ω ξ) κ0 hκ0
    (fun m ω ξ ↦ ‖rootScore (Xd m ω) (relativeCovariance (G m ω) (Λhat m ω)) (βhat m ω)
      (σhat m ω) ξ‖) (fun m ω ξ ↦ norm_nonneg _) htight
    (fun m ω hω ξ ↦ by
      simp only [Γh, esharp]
      rw [secondary_marks_split _ _ _ _ hω.1.ne']
      refine (hP0 m ω _).trans (le_of_eq ?_)
      rw [rootScore, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)])
    lam hlam0 hpos hlam
  intro ε η hε hη
  simpa only [sub_sub_cancel] using h ε η hε hη

end ScaleConvolutionSecondary
end ResidualProcesses
