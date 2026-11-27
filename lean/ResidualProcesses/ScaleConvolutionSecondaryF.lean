import ResidualProcesses.ScaleConvolutionSecondary

/-! **Lemma `lem:relative-scale`, secondary conclusion for the `F` process**, in the
project's formalisation of the whitened secondary process (`SecondaryProcesses`,
`SecondarySmooth.secondary_whitened_smooth`): the regenerated marks are
`e# = σ̂⁻¹ B̂ {σ̂ V̂^{1/2} ξ − X(β̂# − β̂)}` with the fitted whitening
`B̂ = V̂^{-1/2}` (`LMMWhitening.whitening`) and the fitted relative covariance
`V̂ = I + G Λ̂ Gᵀ`.

On the feasible event `{σ̂ > 0, Λ̂ ⪰ 0}` (condition (S0)) the leading mark matrix
`B̂ V̂^{1/2}` is the identity (`LMMWhitening.sqrt_covariance_inverse`), so the leading
secondary marks are `ξ` itself and the contraction hypothesis of the abstract theorem
`ScaleConvolutionModel.secondary_relative_scale` holds with equality.  The correction
`σ̂⁻¹ B̂ X (β̂# − β̂)` is controlled by (P0) for `F`
(`σ̂⁻¹ n^{-1/2} ‖V̂^{-1/2} X‖_op = O_p(1)`, written as a bound with a factor bounded in
probability, required only on the feasible event) and by (S1).

* `leading_identity_F`, `leading_contraction_F`: the leading `F` mark matrix;
* `secondary_relative_scale_F`: the secondary conclusion, pointwise-supremum form, exactly
  parallel to `ScaleConvolutionSecondary.secondary_relative_scale_OS`;
* `secondary_relative_scale_F_path`: the same conclusion for the bounded secondary paths
  `SmoothMatrices.path (weight λ) t û e#` indexed by any `t : I → ℝ`, the objects used by
  `SecondarySmooth.secondary_whitened_smooth`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set Finset Matrix
open scoped ENNReal MatrixOrder

namespace ResidualProcesses
namespace ScaleConvolutionSecondaryF

open ScaleConvolutionModel ScaleConvolutionRelative StochasticBounds OrderingReplacementSmooth
open SecondaryProcesses LMMOracle LMMWhitening GeneralProjection RandomLMMKernels
open QuinticSmoothing ScaleConvolutionSecondary BoundedProcesses

/-- **The leading `F` secondary mark matrix is the identity** on the feasible event:
`V̂^{-1/2} V̂^{1/2} = I`, so the leading secondary marks are `ξ`. -/
theorem leading_identity_F {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin n) κ ℝ) (Λ : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) :
    whitening G Λ * CFC.sqrt (relativeCovariance G Λ) = 1 :=
  sqrt_covariance_inverse G Λ hΛ

/-- The leading `F` secondary marks are the standard normal vector itself. -/
theorem leading_marks_F {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin n) κ ℝ) (Λ : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (ξ : Fin n → ℝ) :
    leadingMarks (whitening G Λ) (relativeCovariance G Λ) ξ = ξ := by
  rw [leadingMarks, leading_identity_F G Λ hΛ, Matrix.one_mulVec]

/-- **The leading `F` secondary mark matrix is a contraction** (trivially: it is the
identity) on the feasible event. -/
theorem leading_contraction_F {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin n) κ ℝ) (Λ : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (x : Fin n → ℝ) :
    ((whitening G Λ * CFC.sqrt (relativeCovariance G Λ)).transpose *ᵥ x) ⬝ᵥ
      ((whitening G Λ * CFC.sqrt (relativeCovariance G Λ)).transpose *ᵥ x) ≤ x ⬝ᵥ x := by
  rw [leading_identity_F G Λ hΛ, Matrix.transpose_one, Matrix.one_mulVec]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Lemma `lem:relative-scale`, secondary conclusion for the `F` process.**  Under
(S0) (feasible fitted covariance with probability tending to one), (P0) for `F`
(`σ̂⁻¹ n^{-1/2} ‖V̂^{-1/2} X‖_op = O_p(1)`, written as a bound with a factor `κ₀` bounded
in probability, needed only on the feasible event), (S1) (in the project's form) and
`λ_n → λ_0 > 0` in probability, the `F` secondary process with the fitted ordering `û`
and the regenerated whitened marks satisfies `sup_t |Ŵ#_{λ_n} − Ŵ#_{λ_0}| = o_{p,#}(1)`
in outer probability. -/
theorem secondary_relative_scale_F {κt q : Type*} [Fintype κt] [DecidableEq κt] [Fintype q]
    [DecidableEq q]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ)
    (G : (m : ℕ) → Ω → Matrix (Fin (N m)) κt ℝ) (Λhat : (m : ℕ) → Ω → Matrix κt κt ℝ)
    (σhat : ℕ → Ω → ℝ) (βhat : (m : ℕ) → Ω → q → ℝ)
    (Xd : (m : ℕ) → Ω → Matrix (Fin (N m)) q ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (hS0 : Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0))
    (κ0 : ℕ → Ω → ℝ) (hκ0 : Bounded (fun _ ↦ P) κ0)
    (hP0 : ∀ m ω, 0 < σhat m ω ∧ (Λhat m ω).PosSemidef → ∀ w : q → ℝ,
      l2 (((σhat m ω)⁻¹ • (whitening (G m ω) (Λhat m ω) * Xd m ω)) *ᵥ w) ≤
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
    let esharp := fun m ω ξ ↦ secondaryMarks (whitening (G m ω) (Λhat m ω)) (Xd m ω)
      (relativeCovariance (G m ω) (Λhat m ω)) (βhat m ω) (σhat m ω) ξ
    ∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω | ENNReal.ofReal η <
      standardNormalLaw (Fin (N m)) {ξ | ∃ t,
        ε < |SmoothWeights.process (weight (lam m ω) (hpos m ω)) (uhat m ω) (esharp m ω ξ) t -
            SmoothWeights.process (weight lam0 hlam0) (uhat m ω) (esharp m ω ξ) t|}}) atTop
        (𝓝 0) := by
  intro esharp
  set Γh : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (N m)) ℝ :=
    fun m ω ↦ whitening (G m ω) (Λhat m ω) * CFC.sqrt (relativeCovariance (G m ω) (Λhat m ω))
    with hΓh
  set Feas : (m : ℕ) → Set Ω := fun m ↦ {ω | 0 < σhat m ω ∧ (Λhat m ω).PosSemidef} with hFeas
  have htight := root_score_tight P N (fun m ω ξ ↦ rootScore (Xd m ω)
    (relativeCovariance (G m ω) (Λhat m ω)) (βhat m ω) (σhat m ω) ξ) Tsharp hS1t hS1l
  have h := secondary_relative_scale P N uhat Γh Feas
    (by simpa only [hFeas, compl_ofPred] using hS0)
    (fun m ω hω x ↦ leading_contraction_F (G m ω) (Λhat m ω) hω.2 x)
    (fun m ω ξ ↦ Γh m ω *ᵥ ξ - esharp m ω ξ) κ0 hκ0
    (fun m ω ξ ↦ ‖rootScore (Xd m ω) (relativeCovariance (G m ω) (Λhat m ω)) (βhat m ω)
      (σhat m ω) ξ‖) (fun m ω ξ ↦ norm_nonneg _) htight
    (fun m ω hω ξ ↦ by
      simp only [Γh, esharp]
      rw [secondary_marks_split _ _ _ _ hω.1.ne']
      refine (hP0 m ω hω _).trans (le_of_eq ?_)
      rw [rootScore, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)])
    lam hlam0 hpos hlam
  intro ε η hε hη
  simpa only [sub_sub_cancel] using h ε η hε hη

/-- **Lemma `lem:relative-scale`, secondary conclusion for the `F` process, path form.**
For any threshold map `t : I → ℝ`, the bounded secondary paths
`SmoothMatrices.path (weight λ) t û e#` (the objects of
`SecondarySmooth.secondary_whitened_smooth`) at the data-selected scale `λ_n` and at the
fixed scale `λ_0` are uniformly close: for every `ε, η > 0`,
`P{ν_n(‖Ŵ#_{λ_n} − Ŵ#_{λ_0}‖_∞ > ε) > η} → 0`, in outer probability. -/
theorem secondary_relative_scale_F_path {κt q I : Type*} [Fintype κt] [DecidableEq κt]
    [Fintype q] [DecidableEq q]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ)
    (G : (m : ℕ) → Ω → Matrix (Fin (N m)) κt ℝ) (Λhat : (m : ℕ) → Ω → Matrix κt κt ℝ)
    (σhat : ℕ → Ω → ℝ) (βhat : (m : ℕ) → Ω → q → ℝ)
    (Xd : (m : ℕ) → Ω → Matrix (Fin (N m)) q ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (hS0 : Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0))
    (κ0 : ℕ → Ω → ℝ) (hκ0 : Bounded (fun _ ↦ P) κ0)
    (hP0 : ∀ m ω, 0 < σhat m ω ∧ (Λhat m ω).PosSemidef → ∀ w : q → ℝ,
      l2 (((σhat m ω)⁻¹ • (whitening (G m ω) (Λhat m ω) * Xd m ω)) *ᵥ w) ≤
        |κ0 m ω| * (Real.sqrt (N m : ℝ) * ‖w‖))
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (hS1t : ∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω | ENNReal.ofReal η <
      standardNormalLaw (Fin (N m)) {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0))
    (hS1l : ∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω | ENNReal.ofReal η <
      standardNormalLaw (Fin (N m)) {ξ | ε < ‖rootScore (Xd m ω)
        (relativeCovariance (G m ω) (Λhat m ω)) (βhat m ω) (σhat m ω) ξ - Tsharp m ω ξ‖}})
        atTop (𝓝 0))
    (lam : ℕ → Ω → ℝ) {lam0 : ℝ} (hlam0 : 0 < lam0) (hpos : ∀ m ω, 0 < lam m ω)
    (hlam : Small (fun _ ↦ P) (fun m ω ↦ lam m ω - lam0)) (t : I → ℝ) :
    let esharp := fun m ω ξ ↦ secondaryMarks (whitening (G m ω) (Λhat m ω)) (Xd m ω)
      (relativeCovariance (G m ω) (Λhat m ω)) (βhat m ω) (σhat m ω) ξ
    ∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω | ENNReal.ofReal η <
      standardNormalLaw (Fin (N m)) {ξ |
        ε < dist (SmoothMatrices.path (weight (lam m ω) (hpos m ω)) t (uhat m ω) (esharp m ω ξ))
          (SmoothMatrices.path (weight lam0 hlam0) t (uhat m ω) (esharp m ω ξ))}}) atTop
        (𝓝 0) := by
  intro esharp ε η hε hη
  have h := secondary_relative_scale_F P N G Λhat σhat βhat Xd uhat hS0 κ0 hκ0 hP0 Tsharp
    hS1t hS1l lam hlam0 hpos hlam ε η hε hη
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    (fun m ↦ measure_mono ?_)
  intro ω hω
  refine lt_of_lt_of_le hω (measure_mono ?_)
  intro ξ hξ
  obtain ⟨i, hi⟩ := (path_dist_gt_iff _ _ hε.le).mp hξ
  exact ⟨t i, by simpa only [SmoothMatrices.path_apply] using hi⟩

end ScaleConvolutionSecondaryF
end ResidualProcesses
