import ResidualProcesses.OrderingReplacementSmooth
import ResidualProcesses.CovarianceReplacement
import ResidualProcesses.RandomInterceptInstance
import ResidualProcesses.OrderingReplacementIndicator
import ResidualProcesses.OrderingReplacementAffine

/-! **The random-intercept instance of the proposition "ML and REML with bounded group
sizes".** The general verification theorems — `ordering_replacement_smooth` for condition
(E3) and `covariance_replacement_smooth` for condition (E4), both for the quintic/Lipschitz
smooth weights — are instantiated with the explicit random-intercept algebra of
`RandomInterceptInstance`: the BLUP matrix `H(c)`, its derivative, the symmetric square root
`S` of `V(c) = I + c Z Zᵀ`, the whitening matrix `W(c) = V(c)^{-1/2}` and the residual
projection `P = I − Z Z⁺`.

Theorem 1 (`random_intercept_ordering_replacement_smooth`) discharges (V1)–(V3) for the
`O` process: the fitted-value perturbation identity, the independence of the data `(y, u)`
from the projected marks `P S ξ` (a zero cross-covariance of two linear images of one
Gaussian vector) and the normalized design bounds.

Theorem 2 (`random_intercept_covariance_replacement_smooth`) discharges the whitening
expansion for the `F` process: the first-order terms in `σ̂ − σ` and `ĉ − c` are the explicit
matrices `M₁ = −σ⁻² W(c)`, `M₂ = −σ⁻¹ diag(a'(c))`, and the remainder is `O(‖θ̂ − θ‖²)` in
operator norm on the event `σ̂ ≥ σ/2`, whose complement is asymptotically negligible. -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset
open scoped ENNReal BigOperators

namespace ResidualProcesses
namespace RandomInterceptVerification

open StochasticBounds RandomLMMKernels RandomInterceptInstance GeneralProjection

noncomputable section

/-! ### Deterministic linear algebra -/

section Deterministic

theorem sum_sq_eq_dotProduct {n : ℕ} (x : Fin n → ℝ) : ∑ i, (x i)^2 = x ⬝ᵥ x := by
  simp only [dotProduct, sq]

/-- The residual projection is an `ℓ₂`-contraction. -/
theorem residual_sum_sq_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (G : Matrix ι κ ℝ) (x : ι → ℝ) :
    ∑ i, ((residualMatrix G *ᵥ x) i)^2 ≤ ∑ i, (x i)^2 := by
  have h := residual_projection_contracts G (WithLp.toLp 2 x)
  rw [← residual_matrix_apply] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rwa [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h2

variable {n m : ℕ} (g : Fin n → Fin m)

theorem transpose_Z_mul_residual : (Z g).transpose * residualMatrix (Z g) = 0 := by
  have h := congrArg Matrix.transpose (residual_matrix_annihilates (Z g))
  rwa [Matrix.transpose_mul, residual_matrix_symmetric, Matrix.transpose_zero] at h

/-- `V(c) P = P`: the relative covariance acts as the identity on the residual space. -/
theorem V_mul_residual (c : ℝ) : V g c * residualMatrix (Z g) = residualMatrix (Z g) := by
  rw [V, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc,
    transpose_Z_mul_residual, Matrix.mul_zero, smul_zero, add_zero]

theorem H_mul_residual (c : ℝ) : H g c * residualMatrix (Z g) = 0 := by
  have h := congrArg Matrix.transpose (residual_mul_H g c)
  rwa [Matrix.transpose_mul, H_transpose, residual_matrix_symmetric, Matrix.transpose_zero] at h

theorem Hderiv_mul_residual (c : ℝ) : Hderiv g c * residualMatrix (Z g) = 0 := by
  have h := congrArg Matrix.transpose (residual_mul_Hderiv g c)
  rwa [Matrix.transpose_mul, Hderiv_transpose, residual_matrix_symmetric,
    Matrix.transpose_zero] at h

/-- The cross-covariance `(H S)(P S)ᵀ = H V P` vanishes. -/
theorem HS_mul_residual_S_transpose (c : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (hSsymm : S.transpose = S) (hS : S * S = V g c) :
    (H g c * S) * (residualMatrix (Z g) * S).transpose = 0 := by
  rw [Matrix.transpose_mul, hSsymm, residual_matrix_symmetric, Matrix.mul_assoc,
    ← Matrix.mul_assoc S S, hS, V_mul_residual, H_mul_residual]

theorem HderivS_mul_residual_S_transpose (c : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (hSsymm : S.transpose = S) (hS : S * S = V g c) :
    (Hderiv g c * S) * (residualMatrix (Z g) * S).transpose = 0 := by
  rw [Matrix.transpose_mul, hSsymm, residual_matrix_symmetric, Matrix.mul_assoc,
    ← Matrix.mul_assoc S S, hS, V_mul_residual, Hderiv_mul_residual]

theorem vecMul_symm (S : Matrix (Fin n) (Fin n) ℝ) (hSsymm : S.transpose = S) (x : Fin n → ℝ) :
    x ᵥ* S = S *ᵥ x := by
  rw [← Matrix.vecMul_transpose, hSsymm]

/-- `‖S x‖₂² = ⟨x, V x⟩` for a symmetric square root `S` of `V`. -/
theorem sum_sq_S_mulVec (c : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (hSsymm : S.transpose = S)
    (hS : S * S = V g c) (x : Fin n → ℝ) :
    ∑ i, ((S *ᵥ x) i)^2 = x ⬝ᵥ (V g c *ᵥ x) := by
  rw [sum_sq_eq_dotProduct, ← hS, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    vecMul_symm S hSsymm, dotProduct_comm]

/-- The operator bound `‖S x‖₂² ≤ (1 + mmax c) ‖x‖₂²` for the square root of `V`. -/
theorem S_sum_sq_le (c : ℝ) (hc : 0 ≤ c) (mmax : ℝ) (hm : ∀ j, (cnt g j : ℝ) ≤ mmax)
    (hmm : 0 ≤ mmax) (S : Matrix (Fin n) (Fin n) ℝ) (hSsymm : S.transpose = S)
    (hS : S * S = V g c) (x : Fin n → ℝ) :
    ∑ i, ((S *ᵥ x) i)^2 ≤ (1 + mmax * c) * ∑ i, (x i)^2 := by
  rw [sum_sq_S_mulVec g c S hSsymm hS]
  have h0 : 0 ≤ 1 + mmax * c := by positivity
  have hV : CovarianceReplacement.l2 (V g c *ᵥ x) ≤ (1 + mmax * c) * CovarianceReplacement.l2 x :=
    CovarianceReplacement.l2_mulVec_le (V g c) (1 + mmax * c) h0
      (V_mulVec_sq_le g c hc mmax hm) x
  calc x ⬝ᵥ (V g c *ᵥ x) ≤ |x ⬝ᵥ (V g c *ᵥ x)| := le_abs_self _
    _ ≤ CovarianceReplacement.l2 x * CovarianceReplacement.l2 (V g c *ᵥ x) :=
        CovarianceReplacement.abs_dotProduct_le _ _
    _ ≤ CovarianceReplacement.l2 x * ((1 + mmax * c) * CovarianceReplacement.l2 x) :=
        mul_le_mul_of_nonneg_left hV (CovarianceReplacement.l2_nonneg x)
    _ = (1 + mmax * c) * ∑ i, (x i)^2 := by
        rw [← CovarianceReplacement.l2_sq]
        ring

/-- The contracted marks `Γ = P S` satisfy the transposed contraction `‖Γᵀ x‖₂ ≤ ‖x‖₂`,
since `Γ Γᵀ = P V P = P`. -/
theorem residual_S_contraction (c : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (hSsymm : S.transpose = S) (hS : S * S = V g c) (x : Fin n → ℝ) :
    ((residualMatrix (Z g) * S).transpose *ᵥ x) ⬝ᵥ ((residualMatrix (Z g) * S).transpose *ᵥ x) ≤
      x ⬝ᵥ x := by
  rw [Matrix.transpose_mul, hSsymm, residual_matrix_symmetric, ← Matrix.mulVec_mulVec,
    ← sum_sq_eq_dotProduct, sum_sq_S_mulVec g c S hSsymm hS, Matrix.mulVec_mulVec,
    V_mul_residual, ← sum_sq_eq_dotProduct, ← sum_sq_eq_dotProduct]
  exact residual_sum_sq_le _ _

/-- A design with entries bounded by `CX` satisfies `‖X v‖₂² ≤ CX² p n ‖v‖₂²`. -/
theorem design_sum_sq_le {p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (CX : ℝ)
    (hX : ∀ i j, |X i j| ≤ CX) (v : Fin p → ℝ) :
    ∑ i, ((X *ᵥ v) i)^2 ≤ CX^2 * p * n * ∑ j, (v j)^2 := by
  have hrow : ∀ i, ((X *ᵥ v) i)^2 ≤ CX^2 * p * ∑ j, (v j)^2 := by
    intro i
    calc ((X *ᵥ v) i)^2 = (∑ j, X i j * v j)^2 := rfl
      _ ≤ (∑ j, (X i j)^2) * ∑ j, (v j)^2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (∑ _j : Fin p, CX^2) * ∑ j, (v j)^2 := by
          apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))
          apply Finset.sum_le_sum
          intro j _
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hX i j) 2
      _ = CX^2 * p * ∑ j, (v j)^2 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  calc ∑ i, ((X *ᵥ v) i)^2 ≤ ∑ _i : Fin n, CX^2 * p * ∑ j, (v j)^2 :=
        Finset.sum_le_sum (fun i _ ↦ hrow i)
    _ = CX^2 * p * n * ∑ j, (v j)^2 := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Deterministic

/-! ### Probabilistic ingredients -/

section Probabilistic

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Independence under the image measure transports to independence of the compositions. -/
theorem indepFun_comp_of_map {E F G : Type*} [MeasurableSpace E] [MeasurableSpace F]
    [MeasurableSpace G] (P : Measure Ω) (ξ : Ω → E) (hξ : Measurable ξ) (f : E → F) (h : E → G)
    (hf : Measurable f) (hh : Measurable h) (hind : IndepFun f h (P.map ξ)) :
    IndepFun (fun ω ↦ f (ξ ω)) (fun ω ↦ h (ξ ω)) P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind ⊢
  intro s t hs ht
  have := hind s t hs ht
  rwa [Measure.map_apply hξ ((hf hs).inter (hh ht)), Measure.map_apply hξ (hf hs),
    Measure.map_apply hξ (hh ht)] at this

/-- `n⁻¹ ‖ξ‖₂²` is bounded in probability for standard normal `ξ`. -/
theorem inv_sum_sq_bounded (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m))) :
    Bounded (fun _ ↦ P) (fun m ω ↦ (N m : ℝ)⁻¹ * ∑ i, (ξ m ω i)^2) := by
  have h := OrderingReplacementSmooth.inv_sqrt_l2_mulVec_bounded P N hN ξ hξm hξ (fun _ ↦ 1)
    (fun m x ↦ by simp only [Matrix.transpose_one, Matrix.one_mulVec, le_refl])
  have h2 := OrderingReplacementSmooth.bounded_mul _ _ _ h h
  refine OrderingReplacementSmooth.bounded_of_norm_le _ _ _ h2 (fun m ω ↦ ?_)
  apply le_of_eq
  congr 1
  simp only [Matrix.one_mulVec]
  rw [← sq, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    OrderingReplacementSmooth.l2_sq]

end Probabilistic

/-! ### Theorem 1: ordering replacement (E3) for the `O` process -/

section OrderingReplacement

open OrderingReplacementSmooth

variable {Ω I : Type*} [MeasurableSpace Ω]

/-- **(E3) for the random-intercept `O` process, smooth weights.** The data are
`y = X β + e` with `e = σ S ξ ~ N(0, σ² V(c))`, the oracle fitted values are
`yO = X β + H(c) e`, the estimated ones `ŷO = X β̂ + H(ĉ)(y − X β̂)`, and the adjusted marks are
`ē = σ⁻¹ P (e − X d)` with `P = I − Z Z⁺`. Root-`n` consistency of `(β̂, ĉ)` gives the ordering
replacement remainder uniformly in the index set, in outer probability. -/
theorem random_intercept_ordering_replacement_smooth
    (P : Measure Ω) [IsProbabilityMeasure P]
    (t : I → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (mg : ℕ → ℕ) (g : (m : ℕ) → Fin (N m) → Fin (mg m))
    (mmax : ℝ) (hm : ∀ m j, (cnt (g m) j : ℝ) ≤ mmax)
    (p : ℕ) (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ) (c : ℝ) (hc : 0 ≤ c)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hSsymm : ∀ m, (S m).transpose = S m) (hS : ∀ m, S m * S m = V (g m) c)
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (chat : ℕ → Ω → ℝ) (hchat : ∀ m ω, 0 ≤ chat m ω)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hcr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * (chat m ω - c))) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let y := fun m ω ↦ X m *ᵥ β + e m ω
    let d := fun m ω ↦ βhat m ω - β
    let yO := fun m ω ↦ X m *ᵥ β + H (g m) c *ᵥ e m ω
    let yhatO := fun m ω ↦ X m *ᵥ βhat m ω + H (g m) (chat m ω) *ᵥ (y m ω - X m *ᵥ βhat m ω)
    let Pm := fun m ↦ GeneralProjection.residualMatrix (Z (g m))
    let ebar := fun m ω ↦ σ⁻¹ • (Pm m *ᵥ (e m ω - X m *ᵥ d m ω))
    Small (fun _ ↦ P) (fun m ω ↦
      SmoothMatrices.path (QuinticSmoothing.weight lam hlam) t (yhatO m ω) (ebar m ω) -
      SmoothMatrices.path (QuinticSmoothing.weight lam hlam) t (yO m ω) (ebar m ω)) := by
  intro e y d yO yhatO Pm ebar
  obtain ⟨m0, hm0⟩ := (hN.eventually (eventually_gt_atTop 0)).exists
  have hmm : 0 ≤ mmax := mmax_nonneg (g m0) mmax (hm m0) ⟨0, hm0⟩
  have hX' : ∀ m i j, |X m i j| ≤ |CX| := fun m i j ↦ (hX m i j).trans (le_abs_self _)
  have hV0 : 0 ≤ 1 + mmax * c := by positivity
  /- The ingredients of the general theorem. -/
  set u : (m : ℕ) → Ω → Fin 1 → Fin (N m) → ℝ := fun m ω _ ↦ Hderiv (g m) c *ᵥ e m ω with hu_def
  set γ : (m : ℕ) → Ω → Fin 1 → ℝ := fun m ω _ ↦ chat m ω - c with hγ_def
  set r : (m : ℕ) → Ω → Fin (N m) → ℝ := fun m ω ↦
    -((H (g m) (chat m ω) - H (g m) c) *ᵥ (X m *ᵥ d m ω)) +
      ((H (g m) (chat m ω) - H (g m) c - (chat m ω - c) • Hderiv (g m) c) *ᵥ e m ω) with hr_def
  set M : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ := fun m ↦ (1 - H (g m) c) * X m with hM_def
  set BX : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ := fun m ↦ σ⁻¹ • (Pm m * X m) with hBX_def
  set Γ : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ := fun m ↦ Pm m * S m with hΓ_def
  set CM : ℝ := 2 * |CX| * Real.sqrt (p : ℝ) with hCM_def
  set CB : ℝ := σ⁻¹ * |CX| * Real.sqrt (p : ℝ) with hCB_def
  /- Measurability. -/
  have he : ∀ m, Measurable (e m) := fun m ↦
    ((OrderingReplacementIndicator.mulVec_measurable (S m)).comp (hξm m)).const_smul σ
  have hy : ∀ m, Measurable (yO m) := fun m ↦
    measurable_const.add ((OrderingReplacementIndicator.mulVec_measurable _).comp (he m))
  have hu : ∀ m, Measurable (u m) := fun m ↦
    Measurable.of_eval (fun _ ↦ (OrderingReplacementIndicator.mulVec_measurable _).comp (he m))
  /- (V2): independence of `(yO, u)` and `Γ ξ`. -/
  have hind : ∀ m, IndepFun (fun ω ↦ (yO m ω, u m ω)) (fun ω ↦ Γ m *ᵥ ξ m ω) P := by
    intro m
    let A : Matrix (Fin (N m) ⊕ Fin (N m)) (Fin (N m)) ℝ :=
      Matrix.fromRows (H (g m) c * S m) (Hderiv (g m) c * S m)
    have hAB : A * (Γ m).transpose = 0 := by
      simp only [A, Γ]
      rw [Matrix.fromRows_mul, HS_mul_residual_S_transpose (g m) c (S m) (hSsymm m) (hS m),
        HderivS_mul_residual_S_transpose (g m) c (S m) (hSsymm m) (hS m), Matrix.fromRows_zero]
    have hcan : IndepFun (fun z : Fin (N m) → ℝ ↦ A *ᵥ z) (fun z ↦ Γ m *ᵥ z)
        (standardNormalLaw (Fin (N m))) :=
      GaussianMatrixTransforms.matrix_transforms_independent (fun z ↦ z)
        OrderingReplacementIndicator.standard_normal_hasGaussianLaw A (Γ m)
        (by rw [OrderingReplacementIndicator.standard_normal_covariance, Matrix.mul_one]; exact hAB)
    have hP : IndepFun (fun ω ↦ A *ᵥ ξ m ω) (fun ω ↦ Γ m *ᵥ ξ m ω) P := by
      rw [← hξ m] at hcan
      exact indepFun_comp_of_map P (ξ m) (hξm m) _ _
        (OrderingReplacementIndicator.mulVec_measurable A)
        (OrderingReplacementIndicator.mulVec_measurable (Γ m)) hcan
    let φ : (Fin (N m) ⊕ Fin (N m) → ℝ) → (Fin (N m) → ℝ) × (Fin 1 → Fin (N m) → ℝ) :=
      fun a ↦ (X m *ᵥ β + σ • (fun i ↦ a (Sum.inl i)), fun _ ↦ σ • (fun i ↦ a (Sum.inr i)))
    have hφ : Measurable φ := by
      apply Measurable.prodMk
      · exact measurable_const.add
          ((Measurable.of_eval (fun i ↦ measurable_pi_apply (Sum.inl i))).const_smul σ)
      · exact Measurable.of_eval
          (fun _ ↦ (Measurable.of_eval (fun i ↦ measurable_pi_apply (Sum.inr i))).const_smul σ)
    have hcomp := hP.comp hφ measurable_id
    have heq : (φ ∘ fun ω ↦ A *ᵥ ξ m ω) = fun ω ↦ (yO m ω, u m ω) := by
      funext ω
      simp only [Function.comp, φ, A, Matrix.fromRows_mulVec, Sum.elim_inl, Sum.elim_inr, yO, u,
        e, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
    rw [heq, Function.id_comp] at hcomp
    exact hcomp
  /- (V3): the normalized design bounds. -/
  have hCM : 0 ≤ CM := by positivity
  have hCB : 0 ≤ CB := by positivity
  have hM : ∀ m (v : Fin p → ℝ), ∑ i, ((M m *ᵥ v) i)^2 ≤ CM^2 * (N m : ℝ) * ∑ j, (v j)^2 := by
    intro m v
    simp only [M]
    rw [← Matrix.mulVec_mulVec]
    calc ∑ i, (((1 - H (g m) c) *ᵥ (X m *ᵥ v)) i)^2 ≤ 4 * ∑ i, ((X m *ᵥ v) i)^2 :=
          one_sub_H_mulVec_sq_le _ c hc _
      _ ≤ 4 * (|CX|^2 * p * (N m : ℝ) * ∑ j, (v j)^2) := by
          gcongr
          exact design_sum_sq_le (X m) |CX| (hX' m) v
      _ = CM^2 * (N m : ℝ) * ∑ j, (v j)^2 := by
          rw [hCM_def, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
          ring
  have hBX : ∀ m (v : Fin p → ℝ), ∑ i, ((BX m *ᵥ v) i)^2 ≤ CB^2 * (N m : ℝ) * ∑ j, (v j)^2 := by
    intro m v
    simp only [BX]
    rw [Matrix.smul_mulVec, sum_sq_smul, ← Matrix.mulVec_mulVec]
    calc (σ⁻¹)^2 * ∑ i, ((Pm m *ᵥ (X m *ᵥ v)) i)^2 ≤ (σ⁻¹)^2 * ∑ i, ((X m *ᵥ v) i)^2 :=
          mul_le_mul_of_nonneg_left (residual_sum_sq_le _ _) (sq_nonneg _)
      _ ≤ (σ⁻¹)^2 * (|CX|^2 * p * (N m : ℝ) * ∑ j, (v j)^2) := by
          gcongr
          exact design_sum_sq_le (X m) |CX| (hX' m) v
      _ = CB^2 * (N m : ℝ) * ∑ j, (v j)^2 := by
          rw [hCB_def, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
          ring
  /- (V1): the contraction `Γ`, the coefficient bounds, the multipliers and the remainder. -/
  have hΓ : ∀ m (x : Fin (N m) → ℝ),
      ((Γ m).transpose *ᵥ x) ⬝ᵥ ((Γ m).transpose *ᵥ x) ≤ x ⬝ᵥ x :=
    fun m x ↦ residual_S_contraction (g m) c (S m) (hSsymm m) (hS m) x
  have hγ : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • γ m ω) := by
    refine bounded_of_norm_le _ _ _ hcr (fun m ω ↦ ?_)
    simp only [γ]
    rw [norm_smul, pi_norm_const, norm_mul]
  have hξb := inv_sum_sq_bounded P N hN ξ hξm hξ
  have hu2 : Bounded (fun _ ↦ P)
      (fun m ω (k : Fin 1) ↦ (N m : ℝ)⁻¹ * ∑ i, (u m ω k i)^2) := by
    refine bounded_of_norm_le _ _ _
      (bounded_const_mul _ _ hξb (mmax^2 * σ^2 * (1 + mmax * c))) (fun m ω ↦ ?_)
    simp only [u]
    rw [pi_norm_const, Real.norm_eq_abs, Real.norm_eq_abs]
    have hbound : (N m : ℝ)⁻¹ * ∑ i, ((Hderiv (g m) c *ᵥ e m ω) i)^2 ≤
        mmax^2 * σ^2 * (1 + mmax * c) * ((N m : ℝ)⁻¹ * ∑ i, (ξ m ω i)^2) := by
      calc (N m : ℝ)⁻¹ * ∑ i, ((Hderiv (g m) c *ᵥ e m ω) i)^2
          ≤ (N m : ℝ)⁻¹ * (mmax^2 * ∑ i, (e m ω i)^2) := by
            gcongr
            exact Hderiv_mulVec_sq_le _ c hc mmax (hm m) _
        _ = (N m : ℝ)⁻¹ * (mmax^2 * (σ^2 * ∑ i, ((S m *ᵥ ξ m ω) i)^2)) := by
            simp only [e]
            rw [sum_sq_smul]
        _ ≤ (N m : ℝ)⁻¹ * (mmax^2 * (σ^2 * ((1 + mmax * c) * ∑ i, (ξ m ω i)^2))) := by
            gcongr
            exact S_sum_sq_le (g m) c hc mmax (hm m) hmm (S m) (hSsymm m) (hS m) _
        _ = _ := by ring
    have h0 : 0 ≤ (N m : ℝ)⁻¹ * ∑ i, ((Hderiv (g m) c *ᵥ e m ω) i)^2 := by positivity
    rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans hbound)]
    exact hbound
  have hsn : Small (fun _ ↦ P) (fun m (_ : Ω) ↦ (Real.sqrt (N m : ℝ))⁻¹) :=
    small_of_tendsto_zero _ _ (tendsto_inv_sqrt N hN)
  have hr : Small (fun _ ↦ P) (fun m ω ↦ Real.sqrt (∑ i, (r m ω i)^2)) := by
    /- The bounded factor `Y`. -/
    set Y : ℕ → Ω → ℝ := fun m ω ↦
      2 * mmax^2 * |CX|^2 * (p : ℝ)^2 *
          ((Real.sqrt (N m : ℝ) * (chat m ω - c)) * (Real.sqrt (N m : ℝ) * (chat m ω - c))) *
          (‖Real.sqrt (N m : ℝ) • (βhat m ω - β)‖ * ‖Real.sqrt (N m : ℝ) • (βhat m ω - β)‖) +
        2 * mmax^4 * σ^2 * (1 + mmax * c) *
          (((Real.sqrt (N m : ℝ) * (chat m ω - c)) * (Real.sqrt (N m : ℝ) * (chat m ω - c))) *
            ((Real.sqrt (N m : ℝ) * (chat m ω - c)) * (Real.sqrt (N m : ℝ) * (chat m ω - c)))) *
          ((N m : ℝ)⁻¹ * ∑ i, (ξ m ω i)^2) with hY_def
    have hY : Bounded (fun _ ↦ P) Y := by
      apply bounded_add
      · apply bounded_mul _ _ _ (bounded_const_mul _ _ (bounded_mul _ _ _ hcr hcr) _)
        exact bounded_mul _ _ _ (bounded_norm _ _ hd) (bounded_norm _ _ hd)
      · apply bounded_mul _ _ _ (bounded_const_mul _ _ (bounded_mul _ _ _
          (bounded_mul _ _ _ hcr hcr) (bounded_mul _ _ _ hcr hcr)) _) hξb
    refine small_of_norm_le_eventually _ _ _
      (small_mul_bounded _ _ _ hsn (bounded_sqrt _ _ hY)) ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with m hmpos ω
    have hn : (0 : ℝ) < N m := by exact_mod_cast hmpos
    set s : ℝ := Real.sqrt (N m : ℝ) with hs_def
    have hs : s^2 = N m := Real.sq_sqrt (Nat.cast_nonneg _)
    have hs0 : 0 < s := Real.sqrt_pos.mpr hn
    /- The deterministic remainder bound. -/
    have hrem := remainder_sq_le (g m) c (chat m ω) hc (hchat m ω) mmax (hm m)
      (X m *ᵥ d m ω) (e m ω)
    dsimp only at hrem
    have hXd : ∑ i, ((X m *ᵥ d m ω) i)^2 ≤ |CX|^2 * (p : ℝ)^2 * ‖s • d m ω‖^2 := by
      have h1 : l2 (X m *ᵥ d m ω) ≤ |CX| * Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) * ‖s • d m ω‖ := by
        have := l2_mulVec_le_norm_smul (X m) (|CX| * Real.sqrt (p : ℝ)) (by positivity)
          (fun v ↦ by
            have := design_sum_sq_le (X m) |CX| (hX' m) v
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
            linarith) (d m ω)
        linarith
      have h2 := pow_le_pow_left₀ (l2_nonneg _) h1 2
      rw [l2_sq] at h2
      calc ∑ i, ((X m *ᵥ d m ω) i)^2
          ≤ (|CX| * Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) * ‖s • d m ω‖)^2 := h2
        _ = |CX|^2 * (p : ℝ)^2 * ‖s • d m ω‖^2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
            ring
    have hee : ∑ i, (e m ω i)^2 ≤ σ^2 * ((1 + mmax * c) * ∑ i, (ξ m ω i)^2) := by
      simp only [e]
      rw [sum_sq_smul]
      gcongr
      exact S_sum_sq_le (g m) c hc mmax (hm m) hmm (S m) (hSsymm m) (hS m) _
    have hrY : ∑ i, (r m ω i)^2 ≤ (N m : ℝ)⁻¹ * Y m ω := by
      calc ∑ i, (r m ω i)^2
          ≤ 2 * (mmax * |chat m ω - c|)^2 * ∑ i, ((X m *ᵥ d m ω) i)^2 +
            2 * (mmax^2 * (chat m ω - c)^2)^2 * ∑ i, (e m ω i)^2 := hrem
        _ ≤ 2 * (mmax * |chat m ω - c|)^2 * (|CX|^2 * (p : ℝ)^2 * ‖s • d m ω‖^2) +
            2 * (mmax^2 * (chat m ω - c)^2)^2 *
              (σ^2 * ((1 + mmax * c) * ∑ i, (ξ m ω i)^2)) := by gcongr
        _ = (N m : ℝ)⁻¹ * Y m ω := by
            simp only [Y, d]
            rw [← hs_def, ← hs]
            simp only [mul_pow, sq_abs]
            field_simp
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (by positivity)]
    calc Real.sqrt (∑ i, (r m ω i)^2) ≤ Real.sqrt ((N m : ℝ)⁻¹ * Y m ω) := Real.sqrt_le_sqrt hrY
      _ = (Real.sqrt (N m : ℝ))⁻¹ * Real.sqrt (Y m ω) := by
          rw [Real.sqrt_mul (inv_nonneg.mpr hn.le), Real.sqrt_inv]
  /- Assemble. -/
  have key := ordering_replacement_smooth P t lam hlam N hN p 1 ξ hξm hξ Γ hΓ yO hy u hu hind
    d γ r M CM hCM hM BX CB hCB hBX hd hγ hu2 hr
  dsimp only at key
  have h1 : ∀ m ω, yhatO m ω = yO m ω + M m *ᵥ d m ω + ∑ k, γ m ω k • u m ω k + r m ω := by
    intro m ω
    have hfp := fitted_perturbation (g m) (X m) β (βhat m ω) (e m ω) c (chat m ω)
    dsimp only at hfp
    rw [sub_eq_iff_eq_add] at hfp
    simp only [yhatO, yO, y, d, u, γ, r, M, Fin.sum_univ_one, ← Matrix.mulVec_mulVec]
    rw [hfp]
    abel
  have h2 : ∀ m ω, ebar m ω = Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω := by
    intro m ω
    simp only [ebar, e, d, Γ, BX, Matrix.mulVec_sub, smul_sub, Matrix.mulVec_smul, smul_smul,
      inv_mul_cancel₀ hσ.ne', one_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  have hfun : (fun m ω ↦
      SmoothMatrices.path (QuinticSmoothing.weight lam hlam) t (yhatO m ω) (ebar m ω) -
      SmoothMatrices.path (QuinticSmoothing.weight lam hlam) t (yO m ω) (ebar m ω)) =
      (fun m ω ↦
      SmoothMatrices.path (QuinticSmoothing.weight lam hlam) t
        (yO m ω + M m *ᵥ d m ω + ∑ k, γ m ω k • u m ω k + r m ω)
        (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω) -
      SmoothMatrices.path (QuinticSmoothing.weight lam hlam) t (yO m ω)
        (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω)) := by
    funext m ω
    rw [h1 m ω, h2 m ω]
  rw [hfun]
  exact key

end OrderingReplacement

/-! ### Theorem 2: covariance replacement (E4) for the `F` process -/

section CovarianceReplacementInstance

open CovarianceReplacement

variable {Ω I : Type*} [MeasurableSpace Ω]

/-- **(E4) for the random-intercept `F` process, smooth weights.** The oracle whitening
matrix is `B^F = W(c) = V(c)^{-1/2}` (scaled by `σ⁻¹`), its estimated version is
`σ̂⁻¹ W(ĉ)`, and the whitening expansion
`σ̂⁻¹ W(ĉ) − σ⁻¹ W(c) = (σ̂ − σ) M₁ + (ĉ − c) M₂ + R_n` with `‖R_n‖ = O((σ̂ − σ)² + (ĉ − c)²)`
on `{σ̂ ≥ σ/2}` makes the replacement remainder vanish uniformly in the index set. -/
theorem random_intercept_covariance_replacement_smooth
    (P : Measure Ω) [IsProbabilityMeasure P]
    (w : SmoothWeights.Weight) (L : ℝ) (hL : 0 ≤ L) (hw : ∀ x y, |w x - w y| ≤ L * |x - y|)
    (t : I → ℝ) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (mg : ℕ → ℕ)
    (g : (m : ℕ) → Fin (N m) → Fin (mg m))
    (mmax : ℝ) (hm : ∀ m j, (cnt (g m) j : ℝ) ≤ mmax)
    (p : ℕ) (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ) (c : ℝ) (hc : 0 ≤ c)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hSsymm : ∀ m, (S m).transpose = S m) (hS : ∀ m, S m * S m = V (g m) c)
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (σhat : ℕ → Ω → ℝ) (chat : ℕ → Ω → ℝ)
    (hchat : ∀ m ω, 0 ≤ chat m ω)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hσr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * (σhat m ω - σ)))
    (hcr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * (chat m ω - c))) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let U := fun m ↦ X m *ᵥ β
    let d := fun m ω ↦ βhat m ω - β
    let uhat := fun m ω ↦ U m + X m *ᵥ d m ω
    let rhat := fun m ω ↦ e m ω - X m *ᵥ d m ω
    Small (fun _ ↦ P) (fun m ω ↦ SmoothMatrices.path w t (uhat m ω)
      ((((σhat m ω)⁻¹ • W (g m) (chat m ω)) - σ⁻¹ • W (g m) c) *ᵥ rhat m ω)) := by
  intro e U d uhat rhat
  obtain ⟨m0, hm0⟩ := (hN.eventually (eventually_gt_atTop 0)).exists
  have hmm : 0 ≤ mmax := mmax_nonneg (g m0) mmax (hm m0) ⟨0, hm0⟩
  have hV0 : 0 ≤ 1 + mmax * c := by positivity
  /- The expansion data. -/
  set Cst : ℝ := 4 / σ^3 + mmax / σ^2 + 3 / 2 * mmax^2 / σ with hCst_def
  have hCst0 : 0 ≤ Cst := by positivity
  set M1 : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ := fun m ↦ -(σ^2)⁻¹ • W (g m) c
    with hM1_def
  set M2 : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ :=
    fun m ↦ -σ⁻¹ • blockMatrix (g m) (aCoefDeriv (g m) c) with hM2_def
  set M' : (m : ℕ) → Fin 2 → Matrix (Fin (N m)) (Fin (N m)) ℝ := fun m ↦ ![M1 m, M2 m]
    with hM'_def
  set γ' : (m : ℕ) → Ω → Fin 2 → ℝ := fun m ω ↦ ![σhat m ω - σ, chat m ω - c] with hγ'_def
  set Rn : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (N m)) ℝ := fun m ω ↦
    (σhat m ω)⁻¹ • W (g m) (chat m ω) - σ⁻¹ • W (g m) c - (σhat m ω - σ) • M1 m -
      (chat m ω - c) • M2 m with hRn_def
  set ρbad : ℕ → Ω → ℝ := fun m ω ↦
    2 * |(σhat m ω)⁻¹| + 2 * σ⁻¹ + 2 * (σ^2)⁻¹ * |σhat m ω - σ| +
      σ⁻¹ * (mmax / 2) * |chat m ω - c| with hρbad_def
  set ρ : ℕ → Ω → ℝ := fun m ω ↦ Cst * ((σhat m ω - σ)^2 + (chat m ω - c)^2) +
    (if σ / 2 ≤ σhat m ω then 0 else ρbad m ω) with hρ_def
  set CV : ℝ := Real.sqrt (1 + mmax * c) with hCV_def
  set C : ℝ := 2 / σ^2 + mmax / (2 * σ) with hC_def
  /- The operator bounds. -/
  have hCV : 0 ≤ CV := Real.sqrt_nonneg _
  have hS' : ∀ m (x : Fin (N m) → ℝ), ∑ i, ((S m *ᵥ x) i)^2 ≤ CV^2 * ∑ i, (x i)^2 := by
    intro m x
    rw [hCV_def, Real.sq_sqrt hV0]
    exact S_sum_sq_le (g m) c hc mmax (hm m) hmm (S m) (hSsymm m) (hS m) x
  have hC : 0 ≤ C := by positivity
  have hW : ∀ m (c' : ℝ), 0 ≤ c' → ∀ x : Fin (N m) → ℝ, l2 (W (g m) c' *ᵥ x) ≤ 2 * l2 x := by
    intro m c' hc' x
    refine l2_mulVec_le _ 2 (by norm_num) (fun y ↦ ?_) x
    have := W_mulVec_sq_le (g m) c' hc' y
    norm_num
    exact this
  have hB : ∀ m (x : Fin (N m) → ℝ),
      l2 (blockMatrix (g m) (aCoefDeriv (g m) c) *ᵥ x) ≤ (mmax / 2) * l2 x := by
    intro m x
    refine l2_mulVec_le _ (mmax / 2) (by positivity) (fun y ↦ ?_) x
    exact blockMatrix_mulVec_sq_le (g m) _ (mmax / 2)
      (fun j ↦ (abs_aCoefDeriv_le (g m) c hc j).trans (by linarith [hm m j])) y
  have hM1 : ∀ m (x : Fin (N m) → ℝ), l2 (M1 m *ᵥ x) ≤ 2 / σ^2 * l2 x := by
    intro m x
    simp only [M1]
    rw [Matrix.smul_mulVec, l2_smul, abs_neg, abs_inv, abs_of_pos (by positivity : 0 < σ^2)]
    calc (σ^2)⁻¹ * l2 (W (g m) c *ᵥ x) ≤ (σ^2)⁻¹ * (2 * l2 x) :=
          mul_le_mul_of_nonneg_left (hW m c hc x) (by positivity)
      _ = 2 / σ^2 * l2 x := by ring
  have hM2 : ∀ m (x : Fin (N m) → ℝ), l2 (M2 m *ᵥ x) ≤ mmax / (2 * σ) * l2 x := by
    intro m x
    simp only [M2]
    rw [Matrix.smul_mulVec, l2_smul, abs_neg, abs_inv, abs_of_pos hσ]
    calc σ⁻¹ * l2 (blockMatrix (g m) (aCoefDeriv (g m) c) *ᵥ x) ≤ σ⁻¹ * ((mmax / 2) * l2 x) :=
          mul_le_mul_of_nonneg_left (hB m x) (by positivity)
      _ = mmax / (2 * σ) * l2 x := by
          field_simp
  have hM' : ∀ m k (x : Fin (N m) → ℝ), ∑ i, ((M' m k *ᵥ x) i)^2 ≤ C^2 * ∑ i, (x i)^2 := by
    intro m k x
    rw [← l2_sq, ← l2_sq, ← mul_pow]
    apply pow_le_pow_left₀ (l2_nonneg _)
    fin_cases k
    · simp only [M']
      calc l2 (M1 m *ᵥ x) ≤ 2 / σ^2 * l2 x := hM1 m x
        _ ≤ C * l2 x := by
            apply mul_le_mul_of_nonneg_right _ (l2_nonneg _)
            rw [hC_def]
            have : 0 ≤ mmax / (2 * σ) := by positivity
            linarith
    · simp only [M']
      calc l2 (M2 m *ᵥ x) ≤ mmax / (2 * σ) * l2 x := hM2 m x
        _ ≤ C * l2 x := by
            apply mul_le_mul_of_nonneg_right _ (l2_nonneg _)
            rw [hC_def]
            have : 0 ≤ 2 / σ^2 := by positivity
            linarith
  /- The coefficient bound. -/
  have hγ' : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • γ' m ω) := by
    have hb : Bounded (fun _ ↦ P) (fun m ω ↦
        ‖Real.sqrt (N m : ℝ) * (σhat m ω - σ)‖ + ‖Real.sqrt (N m : ℝ) * (chat m ω - c)‖) :=
      bounded_add _ _ _ (bounded_norm _ _ hσr) (bounded_norm _ _ hcr)
    refine bounded_of_norm_le _ _ _ hb (fun m ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    fin_cases k
    · simp only [γ', Pi.smul_apply, smul_eq_mul]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · simp only [γ', Pi.smul_apply, smul_eq_mul]
      exact le_add_of_nonneg_left (norm_nonneg _)
  /- The remainder bound: the whitening expansion on `{σ̂ ≥ σ/2}`, a crude bound elsewhere. -/
  have hρ : ∀ m ω (x : Fin (N m) → ℝ),
      ∑ i, ((Rn m ω *ᵥ x) i)^2 ≤ (ρ m ω)^2 * ∑ i, (x i)^2 := by
    intro m ω x
    by_cases hgood : σ / 2 ≤ σhat m ω
    · have hwe := whitening_expansion (g m) σ (σhat m ω) c (chat m ω) hσ hgood hc (hchat m ω)
        mmax (hm m) x
      simp only [ρ, hgood, ↓reduceIte, add_zero]
      exact hwe
    · have hρeq : ρ m ω = Cst * ((σhat m ω - σ)^2 + (chat m ω - c)^2) + ρbad m ω := by
        simp only [ρ, hgood, ↓reduceIte]
      have hbad0 : 0 ≤ ρbad m ω := by
        simp only [ρbad]
        positivity
      have hle : ρbad m ω ≤ ρ m ω := by
        rw [hρeq]
        have : 0 ≤ Cst * ((σhat m ω - σ)^2 + (chat m ω - c)^2) := by positivity
        linarith
      have hRx : Rn m ω *ᵥ x = (σhat m ω)⁻¹ • (W (g m) (chat m ω) *ᵥ x) -
          σ⁻¹ • (W (g m) c *ᵥ x) - (σhat m ω - σ) • (M1 m *ᵥ x) - (chat m ω - c) • (M2 m *ᵥ x) := by
        simp only [Rn, Matrix.sub_mulVec, Matrix.smul_mulVec]
      have hl2 : l2 (Rn m ω *ᵥ x) ≤ ρbad m ω * l2 x := by
        rw [hRx]
        set A := (σhat m ω)⁻¹ • (W (g m) (chat m ω) *ᵥ x) with hA
        set B := σ⁻¹ • (W (g m) c *ᵥ x) with hB
        set Cv := (σhat m ω - σ) • (M1 m *ᵥ x) with hCv
        set D := (chat m ω - c) • (M2 m *ᵥ x) with hD
        have t1 : l2 (A - B - Cv - D) ≤ l2 (A - B - Cv) + l2 D := l2_sub_le _ _
        have t2 : l2 (A - B - Cv) ≤ l2 (A - B) + l2 Cv := l2_sub_le _ _
        have t3 : l2 (A - B) ≤ l2 A + l2 B := l2_sub_le _ _
        have bA : l2 A ≤ |(σhat m ω)⁻¹| * (2 * l2 x) := by
          rw [hA, l2_smul]
          exact mul_le_mul_of_nonneg_left (hW m _ (hchat m ω) x) (abs_nonneg _)
        have bB : l2 B ≤ σ⁻¹ * (2 * l2 x) := by
          rw [hB, l2_smul, abs_inv, abs_of_pos hσ]
          exact mul_le_mul_of_nonneg_left (hW m c hc x) (by positivity)
        have bC : l2 Cv ≤ |σhat m ω - σ| * (2 / σ^2 * l2 x) := by
          rw [hCv, l2_smul]
          exact mul_le_mul_of_nonneg_left (hM1 m x) (abs_nonneg _)
        have bD : l2 D ≤ |chat m ω - c| * (mmax / (2 * σ) * l2 x) := by
          rw [hD, l2_smul]
          exact mul_le_mul_of_nonneg_left (hM2 m x) (abs_nonneg _)
        have hfinal : |(σhat m ω)⁻¹| * (2 * l2 x) + σ⁻¹ * (2 * l2 x) +
            |σhat m ω - σ| * (2 / σ^2 * l2 x) + |chat m ω - c| * (mmax / (2 * σ) * l2 x) =
            ρbad m ω * l2 x := by
          simp only [ρbad]
          field_simp
        linarith
      calc ∑ i, ((Rn m ω *ᵥ x) i)^2 = l2 (Rn m ω *ᵥ x)^2 := (l2_sq _).symm
        _ ≤ (ρbad m ω * l2 x)^2 := pow_le_pow_left₀ (l2_nonneg _) hl2 2
        _ = (ρbad m ω)^2 * ∑ i, (x i)^2 := by rw [mul_pow, l2_sq]
        _ ≤ (ρ m ω)^2 * ∑ i, (x i)^2 := by gcongr
  /- The remainder is `o_P(n^{-1/2})`. -/
  have hsn : Small (fun _ ↦ P) (fun m (_ : Ω) ↦ (Real.sqrt (N m : ℝ))⁻¹) :=
    small_of_tendsto_zero _ _ (tendsto_inv_sqrt N hN)
  have hG : Small (fun _ ↦ P) (fun m ω ↦
      Real.sqrt (N m : ℝ) * (Cst * ((σhat m ω - σ)^2 + (chat m ω - c)^2))) := by
    have hB : Bounded (fun _ ↦ P) (fun m ω ↦ Cst *
        ((Real.sqrt (N m : ℝ) * (σhat m ω - σ)) * (Real.sqrt (N m : ℝ) * (σhat m ω - σ)) +
          (Real.sqrt (N m : ℝ) * (chat m ω - c)) * (Real.sqrt (N m : ℝ) * (chat m ω - c)))) :=
      bounded_const_mul _ Cst _ (bounded_add _ _ _ (bounded_mul _ _ _ hσr hσr)
        (bounded_mul _ _ _ hcr hcr))
    refine small_of_norm_le _ _ _ (small_mul_bounded _ _ _ hsn hB) (fun m ω ↦ ?_)
    apply le_of_eq
    congr 1
    rcases Nat.eq_zero_or_pos (N m) with h0 | hpos
    · simp [h0]
    · have hs : Real.sqrt (N m : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (by exact_mod_cast hpos)).ne'
      field_simp
  have hdiff : Small (fun _ ↦ P) (fun m ω ↦ σhat m ω - σ) := by
    refine OrderingReplacementSmooth.small_of_norm_le_eventually _ _ _
      (small_mul_bounded _ _ _ hsn hσr) ?_
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with m hmpos ω
    have hs : Real.sqrt (N m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hmpos)).ne'
    rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  have hbad : Small (fun _ ↦ P) (fun m ω ↦
      Real.sqrt (N m : ℝ) * (if σ / 2 ≤ σhat m ω then 0 else ρbad m ω)) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hdiff (σ / 2) (by positivity)) (fun _ ↦ zero_le) (fun m ↦ measure_mono ?_)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_cases hgood : σ / 2 ≤ σhat m ω
    · simp only [hgood, ↓reduceIte, mul_zero, norm_zero] at hω
      exact absurd hω (not_lt.mpr hε.le)
    · rw [not_le] at hgood
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_pos (by linarith)]
      linarith
  have hρS : Small (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * ρ m ω) := by
    have heq : (fun m ω ↦ Real.sqrt (N m : ℝ) * ρ m ω) = fun m ω ↦
        Real.sqrt (N m : ℝ) * (Cst * ((σhat m ω - σ)^2 + (chat m ω - c)^2)) +
          Real.sqrt (N m : ℝ) * (if σ / 2 ≤ σhat m ω then 0 else ρbad m ω) := by
      funext m ω
      exact mul_add _ _ _
    rw [heq]
    exact small_add _ _ _ hG hbad
  /- Assemble. -/
  have hsum : ∀ m ω, ∑ k, γ' m ω k • M' m k + Rn m ω =
      (σhat m ω)⁻¹ • W (g m) (chat m ω) - σ⁻¹ • W (g m) c := by
    intro m ω
    simp only [γ', M', Rn, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    abel
  /- The trace-form operator bounds of the generalized theorem: `‖M'_k S‖_op ≤ C CV`,
  `n^{-1/2} ‖M'_k X‖_op ≤ C |CX| √p`, `‖R_n S‖_op ≤ ρ'`, `n^{-1/2} ‖R_n X‖_op ≤ ρ'` with
  `ρ' = (CV + |CX| √p) ρ`. -/
  have hMS : ∀ m k (x : Fin (N m) → ℝ),
      ∑ i, (((M' m k * S m) *ᵥ x) i)^2 ≤ (C * CV)^2 * ∑ i, (x i)^2 := by
    intro m k x
    rw [← l2_sq, ← l2_sq, ← mul_pow, ← Matrix.mulVec_mulVec]
    apply pow_le_pow_left₀ (l2_nonneg _)
    calc l2 (M' m k *ᵥ (S m *ᵥ x)) ≤ C * l2 (S m *ᵥ x) := l2_mulVec_le _ C hC (hM' m k) _
      _ ≤ C * (CV * l2 x) := mul_le_mul_of_nonneg_left (l2_mulVec_le _ CV hCV (hS' m) _) hC
      _ = C * CV * l2 x := by ring
  have hXl2 : ∀ m (v : Fin p → ℝ),
      l2 (X m *ᵥ v) ≤ |CX| * Real.sqrt p * Real.sqrt (N m : ℝ) * l2 v := by
    intro m v
    apply l2_le_of_sq_le _ _ _ (by positivity)
    rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _)]
    exact design_sum_sq_le (X m) CX (hX m) v
  have hMX : ∀ m k (v : Fin p → ℝ),
      ∑ i, (((M' m k * X m) *ᵥ v) i)^2 ≤
        (C * |CX| * Real.sqrt p)^2 * (N m : ℝ) * ∑ j, (v j)^2 := by
    intro m k v
    rw [← l2_sq, ← l2_sq, ← Real.sq_sqrt (Nat.cast_nonneg (N m)), ← mul_pow, ← mul_pow,
      ← Matrix.mulVec_mulVec]
    apply pow_le_pow_left₀ (l2_nonneg _)
    calc l2 (M' m k *ᵥ (X m *ᵥ v)) ≤ C * l2 (X m *ᵥ v) := l2_mulVec_le _ C hC (hM' m k) _
      _ ≤ C * (|CX| * Real.sqrt p * Real.sqrt (N m : ℝ) * l2 v) :=
          mul_le_mul_of_nonneg_left (hXl2 m v) hC
      _ = C * |CX| * Real.sqrt p * Real.sqrt (N m : ℝ) * l2 v := by ring
  have hρ0 : ∀ m ω, 0 ≤ ρ m ω := by
    intro m ω
    simp only [ρ]
    split_ifs
    · positivity
    · simp only [ρbad]
      positivity
  set ρ' : ℕ → Ω → ℝ := fun m ω ↦ (CV + |CX| * Real.sqrt p) * ρ m ω with hρ'_def
  have hρ' : ∀ m ω (x : Fin (N m) → ℝ),
      ∑ i, (((Rn m ω * S m) *ᵥ x) i)^2 ≤ (ρ' m ω)^2 * ∑ i, (x i)^2 := by
    intro m ω x
    rw [← l2_sq, ← l2_sq, ← mul_pow, ← Matrix.mulVec_mulVec]
    apply pow_le_pow_left₀ (l2_nonneg _)
    have h0 : 0 ≤ |CX| * Real.sqrt p * (ρ m ω * l2 x) :=
      mul_nonneg (by positivity) (mul_nonneg (hρ0 m ω) (l2_nonneg _))
    calc l2 (Rn m ω *ᵥ (S m *ᵥ x)) ≤ ρ m ω * l2 (S m *ᵥ x) :=
          l2_mulVec_le _ (ρ m ω) (hρ0 m ω) (hρ m ω) _
      _ ≤ ρ m ω * (CV * l2 x) :=
          mul_le_mul_of_nonneg_left (l2_mulVec_le _ CV hCV (hS' m) _) (hρ0 m ω)
      _ ≤ ρ' m ω * l2 x := by
          simp only [ρ']
          have heq : (CV + |CX| * Real.sqrt p) * ρ m ω * l2 x =
              ρ m ω * (CV * l2 x) + |CX| * Real.sqrt p * (ρ m ω * l2 x) := by ring
          rw [heq]
          linarith
  have hρX' : ∀ m ω (v : Fin p → ℝ),
      ∑ i, (((Rn m ω * X m) *ᵥ v) i)^2 ≤ (ρ' m ω)^2 * (N m : ℝ) * ∑ j, (v j)^2 := by
    intro m ω v
    rw [← l2_sq, ← l2_sq, ← Real.sq_sqrt (Nat.cast_nonneg (N m)), ← mul_pow, ← mul_pow,
      ← Matrix.mulVec_mulVec]
    apply pow_le_pow_left₀ (l2_nonneg _)
    have h0 : 0 ≤ CV * (ρ m ω * (Real.sqrt (N m : ℝ) * l2 v)) :=
      mul_nonneg hCV (mul_nonneg (hρ0 m ω) (mul_nonneg (Real.sqrt_nonneg _) (l2_nonneg _)))
    calc l2 (Rn m ω *ᵥ (X m *ᵥ v)) ≤ ρ m ω * l2 (X m *ᵥ v) :=
          l2_mulVec_le _ (ρ m ω) (hρ0 m ω) (hρ m ω) _
      _ ≤ ρ m ω * (|CX| * Real.sqrt p * Real.sqrt (N m : ℝ) * l2 v) :=
          mul_le_mul_of_nonneg_left (hXl2 m v) (hρ0 m ω)
      _ ≤ ρ' m ω * Real.sqrt (N m : ℝ) * l2 v := by
          simp only [ρ']
          have heq : (CV + |CX| * Real.sqrt p) * ρ m ω * Real.sqrt (N m : ℝ) * l2 v =
              ρ m ω * (|CX| * Real.sqrt p * Real.sqrt (N m : ℝ) * l2 v) +
                CV * (ρ m ω * (Real.sqrt (N m : ℝ) * l2 v)) := by ring
          rw [heq]
          linarith
  have hρS' : Small (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * ρ' m ω) := by
    have h := small_const_mul (fun _ ↦ P) _ hρS (CV + |CX| * Real.sqrt p)
    refine small_of_norm_le _ _ _ h (fun m ω ↦ le_of_eq ?_)
    simp only [ρ']
    congr 1
    ring
  have key := covariance_replacement_smooth P w L hL hw t N hN p 2 ξ hξm hξ σ S U X CX hX d hd
    γ' hγ' M' (C * CV) (by positivity) hMS (C * |CX| * Real.sqrt p) (by positivity) hMX Rn ρ'
    hρ' hρX' hρS'
  dsimp only at key
  simp only [hsum] at key
  exact key

end CovarianceReplacementInstance

/-! ### Theorem 3: ordering replacement (E3) for the `O` process, indicator weights -/

section AffineInstance

open OrderingReplacementSmooth LMMGlobalOracle

/-- The scalar BLUP shrinkage factor `κ^{(k)}(x) = k x / (1 + k x)`, indexed by the group size
`k ≤ mmax`. -/
def kap {mmax : ℕ} (k : Fin (mmax + 1)) (x : ℝ) : ℝ :=
  ((k : ℕ) : ℝ) * x / (1 + ((k : ℕ) : ℝ) * x)

theorem kap_nonneg {mmax : ℕ} (k : Fin (mmax + 1)) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ kap k x := by
  unfold kap
  positivity

theorem kap_le_one {mmax : ℕ} (k : Fin (mmax + 1)) (x : ℝ) (hx : 0 ≤ x) : kap k x ≤ 1 := by
  unfold kap
  have h : 0 < 1 + ((k : ℕ) : ℝ) * x := by positivity
  rw [div_le_one h]
  linarith

theorem abs_kap_le_one {mmax : ℕ} (k : Fin (mmax + 1)) (x : ℝ) (hx : 0 ≤ x) : |kap k x| ≤ 1 := by
  rw [abs_of_nonneg (kap_nonneg k x hx)]
  exact kap_le_one k x hx

theorem abs_kap_sub_le {mmax : ℕ} (k : Fin (mmax + 1)) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |kap k y - kap k x| ≤ ((k : ℕ) : ℝ) * |y - x| := by
  have hk : (0:ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 : 0 < 1 + ((k : ℕ) : ℝ) * x := by positivity
  have h2 : 0 < 1 + ((k : ℕ) : ℝ) * y := by positivity
  have hsub : kap k y - kap k x =
      ((k : ℕ) : ℝ) * (y - x) / ((1 + ((k : ℕ) : ℝ) * y) * (1 + ((k : ℕ) : ℝ) * x)) := by
    unfold kap
    field_simp
    ring
  rw [hsub, abs_div, abs_mul, abs_of_nonneg hk, abs_of_pos (mul_pos h2 h1)]
  refine div_le_self (mul_nonneg hk (abs_nonneg _)) ?_
  have hy' : 0 ≤ ((k : ℕ) : ℝ) * y := mul_nonneg hk hy
  have hx' : 0 ≤ ((k : ℕ) : ℝ) * x := mul_nonneg hk hx
  nlinarith

/-- The group size of group `j` as an index in `Fin (mmax + 1)`. -/
def cntIdx {n m : ℕ} (g : Fin n → Fin m) (mmax : ℕ) (hm : ∀ j, cnt g j ≤ mmax) (j : Fin m) :
    Fin (mmax + 1) :=
  ⟨cnt g j, Nat.lt_succ_of_le (hm j)⟩

theorem kappa_eq_kap {n m : ℕ} (g : Fin n → Fin m) (mmax : ℕ) (hm : ∀ j, cnt g j ≤ mmax)
    (x : ℝ) (j : Fin m) : kappa g x j = kap (cntIdx g mmax hm j) x := rfl

variable {n m : ℕ} (g : Fin n → Fin m)

theorem A_nonneg (i i' : Fin n) : 0 ≤ A g i i' := by
  rw [A_apply]
  split_ifs
  · positivity
  · exact le_rfl

theorem A_transpose : (A g).transpose = A g := by
  rw [A_eq, blockMatrix_transpose]

theorem A_mulVec_apply (v : Fin n → ℝ) (i : Fin n) : (A g *ᵥ v) i = groupMean g v (g i) := by
  rw [A_eq, blockMatrix_mulVec_apply, one_mul]

theorem H_mulVec_apply (c : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    (H g c *ᵥ v) i = kappa g c (g i) * (A g *ᵥ v) i := by
  rw [H, blockMatrix_mulVec_apply, A_mulVec_apply]

theorem A_mulVec_sum_sq_le (x : Fin n → ℝ) : ∑ i, ((A g *ᵥ x) i)^2 ≤ ∑ i, (x i)^2 := by
  have := blockMatrix_mulVec_sq_le g (fun _ ↦ (1:ℝ)) 1 (fun _ ↦ by simp) x
  rwa [← A_eq, one_pow, one_mul] at this

/-- Entries of `A X` (group means of the columns of `X`) are bounded by the entry bound of `X`. -/
theorem abs_A_mul_apply_le {p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (CX : ℝ)
    (hX : ∀ i j, |X i j| ≤ CX) (i : Fin n) (j : Fin p) : |(A g * X) i j| ≤ CX := by
  rw [Matrix.mul_apply]
  calc |∑ i', A g i i' * X i' j| ≤ ∑ i', |A g i i' * X i' j| := abs_sum_le_sum_abs _ _
    _ = ∑ i', A g i i' * |X i' j| := by
        refine Finset.sum_congr rfl (fun i' _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (A_nonneg g i i')]
    _ ≤ ∑ i', A g i i' * CX :=
        Finset.sum_le_sum (fun i' _ ↦ mul_le_mul_of_nonneg_left (hX i' j) (A_nonneg g i i'))
    _ = CX := by rw [← Finset.sum_mul, sum_A_row, one_mul]

theorem A_mul_residual : A g * residualMatrix (Z g) = 0 := by
  have h := congrArg Matrix.transpose (residual_mul_blockMatrix g (fun _ ↦ (1:ℝ)))
  rwa [Matrix.transpose_mul, blockMatrix_transpose, residual_matrix_symmetric,
    Matrix.transpose_zero, ← A_eq] at h

theorem AS_mul_residual_S_transpose (c : ℝ) (S : Matrix (Fin n) (Fin n) ℝ)
    (hSsymm : S.transpose = S) (hS : S * S = V g c) :
    (A g * S) * (residualMatrix (Z g) * S).transpose = 0 := by
  rw [Matrix.transpose_mul, hSsymm, residual_matrix_symmetric, Matrix.mul_assoc,
    ← Matrix.mul_assoc S S, hS, V_mul_residual, A_mul_residual]

/-- The exact affine representation of the coordinatewise BLUP perturbation. -/
theorem affine_dot {p : ℕ} (mmax : ℕ) (hm : ∀ j, cnt g j ≤ mmax) (X : Matrix (Fin n) (Fin p) ℝ)
    (ev : Fin n → ℝ) (dv : Fin p → ℝ) (ĉ c : ℝ) (i : Fin n) :
    (Sum.elim (fun j ↦ X i j) (Sum.elim
        (fun k ↦ if cntIdx g mmax hm (g i) = k then (A g *ᵥ ev) i else 0)
        (fun jk : Fin p × Fin (mmax + 1) ↦
          if cntIdx g mmax hm (g i) = jk.2 then -((A g * X) i jk.1) else 0)) ⬝ᵥ
      Sum.elim dv (Sum.elim (fun k ↦ kap k ĉ - kap k c)
        (fun jk : Fin p × Fin (mmax + 1) ↦ kap jk.2 ĉ * dv jk.1))) =
      (X *ᵥ dv) i + kappa g ĉ (g i) * ((A g *ᵥ ev) i - (A g *ᵥ (X *ᵥ dv)) i) -
        kappa g c (g i) * (A g *ᵥ ev) i := by
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, kappa_eq_kap g mmax hm]
  have e1 : ∑ j, X i j * dv j = (X *ᵥ dv) i := rfl
  have e3 : ∑ x, -(A g * X) i x * (kap (cntIdx g mmax hm (g i)) ĉ * dv x) =
      -(kap (cntIdx g mmax hm (g i)) ĉ * ((A g * X) *ᵥ dv) i) := by
    rw [show ((A g * X) *ᵥ dv) i = ∑ x, (A g * X) i x * dv x from rfl, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun x _ ↦ by ring)
  rw [e1, e3, Matrix.mulVec_mulVec]
  ring

variable {Ω I : Type*} [MeasurableSpace Ω]

/-- **(E3) for the random-intercept `O` process, indicator weights.** The BLUP perturbation
`ŷO − yO` has the exact affine representation `W ζ` with a bounded-dimensional parameter
`ζ = (d, κ^{(k)}(ĉ) − κ^{(k)}(c), κ^{(k)}(ĉ) d_j)` (indexed by the group size `k ≤ mmax`) and
design `W = (xᵢ, ē_{g(i)} 1{|g(i)| = k}, −x̄_{g(i),j} 1{|g(i)| = k})`, so the general affine
ordering-replacement theorem applies with `κ = 1/4` under the band condition `(D_{1/4})` for
the oracle fitted values. -/
theorem random_intercept_ordering_replacement_indicator
    (P : Measure Ω) [IsProbabilityMeasure P] (t : I → ℝ)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (mg : ℕ → ℕ) (g : (m : ℕ) → Fin (N m) → Fin (mg m))
    (mmax : ℕ) (hm : ∀ m j, cnt (g m) j ≤ mmax)
    (p : ℕ) (X : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |X m i j| ≤ CX)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ) (c : ℝ) (hc : 0 ≤ c)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hSsymm : ∀ m, (S m).transpose = S m) (hS : ∀ m, S m * S m = V (g m) c)
    (βhat : (m : ℕ) → Ω → Fin p → ℝ) (chat : ℕ → Ω → ℝ) (hchat : ∀ m ω, 0 ≤ chat m ω)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • (βhat m ω - β)))
    (hcr : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * (chat m ω - c)))
    (hband : ∀ c' : ℝ, 0 < c' → ∃ C : ℝ, Tendsto (fun m ↦ P {ω | ∃ s : ℝ,
        C * (N m : ℝ) ^ ((3:ℝ)/4) <
          ((Finset.univ.filter (fun i ↦
            |(X m *ᵥ β + H (g m) c *ᵥ (σ • (S m *ᵥ ξ m ω))) i - s| ≤
              c' * (N m : ℝ) ^ (-(1:ℝ)/4))).card : ℝ)}) atTop (𝓝 0)) :
    let e := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let y := fun m ω ↦ X m *ᵥ β + e m ω
    let d := fun m ω ↦ βhat m ω - β
    let yO := fun m ω ↦ X m *ᵥ β + H (g m) c *ᵥ e m ω
    let yhatO := fun m ω ↦ X m *ᵥ βhat m ω + H (g m) (chat m ω) *ᵥ (y m ω - X m *ᵥ βhat m ω)
    let Pm := fun m ↦ GeneralProjection.residualMatrix (Z (g m))
    let ebar := fun m ω ↦ σ⁻¹ • (Pm m *ᵥ (e m ω - X m *ᵥ d m ω))
    Small (fun _ ↦ P) (fun m ω ↦
      oraclePath t (yhatO m ω) (ebar m ω) - oraclePath t (yO m ω) (ebar m ω)) := by
  intro e y d yO yhatO Pm ebar
  have hmR : ∀ m j, (cnt (g m) j : ℝ) ≤ (mmax : ℝ) := fun m j ↦ by exact_mod_cast hm m j
  have hmm : (0:ℝ) ≤ (mmax : ℝ) := Nat.cast_nonneg _
  have hX' : ∀ m i j, |X m i j| ≤ |CX| := fun m i j ↦ (hX m i j).trans (le_abs_self _)
  have hV0 : 0 ≤ 1 + (mmax : ℝ) * c := by positivity
  have hV1 : 0 < 1 + (mmax : ℝ) * c := by positivity
  set sV : ℝ := Real.sqrt (1 + (mmax : ℝ) * c) with hsV_def
  have hsV : 0 < sV := Real.sqrt_pos.mpr hV1
  /- The affine data: parameter `ζ`, design `W`, marks `Γ ξ`, adjustment `B_X`. -/
  set ζ : (m : ℕ) → Ω → Fin p ⊕ Fin (mmax + 1) ⊕ (Fin p × Fin (mmax + 1)) → ℝ := fun m ω ↦
    Sum.elim (d m ω) (Sum.elim (fun k ↦ kap k (chat m ω) - kap k c)
      (fun jk ↦ kap jk.2 (chat m ω) * d m ω jk.1)) with hζ_def
  set W : (m : ℕ) → Ω → Fin (N m) → Fin p ⊕ Fin (mmax + 1) ⊕ (Fin p × Fin (mmax + 1)) → ℝ :=
    fun m ω i ↦ Sum.elim (fun j ↦ X m i j) (Sum.elim
      (fun k ↦ if cntIdx (g m) mmax (hm m) (g m i) = k then (A (g m) *ᵥ e m ω) i else 0)
      (fun jk ↦ if cntIdx (g m) mmax (hm m) (g m i) = jk.2 then -((A (g m) * X m) i jk.1)
        else 0)) with hW_def
  set BX : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ := fun m ↦ σ⁻¹ • (Pm m * X m) with hBX_def
  set Γ : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ := fun m ↦ Pm m * S m with hΓ_def
  set Γ' : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ := fun m ↦ sV⁻¹ • (A (g m) * S m)
    with hΓ'_def
  set CB : ℝ := σ⁻¹ * |CX| * Real.sqrt (p : ℝ) with hCB_def
  /- Measurability. -/
  have he : ∀ m, Measurable (e m) := fun m ↦
    ((OrderingReplacementIndicator.mulVec_measurable (S m)).comp (hξm m)).const_smul σ
  have hy : ∀ m, Measurable (yO m) := fun m ↦
    measurable_const.add ((OrderingReplacementIndicator.mulVec_measurable _).comp (he m))
  have hW : ∀ m, Measurable (W m) := by
    intro m
    refine Measurable.of_eval (fun i ↦ Measurable.of_eval (fun dd ↦ ?_))
    rcases dd with j | k | jk
    · simp only [W, Sum.elim_inl]
      exact measurable_const
    · simp only [W, Sum.elim_inl, Sum.elim_inr]
      exact Measurable.ite (MeasurableSet.const _)
        ((measurable_pi_apply i).comp
          ((OrderingReplacementIndicator.mulVec_measurable _).comp (he m))) measurable_const
    · simp only [W, Sum.elim_inr]
      exact measurable_const
  /- (V2): independence of `(yO, W)` and `Γ ξ`. -/
  have hind : ∀ m, IndepFun (fun ω ↦ (yO m ω, W m ω)) (fun ω ↦ Γ m *ᵥ ξ m ω) P := by
    intro m
    let Ast : Matrix (Fin (N m) ⊕ Fin (N m)) (Fin (N m)) ℝ :=
      Matrix.fromRows (H (g m) c * S m) (A (g m) * S m)
    have hAB : Ast * (Γ m).transpose = 0 := by
      simp only [Ast, Γ]
      rw [Matrix.fromRows_mul, HS_mul_residual_S_transpose (g m) c (S m) (hSsymm m) (hS m),
        AS_mul_residual_S_transpose (g m) c (S m) (hSsymm m) (hS m), Matrix.fromRows_zero]
    have hcan : IndepFun (fun z : Fin (N m) → ℝ ↦ Ast *ᵥ z) (fun z ↦ Γ m *ᵥ z)
        (standardNormalLaw (Fin (N m))) :=
      GaussianMatrixTransforms.matrix_transforms_independent (fun z ↦ z)
        OrderingReplacementIndicator.standard_normal_hasGaussianLaw Ast (Γ m)
        (by rw [OrderingReplacementIndicator.standard_normal_covariance, Matrix.mul_one]; exact hAB)
    have hP : IndepFun (fun ω ↦ Ast *ᵥ ξ m ω) (fun ω ↦ Γ m *ᵥ ξ m ω) P := by
      rw [← hξ m] at hcan
      exact indepFun_comp_of_map P (ξ m) (hξm m) _ _
        (OrderingReplacementIndicator.mulVec_measurable Ast)
        (OrderingReplacementIndicator.mulVec_measurable (Γ m)) hcan
    let φ : (Fin (N m) ⊕ Fin (N m) → ℝ) →
        (Fin (N m) → ℝ) × (Fin (N m) → Fin p ⊕ Fin (mmax + 1) ⊕ (Fin p × Fin (mmax + 1)) → ℝ) :=
      fun a ↦ (X m *ᵥ β + σ • (fun i ↦ a (Sum.inl i)), fun i ↦ Sum.elim (fun j ↦ X m i j) (Sum.elim
        (fun k ↦ if cntIdx (g m) mmax (hm m) (g m i) = k then σ * a (Sum.inr i) else 0)
        (fun jk ↦ if cntIdx (g m) mmax (hm m) (g m i) = jk.2 then -((A (g m) * X m) i jk.1)
          else 0)))
    have hφ : Measurable φ := by
      apply Measurable.prodMk
      · exact measurable_const.add
          ((Measurable.of_eval (fun i ↦ measurable_pi_apply (Sum.inl i))).const_smul σ)
      · refine Measurable.of_eval (fun i ↦ Measurable.of_eval (fun dd ↦ ?_))
        rcases dd with j | k | jk
        · exact measurable_const
        · simp only [Sum.elim_inl, Sum.elim_inr]
          exact Measurable.ite (MeasurableSet.const _)
            (measurable_const.mul (measurable_pi_apply (Sum.inr i))) measurable_const
        · exact measurable_const
    have hcomp := hP.comp hφ measurable_id
    have heq : (φ ∘ fun ω ↦ Ast *ᵥ ξ m ω) = fun ω ↦ (yO m ω, W m ω) := by
      funext ω
      simp only [Function.comp, φ, Ast, Matrix.fromRows_mulVec, Sum.elim_inl, Sum.elim_inr, yO, W,
        e, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [heq, Function.id_comp] at hcomp
    exact hcomp
  /- (V3): the design bound and the contractions. -/
  have hCB : 0 ≤ CB := by positivity
  have hBX : ∀ m (v : Fin p → ℝ), ∑ i, ((BX m *ᵥ v) i)^2 ≤ CB^2 * (N m : ℝ) * ∑ j, (v j)^2 := by
    intro m v
    simp only [BX]
    rw [Matrix.smul_mulVec, sum_sq_smul, ← Matrix.mulVec_mulVec]
    calc (σ⁻¹)^2 * ∑ i, ((Pm m *ᵥ (X m *ᵥ v)) i)^2 ≤ (σ⁻¹)^2 * ∑ i, ((X m *ᵥ v) i)^2 :=
          mul_le_mul_of_nonneg_left (residual_sum_sq_le _ _) (sq_nonneg _)
      _ ≤ (σ⁻¹)^2 * (|CX|^2 * p * (N m : ℝ) * ∑ j, (v j)^2) := by
          gcongr
          exact design_sum_sq_le (X m) |CX| (hX' m) v
      _ = CB^2 * (N m : ℝ) * ∑ j, (v j)^2 := by
          rw [hCB_def, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
          ring
  have hΓ : ∀ m (x : Fin (N m) → ℝ),
      ((Γ m).transpose *ᵥ x) ⬝ᵥ ((Γ m).transpose *ᵥ x) ≤ x ⬝ᵥ x :=
    fun m x ↦ residual_S_contraction (g m) c (S m) (hSsymm m) (hS m) x
  have hΓ' : ∀ m (x : Fin (N m) → ℝ),
      ((Γ' m).transpose *ᵥ x) ⬝ᵥ ((Γ' m).transpose *ᵥ x) ≤ x ⬝ᵥ x := by
    intro m x
    rw [← sum_sq_eq_dotProduct, ← sum_sq_eq_dotProduct]
    simp only [Γ']
    rw [Matrix.transpose_smul, Matrix.transpose_mul, hSsymm, A_transpose, Matrix.smul_mulVec,
      sum_sq_smul, ← Matrix.mulVec_mulVec, inv_pow, hsV_def, Real.sq_sqrt hV0]
    have hS1 := S_sum_sq_le (g m) c hc mmax (hmR m) hmm (S m) (hSsymm m) (hS m) (A (g m) *ᵥ x)
    calc (1 + (mmax : ℝ) * c)⁻¹ * ∑ i, ((S m *ᵥ (A (g m) *ᵥ x)) i)^2
        ≤ (1 + (mmax : ℝ) * c)⁻¹ * ((1 + (mmax : ℝ) * c) * ∑ i, ((A (g m) *ᵥ x) i)^2) :=
          mul_le_mul_of_nonneg_left hS1 (by positivity)
      _ = ∑ i, ((A (g m) *ᵥ x) i)^2 := inv_mul_cancel_left₀ hV1.ne' _
      _ ≤ ∑ i, (x i)^2 := A_mulVec_sum_sq_le (g m) x
  /- The parameter bound `√n ζ = O_P(1)`. -/
  have hζ : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • ζ m ω) := by
    have hY : Bounded (fun _ ↦ P) (fun m ω ↦ ‖Real.sqrt (N m : ℝ) • (βhat m ω - β)‖ +
        (mmax : ℝ) * ‖Real.sqrt (N m : ℝ) * (chat m ω - c)‖) :=
      bounded_add _ _ _ (bounded_norm _ _ hd) (bounded_const_mul _ _ (bounded_norm _ _ hcr) _)
    refine bounded_of_norm_le _ _ _ hY (fun m ω ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), pi_norm_le_iff_of_nonneg (by positivity)]
    intro dd
    have hdj : ∀ j, |Real.sqrt (N m : ℝ) * d m ω j| ≤ ‖Real.sqrt (N m : ℝ) • (βhat m ω - β)‖ :=
      fun j ↦ norm_le_pi_norm (Real.sqrt (N m : ℝ) • (βhat m ω - β)) j
    have hn0 : 0 ≤ Real.sqrt (N m : ℝ) := Real.sqrt_nonneg _
    have hpn : 0 ≤ ‖Real.sqrt (N m : ℝ) • (βhat m ω - β)‖ := norm_nonneg _
    rcases dd with j | k | ⟨j, k⟩
    · simp only [ζ, Pi.smul_apply, Sum.elim_inl, smul_eq_mul, Real.norm_eq_abs]
      have := hdj j
      have : 0 ≤ (mmax : ℝ) * |Real.sqrt (N m : ℝ) * (chat m ω - c)| := by positivity
      linarith
    · simp only [ζ, Pi.smul_apply, Sum.elim_inr, Sum.elim_inl, smul_eq_mul, Real.norm_eq_abs]
      have h1 := abs_kap_sub_le k c (chat m ω) hc (hchat m ω)
      have hk : ((k : ℕ) : ℝ) ≤ (mmax : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
      have h2 : |Real.sqrt (N m : ℝ) * (kap k (chat m ω) - kap k c)| ≤
          (mmax : ℝ) * |Real.sqrt (N m : ℝ) * (chat m ω - c)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hn0]
        calc Real.sqrt (N m : ℝ) * |kap k (chat m ω) - kap k c|
            ≤ Real.sqrt (N m : ℝ) * (((k : ℕ) : ℝ) * |chat m ω - c|) :=
              mul_le_mul_of_nonneg_left h1 hn0
          _ ≤ Real.sqrt (N m : ℝ) * ((mmax : ℝ) * |chat m ω - c|) := by gcongr
          _ = (mmax : ℝ) * (Real.sqrt (N m : ℝ) * |chat m ω - c|) := by ring
      linarith
    · simp only [ζ, Pi.smul_apply, Sum.elim_inr, smul_eq_mul, Real.norm_eq_abs]
      have h1 := abs_kap_le_one k (chat m ω) (hchat m ω)
      have h2 : |Real.sqrt (N m : ℝ) * (kap k (chat m ω) * d m ω j)| ≤
          |Real.sqrt (N m : ℝ) * d m ω j| := by
        rw [show Real.sqrt (N m : ℝ) * (kap k (chat m ω) * d m ω j) =
          kap k (chat m ω) * (Real.sqrt (N m : ℝ) * d m ω j) by ring, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) h1
      have := hdj j
      have : 0 ≤ (mmax : ℝ) * |Real.sqrt (N m : ℝ) * (chat m ω - c)| := by positivity
      linarith
  /- The design bound `max_{i,j} |W_{ij}| = O_P(n^{1/4})`. -/
  have hq := quarter_inv_mul_norm_mulVec_bounded P N hN ξ hξm hξ Γ' hΓ'
  have hconst : Bounded (fun _ ↦ P) (fun m (_ : Ω) ↦ ((N m : ℝ)^((1:ℝ)/4))⁻¹ * |CX|) := by
    apply small_bounded
    apply small_of_tendsto_zero
    have := (tendsto_inv_quarter N hN).mul_const |CX|
    rwa [zero_mul] at this
  have hWmax : Bounded (fun _ ↦ P) (fun m ω ↦ ((N m : ℝ) ^ (1/4 : ℝ))⁻¹ * ‖W m ω‖) := by
    refine bounded_of_norm_le _ _ _
      (bounded_add _ _ _ hconst (bounded_const_mul _ _ hq (σ * sV))) (fun m ω ↦ ?_)
    have hq0 : 0 ≤ ((N m : ℝ)^((1:ℝ)/4))⁻¹ := by positivity
    have hWle : ‖W m ω‖ ≤ |CX| + σ * sV * ‖Γ' m *ᵥ ξ m ω‖ := by
      have hAe : ∀ i, |(A (g m) *ᵥ e m ω) i| ≤ σ * sV * ‖Γ' m *ᵥ ξ m ω‖ := by
        intro i
        have hrep : A (g m) *ᵥ e m ω = (σ * sV) • (Γ' m *ᵥ ξ m ω) := by
          simp only [e, Γ']
          rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.smul_mulVec, smul_smul, mul_assoc,
            mul_inv_cancel₀ hsV.ne', mul_one]
        rw [hrep, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (Γ' m *ᵥ ξ m ω) i) (by positivity)
      have hB0 : 0 ≤ |CX| + σ * sV * ‖Γ' m *ᵥ ξ m ω‖ := by positivity
      have hT0 : 0 ≤ σ * sV * ‖Γ' m *ᵥ ξ m ω‖ := by positivity
      rw [pi_norm_le_iff_of_nonneg hB0]
      intro i
      rw [pi_norm_le_iff_of_nonneg hB0]
      intro dd
      rcases dd with j | k | ⟨j, k⟩
      · simp only [W, Sum.elim_inl, Real.norm_eq_abs]
        linarith [hX' m i j]
      · simp only [W, Sum.elim_inr, Sum.elim_inl, Real.norm_eq_abs]
        have := hAe i
        split_ifs
        · linarith [abs_nonneg CX]
        · rw [abs_zero]
          exact hB0
      · simp only [W, Sum.elim_inr, Real.norm_eq_abs]
        have := abs_A_mul_apply_le (g m) (X m) |CX| (hX' m) i j
        split_ifs
        · rw [abs_neg]
          linarith
        · rw [abs_zero]
          exact hB0
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc ((N m : ℝ)^((1:ℝ)/4))⁻¹ * ‖W m ω‖
        ≤ ((N m : ℝ)^((1:ℝ)/4))⁻¹ * (|CX| + σ * sV * ‖Γ' m *ᵥ ξ m ω‖) :=
          mul_le_mul_of_nonneg_left hWle hq0
      _ = ((N m : ℝ)^((1:ℝ)/4))⁻¹ * |CX| +
          σ * sV * (((N m : ℝ)^((1:ℝ)/4))⁻¹ * ‖Γ' m *ᵥ ξ m ω‖) := by ring
  /- The band condition, with the exponents `3/4 = 1/2 + 1/4` and `−1/4 = 1/4 − 1/2`. -/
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
  /- The exact affine representation of the fitted-value perturbation. -/
  have hyhat : ∀ m ω, yhatO m ω = yO m ω + fun i ↦ W m ω i ⬝ᵥ ζ m ω := by
    intro m ω
    funext i
    have hv : y m ω - X m *ᵥ βhat m ω = e m ω - X m *ᵥ d m ω := by
      simp only [y, d, Matrix.mulVec_sub]
      abel
    have hXd : (X m *ᵥ d m ω) i = (X m *ᵥ βhat m ω) i - (X m *ᵥ β) i := by
      simp only [d, Matrix.mulVec_sub, Pi.sub_apply]
    simp only [yhatO, yO, W, ζ, Pi.add_apply]
    rw [hv, affine_dot (g m) mmax (hm m) (X m) (e m ω) (d m ω) (chat m ω) c i, H_mulVec_apply,
      H_mulVec_apply, Matrix.mulVec_sub, Pi.sub_apply, hXd]
    ring
  have h2 : ∀ m ω, ebar m ω = Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω := by
    intro m ω
    simp only [ebar, e, d, Γ, BX, Matrix.mulVec_sub, smul_sub, Matrix.mulVec_smul, smul_smul,
      inv_mul_cancel₀ hσ.ne', one_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  /- Assemble. -/
  have hfun : (fun m ω ↦ oraclePath t (yhatO m ω) (ebar m ω) - oraclePath t (yO m ω) (ebar m ω)) =
      (fun m ω ↦ oraclePath t (yO m ω + fun i ↦ W m ω i ⬝ᵥ ζ m ω)
        (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω) -
        oraclePath t (yO m ω) (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω)) := by
    funext m ω
    rw [hyhat m ω, h2 m ω]
  rw [hfun]
  exact OrderingReplacementAffine.ordering_replacement_indicator_affine P t N hN p (1/4 : ℝ)
    (by norm_num) (by norm_num) ξ hξm hξ Γ hΓ yO hy W hW hind ζ hζ hWmax hband' d hd BX CB hCB hBX

end AffineInstance

end

end RandomInterceptVerification
end ResidualProcesses
