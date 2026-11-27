import ResidualProcesses.MLREMLGeneralFamily
import ResidualProcesses.RandomInterceptVerification

/-! # General multi-level ML/REML: probabilistic ingredients

The model is written in conditional-residual form: `ξ ~ N(0, I_n)` and the
residual is `e = σ S ξ` for a factor `S` with `S Sᵀ = V`.

* `linear_images_indep`: two linear images `A ξ`, `B ξ` with `A Bᵀ = 0` are independent
  (zero cross-covariance of a Gaussian vector; via `GaussianMatrixTransforms`).
* `contraction_of_norm_le_one`: an operator-norm contraction is a contraction in the
  form used by the replacement theorems.
* `inv_sum_sq_mulVec_bounded`, `quarter_max_mulVec_bounded`: `n⁻¹‖A ξ‖₂² = O_p(1)` and
  `n^{-1/4} max_i |(A ξ)_i| = O_p(1)` for `‖A‖_op` bounded.
* `oracle_indicator_bounded_indep`: the indicator oracle process of contracted marks at
  random fitted values independent of the marks is `O_p(1)` (the conditional chaining
  bound is transferred through the independence).
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ResidualProcesses
namespace MLREMLGeneralProbability

open StochasticBounds RandomLMMKernels MLREMLGeneralMatrix LMMIndicatorOracle LMMGlobalOracle

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Contractions -/

theorem contraction_of_norm_le_one {n : ℕ} (Γ : Matrix (Fin n) (Fin n) ℝ) (hΓ : ‖Γ‖ ≤ 1)
    (x : Fin n → ℝ) : (Γᵀ *ᵥ x) ⬝ᵥ (Γᵀ *ᵥ x) ≤ x ⬝ᵥ x := by
  have h := sum_sq_mulVec_le_of_norm_le Γᵀ (c := 1) (by rw [opNorm_transpose]; exact hΓ) x
  simpa only [dotProduct, sq, one_mul] using h

theorem norm_smul_inv_le_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {c : ℝ} (hc : 0 < c)
    (hA : ‖A‖ ≤ c) : ‖c⁻¹ • A‖ ≤ 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hc]
  calc c⁻¹ * ‖A‖ ≤ c⁻¹ * c := by gcongr
    _ = 1 := inv_mul_cancel₀ hc.ne'

/-! ### Independence of linear images -/

/-- **(V2) from zero cross-covariance**: for `ξ ~ N(0, I_n)` and `A Bᵀ = 0`,
`A ξ` and `B ξ` are independent. -/
theorem linear_images_indep (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} {α : Type*}
    [Fintype α] (ξ : Ω → Fin n → ℝ) (hξm : Measurable ξ)
    (hξ : P.map ξ = standardNormalLaw (Fin n))
    (A : Matrix α (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) (hAB : A * Bᵀ = 0) :
    IndepFun (fun ω ↦ A *ᵥ ξ ω) (fun ω ↦ B *ᵥ ξ ω) P := by
  have hcan : IndepFun (fun z : Fin n → ℝ ↦ A *ᵥ z) (fun z ↦ B *ᵥ z)
      (standardNormalLaw (Fin n)) :=
    GaussianMatrixTransforms.matrix_transforms_independent (fun z ↦ z)
      OrderingReplacementIndicator.standard_normal_hasGaussianLaw A B
      (by rw [OrderingReplacementIndicator.standard_normal_covariance, Matrix.mul_one]; exact hAB)
  rw [← hξ] at hcan
  exact RandomInterceptVerification.indepFun_comp_of_map P ξ hξm _ _
    (OrderingReplacementIndicator.mulVec_measurable A)
    (OrderingReplacementIndicator.mulVec_measurable B) hcan

/-! ### Norm bounds in probability -/

/-- `n⁻¹ ‖A ξ‖₂² = O_p(1)` when `‖A‖_op ≤ c` uniformly. -/
theorem inv_sum_sq_mulVec_bounded (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (A : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ) (c : ℝ) (hA : ∀ m, ‖A m‖ ≤ c) :
    Bounded (fun _ ↦ P) (fun m ω ↦ (N m : ℝ)⁻¹ * ∑ i, ((A m *ᵥ ξ m ω) i) ^ 2) := by
  have hξb := RandomInterceptVerification.inv_sum_sq_bounded P N hN ξ hξm hξ
  refine OrderingReplacementSmooth.bounded_of_norm_le _ _ _
    (OrderingReplacementSmooth.bounded_const_mul _ _ hξb (c ^ 2)) (fun m ω ↦ ?_)
  have h1 := sum_sq_mulVec_le_of_norm_le (A m) (hA m) (ξ m ω)
  have h0 : 0 ≤ (N m : ℝ)⁻¹ * ∑ i, ((A m *ᵥ ξ m ω) i) ^ 2 := by positivity
  have h0' : 0 ≤ (N m : ℝ)⁻¹ * ∑ i, (ξ m ω i) ^ 2 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, abs_of_nonneg (by positivity)]
  calc (N m : ℝ)⁻¹ * ∑ i, ((A m *ᵥ ξ m ω) i) ^ 2
      ≤ (N m : ℝ)⁻¹ * (c ^ 2 * ∑ i, (ξ m ω i) ^ 2) := by gcongr
    _ = c ^ 2 * ((N m : ℝ)⁻¹ * ∑ i, (ξ m ω i) ^ 2) := by ring

/-- `n^{-1/4} max_i |(A ξ)_i| = O_p(1)` when `‖A‖_op ≤ c` uniformly. -/
theorem quarter_max_mulVec_bounded (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (A : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ) (c : ℝ) (hc : 0 < c)
    (hA : ∀ m, ‖A m‖ ≤ c) :
    Bounded (fun _ ↦ P) (fun m ω ↦ ((N m : ℝ) ^ ((1:ℝ) / 4))⁻¹ * ‖A m *ᵥ ξ m ω‖) := by
  have hq := OrderingReplacementSmooth.quarter_inv_mul_norm_mulVec_bounded P N hN ξ hξm hξ
    (fun m ↦ c⁻¹ • A m) (fun m x ↦ contraction_of_norm_le_one _
      (norm_smul_inv_le_one (A m) hc (hA m)) x)
  refine OrderingReplacementSmooth.bounded_of_norm_le _ _ _
    (OrderingReplacementSmooth.bounded_const_mul _ _ hq c) (fun m ω ↦ ?_)
  have e : A m *ᵥ ξ m ω = c • ((c⁻¹ • A m) *ᵥ ξ m ω) := by
    rw [Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  rw [e, norm_smul, Real.norm_eq_abs c, abs_of_pos hc]
  apply le_of_eq
  congr 1
  ring

/-! ### The indicator oracle process at independent random fitted values -/

theorem indicatorProcess_right_continuous {n : ℕ} (u z : Fin n → ℝ) (t : ℝ) :
    ContinuousWithinAt (fun s ↦ indicatorProcess u z s) (Set.Ici t) t := by
  unfold indicatorProcess
  apply ContinuousWithinAt.mul continuousWithinAt_const
  change Tendsto (fun s ↦ ∑ i, threshold (u i) s * z i) (𝓝[Set.Ici t] t)
    (𝓝 (∑ i, threshold (u i) t * z i))
  apply tendsto_finsetSum
  intro i _
  exact (SecondarySufficient.threshold_right_continuous (u i) t).mul_const _

theorem indicator_sup_event_measurable {n : ℕ} (B : ℝ) :
    MeasurableSet {q : (Fin n → ℝ) × (Fin n → ℝ) | ∃ s : ℝ, B < |indicatorProcess q.1 q.2 s|} := by
  have heq : {q : (Fin n → ℝ) × (Fin n → ℝ) | ∃ s : ℝ, B < |indicatorProcess q.1 q.2 s|} =
      ⋃ r : ℚ, {q : (Fin n → ℝ) × (Fin n → ℝ) | B < |indicatorProcess q.1 q.2 r|} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨s, hs⟩
      exact OrderingReplacementIndicator.exists_rat_witness _
        (indicatorProcess_right_continuous q.1 q.2) B s hs
    · rintro ⟨r, hr⟩
      exact ⟨r, hr⟩
  rw [heq]
  refine MeasurableSet.iUnion (fun r ↦ measurableSet_lt measurable_const ?_)
  apply continuous_abs.measurable.comp
  unfold indicatorProcess
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i _
  exact (ConditionalIndicators.random_threshold_measurable
    (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ q.1 i) (fun _ ↦ (r : ℝ))
    ((measurable_pi_apply i).comp measurable_fst) measurable_const).mul
    ((measurable_pi_apply i).comp measurable_snd)

/-- **The indicator oracle process at independent random fitted values is `O_p(1)`.** -/
theorem oracle_indicator_bounded_indep {I : Type*} (P : Measure Ω) [IsProbabilityMeasure P]
    (t : I → ℝ) (N : ℕ → ℕ)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (Γ : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hΓ : ∀ m (x : Fin (N m) → ℝ), ((Γ m).transpose *ᵥ x) ⬝ᵥ ((Γ m).transpose *ᵥ x) ≤ x ⬝ᵥ x)
    (U : (m : ℕ) → Ω → Fin (N m) → ℝ) (hU : ∀ m, Measurable (U m))
    (hind : ∀ m, IndepFun (U m) (fun ω ↦ Γ m *ᵥ ξ m ω) P) :
    Bounded (fun _ ↦ P) (fun m ω ↦ oraclePath t (U m ω) (Γ m *ᵥ ξ m ω)) := by
  apply CovarianceReplacement.bounded_of_uniform_tail
  intro K m
  have hK : (0:ℝ) ≤ 96 * K + 160 := by positivity
  set E : Set ((Fin (N m) → ℝ) × (Fin (N m) → ℝ)) :=
    {q | ∃ s : ℝ, 96 * (K:ℝ) + 160 < |indicatorProcess q.1 q.2 s|} with hE
  have hΓm : Measurable (fun z : Fin (N m) → ℝ ↦ Γ m *ᵥ z) :=
    OrderingReplacementIndicator.mulVec_measurable (Γ m)
  have hmap : P.map (fun ω ↦ Γ m *ᵥ ξ m ω) = (P.map (ξ m)).map (fun z ↦ Γ m *ᵥ z) := by
    rw [Measure.map_map hΓm (hξm m)]
    rfl
  have htrans := OrderingReplacementSmooth.indep_tail_transfer P (U m)
    (fun ω ↦ Γ m *ᵥ ξ m ω) (hU m) (hΓm.comp (hξm m)) (hind m) E
    (indicator_sup_event_measurable _) (ENNReal.ofReal (60 / (2:ℝ) ^ K)) (fun u ↦ by
      rw [hmap, hξ m, Measure.map_apply hΓm
        ((indicator_sup_event_measurable _).preimage measurable_prodMk_left)]
      exact WeightedSupremum.contraction_indicator_sup_tail (Γ m) u (hΓ m) K)
  refine (measure_mono ?_).trans htrans
  intro ω hω
  exact CovarianceReplacement.exists_lt_of_lt_oraclePath_norm t (U m ω) (Γ m *ᵥ ξ m ω) _ hK hω

/-- **The smooth oracle process at independent random fitted values is `O_p(1)`.** -/
theorem oracle_smooth_bounded_indep {I : Type*} (P : Measure Ω) [IsProbabilityMeasure P]
    (w : SmoothWeights.Weight) (t : I → ℝ) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (Γ : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hΓ : ∀ m (x : Fin (N m) → ℝ), ((Γ m).transpose *ᵥ x) ⬝ᵥ ((Γ m).transpose *ᵥ x) ≤ x ⬝ᵥ x)
    (U : (m : ℕ) → Ω → Fin (N m) → ℝ) (hU : ∀ m, Measurable (U m))
    (hind : ∀ m, IndepFun (U m) (fun ω ↦ Γ m *ᵥ ξ m ω) P) :
    Bounded (fun _ ↦ P) (fun m ω ↦ SmoothMatrices.path w t (U m ω) (Γ m *ᵥ ξ m ω)) := by
  let u : (m : ℕ) → Ω → Fin 0 → Fin (N m) → ℝ := fun _ _ k ↦ Fin.elim0 k
  have hu : ∀ m, Measurable (u m) := fun m ↦ measurable_const
  have hind' : ∀ m, IndepFun (fun ω ↦ (U m ω, u m ω)) (fun ω ↦ Γ m *ᵥ ξ m ω) P := by
    intro m
    have hφ : Measurable (fun y : Fin (N m) → ℝ ↦ (y, (fun k ↦ Fin.elim0 k :
        Fin 0 → Fin (N m) → ℝ))) := measurable_id.prodMk measurable_const
    exact (hind m).comp hφ measurable_id
  have h := OrderingReplacementSmooth.weighted_path_bounded P t N 0 ξ hξm hξ Γ hΓ U hU u hu hind'
    w (fun _ _ _ ↦ 1) (fun _ ↦ continuous_const) (by
      refine OrderingReplacementSmooth.bounded_of_norm_le_eventually _ _ _
        (OrderingReplacementSmooth.bounded_const _ 1) ?_
      filter_upwards [hN.eventually (eventually_gt_atTop 0)] with m hm ω
      have hn : (0:ℝ) < N m := by exact_mod_cast hm
      simp only [one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        div_self hn.ne', norm_one, le_refl])
  simpa only [one_mul] using h

end MLREMLGeneralProbability
end ResidualProcesses
