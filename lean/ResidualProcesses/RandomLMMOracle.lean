import ResidualProcesses.ProjectionMeasurability
import ResidualProcesses.LMMOracleEquicontinuity

/-! The original BLUP-ordered oracle with measurable random designs.
Conditional Gaussian assumptions are required only for almost every
design. The finite-pattern event is measurable jointly in design and data. -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped BigOperators Real

namespace ResidualProcesses
namespace RandomLMMOracle

open GeneralProjection ProjectionMeasurability MatrixMeasurability
open LMMOracle LMMIndicatorOracle GaussianMatrixTransforms

variable {E Ω ι κ : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq κ] in
theorem relative_covariance_measurable (G : E → Matrix ι κ ℝ) (Λ : E → Matrix κ κ ℝ)
    (hG : Measurable G) (hΛ : Measurable Λ) :
    Measurable (fun e ↦ relativeCovariance (G e) (Λ e)) := by
  have ht : Measurable (fun e ↦ (G e).transpose) := by
    exact Measurable.of_eval (fun j ↦ Measurable.of_eval (fun i ↦
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hG)))
  have hc := measurable_matrix_mul _ _ (measurable_matrix_mul G Λ hG hΛ) ht
  exact Measurable.of_eval (fun i ↦ Measurable.of_eval (fun j ↦
    measurable_const.add ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hc))))

omit [DecidableEq κ] in
theorem predictor_measurable (G : E → Matrix ι κ ℝ) (Λ ΛS : E → Matrix κ κ ℝ)
    (hG : Measurable G) (hΛ : Measurable Λ) (hΛS : Measurable ΛS) :
    Measurable (fun e ↦ predictor (G e) (Λ e) (ΛS e)) := by
  have ht : Measurable (fun e ↦ (G e).transpose) := by
    exact Measurable.of_eval (fun j ↦ Measurable.of_eval (fun i ↦
      (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hG)))
  exact measurable_matrix_mul _ _
    (measurable_matrix_mul _ _ (measurable_matrix_mul G ΛS hG hΛS) ht)
    (measurable_inverse _ (relative_covariance_measurable G Λ hG hΛ))

noncomputable def ordering (G : E → Matrix ι κ ℝ) (Λ ΛS : E → Matrix κ κ ℝ)
    (μ : E → ι → ℝ) (R : E × Ω → ι → ℝ) (p : E × Ω) : ι → ℝ :=
  μ p.1+predictor (G p.1) (Λ p.1) (ΛS p.1) *ᵥ R p

noncomputable def marks (G : E → Matrix ι κ ℝ) (σ : E → ℝ)
    (R : E × Ω → ι → ℝ) (p : E × Ω) : ι → ℝ :=
  ((σ p.1)⁻¹ • residualMatrix (G p.1)) *ᵥ R p

omit [DecidableEq κ] in
theorem ordering_measurable (G : E → Matrix ι κ ℝ) (Λ ΛS : E → Matrix κ κ ℝ)
    (μ : E → ι → ℝ) (R : E × Ω → ι → ℝ)
    (hG : Measurable G) (hΛ : Measurable Λ) (hΛS : Measurable ΛS)
    (hμ : Measurable μ) (hR : Measurable R) : Measurable (ordering G Λ ΛS μ R) :=
  (hμ.comp measurable_fst).add (measurable_mulVec _ _
    ((predictor_measurable G Λ ΛS hG hΛ hΛS).comp measurable_fst) hR)

theorem marks_measurable (G : E → Matrix ι κ ℝ) (σ : E → ℝ)
    (R : E × Ω → ι → ℝ) (hG : Measurable G) (hσ : Measurable σ) (hR : Measurable R) :
    Measurable (marks G σ R) := by
  have hQ : Measurable (fun p : E × Ω ↦ residualMatrix (G p.1)) :=
    residual_matrix_measurable.comp (hG.comp measurable_fst)
  have hm : Measurable (fun p : E × Ω ↦ ((σ p.1)⁻¹ • residualMatrix (G p.1))) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    exact (hσ.comp measurable_fst).inv.mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hQ))
  exact measurable_mulVec _ _ hm hR

/-- The design, ordering and marks may all be random and dependent.
Measurability follows from the common finite indicator representatives. -/
theorem random_modulus_measurable {A : Type*} [MeasurableSpace A] {n : ℕ}
    (G : A → Matrix (Fin n) κ ℝ) (u z : A → Fin n → ℝ)
    (hG : Measurable G) (hu : Measurable u) (hz : Measurable z) (r b : ℝ) :
    MeasurableSet {a | ∃ s t : ℝ, canonicalMetric (G a) (u a) s t ≤ r ∧
      b < |indicatorProcess (u a) (z a) s-indicatorProcess (u a) (z a) t|} := by
  let v (i : Option (Fin n)) (a : A) :=
    GaussianLinear.projectedCoefficient (u a) (residualProjection (G a))
      (GaussianLinear.patternRepresentative (u a) i)
  have hu' (i : Fin n) : Measurable (fun a ↦ u a i) := (measurable_pi_apply i).comp hu
  have ht (i : Option (Fin n)) : Measurable (fun a ↦ GaussianLinear.patternRepresentative (u a) i) :=
    ConditionalIndicators.pattern_representative_measurable u hu' i
  have hv (i : Option (Fin n)) : Measurable (v i) :=
    ConditionalIndicators.random_projected_coefficient_measurable u hu' _
      (residual_projection_measurable.comp hG) _ (ht i)
  let X (i : Option (Fin n)) (a : A) :=
    indicatorProcess (u a) (z a) (GaussianLinear.patternRepresentative (u a) i)
  have hX (i : Option (Fin n)) : Measurable (X i) := by
    change Measurable (fun a ↦ (Real.sqrt (n:ℝ))⁻¹ *
      ∑ j, threshold (u a j) (GaussianLinear.patternRepresentative (u a) i)*z a j)
    apply measurable_const.mul
    apply Finset.measurable_sum
    intro j _
    exact (ConditionalIndicators.random_threshold_measurable _ _ (hu' j) (ht i)).mul
      ((measurable_pi_apply j).comp hz)
  have heq : {a | ∃ s t : ℝ, canonicalMetric (G a) (u a) s t ≤ r ∧
      b < |indicatorProcess (u a) (z a) s-indicatorProcess (u a) (z a) t|} =
      {a | ∃ i j, dist (v i a) (v j a) ≤ r ∧ b < |X i a-X j a|} := by
    ext a
    exact GaussianLinear.indicator_pair_reduction (u a) (fun v w ↦
      dist ((Real.sqrt (n:ℝ))⁻¹ • residualProjection (G a) v)
        ((Real.sqrt (n:ℝ))⁻¹ • residualProjection (G a) w) ≤ r ∧
      b < |(Real.sqrt (n:ℝ))⁻¹ * (∑ i, v i*z a i)-
        (Real.sqrt (n:ℝ))⁻¹ * (∑ i, w i*z a i)|)
  rw [heq]
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro j
  exact (measurableSet_le ((hv i).dist (hv j)) measurable_const).inter
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hX i).sub (hX j))))

/-- The canonical modulus for the original random-design LMM statistic,
integrated under its conditional outcome law. The ordering and residual
are computed from the same observation, as in the paper. -/
theorem random_design_modulus {n : ℕ}
    (ν : Measure E) [IsProbabilityMeasure ν] (η : Kernel E Ω) [IsMarkovKernel η]
    (G : E → Matrix (Fin n) κ ℝ) (Λ ΛS : E → Matrix κ κ ℝ)
    (σ : E → ℝ) (μ : E → Fin n → ℝ) (R : E × Ω → Fin n → ℝ)
    (hG : Measurable G) (hΛ : Measurable Λ) (hΛS : Measurable ΛS)
    (hσ : Measurable σ) (hμ : Measurable μ) (hmR : Measurable R)
    (hmodel : ∀ᵐ e ∂ν, (Λ e).PosSemidef ∧ (ΛS e).transpose = ΛS e ∧ σ e ≠ 0 ∧
      HasGaussianLaw (fun ω ↦ R (e,ω)) (η e) ∧
      (∀ i, (∫ ω, R (e,ω) i ∂η e) = 0) ∧
      covarianceMatrix (fun ω ↦ R (e,ω)) (η e) = (σ e)^2 • relativeCovariance (G e) (Λ e))
    (K : ℕ) :
    let U := ordering G Λ ΛS μ R
    let Z := marks G σ R
    (ν ⊗ₘ η) {p | ∃ s t : ℝ, canonicalMetric (G p.1) (U p) s t ≤ 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K < |indicatorProcess (U p) (Z p) s-indicatorProcess (U p) (Z p) t|} ≤
        ENNReal.ofReal (60/(2:ℝ)^K) := by
  intro U Z
  have hmU := ordering_measurable G Λ ΛS μ R hG hΛ hΛS hμ hmR
  have hmZ := marks_measurable G σ R hG hσ hmR
  rw [Measure.compProd_apply (random_modulus_measurable (fun p : E × Ω ↦ G p.1)
    U Z (hG.comp measurable_fst) hmU hmZ _ _)]
  calc
    _ ≤ ∫⁻ _e, ENNReal.ofReal (60/(2:ℝ)^K) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hmodel] with e he
      obtain ⟨hΛe,hΛSe,hσe,hRe,hmeane,hcove⟩ := he
      exact original_oracle_modulus (fun ω ↦ R (e,ω))
        (hmR.comp (measurable_const.prodMk measurable_id)) hRe hmeane
        (G e) (Λ e) (ΛS e) hΛe hΛSe (σ e) hσe (μ e) hcove K
    _ = _ := by simp

end RandomLMMOracle
end ResidualProcesses
