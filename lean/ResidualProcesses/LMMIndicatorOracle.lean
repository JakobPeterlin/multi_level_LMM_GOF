import ResidualProcesses.LMMConditionalLaw
import ResidualProcesses.ConditionalIndicators

/-! The canonical indicator modulus for the original mixed-model oracle.
The finite-dimensional Gaussian product law is transported through a
measurable finite-pattern event, without assuming path measurability. -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped BigOperators Real

namespace ResidualProcesses
namespace LMMIndicatorOracle

open GeneralProjection GaussianMatrixTransforms LMMOracle LMMConditionalLaw GaussianLinear

variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

noncomputable def indicatorProcess (u z : Fin n → ℝ) (t : ℝ) : ℝ :=
  (Real.sqrt (n:ℝ))⁻¹ * ∑ i, threshold (u i) t*z i

noncomputable def canonicalMetric (G : Matrix (Fin n) κ ℝ) (u : Fin n → ℝ)
    (s t : ℝ) : ℝ :=
  dist (projectedCoefficient u (residualProjection G) s)
    (projectedCoefficient u (residualProjection G) t)

theorem projected_indicator_identity (G : Matrix (Fin n) κ ℝ) (u x : Fin n → ℝ) (t : ℝ) :
    indicatorProcess u (residualMatrix G *ᵥ x) t =
      ∑ i, projectedCoefficient u (residualProjection G) t i*x i := by
  have hq : residualProjection G (indicatorVector u t) =
      WithLp.toLp 2 (residualMatrix G *ᵥ (fun i ↦ threshold (u i) t)) :=
    (residual_matrix_apply G _).symm
  unfold indicatorProcess projectedCoefficient
  rw [hq]
  simp only [PiLp.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  congr 1
  change (fun i ↦ threshold (u i) t) ⬝ᵥ (residualMatrix G *ᵥ x) =
    (residualMatrix G *ᵥ (fun i ↦ threshold (u i) t)) ⬝ᵥ x
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,residual_matrix_symmetric]

theorem canonical_metric_domination (G : Matrix (Fin n) κ ℝ) (u : Fin n → ℝ) (s t : ℝ) :
    (canonicalMetric G u s t)^2 ≤ |indicatorCdf u s-indicatorCdf u t| :=
  projected_indicator_domination u (residualProjection G)
    (residual_projection_idempotent G) (residual_projection_symmetric G) s t

/-- The coefficient-distance metric is exactly the paper's quadratic
covariance expression for the original projected residuals. -/
theorem canonical_metric_matrix (G : Matrix (Fin n) κ ℝ) (u : Fin n → ℝ) (s t : ℝ) :
    (canonicalMetric G u s t)^2 =
      ((fun i ↦ threshold (u i) s-threshold (u i) t) ⬝ᵥ
        (residualMatrix G *ᵥ (fun i ↦ threshold (u i) s-threshold (u i) t)))/(n:ℝ) := by
  unfold canonicalMetric projectedCoefficient
  rw [dist_eq_norm,← smul_sub,← map_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)]
  have hdiff : indicatorVector u s-indicatorVector u t =
      WithLp.toLp 2 (fun i ↦ threshold (u i) s-threshold (u i) t) := rfl
  rw [hdiff,projection_norm_sq_matrix,div_eq_mul_inv,mul_comm]

/-- Both the metric and statistic reduce to the same finite set of
indicator patterns, including tied orderings and the empty pattern. -/
theorem oracle_modulus_measurable (G : Matrix (Fin n) κ ℝ) (r b : ℝ) :
    MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) | ∃ s t : ℝ,
      canonicalMetric G p.1 s t ≤ r ∧
      b < |indicatorProcess p.1 p.2 s-indicatorProcess p.1 p.2 t|} := by
  let a (i : Option (Fin n)) (u : Fin n → ℝ) :=
    projectedCoefficient u (residualProjection G) (patternRepresentative u i)
  have ha (i : Option (Fin n)) : Measurable (a i) :=
    ConditionalIndicators.random_projected_coefficient_measurable id
      (fun j ↦ measurable_pi_apply j) (fun _ ↦ residualProjection G) measurable_const _
      (ConditionalIndicators.pattern_representative_measurable id (fun j ↦ measurable_pi_apply j) i)
  let X (i : Option (Fin n)) (p : (Fin n → ℝ) × (Fin n → ℝ)) :=
    indicatorProcess p.1 p.2 (patternRepresentative p.1 i)
  have hX (i : Option (Fin n)) : Measurable (X i) := by
    change Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
      (Real.sqrt (n:ℝ))⁻¹ * ∑ j, threshold (p.1 j) (patternRepresentative p.1 i)*p.2 j)
    apply measurable_const.mul
    apply Finset.measurable_sum
    intro j _
    have hp : Measurable (fun u : Fin n → ℝ ↦ threshold (u j) (patternRepresentative u i)) :=
      ConditionalIndicators.random_threshold_measurable _ _ (measurable_pi_apply j)
        (ConditionalIndicators.pattern_representative_measurable id
          (fun j ↦ measurable_pi_apply j) i)
    have hv : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ p.2 j) :=
      (measurable_pi_apply j).comp measurable_snd
    exact (hp.comp measurable_fst).mul hv
  have heq : {p : (Fin n → ℝ) × (Fin n → ℝ) | ∃ s t : ℝ,
      canonicalMetric G p.1 s t ≤ r ∧
      b < |indicatorProcess p.1 p.2 s-indicatorProcess p.1 p.2 t|} =
      {p : (Fin n → ℝ) × (Fin n → ℝ) | ∃ i j,
        dist (a i p.1) (a j p.1) ≤ r ∧ b < |X i p-X j p|} := by
    ext p
    exact indicator_pair_reduction p.1 (fun v w ↦
      dist ((Real.sqrt (n:ℝ))⁻¹ • residualProjection G v)
        ((Real.sqrt (n:ℝ))⁻¹ • residualProjection G w) ≤ r ∧
      b < |(Real.sqrt (n:ℝ))⁻¹ * (∑ i, v i*p.2 i)-
        (Real.sqrt (n:ℝ))⁻¹ * (∑ i, w i*p.2 i)|)
  rw [heq]
  exact ConditionalModulus.finite_modulus_measurable X hX
    (fun u i j ↦ dist (a i u) (a j u)) (fun i j ↦ (ha i).dist (ha j)) r b

/-- The dyadic indicator modulus for the actual BLUP ordering and
projected residual from the same observation vector. Independence and
the conditional Gaussian representation are derived from the LMM law. -/
theorem original_oracle_modulus
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (R : Ω → Fin n → ℝ) (hmR : Measurable R) (hR : HasGaussianLaw R P)
    (hmean : ∀ i, (∫ ω, R ω i ∂P) = 0)
    (G : Matrix (Fin n) κ ℝ) (Λ ΛS : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef)
    (hΛS : ΛS.transpose = ΛS) (σ : ℝ) (hσ : σ ≠ 0) (μ : Fin n → ℝ)
    (hcov : covarianceMatrix R P = σ^2 • relativeCovariance G Λ) (K : ℕ) :
    let U := fun ω ↦ μ+predictor G Λ ΛS *ᵥ R ω
    let E := fun ω ↦ (σ⁻¹ • residualMatrix G) *ᵥ R ω
    P {ω | ∃ s t : ℝ, canonicalMetric G (U ω) s t ≤ 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K <
        |indicatorProcess (U ω) (E ω) s-indicatorProcess (U ω) (E ω) t|} ≤
      ENNReal.ofReal (60/(2:ℝ)^K) := by
  intro U E
  let Ω' := Fin n → ℝ
  let P' : Measure Ω' := Measure.pi (fun _ ↦ gaussianReal 0 1)
  let ξ : Fin n → Ω' → ℝ := fun i z ↦ z i
  have hmξ : ∀ i, Measurable (ξ i) := fun i ↦ measurable_pi_apply i
  have hiξ : iIndepFun ξ P' := iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P' :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).hasLaw
  have hmU : Measurable U :=
    measurable_const.add ((predictor G Λ ΛS).mulVecLin.toContinuousLinearMap.continuous.measurable.comp hmR)
  let Z := fun ω ↦ residualMatrix G *ᵥ (fun i ↦ ξ i ω)
  have hmZ : Measurable Z :=
    (residualMatrix G).mulVecLin.toContinuousLinearMap.continuous.measurable.comp (Measurable.of_eval hmξ)
  have hLaw := oracle_joint_law R hmR hR hmean G Λ ΛS hΛ hΛS σ hσ μ hcov ξ hmξ hiξ hξ
  have hmeas := oracle_modulus_measurable G (1/(2:ℝ)^K) ((96*(K:ℝ)+160)/(2:ℝ)^K)
  have hbound := ConditionalIndicators.conditional_projected_indicator_modulus (ν := P)
    (Kernel.const Ω P') U (fun i ↦ (measurable_pi_apply i).comp hmU)
    (fun _ ↦ residualProjection G) measurable_const
    (fun _ ↦ residual_projection_idempotent G) (fun _ ↦ residual_projection_symmetric G)
    (fun i (p : Ω × Ω') ↦ ξ i p.2) (fun i ↦ (hmξ i).comp measurable_snd)
    (fun _ ↦ hiξ) (fun _ ↦ hξ) K
  rw [Measure.compProd_const] at hbound
  calc
    _ = ((P.map U).prod (P'.map Z)) {p | ∃ s t : ℝ,
        canonicalMetric G p.1 s t ≤ 1/(2:ℝ)^K ∧
        (96*(K:ℝ)+160)/(2:ℝ)^K <
          |indicatorProcess p.1 p.2 s-indicatorProcess p.1 p.2 t|} := hLaw.measure_eq hmeas
    _ = (P.prod P') {p | ∃ s t : ℝ,
        canonicalMetric G (U p.1) s t ≤ 1/(2:ℝ)^K ∧
        (96*(K:ℝ)+160)/(2:ℝ)^K <
          |indicatorProcess (U p.1) (Z p.2) s-indicatorProcess (U p.1) (Z p.2) t|} := by
      rw [Measure.map_prod_map P P' hmU hmZ,Measure.map_apply (hmU.prodMap hmZ) hmeas]
      rfl
    _ ≤ _ := by
      simpa only [Z,canonicalMetric,projected_indicator_identity,linearProcess] using hbound

/-- Primitive independent Gaussian observation errors and random effects
suffice for the original oracle's modulus inequality; no independence or
process convergence assumption is imposed on its derived statistics. -/
theorem primitive_oracle_modulus
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : Matrix (Fin n) κ ℝ) (Λ ΛS : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef)
    (hΛS : ΛS.transpose = ΛS) (σ : ℝ) (hσ : σ ≠ 0) (μ : Fin n → ℝ)
    (Z : Fin n ⊕ κ → Ω → ℝ) (hmZ : ∀ i, Measurable (Z i)) (hiZ : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (K : ℕ) :
    let R := fun ω ↦ samplingFactor G Λ σ *ᵥ (fun i ↦ Z i ω)
    let U := fun ω ↦ μ+predictor G Λ ΛS *ᵥ R ω
    let E := fun ω ↦ (σ⁻¹ • residualMatrix G) *ᵥ R ω
    P {ω | ∃ s t : ℝ, canonicalMetric G (U ω) s t ≤ 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K <
        |indicatorProcess (U ω) (E ω) s-indicatorProcess (U ω) (E ω) t|} ≤
      ENNReal.ofReal (60/(2:ℝ)^K) := by
  intro R U E
  obtain ⟨hmR,hR,hmean,hcov⟩ := primitive_residual_law G Λ hΛ σ Z hmZ hiZ hZ
  exact original_oracle_modulus R hmR hR hmean G Λ ΛS hΛ hΛS σ hσ μ hcov K

end LMMIndicatorOracle
end ResidualProcesses
