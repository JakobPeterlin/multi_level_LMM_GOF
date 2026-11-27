import ResidualProcesses.MixedFunctionalLimits
import ResidualProcesses.LMMFiniteIndicators

/-! The general O_S indicator oracle under O2 and global O3. The
original residual and BLUP ordering are used throughout. Conditional
Gaussian laws, finite mixtures, equicontinuity, candidate construction,
tightness and the functional limit are all derived in one theorem. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped Real ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace ResidualProcesses
namespace LMMGlobalOracle

open BoundedProcesses LMMOracle LMMIndicatorOracle LMMFiniteIndicators LMMFiniteLaws
open GeneralProjection GaussianMatrixTransforms RandomLMMOracle MixedGaussianConstruction

/-- The actual indicator process, as a bounded path under an arbitrary
indexing of the real thresholds. Finite patterns prove boundedness. -/
noncomputable def oraclePath {I : Type*} {n : ℕ} (t : I → ℝ)
    (u z : Fin n → ℝ) : BoundedPath I :=
  precompose t (indicatorPath u (ContinuousLinearMap.id ℝ _)
    (fun i (x : Fin n → ℝ) ↦ x i) z)

theorem oracle_path_apply {I : Type*} {n : ℕ} (t : I → ℝ)
    (u z : Fin n → ℝ) (i : I) : oraclePath t u z i = indicatorProcess u z (t i) :=
  LMMWhitenedIndicators.identity_indicator_process u z (t i)

theorem oracle_coordinate_measurable {I E : Type*} [MeasurableSpace E] {n : ℕ}
    (t : I → ℝ) (u z : E → Fin n → ℝ) (hu : Measurable u) (hz : Measurable z) (i : I) :
    Measurable (fun e ↦ oraclePath t (u e) (z e) i) := by
  simp only [oracle_path_apply,indicatorProcess]
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro j hj
  exact (ConditionalIndicators.random_threshold_measurable _ _
    ((measurable_pi_apply j).comp hu) measurable_const).mul ((measurable_pi_apply j).comp hz)

/-- The original O_S indicator oracle has a measurable tight mixed
Gaussian functional limit under the paper's global O3 and finite
covariance convergence O2. No Gaussian output law, equicontinuity,
limiting process or limiting path regularity is assumed. The threshold
index can be a copy of the real line carrying the specified semimetric. -/
theorem original_global_indicator_limit
    {Ω I : Type*} [MeasurableSpace Ω] [PseudoMetricSpace I] [Nonempty I] [DecidableEq I]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    {E : ℕ → Type*} [∀ m, MeasurableSpace (E m)]
    (htot : TotallyBounded (Set.univ : Set I)) (t : I → ℝ) (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (R : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (hmD : ∀ m, Measurable (D m)) (hmR : ∀ m, Measurable (R m))
    (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Λ ΛS : (m : ℕ) → E m → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σ : (m : ℕ) → E m → ℝ) (μ : (m : ℕ) → E m → Fin (N m) → ℝ)
    (hG : ∀ m, Measurable (G m)) (hΛ : ∀ m, Measurable (Λ m))
    (hΛS : ∀ m, Measurable (ΛS m)) (hσ : ∀ m, Measurable (σ m))
    (hμ : ∀ m, Measurable (μ m))
    (hmodel : ∀ m, ∀ᵐ e ∂P.map (D m), (Λ m e).PosSemidef ∧
      (ΛS m e).transpose = ΛS m e ∧ σ m e ≠ 0 ∧
      HasGaussianLaw id (condDistrib (R m) (D m) P e) ∧
      (∀ i, (∫ r : Fin (N m) → ℝ, r i ∂condDistrib (R m) (D m) P e) = 0) ∧
      covarianceMatrix id (condDistrib (R m) (D m) P e) =
        (σ m e)^2 • relativeCovariance (G m e) (Λ m e))
    (K : Ω → I → I → ℝ) (hK : ∀ s v, Measurable (fun ω ↦ K ω s v))
    (hposK : ∀ S : Finset I, ∀ᵐ ω ∂P, (finiteCovariance (K ω) S).PosSemidef)
    (ζ : ℕ → Ω → ℝ) :
    let U := fun m ω ↦ μ m (D m ω)+predictor (G m (D m ω)) (Λ m (D m ω))
      (ΛS m (D m ω)) *ᵥ R m ω
    let Z := fun m ω ↦ ((σ m (D m ω))⁻¹ • residualMatrix (G m (D m ω))) *ᵥ R m ω
    let X := fun m ω ↦ oraclePath t (U m ω) (Z m ω)
    (∀ S : Finset I, TendstoInMeasure P
      (fun m ω ↦ weightedCovariance (G m (D m ω)) (indicatorWeights (U m ω) (fun s : S ↦ t s.val)))
      atTop (fun ω ↦ finiteCovariance (K ω) S)) →
    (∀ m, ∀ᵐ ω ∂P, ∀ s v, (canonicalMetric (G m (D m ω)) (U m ω) (t s) (t v))^2 ≤
      (dist s v)^2+ζ m ω) →
    (∀ r : ℝ, 0 < r → Tendsto (fun m ↦ P {ω | r < ζ m ω}) atTop (𝓝 0)) →
    ∃ (Q : Measure (ℕ → ℝ)) (Y : (ℕ → ℝ) → BoundedPath I) (hQ : IsProbabilityMeasure Q),
      letI := hQ
      Measurable Y ∧ IsTightMeasureSet {Q.map Y} ∧
      (∀ ω, UniformContinuous (fun s ↦ Y ω s)) ∧
      (∀ S : Finset I, HasLaw (fun ω (i : S) ↦ Y ω i.val) (mixedFamily P K hK S) Q) ∧
      ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
        Tendsto (fun m ↦ OuterWeakConvergence.boundedUpperMean P (X m) f) atTop
          (𝓝 (∫ ω, f (Y ω) ∂Q)) := by
  intro U Z X hconv hcmp hζ
  have hu (m : ℕ) : Measurable (U m) :=
    (ordering_measurable (G m) (Λ m) (ΛS m) (μ m) Prod.snd
      (hG m) (hΛ m) (hΛS m) (hμ m) measurable_snd).comp ((hmD m).prodMk (hmR m))
  have hz (m : ℕ) : Measurable (Z m) :=
    (marks_measurable (G m) (σ m) Prod.snd (hG m) (hσ m) measurable_snd).comp
      ((hmD m).prodMk (hmR m))
  refine MixedFunctionalLimits.exists_mixed_functional_limit htot (fun _ ↦ P) P X
    (fun m i ↦ oracle_coordinate_measurable t _ _ (hu m) (hz m) i) K hK hposK
    (fun S m ω ↦ weightedCovariance (G m (D m ω))
      (indicatorWeights (U m ω) (fun s : S ↦ t s.val))) ?_ ?_ hconv ?_ ?_
  · intro S m
    exact weighted_covariance_measurable _ _ ((hG m).comp (hmD m))
      (indicator_weights_measurable _ (hu m) _)
  · intro S m
    exact Eventually.of_forall (fun ω ↦ weighted_covariance_posSemidef _ _)
  · intro S m
    have h := original_weighted_factor_law P (D m) (R m) (hmD m) (hmR m)
      (G m) (Λ m) (ΛS m) (σ m) (μ m) (hG m) (hΛ m) (hΛS m) (hσ m) (hμ m)
      (hmodel m) (fun e ↦ indicatorWeights e.2 (fun s : S ↦ t s.val))
      (indicator_weights_measurable Prod.snd measurable_snd _)
    simpa only [X,oracle_path_apply,indicator_vector_eq] using h
  · intro ε η hε hη
    apply RandomLMMEquicontinuity.array_equicontinuity_of_modulus (fun _ ↦ P)
      (fun m ω s v ↦ canonicalMetric (G m (D m ω)) (U m ω) (t s) (t v))
      (fun m s ω ↦ X m ω s) ?_ dist (fun _ _ ↦ dist_nonneg) ζ hcmp hζ hε hη
    intro m k
    apply (measure_mono ?_).trans
      (LMMOriginalSpace.original_sample_modulus P (D m) (R m) (hmD m) (hmR m)
        (G m) (Λ m) (ΛS m) (σ m) (μ m) (hG m) (hΛ m) (hΛS m) (hσ m) (hμ m)
        (hmodel m) k)
    rintro ω ⟨s,v,hsv,hev⟩
    exact ⟨t s,t v,hsv,by simpa only [X,oracle_path_apply] using hev⟩

end LMMGlobalOracle
end ResidualProcesses
