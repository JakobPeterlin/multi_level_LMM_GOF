import ResidualProcesses.SmoothGlobalOracle
import ResidualProcesses.LocalizedGeometry

/-! The full original smooth O_S oracle limit under localized (O3-L) for
finite λ (Theorem `thm:oracle`, smooth weights).
The finite laws, real-indexed modulus and compact comparison construction
are assembled without assuming a candidate limit or its tightness. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped Real ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace ResidualProcesses
namespace SmoothLocalizedOracle

open BoundedProcesses LMMOracle LMMFiniteLaws GeneralProjection GaussianMatrixTransforms
open RandomLMMOracle MixedGaussianConstruction

theorem original_localized_smooth_limit (w : SmoothWeights.Weight)
    {Ω I : Type*} [MeasurableSpace Ω] [Nonempty I] [DecidableEq I]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    {E : ℕ → Type*} [∀ m, MeasurableSpace (E m)]
    {T : ℕ → Type*} [∀ k, PseudoMetricSpace (T k)]
    (htot : ∀ k, TotallyBounded (Set.univ : Set (T k))) (j : ∀ k, I → T k)
    (t : I → ℝ) (N J : ℕ → ℕ)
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
    (γ : ℕ → ℝ) (hγ : Tendsto γ atTop (𝓝 0))
    (A : ℕ → ℕ → Set Ω) (ζ : ℕ → ℕ → Ω → ℝ)
    (hbad : ∀ k, limsup (fun m ↦ P (A k m)ᶜ) atTop ≤ ENNReal.ofReal (γ k)) :
    let U := fun m ω ↦ μ m (D m ω)+predictor (G m (D m ω)) (Λ m (D m ω))
      (ΛS m (D m ω)) *ᵥ R m ω
    let Z := fun m ω ↦ ((σ m (D m ω))⁻¹ • residualMatrix (G m (D m ω))) *ᵥ R m ω
    let X := fun m ω ↦ SmoothMatrices.path w t (U m ω) (Z m ω)
    (∀ S : Finset I, TendstoInMeasure P
      (fun m ω ↦ weightedCovariance (G m (D m ω)) (SmoothMatrices.weights w (U m ω) (fun s : S ↦ t s.val)))
      atTop (fun ω ↦ finiteCovariance (K ω) S)) →
    (∀ k m, ∀ ω ∈ A k m, ∀ s v,
      (SmoothMatrices.canonicalMetric w (G m (D m ω)) (U m ω) (t s) (t v))^2 ≤
        (dist (j k s) (j k v))^2+ζ k m ω) →
    (∀ k (r : ℝ), 0 < r → Tendsto (fun m ↦ P {ω | r < ζ k m ω}) atTop (𝓝 0)) →
    ∃ (Q : Measure (ℕ → ℝ)) (Y : (ℕ → ℝ) → BoundedPath I) (hQ : IsProbabilityMeasure Q),
      letI := hQ
      Measurable Y ∧ IsTightMeasureSet {Q.map Y} ∧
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
  refine LocalizedGeometry.exists_localized_functional_limit htot j (fun _ ↦ P) X
    (fun m i ↦ SmoothWeights.process_measurable w _ _ (hu m) (hz m) (t i))
    (mixedFamily P K hK) (mixed_family_projective P K hK hposK) ?_ ?_
  · intro S
    have hf := LMMFiniteLimits.original_weighted_limit N J P D R hmD hmR G Λ ΛS σ μ
      hG hΛ hΛS hσ hμ hmodel
      (fun _ e ↦ SmoothMatrices.weights w e.2 (fun s : S ↦ t s.val))
      (fun _ ↦ SmoothMatrices.weights_measurable w Prod.snd measurable_snd _)
      (fun ω ↦ finiteCovariance (K ω) S) (finite_covariance_measurable K hK S) (hposK S)
      (hconv S)
    have hi := MixedFunctionalLimits.finite_limit_to_mixture (fun _ ↦ P) P _ _
      (finite_covariance_measurable K hK S) hf
    simpa only [X,U,Z,mixedFamily,SmoothMatrices.path_apply,SmoothMatrices.weights_process] using hi
  · intro ε η hε hη
    apply StrictEquicontinuity.array_local_equicontinuity_of_strict_modulus (fun _ ↦ P)
      (fun m ω s v ↦ SmoothMatrices.canonicalMetric w (G m (D m ω)) (U m ω) (t s) (t v))
      (fun m s ω ↦ X m ω s) ?_ (fun k s v ↦ dist (j k s) (j k v))
      (fun _ _ _ ↦ dist_nonneg) γ hγ A ζ hbad hcmp hζ hε hη
    intro m k
    apply (measure_mono ?_).trans
      (SmoothOriginalModulus.original_smooth_modulus w P (D m) (R m) (hmD m) (hmR m)
        (G m) (Λ m) (ΛS m) (σ m) (μ m) (hG m) (hΛ m) (hΛS m) (hσ m) (hμ m)
        (hmodel m) k)
    rintro ω ⟨s,v,hsv,hev⟩
    exact ⟨t s,t v,hsv,by simpa only [X,SmoothMatrices.path_apply,SmoothMatrices.weights_process] using hev⟩

end SmoothLocalizedOracle
end ResidualProcesses
