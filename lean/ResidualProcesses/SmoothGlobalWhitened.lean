import ResidualProcesses.SmoothWhitening
import ResidualProcesses.SmoothGlobalOracle

/-! Full original F smooth-oracle convergence under (O2) and global (O3)
for finite λ (Theorem `thm:oracle`, smooth weights),
including the constructed tight mixed-Gaussian law and its finite marginals. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped Real ENNReal MatrixOrder Matrix.Norms.L2Operator

namespace ResidualProcesses
namespace SmoothGlobalWhitened

open BoundedProcesses LMMOracle LMMWhitening LMMWhitenedFinite GaussianMatrixTransforms
open MixedGaussianConstruction RandomLMMWhitening

theorem original_global_whitened_smooth_limit (w : SmoothWeights.Weight)
    {Ω I : Type*} [MeasurableSpace Ω] [PseudoMetricSpace I] [Nonempty I] [DecidableEq I]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    {E : ℕ → Type*} [∀ m, MeasurableSpace (E m)]
    (htot : TotallyBounded (Set.univ : Set I)) (t : I → ℝ) (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (R : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (hmD : ∀ m, Measurable (D m)) (hmR : ∀ m, Measurable (R m))
    (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Λ : (m : ℕ) → E m → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σ : (m : ℕ) → E m → ℝ) (μ : (m : ℕ) → E m → Fin (N m) → ℝ)
    (hG : ∀ m, Measurable (G m)) (hΛ : ∀ m, Measurable (Λ m))
    (hσ : ∀ m, Measurable (σ m)) (hμ : ∀ m, Measurable (μ m))
    (hmodel : ∀ m, ∀ᵐ e ∂P.map (D m), (Λ m e).PosSemidef ∧ σ m e ≠ 0 ∧
      HasGaussianLaw id (condDistrib (R m) (D m) P e) ∧
      (∀ i, (∫ r : Fin (N m) → ℝ, r i ∂condDistrib (R m) (D m) P e) = 0) ∧
      covarianceMatrix id (condDistrib (R m) (D m) P e) =
        (σ m e)^2 • relativeCovariance (G m e) (Λ m e))
    (K : Ω → I → I → ℝ) (hK : ∀ s v, Measurable (fun ω ↦ K ω s v))
    (hposK : ∀ S : Finset I, ∀ᵐ ω ∂P, (finiteCovariance (K ω) S).PosSemidef)
    (ζ : ℕ → Ω → ℝ) :
    let U := fun m ω ↦ μ m (D m ω)
    let Z := fun m ω ↦ ((σ m (D m ω))⁻¹ • whitening (G m (D m ω)) (Λ m (D m ω))) *ᵥ R m ω
    let X := fun m ω ↦ SmoothMatrices.path w t (U m ω) (Z m ω)
    (∀ S : Finset I, TendstoInMeasure P
      (fun m ω ↦ let A := SmoothMatrices.weights w (U m ω) (fun s : S ↦ t s.val); A*A.transpose)
      atTop (fun ω ↦ finiteCovariance (K ω) S)) →
    (∀ m, ∀ᵐ ω ∂P, ∀ s v, (SmoothWhitening.metric w (U m ω) (t s) (t v))^2 ≤ (dist s v)^2+ζ m ω) →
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
  have hu (m : ℕ) : Measurable (U m) := (hμ m).comp (hmD m)
  have hz (m : ℕ) : Measurable (Z m) :=
    (whitened_marks_measurable (G m) (Λ m) (σ m) Prod.snd (hG m) (hΛ m) (hσ m)
      measurable_snd).comp ((hmD m).prodMk (hmR m))
  refine PrecompactFunctionalLimits.exists_precompact_functional_limit htot (fun _ ↦ P) X
    (fun m i ↦ SmoothWeights.process_measurable w _ _ (hu m) (hz m) (t i))
    (mixedFamily P K hK) (mixed_family_projective P K hK hposK) ?_ ?_
  · intro S
    have hf := original_whitened_weighted_limit N J P D R hmD hmR G Λ σ hG hΛ hσ hmodel
      (fun m e ↦ SmoothMatrices.weights w (μ m e) (fun s : S ↦ t s.val))
      (fun m ↦ SmoothMatrices.weights_measurable w _ (hμ m) _)
      (fun ω ↦ finiteCovariance (K ω) S) (finite_covariance_measurable K hK S) (hposK S) (hconv S)
    have hi := MixedFunctionalLimits.finite_limit_to_mixture (fun _ ↦ P) P _ _
      (finite_covariance_measurable K hK S) hf
    simpa only [X,U,Z,mixedFamily,SmoothMatrices.path_apply,SmoothMatrices.weights_process] using hi
  · intro ε η hε hη
    apply StrictEquicontinuity.array_equicontinuity_of_strict_modulus (fun _ ↦ P)
      (fun m ω s v ↦ SmoothWhitening.metric w (U m ω) (t s) (t v))
      (fun m s ω ↦ X m ω s) ?_ dist (fun _ _ ↦ dist_nonneg) ζ hcmp hζ hε hη
    intro m k
    apply (measure_mono ?_).trans
      (SmoothWhitening.original_whitened_smooth_modulus w P (D m) (R m) (hmD m) (hmR m)
        (G m) (Λ m) (σ m) (μ m) (hG m) (hΛ m) (hσ m) (hμ m) (hmodel m) k)
    rintro ω ⟨s,v,hsv,hev⟩
    exact ⟨t s,t v,hsv,by simpa only [X,SmoothMatrices.path_apply] using hev⟩

end SmoothGlobalWhitened
end ResidualProcesses
