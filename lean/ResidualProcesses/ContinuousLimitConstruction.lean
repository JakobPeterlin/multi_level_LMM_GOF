import ResidualProcesses.LimitRegularity
import ResidualProcesses.CountableExtension
import ResidualProcesses.ContinuousPaths
import ResidualProcesses.MixedGaussianConstruction

/-! Construct a measurable continuous candidate from consistent finite
laws and asymptotic equicontinuity. The result is not restricted to a
deterministic Gaussian kernel; mixed finite laws are included. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace ContinuousLimitConstruction

theorem finite_limit_to_projective_limit
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (Q : Measure (ℕ → ℝ)) [IsProbabilityMeasure Q]
    (m : (I : Finset ℕ) → Measure (I → ℝ)) [∀ I, IsProbabilityMeasure (m I)]
    (hQ : IsProjectiveLimit (α := fun _ : ℕ ↦ ℝ) Q m)
    (X : ℕ → Ω → ℕ → ℝ) (I : Finset ℕ)
    (hX : TendstoInDistribution (fun n ω (i : I) ↦ X n ω i.val) atTop id μ (m I)) :
    TendstoInDistribution (fun n ω (i : I) ↦ X n ω i.val)
      atTop (fun ω (i : I) ↦ ω i.val) μ Q := by
  refine ⟨hX.forall_aemeasurable,(Finset.measurable_restrict I).aemeasurable,?_⟩
  have heq : Q.map (fun ω (i : I) ↦ ω i.val) = m I := hQ I
  simpa only [heq,Measure.map_id] using hX.tendsto

/-- Consistent dense-coordinate laws and equicontinuity construct a
measurable continuous candidate and identify all dense finite laws.
Continuity of the candidate is proved, rather than assumed. -/
theorem exists_continuous_candidate
    {Ω T : Type*} [MeasurableSpace Ω] [MetricSpace T]
    [SecondCountableTopology T] [LocallyCompactSpace T]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (q : ℕ → T) (hq : DenseRange q)
    (X : ℕ → Ω → ℕ → ℝ)
    (m : (I : Finset ℕ) → Measure (I → ℝ)) [∀ I, IsProbabilityMeasure (m I)]
    (hm : IsProjectiveMeasureFamily (α := fun _ : ℕ ↦ ℝ) m)
    (hfinite : ∀ I : Finset ℕ, TendstoInDistribution
      (fun n ω (i : I) ↦ X n ω i.val) atTop id μ (m I))
    (hmod : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, μ n {ω | ∃ s t, dist (q s) (q t) ≤ δ ∧ ε < |X n ω s-X n ω t|} <
        ENNReal.ofReal η) :
    ∃ (Q : Measure (ℕ → ℝ)) (Y : (ℕ → ℝ) → C(T,ℝ)) (hQ : IsProbabilityMeasure Q),
      letI := hQ
      Measurable Y ∧
      IsProjectiveLimit (α := fun _ : ℕ ↦ ℝ) Q m ∧
      (∀ᵐ ω ∂Q, ∀ i, Y ω (q i) = ω i) ∧
      ∀ I : Finset ℕ, TendstoInDistribution
        (fun n ω (i : I) ↦ X n ω i.val) atTop
        (fun ω (i : I) ↦ Y ω (q i.val)) μ Q := by
  obtain ⟨Q,hQ,hproj⟩ := CountableExtension.exists_projective_extension m hm
  let := hQ
  have hlim (I : Finset ℕ) := finite_limit_to_projective_limit μ Q m hproj X I (hfinite I)
  let : PseudoMetricSpace ℕ := PseudoMetricSpace.induced q inferInstance
  let : UniformSpace ℕ := (PseudoMetricSpace.induced q inferInstance).toUniformSpace
  have huc : ∀ᵐ ω ∂Q, UniformContinuous ω :=
    LimitRegularity.limit_ae_uniformContinuous μ Q X id hlim hmod
  obtain ⟨Y,hY,heq⟩ := ContinuousVersion.exists_continuous_version_of_denseRange
    (P := Q) q (show IsUniformInducing q from ⟨rfl⟩) hq
    (fun i ω ↦ ω i) (fun i ↦ measurable_pi_apply i) huc
  refine ⟨Q,Y,hQ,hY,hproj,heq,?_⟩
  intro I
  exact (hlim I).congr (fun _ ↦ Filter.EventuallyEq.rfl)
    (heq.mono (fun ω hω ↦ funext (fun i : I ↦ (hω i.val).symm)))

/-- For a random kernel, its positive semidefiniteness and coordinate
measurability construct the finite laws. Equicontinuity of the original
array then supplies the missing continuous version. -/
theorem exists_continuous_mixed_gaussian_candidate
    {Ω E T : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MetricSpace T]
    [SecondCountableTopology T] [LocallyCompactSpace T]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (q : ℕ → T) (hq : DenseRange q) (X : ℕ → Ω → ℕ → ℝ)
    (K : E → ℕ → ℕ → ℝ) (hK : ∀ s t, Measurable (fun e ↦ K e s t))
    (hpos : ∀ I : Finset ℕ, ∀ᵐ e ∂ν, Matrix.PosSemidef (fun i j : I ↦ K e i j))
    (hfinite : ∀ I : Finset ℕ, TendstoInDistribution
      (fun n ω (i : I) ↦ X n ω i.val) atTop id μ
      (MixedGaussianConstruction.mixedFamily ν K hK I))
    (hmod : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, μ n {ω | ∃ s t, dist (q s) (q t) ≤ δ ∧ ε < |X n ω s-X n ω t|} <
        ENNReal.ofReal η) :
    ∃ (Q : Measure (ℕ → ℝ)) (Y : (ℕ → ℝ) → C(T,ℝ)) (hQ : IsProbabilityMeasure Q),
      letI := hQ
      Measurable Y ∧
      IsProjectiveLimit (α := fun _ : ℕ ↦ ℝ) Q (MixedGaussianConstruction.mixedFamily ν K hK) ∧
      (∀ᵐ ω ∂Q, ∀ i, Y ω (q i) = ω i) ∧
      ∀ I : Finset ℕ, TendstoInDistribution
        (fun n ω (i : I) ↦ X n ω i.val) atTop
        (fun ω (i : I) ↦ Y ω (q i.val)) μ Q :=
  exists_continuous_candidate μ q hq X _
    (MixedGaussianConstruction.mixed_family_projective ν K hK hpos) hfinite hmod

end ContinuousLimitConstruction
end ResidualProcesses
