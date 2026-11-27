import ResidualProcesses.DenseFunctionalLimits

/-! A full outer functional limit with a constructed measurable tight
candidate. Consistency of dense finite laws and equicontinuity are the
inputs; existence, path regularity and finite approximations are outputs. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace ConstructedFunctionalLimits

open BoundedProcesses ContinuousPaths

/-- Construct the candidate, prove its tightness in the full bounded
path space, and derive every bounded-continuous upper-expectation limit.
The index map need not be injective, measurable or continuous. -/
theorem exists_tight_functional_limit
    {I T Ω : Type*} [MetricSpace T] [CompactSpace T] [SecondCountableTopology T]
    [MeasurableSpace Ω] [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (j : I → T) (q : ℕ → I) (hq : DenseRange (j ∘ q))
    (X : ℕ → Ω → BoundedPath I) (hX : ∀ n t, Measurable (fun ω ↦ X n ω t))
    (m : (J : Finset ℕ) → Measure (J → ℝ)) [∀ J, IsProbabilityMeasure (m J)]
    (hm : IsProjectiveMeasureFamily (α := fun _ : ℕ ↦ ℝ) m)
    (hfinite : ∀ J : Finset ℕ, TendstoInDistribution
      (fun n ω (i : J) ↦ X n ω (q i.val)) atTop id μ (m J))
    (hmod : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, μ n {ω | ∃ s t, dist (j s) (j t) ≤ δ ∧ ε < |X n ω s-X n ω t|} <
        ENNReal.ofReal η) :
    ∃ (Q : Measure (ℕ → ℝ)) (Y : (ℕ → ℝ) → C(T,ℝ)) (hQ : IsProbabilityMeasure Q),
      letI := hQ
      Measurable Y ∧
      IsProjectiveLimit (α := fun _ : ℕ ↦ ℝ) Q m ∧
      (∀ᵐ ω ∂Q, ∀ i, Y ω (j (q i)) = ω i) ∧
      Measurable (fun ω ↦ indexedPath j (Y ω)) ∧
      IsTightMeasureSet {Q.map (fun ω ↦ indexedPath j (Y ω))} ∧
      ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
        Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean (μ n) (X n) f) atTop
          (𝓝 (∫ ω, f (indexedPath j (Y ω)) ∂Q)) := by
  have hcountable : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, μ n {ω | ∃ s t : ℕ, dist (j (q s)) (j (q t)) ≤ δ ∧
        ε < |X n ω (q s)-X n ω (q t)|} < ENNReal.ofReal η := by
    intro ε η hε hη
    obtain ⟨δ,hδ,hd⟩ := hmod ε η hε hη
    refine ⟨δ,hδ,hd.mono (fun n hn ↦ ?_)⟩
    apply lt_of_le_of_lt (measure_mono ?_) hn
    rintro ω ⟨s,t,hst⟩
    exact ⟨q s,q t,hst⟩
  obtain ⟨Q,Y,hQ,hY,hproj,heq,hlim⟩ :=
    ContinuousLimitConstruction.exists_continuous_candidate μ (j ∘ q) hq
      (fun n ω i ↦ X n ω (q i)) m hm hfinite hcountable
  let := hQ
  refine ⟨Q,Y,hQ,hY,hproj,heq,(indexed_path_continuous j).measurable.comp hY,
    indexed_law_tight Q j Y hY,?_⟩
  exact DenseFunctionalLimits.dense_indexed_outer_weak_limit μ Q j q hq X Y hX hY hlim hmod

end ConstructedFunctionalLimits
end ResidualProcesses
