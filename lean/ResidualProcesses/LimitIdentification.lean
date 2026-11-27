import ResidualProcesses.TightFiniteLimits
import ResidualProcesses.OuterApproximation
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Identification of a jointly constructed limit with the constructed
oracle limit. A measurable tight element whose finite-dimensional laws
are limits of the oracle process has the same Borel law as the oracle
limit. Hence it inherits the uniform continuity of the oracle limit's
paths. This is how the paper's proofs use the path regularity in the
oracle theorem for the process component of a joint limit. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace LimitIdentification

open BoundedProcesses

/-- Uniformly continuous bounded paths form a closed subset of the
supremum-norm space. -/
theorem uniformContinuous_isClosed {I : Type*} [PseudoMetricSpace I] :
    IsClosed {x : BoundedPath I | UniformContinuous (fun s ↦ x s)} := by
  apply isClosed_of_closure_subset
  intro x hx
  simp only [Set.mem_setOf_eq]
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx (ε/3) (by positivity)
  obtain ⟨δ,hδ,hyδ⟩ := Metric.uniformContinuous_iff.mp hy (ε/3) (by positivity)
  refine ⟨δ,hδ,fun {a b} hab ↦ ?_⟩
  have hpt (c : I) : |x c-y c| ≤ dist x y := by
    have h := (path_dist_le_iff x y dist_nonneg).mp le_rfl c
    exact h
  have h1 := hpt a
  have h2 := hpt b
  have h3 := hyδ hab
  rw [Real.dist_eq] at h3 ⊢
  calc
    |x a-x b| = |(x a-y a)+(y a-y b)+(y b-x b)| := by ring_nf
    _ ≤ |x a-y a|+|y a-y b|+|y b-x b| := abs_add_three _ _ _
    _ < ε := by
      rw [abs_sub_comm (y b)]
      linarith

/-- A measurable tight joint-limit component whose finite-dimensional
laws are limits of an oracle process that converges to a constructed
limit with uniformly continuous paths: the component is itself the full
functional limit, has the same Borel law, and has almost surely
uniformly continuous paths. -/
theorem joint_version_regular
    {Ω Ω₀ Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] [MeasurableSpace Ω']
    [PseudoMetricSpace I] [Nonempty I]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q₀ : Measure Ω₀) [IsProbabilityMeasure Q₀]
    (μ : Measure Ω') [IsProbabilityMeasure μ]
    (W : ℕ → Ω → BoundedPath I) (hWm : ∀ n t, Measurable (fun ω ↦ W n ω t))
    (Y : Ω₀ → BoundedPath I) (hY : Measurable Y) (htY : IsTightMeasureSet {Q₀.map Y})
    (hYuc : ∀ x, UniformContinuous (fun s ↦ Y x s))
    (hWY : ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
      Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean P (W n) f) atTop
        (𝓝 (∫ x, f (Y x) ∂Q₀)))
    (G : Ω' → BoundedPath I) (hG : Measurable G) (htG : IsTightMeasureSet {μ.map G})
    (hfin : ∀ S : Finset I, TendstoInDistribution
      (fun n ω (s : S) ↦ W n ω s.val) atTop (fun x (s : S) ↦ G x s.val) (fun _ ↦ P) μ) :
    (∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
      Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean P (W n) f) atTop
        (𝓝 (∫ x, f (G x) ∂μ))) ∧
    μ.map G = Q₀.map Y ∧ ∀ᵐ x ∂μ, UniformContinuous (fun s ↦ G x s) := by
  have happrox := OuterApproximation.finite_approximation_of_outer_limit (fun _ ↦ P) Q₀ W Y
    hY htY hWY
  have hWG := TightFiniteLimits.functional_limit_of_finite_approximation (fun _ ↦ P) μ W G
    hWm hG htG happrox hfin
  have hint (f : BoundedContinuousFunction (BoundedPath I) ℝ) :
      ∫ x, f x ∂(μ.map G) = ∫ x, f x ∂(Q₀.map Y) := by
    rw [integral_map hG.aemeasurable f.continuous.aestronglyMeasurable,
      integral_map hY.aemeasurable f.continuous.aestronglyMeasurable]
    exact tendsto_nhds_unique (hWG f) (hWY f)
  have hlaw : μ.map G = Q₀.map Y := ext_of_forall_integral_eq_of_IsFiniteMeasure hint
  refine ⟨hWG,hlaw,?_⟩
  have hclosed := (uniformContinuous_isClosed (I := I)).measurableSet
  have hY1 : (Q₀.map Y) {x : BoundedPath I | UniformContinuous (fun s ↦ x s)}ᶜ = 0 := by
    rw [Measure.map_apply hY hclosed.compl]
    have : Y ⁻¹' {x : BoundedPath I | UniformContinuous (fun s ↦ x s)}ᶜ = ∅ := by
      ext x
      simp [hYuc x]
    rw [this,measure_empty]
  rw [← hlaw,Measure.map_apply hG hclosed.compl] at hY1
  exact measure_eq_zero_iff_ae_notMem.mp hY1 |>.mono (fun x hx ↦ by simpa using hx)

/-- Without any path regularity of the oracle limit: a measurable tight
joint-limit component with the limiting finite-dimensional laws is the
full functional limit of the oracle process. -/
theorem joint_version_limit
    {Ω Ω₀ Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] [MeasurableSpace Ω']
    [Nonempty I] [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q₀ : Measure Ω₀) [IsProbabilityMeasure Q₀]
    (μ : Measure Ω') [IsProbabilityMeasure μ]
    (W : ℕ → Ω → BoundedPath I) (hWm : ∀ n t, Measurable (fun ω ↦ W n ω t))
    (Y : Ω₀ → BoundedPath I) (hY : Measurable Y) (htY : IsTightMeasureSet {Q₀.map Y})
    (hWY : ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
      Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean P (W n) f) atTop
        (𝓝 (∫ x, f (Y x) ∂Q₀)))
    (G : Ω' → BoundedPath I) (hG : Measurable G) (htG : IsTightMeasureSet {μ.map G})
    (hfin : ∀ S : Finset I, TendstoInDistribution
      (fun n ω (s : S) ↦ W n ω s.val) atTop (fun x (s : S) ↦ G x s.val) (fun _ ↦ P) μ) :
    ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
      Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean P (W n) f) atTop
        (𝓝 (∫ x, f (G x) ∂μ)) :=
  TightFiniteLimits.functional_limit_of_finite_approximation (fun _ ↦ P) μ W G hWm hG htG
    (OuterApproximation.finite_approximation_of_outer_limit (fun _ ↦ P) Q₀ W Y hY htY hWY) hfin

end LimitIdentification
end ResidualProcesses
