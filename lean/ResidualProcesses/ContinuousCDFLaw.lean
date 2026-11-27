import ResidualProcesses.ContinuousPaths
import ResidualProcesses.RightContinuousSuprema
import Mathlib.Topology.Instances.EReal.Lemmas

/-! A random continuous cdf has a measurable, tight law in the uniform norm.
The compactification and the continuous-path random element are constructed;
no tightness assumption on the cdf-valued law is made. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace ContinuousCDFLaw

noncomputable def extension (F : ℝ → ℝ) : EReal → ℝ := EReal.rec 0 F 1

@[simp] theorem extension_coe (F : ℝ → ℝ) (t : ℝ) : extension F (t : EReal) = F t :=
  EReal.rec_coe _ _ _ _

@[simp] theorem extension_bot (F : ℝ → ℝ) : extension F ⊥ = 0 := EReal.rec_bot _ _ _

@[simp] theorem extension_top (F : ℝ → ℝ) : extension F ⊤ = 1 := EReal.rec_top _ _ _

theorem extension_continuous (F : ℝ → ℝ) (hc : Continuous F)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) :
    Continuous (extension F) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  induction t using EReal.rec with
  | bot =>
    rw [continuousAt_iff_punctured_nhds,EReal.nhdsWithin_bot,tendsto_map'_iff]
    simpa only [Function.comp_def,extension_coe,extension_bot] using hbot
  | coe t =>
    rw [ContinuousAt,EReal.nhds_coe,tendsto_map'_iff]
    simpa only [Function.comp_def,extension_coe] using (hc.continuousAt (x := t)).tendsto
  | top =>
    rw [continuousAt_iff_punctured_nhds,EReal.nhdsWithin_top,tendsto_map'_iff]
    simpa only [Function.comp_def,extension_coe,extension_top] using htop

/-- Almost-sure continuity suffices: a measurable null superset of the
exceptional paths is replaced by the zero continuous function. -/
theorem exists_measurable_extension {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F : Ω → ℝ → ℝ)
    (hm : ∀ t, Measurable (fun ω ↦ F ω t))
    (hc : ∀ᵐ ω ∂P, Continuous (F ω))
    (hbot : ∀ ω, Tendsto (F ω) atBot (𝓝 0))
    (htop : ∀ ω, Tendsto (F ω) atTop (𝓝 1)) :
    ∃ Y : Ω → C(EReal,ℝ), Measurable Y ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ, Y ω (t : EReal) = F ω t) := by
  classical
  obtain ⟨N,hN,hNm,hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  have hgood (ω : Ω) (hω : ω ∉ N) : Continuous (F ω) := by
    by_contra h
    exact hω (hN h)
  let Y : Ω → C(EReal,ℝ) := fun ω ↦ if h : ω ∈ N then 0 else
    ⟨extension (F ω),extension_continuous (F ω) (hgood ω h) (hbot ω) (htop ω)⟩
  refine ⟨Y,ContinuousMap.measurable_iff_eval.mpr ?_,?_⟩
  · intro t
    induction t using EReal.rec with
    | bot =>
      have heq : (fun ω ↦ Y ω ⊥) = fun _ ↦ (0 : ℝ) := by
        funext ω
        by_cases h : ω ∈ N <;> simp [Y,h]
      rw [heq]
      exact measurable_const
    | coe t =>
      have heq : (fun ω ↦ Y ω (t : EReal)) = fun ω ↦ if ω ∈ N then 0 else F ω t := by
        funext ω
        by_cases h : ω ∈ N <;> simp [Y,h]
      rw [heq]
      exact Measurable.ite hNm measurable_const (hm t)
    | top =>
      have heq : (fun ω ↦ Y ω ⊤) = fun ω ↦ if ω ∈ N then (0 : ℝ) else 1 := by
        funext ω
        by_cases h : ω ∈ N <;> simp [Y,h]
      rw [heq]
      exact Measurable.ite hNm measurable_const measurable_const
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN0] with ω hω
    intro t
    simp [Y,hω]

/-- Restriction to real thresholds is continuous for the supremum norm. -/
noncomputable def restrict (f : C(EReal,ℝ)) : BoundedProcesses.BoundedPath ℝ :=
  ⟨fun t ↦ f (t : EReal),memℓp_infty ⟨‖f‖,by
    rintro _ ⟨t,rfl⟩
    exact f.norm_coe_le_norm (t : EReal)⟩⟩

theorem restrict_continuous : Continuous restrict := by
  apply (show LipschitzWith 1 restrict from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [NNReal.coe_one,one_mul]
  apply (BoundedProcesses.path_dist_le_iff _ _ dist_nonneg).mpr
  intro t
  exact ContinuousMap.dist_apply_le_dist (f := f) (g := g) (t : EReal)

theorem exists_tight_cdf_law {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (BoundedProcesses.BoundedPath ℝ)]
    [BorelSpace (BoundedProcesses.BoundedPath ℝ)]
    (P : Measure Ω) [IsFiniteMeasure P] (F : Ω → ℝ → ℝ)
    (hm : ∀ t, Measurable (fun ω ↦ F ω t))
    (hc : ∀ᵐ ω ∂P, Continuous (F ω))
    (hbot : ∀ ω, Tendsto (F ω) atBot (𝓝 0))
    (htop : ∀ ω, Tendsto (F ω) atTop (𝓝 1)) :
    ∃ Y : Ω → BoundedProcesses.BoundedPath ℝ, Measurable Y ∧
      IsTightMeasureSet {P.map Y} ∧ (∀ᵐ ω ∂P, ∀ t, Y ω t = F ω t) := by
  obtain ⟨Z,hZ,hZF⟩ := exists_measurable_extension P F hm hc hbot htop
  have ht : IsTightMeasureSet {P.map Z} := isTightMeasureSet_singleton
  refine ⟨fun ω ↦ restrict (Z ω),restrict_continuous.measurable.comp hZ,?_,hZF⟩
  simpa only [Set.image_singleton,Measure.map_map restrict_continuous.measurable hZ,
    Function.comp_def] using ht.map restrict_continuous

end ContinuousCDFLaw
end ResidualProcesses
