import ResidualProcesses.PrimaryCorrection
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-! Tight laws give separable almost-sure ranges and measurable versions
of continuous joint transformations, even in nonseparable path spaces.
No joint Borel measurability is presumed merely from marginal measurability. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace TightTransformations

theorem strongly_measurable_of_tight
    {Ω E : Type*} [MeasurableSpace Ω] [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) (X : Ω → E) (hX : AEMeasurable X P)
    (htight : IsTightMeasureSet {P.map X}) : AEStronglyMeasurable X P := by
  let r : ℕ → ℝ := fun n ↦ (1/2:ℝ)^n
  have hrpos (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hc (n : ℕ) : ∃ C : Set E, IsCompact C ∧ P.map X Cᶜ ≤ ENNReal.ofReal (r n) := by
    obtain ⟨C,hC,hp⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight
      (ENNReal.ofReal (r n)) (ENNReal.ofReal_pos.mpr (hrpos n))
    exact ⟨C,hC,hp _ (Set.mem_singleton _)⟩
  choose C hC hp using hc
  have hzero : P.map X (⋃ n, C n)ᶜ = 0 := by
    apply le_antisymm _ zero_le
    apply ge_of_tendsto (show Tendsto (fun n ↦ ENNReal.ofReal (r n)) atTop (𝓝 0) from
      by simpa only [Function.comp_def,ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hr)
    apply Eventually.of_forall
    intro n
    exact (measure_mono (Set.compl_subset_compl.mpr (Set.subset_iUnion C n))).trans (hp n)
  apply aestronglyMeasurable_iff_aemeasurable_separable.mpr
  refine ⟨hX,⋃ n, C n,?_,?_⟩
  · exact TopologicalSpace.IsSeparable.iUnion (fun n ↦ (hC n).isSeparable)
  · apply ae_of_ae_map hX
    exact ae_iff.mpr hzero

theorem continuous_binary_tight
    {Ω E F G : Type*} [MeasurableSpace Ω]
    [MetricSpace E] [MetricSpace F] [MetricSpace G]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace G] [BorelSpace G]
    (P : Measure Ω) (X : Ω → E) (Y : Ω → F)
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (htX : IsTightMeasureSet {P.map X}) (htY : IsTightMeasureSet {P.map Y})
    (g : E × F → G) (hg : Continuous g) :
    AEStronglyMeasurable (fun ω ↦ g (X ω,Y ω)) P ∧
      IsTightMeasureSet {P.map (fun ω ↦ g (X ω,Y ω))} := by
  have hm : AEStronglyMeasurable (fun ω ↦ g (X ω,Y ω)) P :=
    hg.comp_aestronglyMeasurable ((strongly_measurable_of_tight P X hX htX).prodMk
      (strongly_measurable_of_tight P Y hY htY))
  refine ⟨hm,isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr ?_⟩
  intro ε hε
  obtain ⟨K,hK,hk⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htX
    (ε/2) (ENNReal.div_pos hε.ne' (by norm_num))
  obtain ⟨L,hL,hl⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htY
    (ε/2) (ENNReal.div_pos hε.ne' (by norm_num))
  refine ⟨g '' (K ×ˢ L),(hK.prod hL).image hg,?_⟩
  intro μ hμ
  rcases Set.mem_singleton_iff.mp hμ with rfl
  rw [Measure.map_apply_of_aemeasurable hm.aemeasurable ((hK.prod hL).image hg).isClosed.measurableSet.compl]
  have hsub : (fun ω ↦ g (X ω,Y ω)) ⁻¹' (g '' (K ×ˢ L))ᶜ ⊆
      (X ⁻¹' Kᶜ) ∪ (Y ⁻¹' Lᶜ) := by
    intro ω hω
    by_contra hh
    simp only [Set.mem_union,Set.mem_preimage,Set.mem_compl_iff,not_or,not_not] at hh
    exact hω ⟨(X ω,Y ω),hh,rfl⟩
  have hx := hk _ (Set.mem_singleton _)
  have hy := hl _ (Set.mem_singleton _)
  rw [Measure.map_apply_of_aemeasurable hX hK.isClosed.measurableSet.compl] at hx
  rw [Measure.map_apply_of_aemeasurable hY hL.isClosed.measurableSet.compl] at hy
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
    ((add_le_add hx hy).trans_eq (ENNReal.add_halves ε))

/-- The corrected candidate has a measurable tight version. Almost-sure
equality holds as bounded paths, so all finite laws are unchanged at once. -/
theorem corrected_candidate
    {Ω I p : Type*} [MeasurableSpace Ω] [Fintype p]
    [MeasurableSpace (BoundedProcesses.BoundedPath I)] [BorelSpace (BoundedProcesses.BoundedPath I)]
    [MeasurableSpace (p → BoundedProcesses.BoundedPath I)] [BorelSpace (p → BoundedProcesses.BoundedPath I)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Ω → BoundedProcesses.BoundedPath I) (A : Ω → p → BoundedProcesses.BoundedPath I)
    (T : Ω → p → ℝ) (hG : Measurable G) (hA : Measurable A) (hT : Measurable T)
    (htG : IsTightMeasureSet {P.map G}) (htA : IsTightMeasureSet {P.map A}) :
    ∃ Y : Ω → BoundedProcesses.BoundedPath I,
      Measurable Y ∧ IsTightMeasureSet {P.map Y} ∧
      Y =ᵐ[P] (fun ω ↦ G ω-PrimaryCorrection.correction (A ω) (T ω)) := by
  obtain ⟨hmC,htC⟩ := continuous_binary_tight P A T hA.aemeasurable hT.aemeasurable htA
    (isTightMeasureSet_singleton (μ := P.map T))
    (fun z ↦ PrimaryCorrection.correction z.1 z.2) PrimaryCorrection.correction_continuous
  obtain ⟨hm,ht⟩ := continuous_binary_tight P G _ hG.aemeasurable hmC.aemeasurable htG htC
    (fun z ↦ z.1-z.2) (continuous_fst.sub continuous_snd)
  refine ⟨hm.mk _,hm.measurable_mk,?_,hm.ae_eq_mk.symm⟩
  simpa only [Measure.map_congr hm.ae_eq_mk] using ht

end TightTransformations
end ResidualProcesses
