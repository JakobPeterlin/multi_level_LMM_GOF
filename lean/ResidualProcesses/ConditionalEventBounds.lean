import ResidualProcesses.LMMOriginalSpace

/-! Integrating a measurable conditional event bound on the original
sampling space. The conditioning kernel is a disintegration of the actual
joint law, rather than a replacement sampling assumption. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace ResidualProcesses
namespace ConditionalEventBounds

theorem original_event_bound {Ω E Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace Z]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : Ω → E) (V : Ω → Z)
    (hU : Measurable U) (hV : Measurable V) (κ : Kernel E Z) [IsMarkovKernel κ]
    (hkernel : (P.map (fun ω ↦ (U ω,V ω))).IsCondKernel κ)
    (A : Set (E × Z)) (hA : MeasurableSet A) (b : ℝ≥0∞)
    (hb : ∀ᵐ e ∂P.map U, κ e (Prod.mk e ⁻¹' A) ≤ b) :
    P {ω | (U ω,V ω) ∈ A} ≤ b := by
  have : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  change P ((fun ω ↦ (U ω,V ω)) ⁻¹' A) ≤ b
  rw [← Measure.map_apply (hU.prodMk hV) hA,← hkernel.disintegrate,
    Measure.fst_map_prodMk hU hV,Measure.compProd_apply hA]
  calc
    _ ≤ ∫⁻ _e, b ∂P.map U := lintegral_mono_ae hb
    _ = b := by simp

end ConditionalEventBounds
end ResidualProcesses
