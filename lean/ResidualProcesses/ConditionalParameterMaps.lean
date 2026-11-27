import ResidualProcesses.LMMConditionalLaw
import Mathlib.Probability.Kernel.Composition.Lemmas

/-! Measurable transformations depending on the conditioning parameter,
and disintegration of a parameter-dependent product law. -/

open MeasureTheory ProbabilityTheory

namespace ResidualProcesses
namespace ConditionalParameterMaps

variable {E Ω A B : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
variable [MeasurableSpace A] [MeasurableSpace B]

noncomputable def parameterMap (η : Kernel E Ω) (f : E × Ω → A)
    (_hf : Measurable f) : Kernel E A := ((Kernel.id : Kernel E E) ×ₖ η).map f

instance parameterMap_markov (η : Kernel E Ω) [IsMarkovKernel η]
    (f : E × Ω → A) (hf : Measurable f) : IsMarkovKernel (parameterMap η f hf) :=
  Kernel.IsMarkovKernel.map _ hf

theorem parameter_map_apply (η : Kernel E Ω) [IsSFiniteKernel η]
    (f : E × Ω → A) (hf : Measurable f) (e : E) :
    parameterMap η f hf e = (η e).map (fun ω ↦ f (e,ω)) := by
  rw [parameterMap,Kernel.map_apply _ hf,Kernel.prod_apply,Kernel.id_apply,
    Measure.dirac_prod,Measure.map_map hf measurable_prodMk_left]
  rfl

theorem joint_parameter_map (ν : Measure E) [SFinite ν]
    (η : Kernel E Ω) [IsMarkovKernel η] (f : E × Ω → A) (hf : Measurable f) :
    (ν ⊗ₘ η).map (fun p ↦ (p.1,f p)) = ν ⊗ₘ parameterMap η f hf := by
  ext s hs
  rw [Measure.map_apply (measurable_fst.prodMk hf) hs,
    Measure.compProd_apply ((measurable_fst.prodMk hf) hs),Measure.compProd_apply hs]
  apply lintegral_congr
  intro e
  have hfe : Measurable (fun ω ↦ f (e,ω)) := hf.comp (measurable_const.prodMk measurable_id)
  rw [parameter_map_apply,Measure.map_apply hfe (measurable_prodMk_left hs)]
  rfl

theorem kernel_product_as_compProd
    (K : Kernel E A) (M : Kernel E B) [IsMarkovKernel K] [IsMarkovKernel M] :
    K ×ₖ M = K ⊗ₖ M.prodMkRight A := by
  ext e s hs
  rw [Kernel.prod_apply' _ _ _ hs,Kernel.compProd_apply hs]
  rfl

/-- A measurable family of product laws has the second factor as a
conditional kernel given the environment and the first coordinate. -/
theorem product_disintegration (ν : Measure E) [IsProbabilityMeasure ν]
    (K : Kernel E A) (M : Kernel E B) [IsMarkovKernel K] [IsMarkovKernel M] :
    ((ν ⊗ₘ (K ×ₖ M)).map
      (MeasurableEquiv.prodAssoc : (E × A) × B ≃ᵐ E × (A × B)).symm).IsCondKernel
      (M.prodMkRight A) := by
  rw [kernel_product_as_compProd,Measure.compProd_assoc]
  constructor
  rw [Measure.fst_compProd]

/-- Almost-everywhere factorization suffices. This gives a conditional
law on the actual transformed sample, not only pointwise fiber laws. -/
theorem transformed_disintegration (ν : Measure E) [IsProbabilityMeasure ν]
    (η : Kernel E Ω) [IsMarkovKernel η] (u : E × Ω → A) (z : E × Ω → B)
    (hu : Measurable u) (hz : Measurable z)
    (K : Kernel E A) (M : Kernel E B) [IsMarkovKernel K] [IsMarkovKernel M]
    (hfactor : parameterMap η (fun p ↦ (u p,z p)) (hu.prodMk hz) =ᵐ[ν] K ×ₖ M) :
    ((ν ⊗ₘ η).map (fun p ↦ ((p.1,u p),z p))).IsCondKernel (M.prodMkRight A) := by
  have heq : (ν ⊗ₘ η).map (fun p ↦ ((p.1,u p),z p)) =
      (ν ⊗ₘ (K ×ₖ M)).map
        (MeasurableEquiv.prodAssoc : (E × A) × B ≃ᵐ E × (A × B)).symm := by
    rw [← Measure.compProd_congr hfactor,← joint_parameter_map]
    rw [Measure.map_map (MeasurableEquiv.prodAssoc : (E × A) × B ≃ᵐ E × (A × B)).symm.measurable
      (measurable_fst.prodMk (hu.prodMk hz))]
    rfl
  rw [heq]
  exact product_disintegration ν K M

end ConditionalParameterMaps
end ResidualProcesses
