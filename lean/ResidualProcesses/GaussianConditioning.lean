import ResidualProcesses.GaussianPolar
import ResidualProcesses.ConditionalParameterMaps

/-! Disintegration of Gaussian directions after conditioning jointly on an
independent summary and the observed radius. The polar law is derived in
GaussianPolar, rather than supplied as a conditional-law assumption. -/

open MeasureTheory ProbabilityTheory

namespace ResidualProcesses
namespace GaussianConditioning

open GaussianPolar ConditionalParameterMaps

variable {ι : Type*} [Fintype ι] [Nonempty ι]

noncomputable abbrev radiusLaw : Measure (Set.Ioi (0 : ℝ)) :=
  ((volume : Measure (EuclideanSpace ℝ ι)).toSphere Set.univ) •
    radialMeasure (Fintype.card ι)

noncomputable def radiusDirection (x : ({0}ᶜ : Set (EuclideanSpace ℝ ι))) :=
  (((homeomorphUnitSphereProd (EuclideanSpace ℝ ι)) x).2,
   ((homeomorphUnitSphereProd (EuclideanSpace ℝ ι)) x).1)

theorem radius_direction_measurable : Measurable (radiusDirection (ι := ι)) :=
  measurable_swap.comp (homeomorphUnitSphereProd (EuclideanSpace ℝ ι)).measurable

theorem radius_direction_joint :
    (puncturedGaussian (ι := ι)).map radiusDirection =
      (radiusLaw (ι := ι)).prod (surfaceProbability (ι := ι)) := by
  change Measure.map (Prod.swap ∘ (homeomorphUnitSphereProd (EuclideanSpace ℝ ι))) _ = _
  rw [← Measure.map_map measurable_swap
    (homeomorphUnitSphereProd (EuclideanSpace ℝ ι)).measurable,
    gaussian_polar_normalized,Measure.prod_swap]

instance punctured_nonempty : Nonempty ({0}ᶜ : Set (EuclideanSpace ℝ ι)) :=
  nonempty_of_isProbabilityMeasure (puncturedGaussian (ι := ι))

noncomputable def nonzeroVersion (x : EuclideanSpace ℝ ι) :
    ({0}ᶜ : Set (EuclideanSpace ℝ ι)) :=
  (MeasurableEmbedding.subtype_coe (measurableSet_singleton
    (0 : EuclideanSpace ℝ ι)).compl).invFun x

theorem nonzero_version_measurable : Measurable (nonzeroVersion (ι := ι)) :=
  MeasurableEmbedding.measurable_invFun _

theorem nonzero_version_coe (x : ({0}ᶜ : Set (EuclideanSpace ℝ ι))) :
    nonzeroVersion x.1=x :=
  MeasurableEmbedding.leftInverse_invFun _ x

theorem punctured_coe_law :
    (puncturedGaussian (ι := ι)).map Subtype.val=stdGaussian (EuclideanSpace ℝ ι) := by
  rw [puncturedGaussian,map_comap_subtype_coe (measurableSet_singleton 0).compl]
  have hn : NullSingletonClass (stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [stdGaussian_withDensity]
    infer_instance
  exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr (by simp))

/-- A measurable version off the null origin has precisely the induced
punctured Gaussian law, permitting statements on the original sample space. -/
theorem nonzero_version_law :
    (stdGaussian (EuclideanSpace ℝ ι)).map nonzeroVersion=
      puncturedGaussian (ι := ι) := by
  rw [← punctured_coe_law,Measure.map_map nonzero_version_measurable measurable_subtype_coe]
  have hf : (nonzeroVersion (ι := ι) ∘ Subtype.val)=id := by
    funext x
    exact nonzero_version_coe x
  rw [hf,Measure.map_id]

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- An arbitrary independent summary does not alter the angular law when
the Gaussian radius is also conditioned on. -/
theorem summary_radius_direction_joint (ν : Measure A) [IsProbabilityMeasure ν] :
    (ν.prod (puncturedGaussian (ι := ι))).map
      (fun p ↦ ((p.1,(radiusDirection p.2).1),(radiusDirection p.2).2)) =
      (ν.prod (radiusLaw (ι := ι))).prod (surfaceProbability (ι := ι)) := by
  have hp : MeasurePreserving (radiusDirection (ι := ι)) puncturedGaussian
      ((radiusLaw (ι := ι)).prod (surfaceProbability (ι := ι))) :=
    ⟨radius_direction_measurable,radius_direction_joint⟩
  have hprod := (MeasurePreserving.id ν).prod hp
  have ha := (measurePreserving_prodAssoc ν (radiusLaw (ι := ι))
    (surfaceProbability (ι := ι))).symm MeasurableEquiv.prodAssoc
  exact (ha.comp hprod).map_eq

/-- A parameter-dependent transformation of independent fresh randomness
is a genuine conditional kernel for its transformed joint law. -/
theorem parameter_conditional (ν : Measure A) [IsProbabilityMeasure ν]
    {D : Type*} [MeasurableSpace D] (μ : Measure D) [IsProbabilityMeasure μ]
    (f : A × D → B) (hf : Measurable f) :
    ((ν.prod μ).map (fun p ↦ (p.1,f p))).IsCondKernel
      (parameterMap (Kernel.const A μ) f hf) := by
  rw [← Measure.compProd_const, joint_parameter_map ν (Kernel.const A μ) f hf]
  constructor
  rw [Measure.fst_compProd]

/-- Exact spherical conditional simulation, allowing arbitrary measurable
fitted transformations of the summary and radius. This includes rescaling
by a summary-measurable fitted error standard deviation and adding a
summary-measurable residual offset. -/
theorem gaussian_summary_conditional (ν : Measure A) [IsProbabilityMeasure ν]
    (f : (A × Set.Ioi (0 : ℝ)) × Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → B)
    (hf : Measurable f) :
    ((ν.prod (puncturedGaussian (ι := ι))).map
      (fun p ↦ ((p.1,(radiusDirection p.2).1),
        f ((p.1,(radiusDirection p.2).1),(radiusDirection p.2).2)))).IsCondKernel
      (parameterMap (Kernel.const (A × Set.Ioi (0 : ℝ))
        (surfaceProbability (ι := ι))) f hf) := by
  have h := parameter_conditional (ν.prod (radiusLaw (ι := ι)))
    (surfaceProbability (ι := ι)) f hf
  have hm : Measurable (fun p : A × ({0}ᶜ : Set (EuclideanSpace ℝ ι)) ↦
      ((p.1,(radiusDirection p.2).1),(radiusDirection p.2).2)) :=
    (measurable_fst.prodMk (radius_direction_measurable.fst.comp measurable_snd)).prodMk
      (radius_direction_measurable.snd.comp measurable_snd)
  rw [← summary_radius_direction_joint ν,
    Measure.map_map (measurable_fst.prodMk hf) hm] at h
  exact h

/-- Transfer the derived spherical kernel back to any original probability
space carrying an independent summary and an actual standard Gaussian. -/
theorem original_sample_conditional {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → A) (G : Ω → EuclideanSpace ℝ ι)
    (hU : Measurable U) (hG : Measurable G)
    (hLaw : HasLaw G (stdGaussian (EuclideanSpace ℝ ι)) P) (hi : IndepFun U G P)
    (f : (A × Set.Ioi (0 : ℝ)) × Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → B)
    (hf : Measurable f) :
    (P.map (fun ω ↦
      ((U ω,(radiusDirection (nonzeroVersion (G ω))).1),
       f ((U ω,(radiusDirection (nonzeroVersion (G ω))).1),
         (radiusDirection (nonzeroVersion (G ω))).2)))).IsCondKernel
      (parameterMap (Kernel.const (A × Set.Ioi (0 : ℝ))
        (surfaceProbability (ι := ι))) f hf) := by
  have hj := (hi.hasLaw_prod (hasLaw_map hU.aemeasurable) hLaw).map_eq
  have hl : HasLaw (fun ω ↦ (U ω,nonzeroVersion (G ω)))
      ((P.map U).prod (puncturedGaussian (ι := ι))) P := by
    refine ⟨(hU.prodMk (nonzero_version_measurable.comp hG)).aemeasurable,?_⟩
    have hm : Measurable (Prod.map (id : A → A) (nonzeroVersion (ι := ι))) :=
      measurable_id.prodMap nonzero_version_measurable
    change P.map ((Prod.map id nonzeroVersion) ∘ (fun ω ↦ (U ω,G ω))) = _
    rw [← Measure.map_map hm (hU.prodMk hG),hj,← Measure.map_prod_map _ _
      measurable_id nonzero_version_measurable,Measure.map_id,nonzero_version_law]
  have h := gaussian_summary_conditional (P.map U) f hf
  have hm : Measurable (fun p : A × ({0}ᶜ : Set (EuclideanSpace ℝ ι)) ↦
      ((p.1,(radiusDirection p.2).1),
       f ((p.1,(radiusDirection p.2).1),(radiusDirection p.2).2))) := by
    have hh : Measurable (fun p : A × ({0}ᶜ : Set (EuclideanSpace ℝ ι)) ↦
      ((p.1,(radiusDirection p.2).1),(radiusDirection p.2).2)) :=
      (measurable_fst.prodMk (radius_direction_measurable.fst.comp measurable_snd)).prodMk
        (radius_direction_measurable.snd.comp measurable_snd)
    exact hh.fst.prodMk (hf.comp hh)
  have hu : Measurable (fun ω ↦ (U ω,nonzeroVersion (G ω))) :=
    hU.prodMk (nonzero_version_measurable.comp hG)
  rw [← hl.map_eq,Measure.map_map hm hu] at h
  exact h

/-- Factorization of a polar-transformed original sample, retaining its
actual structured summary rather than replacing the sampling space. -/
theorem original_summary_polar_joint {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → A) (G : Ω → EuclideanSpace ℝ ι)
    (hU : Measurable U) (hG : Measurable G)
    (hLaw : HasLaw G (stdGaussian (EuclideanSpace ℝ ι)) P) (hi : IndepFun U G P) :
    P.map (fun ω ↦ ((U ω,(radiusDirection (nonzeroVersion (G ω))).1),
      (radiusDirection (nonzeroVersion (G ω))).2))=
      ((P.map U).prod (radiusLaw (ι := ι))).prod (surfaceProbability (ι := ι)) := by
  have hj := (hi.hasLaw_prod (hasLaw_map hU.aemeasurable) hLaw).map_eq
  have hl : P.map (fun ω ↦ (U ω,nonzeroVersion (G ω)))=
      (P.map U).prod (puncturedGaussian (ι := ι)) := by
    have hm : Measurable (Prod.map (id : A → A) (nonzeroVersion (ι := ι))) :=
      measurable_id.prodMap nonzero_version_measurable
    change P.map ((Prod.map id nonzeroVersion) ∘ (fun ω ↦ (U ω,G ω))) = _
    rw [← Measure.map_map hm (hU.prodMk hG),hj,← Measure.map_prod_map _ _
      measurable_id nonzero_version_measurable,Measure.map_id,nonzero_version_law]
  have hm : Measurable (fun p : A × ({0}ᶜ : Set (EuclideanSpace ℝ ι)) ↦
      ((p.1,(radiusDirection p.2).1),(radiusDirection p.2).2)) :=
    (measurable_fst.prodMk (radius_direction_measurable.fst.comp measurable_snd)).prodMk
      (radius_direction_measurable.snd.comp measurable_snd)
  have hu : Measurable (fun ω ↦ (U ω,nonzeroVersion (G ω))) :=
    hU.prodMk (nonzero_version_measurable.comp hG)
  have h := summary_radius_direction_joint (P.map U) (ι := ι)
  rw [← hl,Measure.map_map hm hu] at h
  exact h

/-- A measurable function of the summary and radius, including the
observed (scaled) radius, remains independent of the uniform direction. -/
theorem original_coarsened_joint {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → A) (G : Ω → EuclideanSpace ℝ ι)
    (hU : Measurable U) (hG : Measurable G)
    (hLaw : HasLaw G (stdGaussian (EuclideanSpace ℝ ι)) P) (hi : IndepFun U G P)
    (g : A × Set.Ioi (0 : ℝ) → C) (hg : Measurable g) :
    P.map (fun ω ↦ (g (U ω,(radiusDirection (nonzeroVersion (G ω))).1),
      (radiusDirection (nonzeroVersion (G ω))).2))=
      (((P.map U).prod (radiusLaw (ι := ι))).map g).prod (surfaceProbability (ι := ι)) := by
  have h := congrArg (fun μ : Measure ((A × Set.Ioi (0 : ℝ)) ×
      Metric.sphere (0 : EuclideanSpace ℝ ι) 1) ↦ μ.map (Prod.map g id))
    (original_summary_polar_joint P U G hU hG hLaw hi)
  have hm : Measurable (fun ω ↦ ((U ω,(radiusDirection (nonzeroVersion (G ω))).1),
      (radiusDirection (nonzeroVersion (G ω))).2)) :=
    (hU.prodMk (radius_direction_measurable.fst.comp
      (nonzero_version_measurable.comp hG))).prodMk
        (radius_direction_measurable.snd.comp (nonzero_version_measurable.comp hG))
  rw [Measure.map_map (hg.prodMap measurable_id) hm,← Measure.map_prod_map _ _ hg
    measurable_id,Measure.map_id] at h
  exact h

/-- Full transformed conditional kernel on the original sample space
for any measurable fit/statistic using only the retained information. -/
theorem original_coarsened_conditional {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Ω → A) (G : Ω → EuclideanSpace ℝ ι)
    (hU : Measurable U) (hG : Measurable G)
    (hLaw : HasLaw G (stdGaussian (EuclideanSpace ℝ ι)) P) (hi : IndepFun U G P)
    (g : A × Set.Ioi (0 : ℝ) → C) (hg : Measurable g)
    (f : C × Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → B) (hf : Measurable f) :
    (P.map (fun ω ↦
      (g (U ω,(radiusDirection (nonzeroVersion (G ω))).1),
       f (g (U ω,(radiusDirection (nonzeroVersion (G ω))).1),
         (radiusDirection (nonzeroVersion (G ω))).2)))).IsCondKernel
      (parameterMap (Kernel.const C (surfaceProbability (ι := ι))) f hf) := by
  have hj := original_coarsened_joint P U G hU hG hLaw hi g hg
  have h := parameter_conditional (((P.map U).prod (radiusLaw (ι := ι))).map g)
    (surfaceProbability (ι := ι)) f hf
  have hm : Measurable (fun ω ↦ (g (U ω,(radiusDirection (nonzeroVersion (G ω))).1),
      (radiusDirection (nonzeroVersion (G ω))).2)) :=
    (hg.comp (hU.prodMk (radius_direction_measurable.fst.comp
      (nonzero_version_measurable.comp hG)))).prodMk
        (radius_direction_measurable.snd.comp (nonzero_version_measurable.comp hG))
  rw [← hj,Measure.map_map (measurable_fst.prodMk hf) hm] at h
  exact h

end GaussianConditioning
end ResidualProcesses
