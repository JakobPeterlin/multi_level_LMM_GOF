import ResidualProcesses.SlopeActivity
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Gaussian density and polar-coordinate foundations for conditional
radius/direction laws. -/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped BigOperators ENNReal NNReal Real

namespace ResidualProcesses
namespace GaussianPolar

variable {ι : Type*} [Fintype ι]

noncomputable def normalProductDensity (x : ι → ℝ) : ℝ :=
  ∏ i, gaussianPDFReal 0 1 (x i)

theorem normal_product_density_nonneg (x : ι → ℝ) : 0 ≤ normalProductDensity x :=
  prod_nonneg (fun _ _ ↦ gaussianPDFReal_nonneg _ _ _)

/-- The actual independent standard-normal product has its product
density. This identity is derived from the one-dimensional Gaussian law. -/
theorem normal_product_withDensity :
    Measure.pi (fun _ : ι ↦ gaussianReal 0 1)=
      (volume : Measure (ι → ℝ)).withDensity (fun x ↦ ENNReal.ofReal (normalProductDensity x)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hi : Integrable normalProductDensity
      ((volume : Measure (ι → ℝ)).restrict (Set.univ.pi s)) := by
    rw [volume_pi,Measure.restrict_pi_pi]
    exact Integrable.fintype_prod (fun _ ↦ (integrable_gaussianPDFReal 0 1).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall normal_product_density_nonneg)]
  rw [volume_pi,Measure.restrict_pi_pi]
  change ENNReal.ofReal (∫ x : ι → ℝ, ∏ i, gaussianPDFReal 0 1 (x i)
    ∂Measure.pi (fun i ↦ (volume : Measure ℝ).restrict (s i)))=_
  rw [integral_fintype_prod_eq_prod,ENNReal.ofReal_prod_of_nonneg
    (fun i _ ↦ integral_nonneg (gaussianPDFReal_nonneg 0 1))]
  apply prod_congr rfl
  intro i _
  rw [gaussianReal_apply 0 (by norm_num : (1 : ℝ≥0) ≠ 0)]
  exact ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 1).restrict
    (Eventually.of_forall (gaussianPDFReal_nonneg 0 1))

noncomputable def radialDensity (d : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt (2*Real.pi))⁻¹^d*Real.exp (-(r^2)/2))

theorem normal_product_radial (x : EuclideanSpace ℝ ι) :
    ENNReal.ofReal (normalProductDensity x.ofLp)=radialDensity (Fintype.card ι) ‖x‖ := by
  congr 1
  change (∏ i, gaussianPDFReal 0 1 (x i))=
    (Real.sqrt (2*Real.pi))⁻¹^(Fintype.card ι)*Real.exp (-(‖x‖^2)/2)
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ]
  rw [← Real.exp_sum,EuclideanSpace.real_norm_sq_eq]
  congr 2
  rw [← Finset.sum_div,Finset.sum_neg_distrib]

/-- Transport a density along an actual measure-preserving map. -/
theorem map_with_density {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) (ν : Measure F) (f : E → F) (h : MeasurePreserving f μ ν)
    (g : F → ℝ≥0∞) (hg : Measurable g) :
    (μ.withDensity (fun x ↦ g (f x))).map f=ν.withDensity g := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply h.measurable hs,withDensity_apply _ (h.measurable hs),
    withDensity_apply _ hs]
  exact h.setLIntegral_comp_preimage hs hg

set_option maxHeartbeats 800000 in
/-- The standard Gaussian in Euclidean coordinates has a density that
depends only on the Euclidean radius. -/
theorem stdGaussian_withDensity :
    stdGaussian (EuclideanSpace ℝ ι)=
      (volume : Measure (EuclideanSpace ℝ ι)).withDensity
        (fun x ↦ radialDensity (Fintype.card ι) ‖x‖) := by
  rw [← map_pi_eq_stdGaussian,normal_product_withDensity]
  have hd : (fun x : ι → ℝ ↦ ENNReal.ofReal (normalProductDensity x))=
      (fun x ↦ radialDensity (Fintype.card ι) ‖WithLp.toLp 2 x‖) := by
    funext x
    exact normal_product_radial (WithLp.toLp 2 x)
  rw [hd]
  exact map_with_density (volume : Measure (ι → ℝ))
    (volume : Measure (EuclideanSpace ℝ ι)) (WithLp.toLp 2)
    (PiLp.volume_preserving_toLp ι)
    (fun x : EuclideanSpace ℝ ι ↦ radialDensity (Fintype.card ι) ‖x‖)
    (by unfold radialDensity; fun_prop)

/-- Restricting a density to a measurable subtype commutes with taking
its induced measure. -/
theorem comap_subtype_with_density {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (s : Set E) (hs : MeasurableSet s) (g : E → ℝ≥0∞) :
    (μ.withDensity g).comap (Subtype.val : s → E)=
      (μ.comap (Subtype.val : s → E)).withDensity (fun x ↦ g x) := by
  apply Measure.ext
  intro t ht
  rw [comap_subtype_coe_apply hs,withDensity_apply _
    ((MeasurableEmbedding.subtype_coe hs).measurableSet_image.mpr ht),
    withDensity_apply _ ht,setLIntegral_subtype hs]

noncomputable def radialMeasure (d : ℕ) : Measure (Set.Ioi (0 : ℝ)) :=
  (Measure.volumeIoiPow (d-1)).withDensity (fun r ↦ radialDensity d r.1)

instance radialMeasure_sfinite (d : ℕ) : SFinite (radialMeasure d) := by
  unfold radialMeasure
  infer_instance

/-- Actual polar-coordinate joint law, derived from the standard Gaussian
density and Haar polar integration. No independence is assumed. -/
theorem gaussian_polar_joint :
    ((stdGaussian (EuclideanSpace ℝ ι)).comap
      (Subtype.val : ({0}ᶜ : Set (EuclideanSpace ℝ ι)) → _)).map
        (homeomorphUnitSphereProd (EuclideanSpace ℝ ι)) =
      (volume : Measure (EuclideanSpace ℝ ι)).toSphere.prod
        (radialMeasure (Fintype.card ι)) := by
  rw [stdGaussian_withDensity,comap_subtype_with_density _ _
    (measurableSet_singleton 0).compl]
  have hp := (volume : Measure (EuclideanSpace ℝ ι)).measurePreserving_homeomorphUnitSphereProd
  have hf : (fun x : ({0}ᶜ : Set (EuclideanSpace ℝ ι)) ↦
      radialDensity (Fintype.card ι) ‖x.1‖)=
    (fun x ↦ radialDensity (Fintype.card ι)
      ((homeomorphUnitSphereProd (EuclideanSpace ℝ ι)) x).2.1) := by
    funext x
    rw [homeomorphUnitSphereProd_apply_snd_coe]
  rw [hf]
  rw [map_with_density _ _ _ hp
    (fun z : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 × Set.Ioi (0 : ℝ) ↦
      radialDensity (Fintype.card ι) z.2.1)
    (by unfold radialDensity; fun_prop)]
  simp only [finrank_euclideanSpace]
  exact (prod_withDensity_right
    (μ := (volume : Measure (EuclideanSpace ℝ ι)).toSphere)
    (ν := Measure.volumeIoiPow (Fintype.card ι-1))
    (g := fun r : Set.Ioi (0 : ℝ) ↦ radialDensity (Fintype.card ι) r.1)
    (by unfold radialDensity; fun_prop)).symm

noncomputable def puncturedGaussian : Measure ({0}ᶜ : Set (EuclideanSpace ℝ ι)) :=
  (stdGaussian (EuclideanSpace ℝ ι)).comap Subtype.val

instance puncturedGaussian_probability [Nonempty ι] :
    IsProbabilityMeasure (puncturedGaussian (ι := ι)) := by
  have hn : NullSingletonClass (stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [stdGaussian_withDensity]
    infer_instance
  refine (MeasurableEmbedding.subtype_coe (measurableSet_singleton
    (0 : EuclideanSpace ℝ ι)).compl).isProbabilityMeasure_comap ?_
  simp only [Subtype.range_coe]
  exact (mem_ae_iff.mpr (by simp))

noncomputable def surfaceProbability : Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :=
  ((volume : Measure (EuclideanSpace ℝ ι)).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ ι)).toSphere

instance surface_probability [Nonempty ι] :
    IsProbabilityMeasure (surfaceProbability (ι := ι)) := by
  have : NeZero (volume : Measure (EuclideanSpace ℝ ι)).toSphere :=
    ⟨Measure.toSphere_ne_zero _⟩
  unfold surfaceProbability
  infer_instance

/-- Normalize the angular factor; the other factor is precisely the
Gaussian radius law (expressed by its density). -/
theorem gaussian_polar_normalized [Nonempty ι] :
    (puncturedGaussian (ι := ι)).map
        (homeomorphUnitSphereProd (EuclideanSpace ℝ ι)) =
      (surfaceProbability (ι := ι)).prod
        (((volume : Measure (EuclideanSpace ℝ ι)).toSphere Set.univ) •
          radialMeasure (Fintype.card ι)) := by
  rw [puncturedGaussian,gaussian_polar_joint,surfaceProbability,
    Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,
    ENNReal.inv_mul_cancel,one_smul]
  · exact (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
  · exact measure_ne_top _ _

/-- The radius factor has total mass one, derived from the actual
Gaussian polar law rather than assumed as a radial normalization. -/
instance gaussian_radial_probability [Nonempty ι] :
    IsProbabilityMeasure
      (((volume : Measure (EuclideanSpace ℝ ι)).toSphere Set.univ) •
        radialMeasure (Fintype.card ι)) := by
  have h := congrArg (fun μ : Measure
      (Metric.sphere (0 : EuclideanSpace ℝ ι) 1 × Set.Ioi (0 : ℝ)) ↦ μ Set.univ)
    (gaussian_polar_normalized (ι := ι))
  rw [measure_univ,← Set.univ_prod_univ,Measure.prod_prod,measure_univ,one_mul] at h
  exact ⟨h.symm⟩

/-- The normalized Gaussian direction and positive radius are independent
under the actual standard-Gaussian sampling law, outside its null origin. -/
theorem gaussian_direction_radius_independent [Nonempty ι] :
    (fun x ↦ ((homeomorphUnitSphereProd (EuclideanSpace ℝ ι)) x).1)
      ⟂ᵢ[puncturedGaussian (ι := ι)]
    (fun x ↦ ((homeomorphUnitSphereProd (EuclideanSpace ℝ ι)) x).2) := by
  have hm := (homeomorphUnitSphereProd (EuclideanSpace ℝ ι)).measurable
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (measurable_fst.comp hm).aemeasurable (measurable_snd.comp hm).aemeasurable).mpr
  change (puncturedGaussian (ι := ι)).map
    (homeomorphUnitSphereProd (EuclideanSpace ℝ ι)) = _
  rw [← Measure.map_map measurable_fst hm,← Measure.map_map measurable_snd hm,
    gaussian_polar_normalized,Measure.map_fst_prod,Measure.map_snd_prod]
  simp only [measure_univ,one_smul]

/-- The angular marginal is the normalized surface measure, not merely
some rotationally symmetric law. -/
theorem gaussian_direction_uniform [Nonempty ι] :
    (puncturedGaussian (ι := ι)).map
      (fun x ↦ ((homeomorphUnitSphereProd (EuclideanSpace ℝ ι)) x).1)=
      surfaceProbability (ι := ι) := by
  change Measure.map (Prod.fst ∘ (homeomorphUnitSphereProd (EuclideanSpace ℝ ι))) _ = _
  rw [← Measure.map_map measurable_fst
    (homeomorphUnitSphereProd (EuclideanSpace ℝ ι)).measurable,
    gaussian_polar_normalized,Measure.map_fst_prod]
  simp only [measure_univ,one_smul]

end GaussianPolar
end ResidualProcesses
