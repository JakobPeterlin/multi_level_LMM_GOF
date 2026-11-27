import ResidualProcesses.GeneralConditionalMarks

/-! Observable spherical kernels expressed using fresh ambient Gaussian
draws, exactly as in the manuscript's simulation formulas. -/

open MeasureTheory ProbabilityTheory Matrix

namespace ResidualProcesses
namespace SphericalDiagnosticDraw

open ProjectedLikelihood PredictionMatrices LikelihoodSummaries GaussianSubspaces
  ProjectedConditional GeneralConditionalMarks GaussianPolar GaussianConditioning
  ConditionalParameterMaps RandomLMMKernels

variable {ι κ p a : Type*} [Fintype ι] [Fintype κ] [Fintype p] [Fintype a]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]

theorem coordinate_projection_norm (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (ξ : ι → ℝ) :
    ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖=‖coordinates Z X ξ‖ := by
  have he : noiseProjection Z X *ᵥ ξ=noiseBasis Z X *ᵥ (coordinates Z X ξ).ofLp := by
    rw [← noise_basis_spans,← Matrix.mulVec_mulVec]
    rfl
  have hh : ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖^2=‖coordinates Z X ξ‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change sqNorm (noiseProjection Z X *ᵥ ξ)=_
    rw [he,basis_energy,EuclideanSpace.real_norm_sq_eq]
    rfl
  nlinarith [norm_nonneg (WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)),norm_nonneg (coordinates Z X ξ)]

noncomputable def directionDraw (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    [Nonempty (Fin (noiseDimension Z X))] (ξ : ι → ℝ) :=
  (radiusDirection (nonzeroVersion (coordinates Z X ξ))).2

theorem direction_draw_measurable (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    [Nonempty (Fin (noiseDimension Z X))] : Measurable (directionDraw Z X) :=
  radius_direction_measurable.snd.comp (nonzero_version_measurable.comp (coordinates_measurable Z X))

theorem direction_draw_law (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    [Nonempty (Fin (noiseDimension Z X))] :
    (standardNormalLaw ι).map (directionDraw Z X)=surfaceProbability (ι := Fin (noiseDimension Z X)) := by
  have hc := (coordinates_law Z X id measurable_id HasLaw.id).map_eq
  change (standardNormalLaw ι).map (coordinates Z X)=
    stdGaussian (EuclideanSpace ℝ (Fin (noiseDimension Z X))) at hc
  have hm : Measurable (fun z : EuclideanSpace ℝ (Fin (noiseDimension Z X)) ↦
      (radiusDirection (nonzeroVersion z)).2) := radius_direction_measurable.snd.comp nonzero_version_measurable
  change Measure.map ((fun z ↦ (radiusDirection (nonzeroVersion z)).2) ∘ coordinates Z X) _=_
  rw [← Measure.map_map hm (coordinates_measurable Z X),hc]
  change Measure.map ((fun z ↦ (radiusDirection z).2) ∘ nonzeroVersion) _=_
  rw [← Measure.map_map radius_direction_measurable.snd nonzero_version_measurable,
    nonzero_version_law]
  exact gaussian_direction_uniform

theorem coordinate_nonzero_ae (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    [Nonempty (Fin (noiseDimension Z X))] :
    ∀ᵐ ξ ∂standardNormalLaw ι, coordinates Z X ξ ≠ 0 := by
  have h := coordinates_law Z X id measurable_id HasLaw.id
  have hn : NullSingletonClass (stdGaussian (EuclideanSpace ℝ (Fin (noiseDimension Z X)))) := by
    rw [stdGaussian_withDensity]
    infer_instance
  apply (h.ae_iff (p := fun z ↦ z ≠ 0) (by fun_prop)).mpr
  exact mem_ae_iff.mpr (by simpa using hn.measure_singleton 0)

/-- Gaussian normalization gives the same common mark as the explicit
uniform-sphere kernel, outside a proved null event. -/
theorem spherical_mark_gaussian_identity (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    [Nonempty (Fin (noiseDimension Z X))]
    (scale : ((ι → ℝ) × ℝ) → ℝ) (q : (ι → ℝ) × ℝ)
    (ξ : ι → ℝ) (hz : coordinates Z X ξ ≠ 0) :
    sphericalMarks Z X scale (q,directionDraw Z X ξ)=
      (Real.sqrt q.2/(scale q*‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖)) •
        (noiseProjection Z X *ᵥ ξ) := by
  have hn : nonzeroVersion (coordinates Z X ξ)=
      (⟨coordinates Z X ξ,by simpa using hz⟩ : ({0}ᶜ : Set
        (EuclideanSpace ℝ (Fin (noiseDimension Z X))))) :=
    nonzero_version_coe ⟨coordinates Z X ξ,by simpa using hz⟩
  have hd : (directionDraw Z X ξ).1=‖coordinates Z X ξ‖⁻¹ • coordinates Z X ξ := by
    dsimp only [directionDraw,radiusDirection]
    rw [hn,homeomorphUnitSphereProd_apply_fst_coe]
  have he : noiseBasis Z X *ᵥ (coordinates Z X ξ).ofLp=noiseProjection Z X *ᵥ ξ := by
    rw [← noise_basis_spans,← Matrix.mulVec_mulVec]
    rfl
  rw [sphericalMarks,hd,WithLp.ofLp_smul,Matrix.mulVec_smul,smul_smul,he,coordinate_projection_norm]
  congr 1
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

/-- Exact ambient-Gaussian implementation of the observable primary mark
kernel, with its zero-denominator event proved null. -/
theorem mark_kernel_gaussian (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    [Nonempty (Fin (noiseDimension Z X))]
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale) (q : (ι → ℝ) × ℝ) :
    markKernel Z X scale hs q=(standardNormalLaw ι).map
      (fun ξ ↦ (Real.sqrt q.2/(scale q*‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖)) •
        (noiseProjection Z X *ᵥ ξ)) := by
  have ht : Measurable (fun θ ↦ sphericalMarks Z X scale (q,θ)) :=
    (spherical_marks_measurable Z X scale hs).comp (measurable_const.prodMk measurable_id)
  rw [markKernel,parameter_map_apply,Kernel.const_apply,← direction_draw_law Z X,
    Measure.map_map ht (direction_draw_measurable Z X)]
  apply Measure.map_congr
  filter_upwards [coordinate_nonzero_ae Z X] with ξ hξ
  exact spherical_mark_gaussian_identity Z X scale q ξ hξ

/-- Formula (CR) for all fitted primary diagnostics simultaneously. -/
theorem diagnostic_kernel_gaussian (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    [Nonempty (Fin (noiseDimension Z X))]
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (A : ((ι → ℝ) × ℝ) → a → Matrix ι ι ℝ) (hA : Measurable A)
    (q : (ι → ℝ) × ℝ) :
    diagnosticKernel Z X scale hs A hA q=(standardNormalLaw ι).map
      (fun ξ ↦ fun j ↦ (scale q)⁻¹ • (A q j *ᵥ q.1)+
        (Real.sqrt q.2/(scale q*‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖)) •
          (noiseProjection Z X *ᵥ ξ)) := by
  haveI : IsMarkovKernel (markKernel Z X scale hs) := by
    unfold markKernel
    infer_instance
  have hm : Measurable (fun z : ι → ℝ ↦ offsetTransform scale A (q,z)) :=
    (offset_transform_measurable scale hs A hA).comp (measurable_const.prodMk measurable_id)
  have ht : Measurable (fun ξ : ι → ℝ ↦
      (Real.sqrt q.2/(scale q*‖WithLp.toLp 2 (noiseProjection Z X *ᵥ ξ)‖)) •
        (noiseProjection Z X *ᵥ ξ)) := by fun_prop
  rw [diagnosticKernel,parameter_map_apply,mark_kernel_gaussian,Measure.map_map hm ht]
  rfl

end SphericalDiagnosticDraw
end ResidualProcesses
