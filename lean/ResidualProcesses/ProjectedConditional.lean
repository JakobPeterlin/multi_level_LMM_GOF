import ResidualProcesses.GaussianSubspaces

/-! Actual conditional primary projected marks under an arbitrary mixed-model
sample with Gaussian observation errors. The conditioning variables and fitted
scale are the observed likelihood summaries, and the kernel contains no unknown
sampling parameters. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

namespace ResidualProcesses
namespace ProjectedConditional

open ProjectedLikelihood PredictionMatrices LikelihoodSummaries GaussianSubspaces
  GaussianPolar GaussianConditioning ConditionalParameterMaps

variable {ι κ p : Type*} [Fintype ι] [Fintype κ] [Fintype p]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]

theorem basis_energy (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (z : Fin (noiseDimension Z X) → ℝ) :
    sqNorm (noiseBasis Z X *ᵥ z)=sqNorm z := by
  rw [sqNorm_eq_dot,← dotProduct_transpose_mulVec,Matrix.mulVec_mulVec,
    noise_basis_orthonormal,Matrix.one_mulVec,sqNorm_eq_dot]

theorem observed_energy (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (β : p → ℝ) (σ : ℝ) (b : κ → ℝ) (ε : ι → ℝ) :
    (summary Z X (X *ᵥ β+Z *ᵥ b+σ • ε)).2=σ^2*‖coordinates Z X ε‖^2 := by
  change sqNorm (noiseProjection Z X *ᵥ (X *ᵥ β+Z *ᵥ b+σ • ε))=_
  rw [mixed_model_noise_reconstruction,sqNorm_smul,basis_energy,
    EuclideanSpace.real_norm_sq_eq]
  rfl

noncomputable def sphericalMarks (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (scale : ((ι → ℝ) × ℝ) → ℝ)
    (v : ((ι → ℝ) × ℝ) × Metric.sphere
      (0 : EuclideanSpace ℝ (Fin (noiseDimension Z X))) 1) : ι → ℝ :=
  (Real.sqrt v.1.2/scale v.1) • (noiseBasis Z X *ᵥ v.2.1.ofLp)

theorem spherical_marks_measurable (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale) :
    Measurable (sphericalMarks Z X scale) := by
  unfold sphericalMarks
  fun_prop

noncomputable def markKernel (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale) :=
  parameterMap (Kernel.const ((ι → ℝ) × ℝ)
    (surfaceProbability (ι := Fin (noiseDimension Z X))))
    (sphericalMarks Z X scale) (spherical_marks_measurable Z X scale hs)

/-- At every nonzero coordinate vector the polar construction reconstructs
the actual fitted projected marks, including the observed residual energy. -/
theorem marks_reconstruction (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    [Nonempty (Fin (noiseDimension Z X))]
    (β : p → ℝ) (σ : ℝ) (hσ : 0 ≤ σ) (b : κ → ℝ) (ε : ι → ℝ)
    (hz : coordinates Z X ε ≠ 0) (scale : ((ι → ℝ) × ℝ) → ℝ) :
    let y := X *ᵥ β+Z *ᵥ b+σ • ε
    let q := radiusDirection (nonzeroVersion (coordinates Z X ε))
    (summary Z X y, (scale (summary Z X y))⁻¹ • (noiseProjection Z X *ᵥ y)) =
      ((meanProjection Z X *ᵥ y,σ^2*q.1.1^2),
        sphericalMarks Z X scale ((meanProjection Z X *ᵥ y,σ^2*q.1.1^2),q.2)) := by
  intro y q
  have hn : nonzeroVersion (coordinates Z X ε)=
      (⟨coordinates Z X ε,by simpa using hz⟩ : ({0}ᶜ : Set
        (EuclideanSpace ℝ (Fin (noiseDimension Z X))))) :=
    nonzero_version_coe (ι := Fin (noiseDimension Z X))
      ⟨coordinates Z X ε,by simpa using hz⟩
  have hr : q.1.1=‖coordinates Z X ε‖ := by
    dsimp only [q,radiusDirection]
    rw [hn,homeomorphUnitSphereProd_apply_snd_coe]
  have hd : q.2.1=‖coordinates Z X ε‖⁻¹ • coordinates Z X ε := by
    dsimp only [q,radiusDirection]
    rw [hn,homeomorphUnitSphereProd_apply_fst_coe]
  have he : summary Z X y=(meanProjection Z X *ᵥ y,σ^2*q.1.1^2) := by
    apply Prod.ext
    · rfl
    · rw [hr]
      exact observed_energy Z X β σ b ε
  apply Prod.ext
  · exact he
  rw [← he,sphericalMarks,hd,WithLp.ofLp_smul,Matrix.mulVec_smul,smul_smul]
  change _=(Real.sqrt (summary Z X y).2/scale (summary Z X y)*
    ‖coordinates Z X ε‖⁻¹) • (noiseBasis Z X *ᵥ (coordinates Z X ε).ofLp)
  rw [observed_energy Z X β σ b ε,← mul_pow,Real.sqrt_sq
    (mul_nonneg hσ (norm_nonneg _)),mixed_model_noise_reconstruction,smul_smul]
  congr 1
  have hnorm : ‖coordinates Z X ε‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Complete conditional primary-mark assembly from the original sampling
law, arbitrary independent random effects and an observed-summary fit rule.
It does not assume any spherical or conditional representation. -/
theorem actual_projected_conditional_kernel
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hR : 0 < noiseDimension Z X)
    (β : p → ℝ) (σ : ℝ) (hσ : 0 ≤ σ) (b : Ω → κ → ℝ) (ε : Ω → ι → ℝ)
    (hmb : Measurable b) (hmε : Measurable ε)
    (hε : HasLaw ε (RandomLMMKernels.standardNormalLaw ι) P) (hbε : IndepFun b ε P)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale) :
    let y := fun ω ↦ X *ᵥ β+Z *ᵥ b ω+σ • ε ω
    (P.map (fun ω ↦ (summary Z X (y ω),
      (scale (summary Z X (y ω)))⁻¹ • (noiseProjection Z X *ᵥ y ω)))).IsCondKernel
      (markKernel Z X scale hs) := by
  intro y
  letI : Nonempty (Fin (noiseDimension Z X)) := ⟨⟨0,hR⟩⟩
  let U := fun ω ↦ meanProjection Z X *ᵥ y ω
  let G := fun ω ↦ coordinates Z X (ε ω)
  have hU : Measurable U := by dsimp [U,y]; fun_prop
  have hG : Measurable G := (coordinates_measurable Z X).comp hmε
  have hl := coordinates_law Z X ε hmε hε
  have hi := mixed_model_coordinates_independent Z X β σ b ε hmb hmε hε hbε
  have hk := original_coarsened_conditional P U G hU hG hl hi
    (fun v : (ι → ℝ) × Set.Ioi (0 : ℝ) ↦ (v.1,σ^2*v.2.1^2))
    (by fun_prop) (sphericalMarks Z X scale) (spherical_marks_measurable Z X scale hs)
  have hn : NullSingletonClass (stdGaussian (EuclideanSpace ℝ (Fin (noiseDimension Z X)))) := by
    rw [stdGaussian_withDensity]
    infer_instance
  have hz : ∀ᵐ ω ∂P, G ω ≠ 0 := by
    apply (hl.ae_iff (p := fun z ↦ z ≠ 0) (by fun_prop)).mpr
    apply mem_ae_iff.mpr
    simpa using hn.measure_singleton 0
  have he : (fun ω ↦ (summary Z X (y ω),
      (scale (summary Z X (y ω)))⁻¹ • (noiseProjection Z X *ᵥ y ω))) =ᵐ[P]
      (fun ω ↦
        ((U ω,σ^2*(radiusDirection (nonzeroVersion (G ω))).1.1^2),
         sphericalMarks Z X scale
          ((U ω,σ^2*(radiusDirection (nonzeroVersion (G ω))).1.1^2),
            (radiusDirection (nonzeroVersion (G ω))).2))) := by
    filter_upwards [hz] with ω hω
    exact marks_reconstruction Z X β σ hσ (b ω) (ε ω) hω scale
  rw [Measure.map_congr he]
  exact hk

end ProjectedConditional
end ResidualProcesses
