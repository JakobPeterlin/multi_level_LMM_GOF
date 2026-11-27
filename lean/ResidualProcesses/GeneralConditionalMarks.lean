import ResidualProcesses.DiagnosticDecomposition
import ResidualProcesses.RandomLMMWhitening

/-! Conditional law of actual fitted residual diagnostics on the original
sampling space. Offsets and fitted maps may depend on all observed likelihood
summaries. A shared spherical draw preserves the joint diagnostic law. -/

open MeasureTheory ProbabilityTheory Matrix

namespace ResidualProcesses
namespace GeneralConditionalMarks

open ProjectedLikelihood LikelihoodSummaries GaussianSubspaces ProjectedConditional
  DiagnosticDecomposition ConditionalParameterMaps GaussianPolar

/-- Transform a genuine conditional law by a measurable function of both
its conditioning variables and its random value. -/
theorem conditional_parameter_transform {E A B : Type*}
    [MeasurableSpace E] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure (E × A)) [IsProbabilityMeasure μ]
    (K : Kernel E A) [IsMarkovKernel K] (h : μ.IsCondKernel K)
    (f : E × A → B) (hf : Measurable f) :
    (μ.map (fun v ↦ (v.1,f v))).IsCondKernel (parameterMap K f hf) := by
  rw [← h.disintegrate,joint_parameter_map]
  constructor
  rw [Measure.fst_compProd]

variable {ι κ p a : Type*} [Fintype ι] [Fintype κ] [Fintype p] [Fintype a]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]

noncomputable def offsetTransform
    (scale : ((ι → ℝ) × ℝ) → ℝ)
    (A : ((ι → ℝ) × ℝ) → a → Matrix ι ι ℝ)
    (v : ((ι → ℝ) × ℝ) × (ι → ℝ)) : a → ι → ℝ :=
  fun j ↦ (scale v.1)⁻¹ • (A v.1 j *ᵥ v.1.1)+v.2

theorem offset_transform_measurable
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (A : ((ι → ℝ) × ℝ) → a → Matrix ι ι ℝ) (hA : Measurable A) :
    Measurable (offsetTransform scale A) := by
  apply measurable_pi_lambda
  intro j
  unfold offsetTransform
  have hm : Measurable (fun v : ((ι → ℝ) × ℝ) × (ι → ℝ) ↦ A v.1 j *ᵥ v.1.1) :=
    MatrixMeasurability.measurable_mulVec _ _ ((measurable_pi_apply j).comp (hA.comp measurable_fst))
      measurable_fst.fst
  exact ((hs.comp measurable_fst).inv.smul hm).add measurable_snd

noncomputable def diagnosticKernel (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (A : ((ι → ℝ) × ℝ) → a → Matrix ι ι ℝ) (hA : Measurable A) :=
  parameterMap (markKernel Z X scale hs) (offsetTransform scale A)
    (offset_transform_measurable scale hs A hA)

/-- Explicit observable spherical simulation formula for the fitted
joint primary kernel. The same direction is shared across diagnostics. -/
theorem diagnostic_kernel_spherical (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    [Nonempty (Fin (noiseDimension Z X))]
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (A : ((ι → ℝ) × ℝ) → a → Matrix ι ι ℝ) (hA : Measurable A)
    (q : (ι → ℝ) × ℝ) :
    diagnosticKernel Z X scale hs A hA q=
      (surfaceProbability (ι := Fin (noiseDimension Z X))).map
        (fun θ ↦ fun j ↦ (scale q)⁻¹ • (A q j *ᵥ q.1)+
          (Real.sqrt q.2/scale q) • (noiseBasis Z X *ᵥ θ.1.ofLp)) := by
  have hm : Measurable (fun z : ι → ℝ ↦ offsetTransform scale A (q,z)) :=
    (offset_transform_measurable scale hs A hA).comp (measurable_const.prodMk measurable_id)
  have ht : Measurable (fun θ ↦ sphericalMarks Z X scale (q,θ)) :=
    (spherical_marks_measurable Z X scale hs).comp (measurable_const.prodMk measurable_id)
  unfold diagnosticKernel markKernel
  rw [parameter_map_apply,parameter_map_apply,Kernel.const_apply,Measure.map_map hm ht]
  rfl

/-- This is a kernel for actual fitted primary marks, not a statement
conditional on an assumed spherical representation. The only diagnostic
matrix condition is its preservation of the constructed pure-error space;
DiagnosticDecomposition proves it for both actual F and O matrices. -/
theorem actual_diagnostic_conditional_kernel
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hR : 0 < noiseDimension Z X)
    (β : p → ℝ) (σ : ℝ) (hσ : 0 ≤ σ) (b : Ω → κ → ℝ) (ε : Ω → ι → ℝ)
    (hmb : Measurable b) (hmε : Measurable ε)
    (hε : HasLaw ε (RandomLMMKernels.standardNormalLaw ι) P) (hbε : IndepFun b ε P)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (A : ((ι → ℝ) × ℝ) → a → Matrix ι ι ℝ) (hmA : Measurable A)
    (hA : ∀ q j, A q j*noiseProjection Z X=noiseProjection Z X) :
    let y := fun ω ↦ X *ᵥ β+Z *ᵥ b ω+σ • ε ω
    (P.map (fun ω ↦ (summary Z X (y ω),fun j ↦
      (scale (summary Z X (y ω)))⁻¹ • (A (summary Z X (y ω)) j *ᵥ y ω)))).IsCondKernel
      (diagnosticKernel Z X scale hs A hmA) := by
  intro y
  letI : Nonempty (Fin (noiseDimension Z X)) := ⟨⟨0,hR⟩⟩
  let U := fun ω ↦ (summary Z X (y ω),
    (scale (summary Z X (y ω)))⁻¹ • (noiseProjection Z X *ᵥ y ω))
  have hy : Measurable y := by dsimp [y]; fun_prop
  have hq : Measurable (fun ω ↦ summary Z X (y ω)) := (summary_measurable Z X).comp hy
  have hu : Measurable U := by
    apply hq.prodMk
    exact (hs.comp hq).inv.smul (MatrixMeasurability.measurable_mulVec _ _ measurable_const hy)
  haveI : IsProbabilityMeasure (P.map U) :=
    ⟨by rw [Measure.map_apply hu MeasurableSet.univ]; simp⟩
  haveI : IsMarkovKernel (markKernel Z X scale hs) := by
    unfold markKernel
    infer_instance
  have hk := actual_projected_conditional_kernel P Z X hR β σ hσ b ε hmb hmε hε hbε scale hs
  have ht := conditional_parameter_transform (P.map U) (markKernel Z X scale hs) hk
    (offsetTransform scale A) (offset_transform_measurable scale hs A hmA)
  rw [Measure.map_map (measurable_fst.prodMk (offset_transform_measurable scale hs A hmA)) hu] at ht
  convert ht using 1
  congr 1
  funext ω
  apply Prod.ext
  · rfl
  · funext j
    exact primary_decomposition Z X (A (summary Z X (y ω)) j) (hA _ j) _ _
  rfl


open GLSProjections LMMOracle LMMWhitening MatrixMeasurability

noncomputable def fittedDiagnostics (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (q : (ι → ℝ) × ℝ) (j : Bool) :=
  if j then diagnosticF Z X (G q) else diagnosticO Z X (G q)

theorem fitted_diagnostics_measurable (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (hG : Measurable G) :
    Measurable (fittedDiagnostics Z X G) := by
  have hv := RandomLMMOracle.relative_covariance_measurable (fun _ : (ι → ℝ) × ℝ ↦ Z)
    G measurable_const hG
  have hvi := inverse_measurable.comp hv
  have hinfo : Measurable (fun q ↦ information X (relativeCovariance Z (G q))) :=
    measurable_matrix_mul _ _ (measurable_matrix_mul _ _ measurable_const hvi) measurable_const
  have hl : Measurable (fun q ↦ estimator X (relativeCovariance Z (G q))) :=
    measurable_matrix_mul _ _ (measurable_matrix_mul _ _
      (inverse_measurable.comp hinfo) measurable_const) hvi
  have hm : Measurable (fun q ↦ residual X (relativeCovariance Z (G q))) :=
    matrix_sub_measurable _ _ measurable_const (measurable_matrix_mul _ _ measurable_const hl)
  have hw := RandomLMMWhitening.whitening_measurable (fun _ : (ι → ℝ) × ℝ ↦ Z)
    G measurable_const hG
  apply measurable_pi_lambda
  intro j
  cases j
  · exact measurable_matrix_mul _ _ measurable_const hm
  · exact measurable_matrix_mul _ _ hw hm

/-- The actual F and O primary conditional law, with both the preservation
identity and fitted-matrix measurability discharged from their formulas. -/
theorem actual_FO_conditional_kernel
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hR : 0 < noiseDimension Z X)
    (β : p → ℝ) (σ : ℝ) (hσ : 0 ≤ σ) (b : Ω → κ → ℝ) (ε : Ω → ι → ℝ)
    (hmb : Measurable b) (hmε : Measurable ε)
    (hε : HasLaw ε (RandomLMMKernels.standardNormalLaw ι) P) (hbε : IndepFun b ε P)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (hmG : Measurable G)
    (hG : ∀ q, (G q).PosSemidef) :
    let y := fun ω ↦ X *ᵥ β+Z *ᵥ b ω+σ • ε ω
    (P.map (fun ω ↦ (summary Z X (y ω),fun j ↦
      (scale (summary Z X (y ω)))⁻¹ •
        (fittedDiagnostics Z X G (summary Z X (y ω)) j *ᵥ y ω)))).IsCondKernel
      (diagnosticKernel Z X scale hs (fittedDiagnostics Z X G)
        (fitted_diagnostics_measurable Z X G hmG)) := by
  apply actual_diagnostic_conditional_kernel P Z X hR β σ hσ b ε hmb hmε hε hbε
    scale hs (fittedDiagnostics Z X G) (fitted_diagnostics_measurable Z X G hmG)
  intro q j
  obtain ⟨hF,_,hO,_⟩ := diagnostics_preserve_combined Z X (G q) (hG q)
  cases j
  · exact hO
  · exact hF

end GeneralConditionalMarks
end ResidualProcesses
