import ResidualProcesses.ProjectedScaleKernel
import ResidualProcesses.SecondaryDiagnosticLaw

/-! Actual joint statistic kernels for a single fitted F/O diagnostic,
with a shared mark vector across all smoothing scales. -/

open MeasureTheory ProbabilityTheory Matrix

namespace ResidualProcesses
namespace GeneralScaleKernel

set_option maxHeartbeats 400000

open ProjectedLikelihood LikelihoodSummaries GaussianSubspaces ProjectedConditional
  ConditionalParameterMaps RandomLMMKernels ProjectedStatisticKernel
  ProjectedRadialProcess FiniteGridStatistics DiagnosticDecomposition

variable {J : Type*} [Fintype J]

noncomputable def offset {n : ℕ}
    (t : ((Fin n → ℝ) × ℝ) → ℝ)
    (A : ((Fin n → ℝ) × ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (v : (Fin n → ℝ) × ℝ) := (Real.sqrt (t v))⁻¹ • (A v *ᵥ v.1)

theorem offset_measurable {n : ℕ}
    (t : ((Fin n → ℝ) × ℝ) → ℝ) (ht : Measurable t)
    (A : ((Fin n → ℝ) × ℝ) → Matrix (Fin n) (Fin n) ℝ) (hA : Measurable A) :
    Measurable (offset t A) := by
  exact (Real.continuous_sqrt.measurable.comp ht).inv.smul
    (MatrixMeasurability.measurable_mulVec _ _ hA measurable_fst)

theorem primary_transform_measurable {n : ℕ} (useCvM : Bool)
    (t : ((Fin n → ℝ) × ℝ) → ℝ) (ht : Measurable t)
    (A : ((Fin n → ℝ) × ℝ) → Matrix (Fin n) (Fin n) ℝ) (hA : Measurable A)
    (w : ((Fin n → ℝ) × ℝ) → J → Fin n → Fin n → ℝ) (hw : Measurable w) :
    Measurable (fun v : ((Fin n → ℝ) × ℝ) × (Fin n → ℝ) ↦
      fun j ↦ statistic useCvM (w v.1 j) (offset t A v.1+v.2)) := by
  have hm : Measurable (fun v : ((Fin n → ℝ) × ℝ) × (Fin n → ℝ) ↦ offset t A v.1+v.2) :=
    ((offset_measurable t ht A hA).comp measurable_fst).add measurable_snd
  apply Measurable.of_eval
  intro j
  have hf : Measurable (fun v : ((Fin n → ℝ) × ℝ) × (Fin n → ℝ) ↦
      fun l ↦ (Real.sqrt (n : ℝ))⁻¹*(w v.1 j l ⬝ᵥ (offset t A v.1+v.2))) := by
    apply Measurable.of_eval
    intro l
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro i hi
    exact (((measurable_pi_apply i).comp ((measurable_pi_apply l).comp
      ((measurable_pi_apply j).comp (hw.comp measurable_fst)))).mul ((measurable_pi_apply i).comp hm))
  cases useCvM
  · exact hf.norm
  · exact Real.continuous_sqrt.measurable.comp
      ((Finset.measurable_sum _ (fun l _ ↦ ((measurable_pi_apply l).comp hf).pow_const 2)).div_const _)

noncomputable def primaryKernel {n q p : ℕ} (useCvM : Bool)
    (Z : Matrix (Fin n) (Fin q) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (t : ((Fin n → ℝ) × ℝ) → ℝ) (ht : Measurable t)
    (A : ((Fin n → ℝ) × ℝ) → Matrix (Fin n) (Fin n) ℝ) (hA : Measurable A)
    (w : ((Fin n → ℝ) × ℝ) → J → Fin n → Fin n → ℝ) (hw : Measurable w) :=
  parameterMap (markKernel Z X (fun v ↦ Real.sqrt (t v)) (Real.continuous_sqrt.measurable.comp ht))
    (fun v ↦ fun j ↦ statistic useCvM (w v.1 j) (offset t A v.1+v.2))
    (primary_transform_measurable useCvM t ht A hA w hw)

instance primaryKernel_markov {n q p : ℕ} (useCvM : Bool)
    (Z : Matrix (Fin n) (Fin q) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    [Nonempty (Fin (noiseDimension Z X))]
    (t : ((Fin n → ℝ) × ℝ) → ℝ) (ht : Measurable t)
    (A : ((Fin n → ℝ) × ℝ) → Matrix (Fin n) (Fin n) ℝ) (hA : Measurable A)
    (w : ((Fin n → ℝ) × ℝ) → J → Fin n → Fin n → ℝ) (hw : Measurable w) :
    IsMarkovKernel (primaryKernel useCvM Z X t ht A hA w hw) := by
  unfold primaryKernel markKernel
  infer_instance

/-- The original diagnostic's joint scale law is proved on the actual
sampling space, with its fitted offset retained. -/
theorem actual_primary_kernel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n q p : ℕ} (useCvM : Bool)
    (Z : Matrix (Fin n) (Fin q) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (hR : 0 < noiseDimension Z X) (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 ≤ σ)
    (b : Ω → Fin q → ℝ) (ε : Ω → Fin n → ℝ)
    (hmb : Measurable b) (hmε : Measurable ε)
    (hε : HasLaw ε (standardNormalLaw (Fin n)) P) (hbε : IndepFun b ε P)
    (t : ((Fin n → ℝ) × ℝ) → ℝ) (ht : Measurable t)
    (A : ((Fin n → ℝ) × ℝ) → Matrix (Fin n) (Fin n) ℝ) (hA : Measurable A)
    (hAR : ∀ v, A v*noiseProjection Z X=noiseProjection Z X)
    (w : ((Fin n → ℝ) × ℝ) → J → Fin n → Fin n → ℝ) (hw : Measurable w) :
    let y := fun ω ↦ X *ᵥ β+Z *ᵥ b ω+σ • ε ω
    (P.map (fun ω ↦ (summary Z X (y ω),fun j ↦ statistic useCvM (w (summary Z X (y ω)) j)
      ((Real.sqrt (t (summary Z X (y ω))))⁻¹ • (A (summary Z X (y ω)) *ᵥ y ω))))).IsCondKernel
      (primaryKernel useCvM Z X t ht A hA w hw) := by
  intro y
  letI : Nonempty (Fin (noiseDimension Z X)) := ⟨⟨0,hR⟩⟩
  let scale := fun v ↦ Real.sqrt (t v)
  have hs : Measurable scale := Real.continuous_sqrt.measurable.comp ht
  let U := fun ω ↦ (summary Z X (y ω),(scale (summary Z X (y ω)))⁻¹ • (noiseProjection Z X *ᵥ y ω))
  have hy : Measurable y := by dsimp [y]; fun_prop
  have hQ : Measurable (fun ω ↦ summary Z X (y ω)) := (summary_measurable Z X).comp hy
  have hU : Measurable U := hQ.prodMk ((hs.comp hQ).inv.smul
    (MatrixMeasurability.measurable_mulVec _ _ measurable_const hy))
  haveI : IsProbabilityMeasure (P.map U) := ⟨by rw [Measure.map_apply hU MeasurableSet.univ]; simp⟩
  haveI : IsMarkovKernel (markKernel Z X scale hs) := by unfold markKernel; infer_instance
  have hk := actual_projected_conditional_kernel P Z X hR β σ hσ b ε hmb hmε hε hbε scale hs
  have hh := GeneralConditionalMarks.conditional_parameter_transform (P.map U) (markKernel Z X scale hs) hk
    (fun v ↦ fun j ↦ statistic useCvM (w v.1 j) (offset t A v.1+v.2))
    (primary_transform_measurable useCvM t ht A hA w hw)
  rw [Measure.map_map (measurable_fst.prodMk (primary_transform_measurable useCvM t ht A hA w hw)) hU] at hh
  convert hh using 1
  congr 1
  funext ω
  apply Prod.ext
  · rfl
  · funext j
    change statistic useCvM (w (summary Z X (y ω)) j) _ = statistic useCvM (w (summary Z X (y ω)) j) _
    apply congrArg (statistic useCvM (w (summary Z X (y ω)) j))
    exact primary_decomposition Z X (A (summary Z X (y ω))) (hAR _) (scale (summary Z X (y ω))) (y ω)
  rfl

noncomputable def radialStatistic {n q p : ℕ} (useCvM : Bool)
    (Z : Matrix (Fin n) (Fin q) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (t : ((Fin n → ℝ) × ℝ) → ℝ)
    (A : ((Fin n → ℝ) × ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (w : ((Fin n → ℝ) × ℝ) → J → Fin n → Fin n → ℝ)
    (y z : Fin n → ℝ) : J → ℝ :=
  fun j ↦ gridStatistic useCvM ((fun l ↦ (Real.sqrt (n : ℝ))⁻¹*
    (w (summary Z X y) j l ⬝ᵥ offset t A (summary Z X y)))+
      radialDraw Z X (w (summary Z X y) j) y (t (summary Z X y)) z)

/-- A single radial Gaussian draw implements the original joint primary
statistic, including all fitted offsets and cross-scale dependence. -/
theorem primary_kernel_radial {n q p : ℕ} (hn : 0 < n) (useCvM : Bool)
    (Z : Matrix (Fin n) (Fin q) ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (hR : 0 < noiseDimension Z X)
    (t : ((Fin n → ℝ) × ℝ) → ℝ) (ht : Measurable t)
    (A : ((Fin n → ℝ) × ℝ) → Matrix (Fin n) (Fin n) ℝ) (hA : Measurable A)
    (w : ((Fin n → ℝ) × ℝ) → J → Fin n → Fin n → ℝ) (hw : Measurable w)
    (y : Fin n → ℝ) :
    primaryKernel useCvM Z X t ht A hA w hw (summary Z X y)=
      (standardNormalLaw (Fin n)).map (radialStatistic useCvM Z X t A w y) := by
  letI : Nonempty (Fin (noiseDimension Z X)) := ⟨⟨0,hR⟩⟩
  haveI : IsMarkovKernel (markKernel Z X (fun v ↦ Real.sqrt (t v)) (Real.continuous_sqrt.measurable.comp ht)) := by
    unfold markKernel
    infer_instance
  have hm : Measurable (fun z ↦ fun j ↦ statistic useCvM (w (summary Z X y) j) (offset t A (summary Z X y)+z)) :=
    Measurable.of_eval (fun j ↦ (fixed_statistic_measurable useCvM (w (summary Z X y) j)).comp
      (measurable_const.add measurable_id))
  have hdraw : Measurable (fun z : Fin n → ℝ ↦
      (Real.sqrt (summary Z X y).2/(Real.sqrt (t (summary Z X y))*
        ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ z)‖)) • (noiseProjection Z X *ᵥ z)) := by fun_prop
  rw [primaryKernel,parameter_map_apply,SphericalDiagnosticDraw.mark_kernel_gaussian,Measure.map_map hm hdraw]
  congr 1
  funext z j
  simp only [Function.comp_apply,radialStatistic]
  rw [radial_draw_formula hn,projected_statistic_identity]
  congr 1
  funext l
  have hnorm : ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ z)‖=
      Real.sqrt (PredictionMatrices.sqNorm (noiseProjection Z X *ᵥ z)) := by
    rw [PredictionMatrices.sqNorm,← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (noiseProjection Z X *ᵥ z)),Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm]
  simp only [Pi.add_apply,dotProduct_add,mul_add]
  rfl

theorem reference_transform_measurable {H : Type*} [MeasurableSpace H] {n : ℕ} (useCvM : Bool)
    (D : H → Matrix (Fin n) (Fin n) ℝ) (hD : Measurable D)
    (w : H → J → Fin n → Fin n → ℝ) (hw : Measurable w) :
    Measurable (fun v : H × (Fin n → ℝ) ↦ fun j ↦ statistic useCvM (w v.1 j) (D v.1 *ᵥ v.2)) := by
  have hm : Measurable (fun v : H × (Fin n → ℝ) ↦ D v.1 *ᵥ v.2) :=
    MatrixMeasurability.measurable_mulVec _ _ (hD.comp measurable_fst) measurable_snd
  apply Measurable.of_eval
  intro j
  have hf : Measurable (fun v : H × (Fin n → ℝ) ↦
      fun l ↦ (Real.sqrt (n : ℝ))⁻¹*(w v.1 j l ⬝ᵥ (D v.1 *ᵥ v.2))) := by
    apply Measurable.of_eval
    intro l
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro i hi
    exact (((measurable_pi_apply i).comp ((measurable_pi_apply l).comp
      ((measurable_pi_apply j).comp (hw.comp measurable_fst)))).mul ((measurable_pi_apply i).comp hm))
  cases useCvM
  · exact hf.norm
  · exact Real.continuous_sqrt.measurable.comp
      ((Finset.measurable_sum _ (fun l _ ↦ ((measurable_pi_apply l).comp hf).pow_const 2)).div_const _)

noncomputable def referenceKernel {H : Type*} [MeasurableSpace H] {n : ℕ} (useCvM : Bool)
    (D : H → Matrix (Fin n) (Fin n) ℝ) (hD : Measurable D)
    (w : H → J → Fin n → Fin n → ℝ) (hw : Measurable w) :=
  parameterMap (Kernel.const H (standardNormalLaw (Fin n)))
    (fun v ↦ fun j ↦ statistic useCvM (w v.1 j) (D v.1 *ᵥ v.2))
    (reference_transform_measurable useCvM D hD w hw)

instance referenceKernel_markov {H : Type*} [MeasurableSpace H] {n : ℕ} (useCvM : Bool)
    (D : H → Matrix (Fin n) (Fin n) ℝ) (hD : Measurable D)
    (w : H → J → Fin n → Fin n → ℝ) (hw : Measurable w) :
    IsMarkovKernel (referenceKernel useCvM D hD w hw) := by
  unfold referenceKernel
  infer_instance

theorem reference_kernel_apply {H : Type*} [MeasurableSpace H] {n : ℕ} (useCvM : Bool)
    (D : H → Matrix (Fin n) (Fin n) ℝ) (hD : Measurable D)
    (w : H → J → Fin n → Fin n → ℝ) (hw : Measurable w) (v : H) :
    referenceKernel useCvM D hD w hw v=(standardNormalLaw (Fin n)).map
      (fun z ↦ fun j ↦ statistic useCvM (w v j) (D v *ᵥ z)) := by
  rw [referenceKernel,parameter_map_apply,Kernel.const_apply]

end GeneralScaleKernel
end ResidualProcesses
