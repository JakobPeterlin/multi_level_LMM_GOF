import ResidualProcesses.RandomLMMWhitening
import ResidualProcesses.ConditionalParameterMaps

/-! A measurable projected-normal mark kernel for random designs, and
its disintegration of the original joint design/ordering/residual law. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped Real

namespace ResidualProcesses
namespace RandomLMMKernels

open GeneralProjection ProjectionMeasurability MatrixMeasurability ConditionalParameterMaps
open RandomLMMOracle LMMOracle LMMConditionalLaw GaussianMatrixTransforms

noncomputable def standardNormalLaw (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ ↦ gaussianReal 0 1)

instance standardNormalLaw_probability (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (standardNormalLaw ι) := by unfold standardNormalLaw; infer_instance

theorem standard_normal_independent (ι : Type*) [Fintype ι] :
    iIndepFun (fun i (z : ι → ℝ) ↦ z i) (standardNormalLaw ι) :=
  iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)

theorem standard_normal_coordinate_law {ι : Type*} [Fintype ι] (i : ι) :
    HasLaw (fun z : ι → ℝ ↦ z i) (gaussianReal 0 1) (standardNormalLaw ι) :=
  (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).hasLaw

variable {E Ω ι κ : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem projected_coordinates_measurable (G : E → Matrix ι κ ℝ) (hG : Measurable G) :
    Measurable (fun p : E × (ι → ℝ) ↦ residualMatrix (G p.1) *ᵥ p.2) :=
  measurable_mulVec _ _ (residual_matrix_measurable.comp (hG.comp measurable_fst)) measurable_snd

noncomputable def normalMarkKernel (G : E → Matrix ι κ ℝ) (hG : Measurable G) : Kernel E (ι → ℝ) :=
  parameterMap (Kernel.const E (standardNormalLaw ι))
    (fun p ↦ residualMatrix (G p.1) *ᵥ p.2) (projected_coordinates_measurable G hG)

instance normalMarkKernel_markov (G : E → Matrix ι κ ℝ) (hG : Measurable G) :
    IsMarkovKernel (normalMarkKernel G hG) := by unfold normalMarkKernel; infer_instance

theorem normal_mark_kernel_apply (G : E → Matrix ι κ ℝ) (hG : Measurable G) (e : E) :
    normalMarkKernel G hG e = (standardNormalLaw ι).map (fun z ↦ residualMatrix (G e) *ᵥ z) := by
  rw [normalMarkKernel,parameter_map_apply,Kernel.const_apply]

theorem normal_mark_kernel_gaussian (G : E → Matrix ι κ ℝ) (hG : Measurable G) (e : E) :
    HasGaussianLaw id (normalMarkKernel G hG e) := by
  rw [normal_mark_kernel_apply]
  have hg := matrix_gaussian (fun z : ι → ℝ ↦ z)
    (iIndepFun.hasGaussianLaw (fun i ↦ (standard_normal_coordinate_law i).hasGaussianLaw)
      (standard_normal_independent ι)) (residualMatrix (G e))
  have := hg.isGaussian_map
  have hi : HasLaw id ((standardNormalLaw ι).map (fun z ↦ residualMatrix (G e) *ᵥ z))
      ((standardNormalLaw ι).map (fun z ↦ residualMatrix (G e) *ᵥ z)) := HasLaw.id
  exact hi.hasGaussianLaw

/-- The derived kernel disintegrates the original mark vector given
both the random design and the actual BLUP ordering. No constant-rank,
conditional independence, or conditional representation assumption is used. -/
theorem original_random_conditional_kernel
    (ν : Measure E) [IsProbabilityMeasure ν] (η : Kernel E Ω) [IsMarkovKernel η]
    (G : E → Matrix ι κ ℝ) (Λ ΛS : E → Matrix κ κ ℝ)
    (σ : E → ℝ) (μ : E → ι → ℝ) (R : E × Ω → ι → ℝ)
    (hG : Measurable G) (hΛ : Measurable Λ) (hΛS : Measurable ΛS)
    (hσ : Measurable σ) (hμ : Measurable μ) (hmR : Measurable R)
    (hmodel : ∀ᵐ e ∂ν, (Λ e).PosSemidef ∧ (ΛS e).transpose = ΛS e ∧ σ e ≠ 0 ∧
      HasGaussianLaw (fun ω ↦ R (e,ω)) (η e) ∧
      (∀ i, (∫ ω, R (e,ω) i ∂η e) = 0) ∧
      covarianceMatrix (fun ω ↦ R (e,ω)) (η e) = (σ e)^2 • relativeCovariance (G e) (Λ e)) :
    ((ν ⊗ₘ η).map (fun p ↦ ((p.1,ordering G Λ ΛS μ R p),marks G σ R p))).IsCondKernel
      ((normalMarkKernel G hG).prodMkRight (ι → ℝ)) := by
  have hu := ordering_measurable G Λ ΛS μ R hG hΛ hΛS hμ hmR
  have hz := marks_measurable G σ R hG hσ hmR
  let K := parameterMap η (ordering G Λ ΛS μ R) hu
  apply transformed_disintegration ν η _ _ hu hz K (normalMarkKernel G hG)
  filter_upwards [hmodel] with e he
  obtain ⟨hΛe,hΛSe,hσe,hRe,hmeane,hcove⟩ := he
  rw [parameter_map_apply,Kernel.prod_apply,normal_mark_kernel_apply]
  change (η e).map (fun ω ↦ (ordering G Λ ΛS μ R (e,ω),marks G σ R (e,ω))) =
    (parameterMap η (ordering G Λ ΛS μ R) hu e).prod _
  rw [parameter_map_apply]
  exact (oracle_joint_law (fun ω ↦ R (e,ω))
    (hmR.comp (measurable_const.prodMk measurable_id)) hRe hmeane
    (G e) (Λ e) (ΛS e) hΛe hΛSe (σ e) hσe (μ e) hcove
    (fun i (z : ι → ℝ) ↦ z i) (fun i ↦ measurable_pi_apply i)
    (standard_normal_independent ι) standard_normal_coordinate_law).map_eq

omit [DecidableEq κ] in
/-- The actual whitened residual is independent of the random design:
its conditional vector law is the same standard-normal law for almost
every design, even though the whitening matrix depends on the design. -/
theorem original_whitened_design_joint_law
    (ν : Measure E) [IsProbabilityMeasure ν] (η : Kernel E Ω) [IsMarkovKernel η]
    (G : E → Matrix ι κ ℝ) (Λ : E → Matrix κ κ ℝ)
    (σ : E → ℝ) (R : E × Ω → ι → ℝ)
    (hG : Measurable G) (hΛ : Measurable Λ) (hσ : Measurable σ) (hmR : Measurable R)
    (hmodel : ∀ᵐ e ∂ν, (Λ e).PosSemidef ∧ σ e ≠ 0 ∧
      HasGaussianLaw (fun ω ↦ R (e,ω)) (η e) ∧
      (∀ i, (∫ ω, R (e,ω) i ∂η e) = 0) ∧
      covarianceMatrix (fun ω ↦ R (e,ω)) (η e) = (σ e)^2 • relativeCovariance (G e) (Λ e)) :
    (ν ⊗ₘ η).map (fun p ↦ (p.1,RandomLMMWhitening.whitenedMarks G Λ σ R p)) =
      ν.prod (standardNormalLaw ι) := by
  let Z := RandomLMMWhitening.whitenedMarks G Λ σ R
  have hmZ := RandomLMMWhitening.whitened_marks_measurable G Λ σ R hG hΛ hσ hmR
  have heq : parameterMap η Z hmZ =ᵐ[ν] Kernel.const E (standardNormalLaw ι) := by
    filter_upwards [hmodel] with e he
    obtain ⟨hΛe,hσe,hRe,hmeane,hcove⟩ := he
    rw [parameter_map_apply,Kernel.const_apply]
    have hh := LMMWhitening.whitened_standard_normal_law (fun ω ↦ R (e,ω))
      (hmR.comp (measurable_const.prodMk measurable_id)) hRe hmeane (G e) (Λ e) hΛe
      (σ e) hσe hcove (fun i (z : ι → ℝ) ↦ z i) (fun i ↦ measurable_pi_apply i)
      (standard_normal_independent ι) standard_normal_coordinate_law
    exact hh.map_eq.trans Measure.map_id
  rw [joint_parameter_map ν η _ hmZ,Measure.compProd_congr heq,Measure.compProd_const]

end RandomLMMKernels
end ResidualProcesses
