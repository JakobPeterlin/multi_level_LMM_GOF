import ResidualProcesses.DiagnosticCovariance
import ResidualProcesses.GeneralConditionalMarks

/-! Joint Gaussian secondary decomposition from independent fresh standard
normal draws. Both diagnostic coordinates use the same pure-error draw and
the same independent structured draw, preserving their full joint law. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped Real MatrixOrder

namespace ResidualProcesses
namespace SecondaryDiagnosticLaw

open RandomLMMKernels GaussianSubspaces GaussianMatrixTransforms ProjectedMoments
  DiagnosticCovariance DiagnosticDecomposition ProjectedLikelihood
  GeneralConditionalMarks ConditionalParameterMaps

variable {ι a : Type*} [Fintype ι] [DecidableEq ι] [Fintype a]

theorem orthogonal_noise_independent (R : Matrix ι ι ℝ)
    (hRt : R.transpose=R) (hRR : R*R=R) :
    IndepFun (fun z : ι → ℝ ↦ R *ᵥ z) (fun z : ι → ℝ ↦ (1-R) *ᵥ z)
      (standardNormalLaw ι) := by
  have hid : HasLaw (id : (ι → ℝ) → ι → ℝ) (standardNormalLaw ι) (standardNormalLaw ι) := HasLaw.id
  apply matrix_transforms_independent id hid.hasGaussianLaw R (1-R)
  rw [normal_vector_covariance id (hid.identDistrib HasLaw.id),Matrix.mul_one,
    Matrix.transpose_sub,Matrix.transpose_one,hRt,Matrix.mul_sub,Matrix.mul_one,hRR,sub_self]

theorem independent_subspace_replacement (R : Matrix ι ι ℝ)
    (hRt : R.transpose=R) (hRR : R*R=R) :
    (standardNormalLaw ι).map (fun z : ι → ℝ ↦ (R *ᵥ z,(1-R) *ᵥ z))=
      ((standardNormalLaw ι).prod (standardNormalLaw ι)).map
        (fun z : (ι → ℝ) × (ι → ℝ) ↦ (R *ᵥ z.1,(1-R) *ᵥ z.2)) := by
  have hf : Measurable (fun z : ι → ℝ ↦ R *ᵥ z) := by fun_prop
  have hg : Measurable (fun z : ι → ℝ ↦ (1-R) *ᵥ z) := by fun_prop
  rw [(orthogonal_noise_independent R hRt hRR).map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    Measure.map_prod_map _ _ hf hg]
  rfl

theorem extra_annihilates_noise (J R : Matrix ι ι ℝ)
    (hRR : R*R=R) (hJR : J*R=R) : (J-R)*R=0 := by
  rw [Matrix.sub_mul,hJR,hRR,sub_self]

theorem extra_uses_structured (J R : Matrix ι ι ℝ)
    (hRR : R*R=R) (hJR : J*R=R) : (J-R)*(1-R)=J-R := by
  rw [Matrix.mul_sub,Matrix.mul_one,extra_annihilates_noise J R hRR hJR,sub_zero]

/-- Actual joint Gaussian secondary law, including dependence between
diagnostics. Orthogonal independence is derived from the Gaussian law. -/
theorem joint_secondary_law (R : Matrix ι ι ℝ)
    (hRt : R.transpose=R) (hRR : R*R=R)
    (J : a → Matrix ι ι ℝ) (hJR : ∀ j, J j*R=R) :
    (standardNormalLaw ι).map (fun z : ι → ℝ ↦ fun j ↦ J j *ᵥ z)=
      ((standardNormalLaw ι).prod (standardNormalLaw ι)).map
        (fun z : (ι → ℝ) × (ι → ℝ) ↦ fun j ↦ R *ᵥ z.1+(J j-R) *ᵥ z.2) := by
  let f := fun z : (ι → ℝ) × (ι → ℝ) ↦ fun j ↦ z.1+(J j-R) *ᵥ z.2
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hpair : Measurable (fun z : ι → ℝ ↦ (R *ᵥ z,(1-R) *ᵥ z)) := by fun_prop
  have hsplit : Measurable (fun z : (ι → ℝ) × (ι → ℝ) ↦ (R *ᵥ z.1,(1-R) *ᵥ z.2)) := by fun_prop
  have he := congrArg (fun μ : Measure ((ι → ℝ) × (ι → ℝ)) ↦ μ.map f)
    (independent_subspace_replacement R hRt hRR)
  rw [Measure.map_map hf hpair,Measure.map_map hf hsplit] at he
  have hleft : (f ∘ (fun z : ι → ℝ ↦ (R *ᵥ z,(1-R) *ᵥ z)))=
      (fun z : ι → ℝ ↦ fun j ↦ J j *ᵥ z) := by
    funext z j
    change R *ᵥ z+(J j-R) *ᵥ ((1-R) *ᵥ z)=J j *ᵥ z
    rw [Matrix.mulVec_mulVec,extra_uses_structured (J j) R hRR (hJR j),Matrix.sub_mulVec]
    abel
  have hright : (f ∘ (fun z : (ι → ℝ) × (ι → ℝ) ↦ (R *ᵥ z.1,(1-R) *ᵥ z.2)))=
      (fun z : (ι → ℝ) × (ι → ℝ) ↦ fun j ↦ R *ᵥ z.1+(J j-R) *ᵥ z.2) := by
    funext z j
    change R *ᵥ z.1+(J j-R) *ᵥ ((1-R) *ᵥ z.2)=_
    rw [Matrix.mulVec_mulVec,extra_uses_structured (J j) R hRR (hJR j)]
  rwa [hleft,hright] at he


variable {E : Type*} [MeasurableSpace E]

noncomputable def secondaryMap (J : E → a → Matrix ι ι ℝ)
    (v : E × (ι → ℝ)) : a → ι → ℝ := fun j ↦ J v.1 j *ᵥ v.2

theorem secondary_map_measurable (J : E → a → Matrix ι ι ℝ) (hJ : Measurable J) :
    Measurable (secondaryMap J) := by
  apply Measurable.of_eval
  intro j
  exact MatrixMeasurability.measurable_mulVec _ _
    ((measurable_pi_apply j).comp (hJ.comp measurable_fst)) measurable_snd

noncomputable def secondaryKernel (J : E → a → Matrix ι ι ℝ) (hJ : Measurable J) :=
  parameterMap (Kernel.const E (standardNormalLaw ι)) (secondaryMap J)
    (secondary_map_measurable J hJ)

/-- The implemented fresh-Gaussian construction has this conditional law
on its actual probability space, whenever the draw is independent of the
observed summary. No conditional-law assumption is supplied. -/
theorem actual_secondary_conditional_kernel
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Ω → E) (ξ : Ω → ι → ℝ) (hQ : Measurable Q) (hmξ : Measurable ξ)
    (hξ : HasLaw ξ (standardNormalLaw ι) P) (hi : IndepFun Q ξ P)
    (J : E → a → Matrix ι ι ℝ) (hJ : Measurable J) :
    (P.map (fun ω ↦ (Q ω,fun j ↦ J (Q ω) j *ᵥ ξ ω))).IsCondKernel
      (secondaryKernel J hJ) := by
  have hp := (hi.hasLaw_prod (hasLaw_map hQ.aemeasurable) hξ).map_eq
  have h := GaussianConditioning.parameter_conditional (P.map Q) (standardNormalLaw ι)
    (secondaryMap J) (secondary_map_measurable J hJ)
  rw [← hp,Measure.map_map (measurable_fst.prodMk (secondary_map_measurable J hJ))
    (hQ.prodMk hmξ)] at h
  exact h

/-- Every fitted conditional secondary kernel has the independent
pure-error/structured simulation representation. -/
theorem secondary_kernel_split (R : Matrix ι ι ℝ)
    (hRt : R.transpose=R) (hRR : R*R=R)
    (J : E → a → Matrix ι ι ℝ) (hJ : Measurable J)
    (hJR : ∀ q j, J q j*R=R) (q : E) :
    secondaryKernel J hJ q=
      ((standardNormalLaw ι).prod (standardNormalLaw ι)).map
        (fun z : (ι → ℝ) × (ι → ℝ) ↦ fun j ↦ R *ᵥ z.1+(J q j-R) *ᵥ z.2) := by
  rw [secondaryKernel,parameter_map_apply,Kernel.const_apply]
  exact joint_secondary_law R hRt hRR (J q) (hJR q)

variable {κ p : Type*} [Fintype κ] [Fintype p] [DecidableEq κ] [DecidableEq p]

noncomputable def fittedSecondary (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (q : (ι → ℝ) × ℝ) (j : Bool) :=
  fittedDiagnostics Z X G q j*CFC.sqrt (LMMOracle.relativeCovariance Z (G q))

theorem fitted_secondary_measurable (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (hG : Measurable G) :
    Measurable (fittedSecondary Z X G) := by
  have hd := fitted_diagnostics_measurable Z X G hG
  have hv := RandomLMMOracle.relative_covariance_measurable (fun _ : (ι → ℝ) × ℝ ↦ Z)
    G measurable_const hG
  have hs := RandomLMMWhitening.matrix_sqrt_measurable.comp hv
  apply Measurable.of_eval
  intro j
  exact MatrixMeasurability.measurable_matrix_mul _ _ ((measurable_pi_apply j).comp hd) hs

/-- The complete fitted F/O covariance and independent-noise representation,
with all preservation identities discharged from the fitted formulas. -/
theorem actual_FO_secondary_split (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hX : Function.Injective X.mulVec)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (hmG : Measurable G)
    (hG : ∀ q, (G q).PosSemidef) (q : (ι → ℝ) × ℝ) :
    secondaryKernel (fittedSecondary Z X G) (fitted_secondary_measurable Z X G hmG) q=
      ((standardNormalLaw ι).prod (standardNormalLaw ι)).map
        (fun z : (ι → ℝ) × (ι → ℝ) ↦ fun j ↦ noiseProjection Z X *ᵥ z.1+
          (fittedSecondary Z X G q j-noiseProjection Z X) *ᵥ z.2) ∧
    ∀ j, (fittedSecondary Z X G q j*(fittedSecondary Z X G q j).transpose-
      noiseProjection Z X).PosSemidef ∧
      fittedSecondary Z X G q j*(fittedSecondary Z X G q j).transpose-noiseProjection Z X ≤ 1 := by
  have hp : ∀ u j, fittedSecondary Z X G u j*noiseProjection Z X=noiseProjection Z X := by
    intro u j
    obtain ⟨hF,hO⟩ := secondary_preserves_combined Z X (G u) (hG u)
    cases j
    · exact hO
    · exact hF
  constructor
  · exact secondary_kernel_split _ (GeneralProjection.residual_matrix_symmetric _)
      (GeneralProjection.residual_matrix_idempotent _) _
      (fitted_secondary_measurable Z X G hmG) hp q
  · intro j
    have hj : fittedSecondary Z X G q j*(fittedSecondary Z X G q j).transpose ≤ 1 := by
      obtain ⟨hF,hO⟩ := secondary_covariances_le_one Z X (G q) (hG q) hX
      cases j
      · exact hO
      · exact hF
    exact (extra_covariance Z X _ (hp q j) hj).2

end SecondaryDiagnosticLaw
end ResidualProcesses
