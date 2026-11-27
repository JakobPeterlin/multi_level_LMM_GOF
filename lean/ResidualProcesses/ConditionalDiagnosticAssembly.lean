import ResidualProcesses.SphericalDiagnosticDraw
import ResidualProcesses.SecondaryDiagnosticLaw

/-! End-to-end conditional F/O mark laws for actual mixed-model sampling
and actual Gaussian secondary draws. No conditional representation, Gaussian
orthogonal independence, or fitted diagnostic covariance is assumed. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped Real MatrixOrder

namespace ResidualProcesses
namespace ConditionalDiagnosticAssembly

open ProjectedLikelihood LikelihoodSummaries GaussianSubspaces ProjectedConditional
  GeneralConditionalMarks SphericalDiagnosticDraw SecondaryDiagnosticLaw
  DiagnosticDecomposition DiagnosticCovariance RandomLMMKernels

variable {ι κ p : Type*} [Fintype ι] [Fintype κ] [Fintype p]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]

/-- Both original-sample conditional kernels and both observable Gaussian
simulation formulas, jointly for F and O. Full-rank fixed design and
positive-semidefinite fitted covariance supply the secondary contraction
bounds; the random effects need neither moments nor Gaussianity. -/
theorem general_conditional_representation
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (hX : Function.Injective X.mulVec)
    (hR : 0 < noiseDimension Z X)
    (β : p → ℝ) (σ : ℝ) (hσ : 0 ≤ σ) (b : Ω → κ → ℝ) (ε ξ : Ω → ι → ℝ)
    (hmb : Measurable b) (hmε : Measurable ε) (hmξ : Measurable ξ)
    (hε : HasLaw ε (standardNormalLaw ι) P) (hbε : IndepFun b ε P)
    (hξ : HasLaw ξ (standardNormalLaw ι) P)
    (hfresh : IndepFun (fun ω ↦ (b ω,ε ω)) ξ P)
    (scale : ((ι → ℝ) × ℝ) → ℝ) (hs : Measurable scale)
    (G : ((ι → ℝ) × ℝ) → Matrix κ κ ℝ) (hmG : Measurable G)
    (hG : ∀ q, (G q).PosSemidef) :
    let y := fun ω ↦ X *ᵥ β+Z *ᵥ b ω+σ • ε ω
    let Q := fun ω ↦ summary Z X (y ω)
    let A := fittedDiagnostics Z X G
    let J := fittedSecondary Z X G
    let K := diagnosticKernel Z X scale hs A (fitted_diagnostics_measurable Z X G hmG)
    let H := secondaryKernel J (fitted_secondary_measurable Z X G hmG)
    (P.map (fun ω ↦ (Q ω,fun j ↦ (scale (Q ω))⁻¹ • (A (Q ω) j *ᵥ y ω)))).IsCondKernel K ∧
    (P.map (fun ω ↦ (Q ω,fun j ↦ J (Q ω) j *ᵥ ξ ω))).IsCondKernel H ∧
    ∀ q,
      K q=(standardNormalLaw ι).map (fun z ↦ fun j ↦
        (scale q)⁻¹ • (A q j *ᵥ q.1)+
        (Real.sqrt q.2/(scale q*‖WithLp.toLp 2 (noiseProjection Z X *ᵥ z)‖)) •
          (noiseProjection Z X *ᵥ z)) ∧
      H q=((standardNormalLaw ι).prod (standardNormalLaw ι)).map
        (fun z : (ι → ℝ) × (ι → ℝ) ↦ fun j ↦ noiseProjection Z X *ᵥ z.1+
          (J q j-noiseProjection Z X) *ᵥ z.2) ∧
      ∀ j, (J q j*(J q j).transpose-noiseProjection Z X).PosSemidef ∧
        J q j*(J q j).transpose-noiseProjection Z X ≤ 1 := by
  intro y Q A J K H
  letI : Nonempty (Fin (noiseDimension Z X)) := ⟨⟨0,hR⟩⟩
  have hy : Measurable y := by dsimp [y]; fun_prop
  have hQ : Measurable Q := (summary_measurable Z X).comp hy
  have hfun : Measurable (fun z : (κ → ℝ) × (ι → ℝ) ↦
      summary Z X (X *ᵥ β+Z *ᵥ z.1+σ • z.2)) :=
    (summary_measurable Z X).comp (by fun_prop)
  have hQξ : IndepFun Q ξ P := hfresh.comp hfun measurable_id
  refine ⟨?_,?_,?_⟩
  · exact actual_FO_conditional_kernel P Z X hR β σ hσ b ε hmb hmε hε hbε scale hs G hmG hG
  · exact actual_secondary_conditional_kernel P Q ξ hQ hmξ hξ hQξ J
      (fitted_secondary_measurable Z X G hmG)
  · intro q
    exact ⟨diagnostic_kernel_gaussian Z X scale hs A (fitted_diagnostics_measurable Z X G hmG) q,
      actual_FO_secondary_split Z X hX G hmG hG q⟩

/-- The original O diagnostic's actual fitted marks reduce to the combined
pure-error marks when fixed-design containment is exhibited by X=ZH. -/
theorem contained_O_marks (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (H : Matrix κ p ℝ) (hX : X=Z*H) (G : Matrix κ κ ℝ) (s : ℝ) (y : ι → ℝ) :
    s⁻¹ • (diagnosticO Z X G *ᵥ y)=s⁻¹ • (noiseProjection Z X *ᵥ y) := by
  rw [contained_O_identity Z X G H hX,contained_projection Z X H hX]

/-- Under containment the actual secondary O matrix is the same fixed
projection for every feasible fitted covariance. -/
theorem contained_O_secondary (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (H : Matrix κ p ℝ) (hX : X=Z*H) (G : Matrix κ κ ℝ) (hG : G.PosSemidef) :
    secondaryO Z X G=noiseProjection Z X := by
  have h := sqrt_fixes_combined Z X G hG
  have hs : (CFC.sqrt (LMMOracle.relativeCovariance Z G)).transpose=
      CFC.sqrt (LMMOracle.relativeCovariance Z G) := by
    simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg (LMMOracle.relativeCovariance Z G)).star_eq
  rw [secondaryO,contained_O_identity Z X G H hX,← contained_projection Z X H hX]
  simpa only [Matrix.transpose_mul,ProjectedLikelihood.noiseProjection,
    GeneralProjection.residual_matrix_symmetric,hs] using congrArg Matrix.transpose h

end ConditionalDiagnosticAssembly
end ResidualProcesses
