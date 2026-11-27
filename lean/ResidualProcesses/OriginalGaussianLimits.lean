import ResidualProcesses.MixedGaussianConstruction
import ResidualProcesses.LMMOriginalSpace

/-! Finite mixed-Gaussian laws and limits on the original observation
space. The conditioning variables and their dimensions may change with
sample size; covariance convergence remains under the original measure. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace ResidualProcesses
namespace OriginalGaussianLimits

open FiniteGaussianLaws MixedGaussianLimits RandomLMMKernels GaussianMatrixTransforms

variable {Ω E A ι : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace A]
variable [Fintype ι] [DecidableEq ι]

theorem original_factor_law
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Ω → E) (Z : Ω → A)
    (hD : Measurable D) (hZ : Measurable Z) (η : Kernel E A) [IsMarkovKernel η]
    (hdis : (P.map (fun ω ↦ (D ω,Z ω))).IsCondKernel η)
    (X : E × A → ι → ℝ) (hX : Measurable X)
    (S : E → Matrix ι ι ℝ) (hS : Measurable S)
    (hmodel : ∀ᵐ e ∂P.map D, (S e).PosSemidef ∧
      HasGaussianLaw (fun z ↦ X (e,z)) (η e) ∧
      (∀ i, (∫ z, X (e,z) i ∂η e) = 0) ∧
      covarianceMatrix (fun z ↦ X (e,z)) (η e) = S e) :
    P.map (fun ω ↦ X (D ω,Z ω)) = (P.prod (standardNormalLaw ι)).map
      (fun p : Ω × (ι → ℝ) ↦ CFC.sqrt (S (D p.1)) *ᵥ p.2) := by
  have heq : (P.map D) ⊗ₘ η = P.map (fun ω ↦ (D ω,Z ω)) := by
    have hh := hdis.disintegrate
    rwa [Measure.fst_map_prodMk hD hZ] at hh
  have h := conditional_gaussian_factor_law (P.map D) η X hX S hS hmodel
  rw [heq,Measure.map_map hX (hD.prodMk hZ)] at h
  have hprod : (P.map D).prod (standardNormalLaw ι) =
      (P.prod (standardNormalLaw ι)).map (Prod.map D id) := by
    simpa using Measure.map_prod_map P (standardNormalLaw ι) hD measurable_id
  rw [hprod,Measure.map_map (factor_measurable S hS) (hD.prodMap measurable_id)] at h
  exact h

/-- Original-space covariance convergence implies convergence to the
constructed mixed-Gaussian vector, with changing conditioning spaces. -/
theorem original_distribution_limit
    {E A : ℕ → Type*} [∀ n, MeasurableSpace (E n)] [∀ n, MeasurableSpace (A n)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (n : ℕ) → Ω → E n) (Z : (n : ℕ) → Ω → A n)
    (hD : ∀ n, Measurable (D n)) (hZ : ∀ n, Measurable (Z n))
    (η : (n : ℕ) → Kernel (E n) (A n)) [∀ n, IsMarkovKernel (η n)]
    (hdis : ∀ n, (P.map (fun ω ↦ (D n ω,Z n ω))).IsCondKernel (η n))
    (X : (n : ℕ) → E n × A n → ι → ℝ) (hX : ∀ n, Measurable (X n))
    (S : (n : ℕ) → E n → Matrix ι ι ℝ) (S₀ : Ω → Matrix ι ι ℝ)
    (hS : ∀ n, Measurable (S n)) (hS₀ : Measurable S₀)
    (hmodel : ∀ n, ∀ᵐ e ∂P.map (D n), (S n e).PosSemidef ∧
      HasGaussianLaw (fun z ↦ X n (e,z)) (η n e) ∧
      (∀ i, (∫ z, X n (e,z) i ∂η n e) = 0) ∧
      covarianceMatrix (fun z ↦ X n (e,z)) (η n e) = S n e)
    (hpos₀ : ∀ᵐ ω ∂P, (S₀ ω).PosSemidef)
    (hc : TendstoInMeasure P (fun n ω ↦ S n (D n ω)) atTop S₀) :
    TendstoInDistribution (fun n ω ↦ X n (D n ω,Z n ω)) atTop
      (fun p : Ω × (ι → ℝ) ↦ CFC.sqrt (S₀ p.1) *ᵥ p.2)
      (fun _ ↦ P) (P.prod (standardNormalLaw ι)) := by
  have hpos (n : ℕ) : ∀ᵐ ω ∂P, (S n (D n ω)).PosSemidef :=
    ae_of_ae_map (hD n).aemeasurable ((hmodel n).mono (fun _ he ↦ he.1))
  have hd := factor_distribution_limit P (fun n ω ↦ S n (D n ω)) S₀
    (fun n ↦ (hS n).comp (hD n)) hS₀ hpos hpos₀ hc
  refine ⟨fun n ↦ ((hX n).comp ((hD n).prodMk (hZ n))).aemeasurable,
    hd.aemeasurable_limit,?_⟩
  have heq (n : ℕ) := original_factor_law P (D n) (Z n) (hD n) (hZ n) (η n) (hdis n)
    (X n) (hX n) (S n) (hS n) (hmodel n)
  simpa only [heq] using hd.tendsto

end OriginalGaussianLimits
end ResidualProcesses
