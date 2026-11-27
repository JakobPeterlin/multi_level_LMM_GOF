import ResidualProcesses.FiniteGaussianLaws
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Random covariance convergence in probability yields the genuine
mixed-Gaussian finite-dimensional limit. No moment convergence, lower
eigenvalue bound, or almost-sure covariance convergence is assumed. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped Real MatrixOrder Matrix.Norms.L2Operator

namespace ResidualProcesses
namespace MixedGaussianLimits

open FiniteGaussianLaws RandomLMMKernels ConditionalParameterMaps GaussianMatrixTransforms

variable {E ι : Type*} [MeasurableSpace E] [Fintype ι] [DecidableEq ι]

theorem sqrt_tendsto {S : ℕ → Matrix ι ι ℝ} {S₀ : Matrix ι ι ℝ}
    (hS : ∀ n, (S n).PosSemidef) (hS₀ : S₀.PosSemidef)
    (hc : Tendsto S atTop (𝓝 S₀)) :
    Tendsto (fun n ↦ CFC.sqrt (S n)) atTop (𝓝 (CFC.sqrt S₀)) := by
  exact (CFC.continuousOn_sqrt S₀ hS₀.nonneg).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hc,Eventually.of_forall (fun n ↦ (hS n).nonneg)⟩)

theorem factor_tendsto {S : ℕ → Matrix ι ι ℝ} {S₀ : Matrix ι ι ℝ}
    (hS : ∀ n, (S n).PosSemidef) (hS₀ : S₀.PosSemidef)
    (hc : Tendsto S atTop (𝓝 S₀)) (z : ι → ℝ) :
    Tendsto (fun n ↦ CFC.sqrt (S n) *ᵥ z) atTop (𝓝 (CFC.sqrt S₀ *ᵥ z)) := by
  have hm : Continuous (fun A : Matrix ι ι ℝ ↦ A *ᵥ z) := by
    apply continuous_pi
    intro i
    exact continuous_finsetSum _ (fun j _ ↦
      (show Continuous (fun A : Matrix ι ι ℝ ↦ A i j) from
        (continuous_apply j).comp (continuous_apply i)).mul continuous_const)
  exact (hm.tendsto _).comp (sqrt_tendsto hS hS₀ hc)

/-- The covariance matrices may depend on the observed environment and
converge only in probability. Independent auxiliary normals construct
the mixed-Gaussian limit on an explicit probability space. -/
theorem factor_distribution_limit
    (ν : Measure E) [IsProbabilityMeasure ν]
    (S : ℕ → E → Matrix ι ι ℝ) (S₀ : E → Matrix ι ι ℝ)
    (hmS : ∀ n, Measurable (S n)) (hmS₀ : Measurable S₀)
    (hS : ∀ n, ∀ᵐ e ∂ν, (S n e).PosSemidef)
    (hS₀ : ∀ᵐ e ∂ν, (S₀ e).PosSemidef)
    (hc : TendstoInMeasure ν S atTop S₀) :
    TendstoInDistribution (fun n (p : E × (ι → ℝ)) ↦ CFC.sqrt (S n p.1) *ᵥ p.2)
      atTop (fun p : E × (ι → ℝ) ↦ CFC.sqrt (S₀ p.1) *ᵥ p.2)
      (fun _ ↦ ν.prod (standardNormalLaw ι)) (ν.prod (standardNormalLaw ι)) := by
  refine ⟨fun n ↦ (factor_measurable _ (hmS n)).aemeasurable,
    (factor_measurable _ hmS₀).aemeasurable,?_⟩
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms,hms,hlim⟩ := (hc.comp hns).exists_seq_tendsto_ae
  refine ⟨ms,?_⟩
  apply TendstoInDistribution.tendsto
  apply tendstoInDistribution_of_ae_tendsto
    (fun n ↦ (factor_measurable _ (hmS (ns (ms n)))).aemeasurable)
    (factor_measurable _ hmS₀).aemeasurable
  have ha : ∀ᵐ e ∂ν, ∀ n, (S n e).PosSemidef := ae_all_iff.mpr hS
  have hp : ∀ᵐ p ∂ν.prod (standardNormalLaw ι),
      (∀ n, (S n p.1).PosSemidef) ∧ (S₀ p.1).PosSemidef ∧
      Tendsto (fun n ↦ S (ns (ms n)) p.1) atTop (𝓝 (S₀ p.1)) :=
    Measure.quasiMeasurePreserving_fst.ae (ha.and (hS₀.and hlim))
  filter_upwards [hp] with p hp
  exact factor_tendsto (fun n ↦ hp.1 (ns (ms n))) hp.2.1 hp.2.2 p.2

theorem parameter_map_marginal {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (ν : Measure E) [IsProbabilityMeasure ν] (η : Kernel E Ω) [IsMarkovKernel η]
    (X : E × Ω → A) (hX : Measurable X) :
    (ν ⊗ₘ parameterMap η X hX).map Prod.snd = (ν ⊗ₘ η).map X := by
  rw [← joint_parameter_map,Measure.map_map measurable_snd
    (measurable_fst.prodMk hX)]
  rfl

/-- Identification of an actual conditional Gaussian vector with the
explicit covariance-square-root mixture. -/
theorem conditional_gaussian_factor_law
    {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure E) [IsProbabilityMeasure ν] (η : Kernel E Ω) [IsMarkovKernel η]
    (X : E × Ω → ι → ℝ) (hmX : Measurable X)
    (S : E → Matrix ι ι ℝ) (hmS : Measurable S)
    (hmodel : ∀ᵐ e ∂ν, (S e).PosSemidef ∧
      HasGaussianLaw (fun ω ↦ X (e,ω)) (η e) ∧
      (∀ i, (∫ ω, X (e,ω) i ∂η e) = 0) ∧
      covarianceMatrix (fun ω ↦ X (e,ω)) (η e) = S e) :
    (ν ⊗ₘ η).map X = (ν.prod (standardNormalLaw ι)).map
      (fun p ↦ CFC.sqrt (S p.1) *ᵥ p.2) := by
  have hk : parameterMap η X hmX =ᵐ[ν] centeredKernel S hmS := by
    filter_upwards [hmodel] with e he
    rw [parameter_map_apply,centered_kernel_apply]
    exact (centered_hasLaw _ (hmX.comp (measurable_const.prodMk measurable_id))
      he.2.1 he.2.2.1 _ he.1 he.2.2.2).map_eq
  rw [← parameter_map_marginal ν η X hmX,Measure.compProd_congr hk]
  rw [centeredKernel,parameter_map_marginal,Measure.compProd_const]

/-- The finite-dimensional mixed-Gaussian limit for conditionally
centered Gaussian arrays. Conditional covariance convergence is the
only asymptotic premise. -/
theorem conditional_gaussian_limit
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (ν : Measure E) [IsProbabilityMeasure ν]
    (η : (n : ℕ) → Kernel E (Ω n)) [∀ n, IsMarkovKernel (η n)]
    (X : (n : ℕ) → E × Ω n → ι → ℝ) (hmX : ∀ n, Measurable (X n))
    (S : ℕ → E → Matrix ι ι ℝ) (S₀ : E → Matrix ι ι ℝ)
    (hmS : ∀ n, Measurable (S n)) (hmS₀ : Measurable S₀)
    (hmodel : ∀ n, ∀ᵐ e ∂ν, (S n e).PosSemidef ∧
      HasGaussianLaw (fun ω ↦ X n (e,ω)) (η n e) ∧
      (∀ i, (∫ ω, X n (e,ω) i ∂η n e) = 0) ∧
      covarianceMatrix (fun ω ↦ X n (e,ω)) (η n e) = S n e)
    (hS₀ : ∀ᵐ e ∂ν, (S₀ e).PosSemidef)
    (hc : TendstoInMeasure ν S atTop S₀) :
    TendstoInDistribution X atTop
      (fun p : E × (ι → ℝ) ↦ CFC.sqrt (S₀ p.1) *ᵥ p.2)
      (fun n ↦ ν ⊗ₘ η n) (ν.prod (standardNormalLaw ι)) := by
  have hd := factor_distribution_limit ν S S₀ hmS hmS₀
    (fun n ↦ (hmodel n).mono (fun _ he ↦ he.1)) hS₀ hc
  refine ⟨fun n ↦ (hmX n).aemeasurable,hd.aemeasurable_limit,?_⟩
  have heq (n : ℕ) := conditional_gaussian_factor_law ν (η n) (X n) (hmX n)
    (S n) (hmS n) (hmodel n)
  simpa only [heq] using hd.tendsto

/-- Exact finite laws transfer the square-root coupling limit to the
original variables, even when their sample spaces differ. -/
theorem distribution_limit_of_factor_laws
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : (n : ℕ) → Ω n → ι → ℝ) (hX : ∀ n, Measurable (X n))
    (ν : Measure E) [IsProbabilityMeasure ν]
    (S : ℕ → E → Matrix ι ι ℝ) (S₀ : E → Matrix ι ι ℝ)
    (hmS : ∀ n, Measurable (S n)) (hmS₀ : Measurable S₀)
    (hS : ∀ n, ∀ᵐ e ∂ν, (S n e).PosSemidef)
    (hS₀ : ∀ᵐ e ∂ν, (S₀ e).PosSemidef)
    (hc : TendstoInMeasure ν S atTop S₀)
    (hLaw : ∀ n, (P n).map (X n) = (ν.prod (standardNormalLaw ι)).map
      (fun p ↦ CFC.sqrt (S n p.1) *ᵥ p.2)) :
    TendstoInDistribution X atTop
      (fun p : E × (ι → ℝ) ↦ CFC.sqrt (S₀ p.1) *ᵥ p.2)
      P (ν.prod (standardNormalLaw ι)) := by
  have hd := factor_distribution_limit ν S S₀ hmS hmS₀ hS hS₀ hc
  refine ⟨fun n ↦ (hX n).aemeasurable,hd.aemeasurable_limit,?_⟩
  simpa only [hLaw] using hd.tendsto

end MixedGaussianLimits
end ResidualProcesses
