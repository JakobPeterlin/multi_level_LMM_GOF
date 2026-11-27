import ResidualProcesses.MixedGaussianLimits

/-! Consistent mixed-Gaussian finite laws and their countable realization.
The environment distribution and the positive semidefinite random kernel
are the inputs; existence of a limiting process is proved. -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace ResidualProcesses
namespace MixedGaussianConstruction

open FiniteGaussianLaws RandomLMMKernels

variable {E T : Type*} [MeasurableSpace E] [DecidableEq T]

def finiteCovariance (K : T → T → ℝ) (I : Finset T) : Matrix I I ℝ :=
  fun i j ↦ K i j

omit [DecidableEq T] in
theorem finite_covariance_measurable (K : E → T → T → ℝ)
    (hK : ∀ s t, Measurable (fun e ↦ K e s t)) (I : Finset T) :
    Measurable (fun e ↦ finiteCovariance (K e) I) :=
  Measurable.of_eval (fun i ↦ Measurable.of_eval (fun j ↦ hK i j))

noncomputable def mixedFamily (ν : Measure E) (K : E → T → T → ℝ)
    (hK : ∀ s t, Measurable (fun e ↦ K e s t)) (I : Finset T) : Measure (I → ℝ) := by
  exact centeredKernel (fun e ↦ finiteCovariance (K e) I) (finite_covariance_measurable K hK I) ∘ₘ ν

instance mixedFamily_probability (ν : Measure E) [IsProbabilityMeasure ν]
    (K : E → T → T → ℝ) (hK : ∀ s t, Measurable (fun e ↦ K e s t)) (I : Finset T) :
    IsProbabilityMeasure (mixedFamily ν K hK I) := by
  classical
  unfold mixedFamily
  infer_instance

/-- Mixing preserves consistency. Positive semidefiniteness is required
only almost surely for each finite covariance matrix. -/
theorem mixed_family_projective (ν : Measure E) (K : E → T → T → ℝ)
    (hK : ∀ s t, Measurable (fun e ↦ K e s t))
    (hpos : ∀ I : Finset T, ∀ᵐ e ∂ν, Matrix.PosSemidef (fun i j : I ↦ K e i j)) :
    IsProjectiveMeasureFamily (α := fun _ : T ↦ ℝ) (mixedFamily ν K hK) := by
  classical
  intro I J hJI
  unfold mixedFamily
  rw [Measure.map_comp ν
    (centeredKernel (fun e ↦ finiteCovariance (K e) I) (finite_covariance_measurable K hK I))
    (Finset.measurable_restrict₂ (X := fun _ : T ↦ ℝ) hJI)]
  symm
  apply Measure.comp_congr
  filter_upwards [hpos I] with e he
  rw [Kernel.map_apply _ (Finset.measurable_restrict₂ (X := fun _ : T ↦ ℝ) hJI)]
  simp only [centered_kernel_apply]
  exact centered_reindex _ he (fun j : J ↦ (⟨j.val,hJI j.property⟩ : I))

/-- A countable process with all prescribed mixed-Gaussian finite laws.
The candidate need not be Gaussian unconditionally. -/
theorem exists_countable_mixed_gaussian
    (ν : Measure E) [IsProbabilityMeasure ν] (K : E → ℕ → ℕ → ℝ)
    (hK : ∀ s t, Measurable (fun e ↦ K e s t))
    (hpos : ∀ I : Finset ℕ, ∀ᵐ e ∂ν, Matrix.PosSemidef (fun i j : I ↦ K e i j)) :
    ∃ P : Measure (ℕ → ℝ), IsProbabilityMeasure P ∧
      IsProjectiveLimit (α := fun _ : ℕ ↦ ℝ) P (mixedFamily ν K hK) :=
  CountableExtension.exists_projective_extension _ (mixed_family_projective ν K hK hpos)

theorem mixed_family_factor_law (ν : Measure E) [IsProbabilityMeasure ν]
    (K : E → T → T → ℝ) (hK : ∀ s t, Measurable (fun e ↦ K e s t)) (I : Finset T) :
    mixedFamily ν K hK I = (ν.prod (standardNormalLaw I)).map
      (fun p : E × (I → ℝ) ↦ CFC.sqrt (finiteCovariance (K p.1) I) *ᵥ p.2) := by
  classical
  unfold mixedFamily
  rw [← Measure.snd_compProd]
  change (ν ⊗ₘ centeredKernel _ _).map Prod.snd = _
  rw [centeredKernel,MixedGaussianLimits.parameter_map_marginal,Measure.compProd_const]

/-- The constructed candidate has the explicit covariance-mixture law
on each finite coordinate set. -/
theorem countable_finite_law
    (ν : Measure E) [IsProbabilityMeasure ν] (K : E → ℕ → ℕ → ℝ)
    (hK : ∀ s t, Measurable (fun e ↦ K e s t))
    (P : Measure (ℕ → ℝ))
    (hP : IsProjectiveLimit (α := fun _ : ℕ ↦ ℝ) P (mixedFamily ν K hK)) (I : Finset ℕ) :
    HasLaw I.restrict ((ν.prod (standardNormalLaw I)).map
      (fun p : E × (I → ℝ) ↦ CFC.sqrt (finiteCovariance (K p.1) I) *ᵥ p.2)) P :=
  ⟨(Finset.measurable_restrict I).aemeasurable,
    (hP I).trans (mixed_family_factor_law ν K hK I)⟩

end MixedGaussianConstruction
end ResidualProcesses
