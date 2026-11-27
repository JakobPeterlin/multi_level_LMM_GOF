import ResidualProcesses.GaussianUniformCvM

/-! Actual projected root-CvM and paired KS/CvM continuity bounds.
All observation normalizations, finite-grid weights and residual-matrix
identities are instantiated here. -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped BigOperators ENNReal

namespace ResidualProcesses
namespace GaussianProjectedAntiConcentration

open MonotoneWeightGeometry GaussianEnergyIntervals

/-- Uniform root-CvM continuity for actual projected residual processes,
with arbitrary probability weights on the finite evaluation grid. -/
theorem uniform_projected_cvm (v η : ℝ) (hv : 0 < v) (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ ∀ {Ω T κ : Type*} [MeasurableSpace Ω] [Fintype T] [Nonempty T]
      [Fintype κ] [DecidableEq κ] (n : ℕ), 0 < n →
      ∀ (P : Measure Ω) [IsProbabilityMeasure P] (Z : Fin n → Ω → ℝ),
      (∀ i, Measurable (Z i)) → iIndepFun Z P →
      (∀ i, HasLaw (Z i) (gaussianReal 0 1) P) →
      ∀ (G : Matrix (Fin n) κ ℝ) (w : T → Fin n → ℝ) (p : T → ℝ),
      (∀ t, 0 ≤ p t) → (∑ t, p t=1) →
      (∀ t i, 0 ≤ w t i ∧ w t i ≤ 1) →
      (∀ s t, (∀ i, w s i ≤ w t i) ∨ (∀ i, w t i ≤ w s i)) →
      (v^2 ≤ ∑ t, p t*((w t ⬝ᵥ (GeneralProjection.residualMatrix G *ᵥ w t))/(n : ℝ))) →
      ∀ x : ℝ, P.real {ω | |Real.sqrt (∑ t, p t*((Real.sqrt (n : ℝ))⁻¹*
        (w t ⬝ᵥ (GeneralProjection.residualMatrix G *ᵥ (fun i ↦ Z i ω))))^2)-x| ≤ e}<η := by
  obtain ⟨e,he,hbound⟩ := GaussianUniformCvM.uniform_cvm_anticoncentration v η hv hη
  refine ⟨e,he,?_⟩
  intro Ω T κ _ _ _ _ _ n hn P _ Z hmZ hi hZ G w p hp hsum hw horder hvar x
  let Q := GeneralProjection.residualProjection G
  let a := fun t ↦ coefficient Q (w t)
  have hQ : ∀ y, ‖Q y‖ ≤ ‖y‖ := GeneralProjection.residual_projection_contracts G
  have ha : ∀ t, ‖a t‖ ≤ 1 := fun t ↦ coefficient_norm_bound hn Q hQ (w t) (hw t)
  have hnondeg : v^2 ≤ ∑ t, p t*‖a t‖^2 := by
    simpa only [a,Q,projected_variance] using hvar
  have hh := hbound P Z hmZ hi hZ p hp hsum a (fun t ↦ mean (w t))
    (fun t ↦ (mean_bounds hn (w t) (hw t)).1) (fun t ↦ (mean_bounds hn (w t) (hw t)).2)
    (fun s t ↦ metric_domination Q hQ (w s) (w t) (hw s) (hw t) (horder s t)) ha hnondeg x
  have heq ω : energy p a (fun i ↦ Z i ω)=∑ t, p t*((Real.sqrt (n : ℝ))⁻¹*
        (w t ⬝ᵥ (GeneralProjection.residualMatrix G *ᵥ (fun i ↦ Z i ω))))^2 := by
    apply sum_congr rfl
    intro t ht
    change p t*(GaussianLinear.linearProcess a Z t ω)^2=_
    rw [show GaussianLinear.linearProcess a Z t ω=_ from projected_linear_process G w Z t ω]
  simpa only [heq] using hh

/-- Equal weights give the exact implemented root-CvM grid statistic,
including repeated grid values. -/
theorem uniform_observed_cvm (v η : ℝ) (hv : 0 < v) (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ ∀ {Ω κ : Type*} [MeasurableSpace Ω]
      [Fintype κ] [DecidableEq κ] (n : ℕ), 0 < n →
      ∀ (P : Measure Ω) [IsProbabilityMeasure P] (Z : Fin n → Ω → ℝ),
      (∀ i, Measurable (Z i)) → iIndepFun Z P →
      (∀ i, HasLaw (Z i) (gaussianReal 0 1) P) →
      ∀ (G : Matrix (Fin n) κ ℝ) (w : Fin n → Fin n → ℝ),
      (∀ t i, 0 ≤ w t i ∧ w t i ≤ 1) →
      (∀ s t, (∀ i, w s i ≤ w t i) ∨ (∀ i, w t i ≤ w s i)) →
      (v^2 ≤ (∑ t, (w t ⬝ᵥ (GeneralProjection.residualMatrix G *ᵥ w t))/(n : ℝ))/(n : ℝ)) →
      ∀ x : ℝ, P.real {ω | |Real.sqrt ((∑ t, ((Real.sqrt (n : ℝ))⁻¹*
        (w t ⬝ᵥ (GeneralProjection.residualMatrix G *ᵥ (fun i ↦ Z i ω))))^2)/(n : ℝ))-x| ≤ e}<η := by
  obtain ⟨e,he,hbound⟩ := uniform_projected_cvm v η hv hη
  refine ⟨e,he,?_⟩
  intro Ω κ _ _ _ n hn P _ Z hmZ hi hZ G w hw horder hvar x
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : (∑ _ : Fin n, (n : ℝ)⁻¹)=1 := by simp [hn.ne']
  have hv' : v^2 ≤ ∑ t, (n : ℝ)⁻¹*((w t ⬝ᵥ (GeneralProjection.residualMatrix G *ᵥ w t))/(n : ℝ)) := by
    simpa only [← Finset.mul_sum,div_eq_mul_inv,mul_comm] using hvar
  have hh := hbound n hn P Z hmZ hi hZ G w (fun _ ↦ (n : ℝ)⁻¹)
    (fun _ ↦ inv_nonneg.mpr hnR.le) hsum hw horder hv' x
  simpa only [← Finset.mul_sum,div_eq_mul_inv,mul_comm] using hh

end GaussianProjectedAntiConcentration
end ResidualProcesses
