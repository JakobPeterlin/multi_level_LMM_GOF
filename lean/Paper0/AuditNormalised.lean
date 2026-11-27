import Paper0.AuditStatistics
import Paper0.NormalisedSecondary

/-! **Audit of assumed hypotheses (17 November 2026): the secondary and consistency theorems with
the normalisation `M_n`** (`NormalisedSecondary`). The instances of `AuditLimits.secondary_instance`
and `AuditStatistics.power_instance`, with `M_n = M_n⁻¹ = I`: every hypothesis of
`secondary_projected_indicator_N` and `consistency_projected_indicator_N` holds at once. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal NNReal

namespace P0
namespace Audit

open ResidualProcesses LMMOracle LMMFiniteLaws LMMFiniteIndicators MixedGaussianConstruction
open GaussianMatrixTransforms RandomLMMKernels LMMGlobalOracle LMMIndicatorOracle
open PValues OuterWeakConvergence OuterExpectation

theorem secondary_N_instance : ∃ p : Prop, p := by
  have hU : ∀ ω : Ω1, (fun _ ↦ (1 : ℝ)) + predictor G1 0 0 *ᵥ ω = fun _ ↦ (1 : ℝ) := by
    intro ω; rw [predictor_zero]; simp
  have hZ : ∀ (c : ℝ) (v : Ω1), (c • GeneralProjection.residualMatrix G1) *ᵥ v = 0 := by
    intro c v; rw [residual_G1, smul_zero, zero_mulVec]
  have h2 : ∀ a : ℝ, a + a - 2 * a = 0 := fun a ↦ by ring
  exact ⟨_, NormalisedSecondary.secondary_projected_indicator_N (Ω := Ω1) (I := Unit)
    (E := fun _ ↦ Unit) (q := Fin 0) (Eenv := Unit) (Ω' := Ω1) totallyBounded_unit
    (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1) P1
    (fun _ _ ↦ ()) (fun _ z ↦ z) (fun _ ↦ measurable_const) (fun _ ↦ measurable_id)
    (fun _ _ ↦ G1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ fun _ ↦ 1)
    (fun _ ↦ measurable_const) (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)
    (fun _ ↦ measurable_const) (fun _ ↦ measurable_const) (fun _ ↦ model_hypothesis G1)
    (fun _ ↦ fixedKernel G1 (fun _ ↦ 1) (fun _ ↦ (0 : ℝ))) (fun _ _ ↦ measurable_const)
    (fun S ↦ Eventually.of_forall fun _ ↦ by
      rw [← kernel_eq]; exact weighted_covariance_posSemidef _ _)
    (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ fun _ ↦ 1)
    (fun _ ↦ ()) measurable_const (Kernel.const Unit P1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    measurable_const measurable_const measurable_const (fun _ _ _ ↦ 0) (fun _ _ ↦ measurable_const)
    (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ Matrix.one_mul 1)
    (fun S ↦ by
      intro ε hε
      have hk := kernel_eq G1 (fun _ ↦ (1 : ℝ)) (fun _ : Unit ↦ (0 : ℝ)) S
      simp only [hU] at hk ⊢
      rw [hk]
      simp [not_le.mpr hε])
    (fun _ ↦ Eventually.of_forall fun _ s v ↦ by
      cases s; cases v; simp [canonicalMetric])
    (fun r hr ↦ by simp [not_lt.mpr hr.le])
    (tight_const _ _)
    (fun S ↦ by
      convert tendstoInDistribution_const_value P1 ((P1.map fun _ ↦ ()) ⊗ₘ Kernel.const Unit P1)
        (fun _ : S ↦ (0 : ℝ)) using 2
      · beta_reduce
        funext ω s
        simp only [hZ, oraclePath_zero]
        rfl
      · rfl)
    (by simp [PosSemidef.zero])
    (fun η hη ↦ ⟨0, by simp⟩)
    (fun ε η hε hη ↦ by
      have : ∀ x : Fin 0 → ℝ, ‖x‖ = 0 := fun x ↦ by rw [Subsingleton.elim x 0, norm_zero]
      simp [this, not_lt.mpr hε.le])
    (fun S ε hε ↦ by
      have hl : ∀ (v : Matrix (Fin 1) (Fin 1) ℝ) (ξ : Fin 1 → ℝ),
          SecondaryProcesses.leadingMarks (GeneralProjection.residualMatrix G1) v ξ = 0 := by
        intro v ξ; simp [SecondaryProcesses.leadingMarks, residual_G1]
      simp only [hl, oraclePath_zero]
      simp [Kernel.const_apply, integral_const, not_lt.mpr hε.le])
    (small_of_zero _ _ fun _ _ ↦ Subsingleton.elim _ _)
    (Eventually.of_forall fun _ j ↦ Fin.elim0 j)
    (fun _ ↦ Eventually.of_forall fun _ s v ↦ by
      cases s; cases v; simp [SecondaryProcesses.secondarySemimetricSq, h2])
    (fun r hr ↦ by simp [not_lt.mpr hr.le])
    1 one_pos⟩


theorem power_N_instance : ∃ p : Prop, p := by
  have hsq : ∀ m : ℕ, Real.sqrt ((m : ℝ) + 1) / Real.sqrt ((m : ℝ) + 1) - 1 = 0 := fun m ↦ by
    rw [div_self (by positivity), sub_self]
  have h0 : ∀ x : Fin 0 → ℝ, ‖x‖ = 0 := fun x ↦ by rw [Subsingleton.elim x 0, norm_zero]
  have h0' : ∀ x : Fin 0 → BoundedProcesses.BoundedPath Unit, ‖x‖ = 0 :=
    fun x ↦ by rw [Subsingleton.elim x 0, norm_zero]
  exact ⟨_, NormalisedSecondary.consistency_projected_indicator_N (Ω := Unit) (I := Unit) (q := Fin 0)
    (E := fun _ ↦ Unit) (fun _ ↦ 0) (fun m ↦ m + 1) (fun _ ↦ 0) (Measure.dirac ())
    (fun _ _ ↦ ()) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 1)
    (fun _ _ ↦ 0) (fun _ _ _ ↦ 0)
    (fun m _ ↦ constPath (Real.sqrt ((m + 1 : ℕ) : ℝ)))
    (fun m _ ↦ constPath (Real.sqrt ((m + 1 : ℕ) : ℝ))) (fun _ _ _ ↦ 1) (fun _ _ ↦ ())
    (1 / 2) (by norm_num) (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ ↦ Matrix.one_mul 1)
    (by simp [PosSemidef.zero])
    (fun η hη ↦ ⟨1, one_pos, Eventually.of_forall fun _ ↦ by simp [h0', hη]⟩)
    (fun η hη ↦ ⟨0, by simp [h0]⟩)
    (fun ε η hε hη ↦ by simp [h0, not_lt.mpr hε.le])
    (by
      have : (fun m : ℕ ↦ Real.sqrt ((m + 1 : ℕ) : ℝ)) =
          Real.sqrt ∘ (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) := rfl
      rw [this]
      exact Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    (by norm_num)
    (fun ε hε ↦ by simp [constPath_apply, hsq, not_lt.mpr hε.le])
    (fun ε hε ↦ by simp [not_lt.mpr hε.le])⟩

end Audit
end P0
