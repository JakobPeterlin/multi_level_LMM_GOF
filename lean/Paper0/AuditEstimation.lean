import Paper0.AuditStatistics
import ResidualProcesses.MLREMLGeneralProposition

/-! **Audit of assumed hypotheses (16 November 2026): Proposition `prop:ml-F`.**

`ml_F_smooth_instance`: every hypothesis of `MLREMLGeneralProposition.ml_reml_a_whitened_smooth`
(conditions (E3) and (E4) for the fixed-part process with smooth weights from root-`n` rates)
holds at once for `n = m` observations with independent standard normal errors on one probability
space (an infinite product), the multi-level design without levels, no fixed effects, and
estimates equal to the true parameters.  Like the other `..._instance` theorems with statement
`∃ p : Prop, p`, the content is the proof term, in which Lean checks every hypothesis. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal NNReal

namespace P0
namespace Audit

open ResidualProcesses MLREMLGeneralMultilevel RandomLMMKernels

/-- The multi-level design without levels (no random effects). -/
def noLevels : MultilevelDesign (fun m ↦ m) (Fin 0) (fun _ ↦ Unit) 0 where
  mg := fun _ _ ↦ 0
  J := fun _ ↦ 0
  col := fun _ ↦ Equiv.equivOfIsEmpty _ _
  Z := fun _ l ↦ l.elim0
  E := fun l ↦ l.elim0
  E_symm := fun l ↦ l.elim0

/-- The sample space carrying a standard normal vector of length `m` for every `m`. -/
abbrev ΩN := (m : ℕ) → (Fin m → ℝ)

noncomputable abbrev PN : Measure ΩN := Measure.infinitePi (fun m ↦ standardNormalLaw (Fin m))

theorem bounded_of_zero {Ω E : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup E]
    (P : ℕ → Measure Ω) (X : ℕ → Ω → E) (h : ∀ n ω, X n ω = 0) :
    StochasticBounds.Bounded P X := by
  intro η hη
  exact ⟨1, one_pos, Eventually.of_forall fun n ↦ by simp [h, not_lt.mpr zero_le_one, hη]⟩

/-- **`prop:ml-F`, smooth weights.** -/
theorem ml_F_smooth_instance : ∃ p : Prop, p := by
  have hS : ∀ m : ℕ, (1 : Matrix (Fin m) (Fin m) ℝ) * (1 : Matrix (Fin m) (Fin m) ℝ)ᵀ =
      LMMOracle.relativeCovariance (noLevels.G m)
        (MLREMLGeneralFamily.lam (noLevels.L m) (0 : Fin 0 → ℝ)) := by
    intro m
    simp [LMMOracle.relativeCovariance, LMMOracle.contribution, MLREMLGeneralFamily.lam]
  exact ⟨_, MLREMLGeneralProposition.ml_reml_a_whitened_smooth (Ω := ΩN) (I := Unit) (p := 0)
    (fun _ ↦ 0) 1 one_pos PN (fun m ↦ m) tendsto_id noLevels 0 (fun _ l ↦ l.elim0)
    (fun _ ↦ 0) 0 (fun _ _ j ↦ j.elim0) 0 1 one_pos 0 (fun l ↦ l.elim0)
    (fun m ω ↦ ω m) (fun m ↦ measurable_pi_apply m)
    (fun m ↦ (measurePreserving_eval_infinitePi _ m).map_eq)
    (fun _ ↦ 1) hS (fun _ _ ↦ 0) (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ l ↦ l.elim0)
    (bounded_of_zero _ _ fun _ _ ↦ by simp)
    (bounded_of_zero _ _ fun _ _ ↦ by simp)
    (bounded_of_zero _ _ fun _ _ ↦ by simp)⟩

end Audit
end P0
