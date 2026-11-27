import Paper0.FKnown

/-! **Audit of assumed hypotheses (17 November 2026): Proposition `prop:F-known`.**

Every hypothesis of `FKnown.F_known` holds in a concrete instance: one observation with its
standard normal law as the sampling space (`e = id`), no fixed-effect columns, `Wh = Vr = I`,
`σ = 1`, one statistic column with the constant statistic, `B = 2`. The statement is
`∃ p : Prop, p` with the conclusion of the audited theorem as witness; the content is the proof
term, in which Lean checks every hypothesis.
-/

open MeasureTheory ProbabilityTheory Matrix

namespace P0
namespace Audit

open ResidualProcesses RandomLMMKernels FKnown

/-- **Audit of `FKnown.F_known`** (`prop:F-known`). -/
theorem F_known_instance : ∃ p : Prop, p :=
  ⟨_,F_known (Ω := Fin 1 → ℝ) (J := Unit) (standardNormalLaw (Fin 1))
    (0 : Matrix (Fin 1) (Fin 0) ℝ) 1 1 (Matrix.one_mul 1) 0 1 one_ne_zero id measurable_id
    HasLaw.id (fun _ _ ↦ 0) measurable_const 2⟩

end Audit
end P0
