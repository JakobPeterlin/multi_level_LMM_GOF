import Paper0.FPerturbation
import Paper0.AuditGaussianO

/-! **Audit of assumed hypotheses (17 November 2026): Proposition `prop:F-perturbation`.**

Every hypothesis of `FPerturbation.F_perturbation` holds at once in a concrete instance:
`n + 1` observations, no fixed-effect columns, `V = I` (`Wh = Vr = I`), `σ = 1`, standard normal
errors on one product space (`AuditGaussianO.ΩG`, `PG`), one column with all weights one, the KS
statistic, and the fitted statistics equal to the oracle ones (`Δ_0 = Δ_1 = 0`); the oracle
nondegeneracy (PN) holds with `δ = 1` (`AuditGaussianO.pn_instance`). The statement is
`∃ p : Prop, p` with the conclusion of the audited theorem as witness.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace P0
namespace Audit

open ResidualProcesses ProjectedLikelihood RandomLMMKernels ProjectedStatisticKernel TildeCalibration

/-- **Audit of `FPerturbation.F_perturbation`** (`prop:F-perturbation`). -/
theorem F_perturbation_instance : ∃ p : Prop, p := by
  have h := FPerturbation.F_perturbation (J := Unit) (Ω := ΩG) (fun _ ↦ PG) (fun n ↦ n+1) (fun _ ↦ 0)
    (fun n ↦ Nat.succ_pos n) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ Matrix.one_mul 1)
    (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ one_ne_zero) (fun n ω ↦ ω (n+1))
    (fun n ↦ measurable_pi_apply (n+1))
    (fun n ↦ ⟨(measurable_pi_apply (n+1)).aemeasurable,
      (measurePreserving_eval_infinitePi _ (n+1)).map_eq⟩)
    false (fun _ _ _ _ _ ↦ 1) (fun _ ↦ measurable_const)
    (fun _ _ _ _ _ ↦ ⟨zero_le_one,le_rfl⟩) (fun _ _ _ _ _ ↦ Or.inl (fun _ ↦ le_rfl))
    (fun n ω c ↦ statistic false (fun _ _ ↦ (1 : ℝ))
      ((1 : ℝ)⁻¹ • (noiseProjection ((1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)*
        (0 : Matrix (Fin (n+1)) (Fin 0) ℝ)) (noFixed (n+1)) *ᵥ
        ((1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) *ᵥ ((0 : Matrix (Fin (n+1)) (Fin 0) ℝ) *ᵥ 0+
          (1 : ℝ) • ((1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) *ᵥ ω (n+1)))))))
    (fun n _ ξ _ ↦ statistic false (fun _ _ ↦ (1 : ℝ))
      (noiseProjection ((1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)*
        (0 : Matrix (Fin (n+1)) (Fin 0) ℝ)) (noFixed (n+1)) *ᵥ ξ)) 2
  refine ⟨_,h ?_ ?_ ?_⟩
  · intro η hη
    simp [not_lt.mpr hη.le]
  · intro η hη
    simp [not_lt.mpr hη.le]
  · intro c γ hγ
    refine ⟨1,one_pos,Eventually.of_forall fun n ↦ ?_⟩
    have h10 : (1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)*(0 : Matrix (Fin (n+1)) (Fin 0) ℝ) = 0 :=
      Matrix.mul_zero _
    have he : {ω : ΩG | ¬Nondegenerate false (Matrix.fromCols ((1 : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)*
        (0 : Matrix (Fin (n+1)) (Fin 0) ℝ)) (noFixed (n+1))) (fun _ _ ↦ (1 : ℝ)) 1} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false,not_not]
      rw [h10]
      exact pn_instance n _ (fun _ _ ↦ rfl)
    simp only [he,measure_empty]
    exact ENNReal.ofReal_pos.mpr hγ

end Audit
end P0
