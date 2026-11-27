import ResidualProcesses.GaussianRegularity
import Mathlib.Topology.Instances.Rat

/-! Continuous finite-sample paths reduce strict canonical-modulus events
to rational threshold pairs. This supplies measurable real-indexed events
and the same dyadic chaining bound without a finite-pattern hypothesis. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace ContinuousModulus

theorem strict_modulus_iff_rational (ρ : ℝ → ℝ → ℝ) (X : ℝ → ℝ)
    (hρ : Continuous (fun p : ℝ × ℝ ↦ ρ p.1 p.2)) (hX : Continuous X) (r b : ℝ) :
    (∃ s t : ℝ, ρ s t < r ∧ b < |X s-X t|) ↔
      ∃ s t : ℚ, ρ s t < r ∧ b < |X s-X t| := by
  constructor
  · rintro ⟨s,t,hst⟩
    have ho : IsOpen {p : ℝ × ℝ | ρ p.1 p.2 < r ∧ b < |X p.1-X p.2|} :=
      (isOpen_lt hρ continuous_const).inter (isOpen_lt continuous_const
        (((hX.comp continuous_fst).sub (hX.comp continuous_snd)).abs))
    obtain ⟨q,hq⟩ := (Rat.denseRange_cast.prodMap Rat.denseRange_cast).exists_mem_open ho
      ⟨(s,t),hst⟩
    exact ⟨q.1,q.2,hq⟩
  · rintro ⟨s,t,hst⟩
    exact ⟨s,t,hst⟩

theorem strict_modulus_measurable {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Ω → ℝ → ℝ → ℝ) (X : Ω → ℝ → ℝ)
    (hmρ : ∀ s t, Measurable (fun ω ↦ ρ ω s t))
    (hmX : ∀ t, Measurable (fun ω ↦ X ω t))
    (hcρ : ∀ ω, Continuous (fun p : ℝ × ℝ ↦ ρ ω p.1 p.2))
    (hcX : ∀ ω, Continuous (X ω)) (r b : ℝ) :
    MeasurableSet {ω | ∃ s t : ℝ, ρ ω s t < r ∧ b < |X ω s-X ω t|} := by
  simp_rw [strict_modulus_iff_rational _ _ (hcρ _) (hcX _) r b]
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion (fun s ↦ MeasurableSet.iUnion (fun t ↦
    (measurableSet_lt (hmρ s t) measurable_const).inter
      (measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((hmX s).sub (hmX t))))))

theorem continuous_gaussian_modulus
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℝ → ℝ) (hF : ∀ t, 0 ≤ F t ∧ F t ≤ 1)
    (ρ : ℝ → ℝ → ℝ) (hρ0 : ∀ s t, 0 ≤ ρ s t) (hρsym : ∀ s t, ρ s t = ρ t s)
    (hρtri : ∀ s t u, ρ s u ≤ ρ s t+ρ t u)
    (hdom : ∀ s t, (ρ s t)^2 ≤ |F s-F t|)
    (hρc : Continuous (fun p : ℝ × ℝ ↦ ρ p.1 p.2))
    (X : ℝ → Ω → ℝ) (hXc : ∀ ω, Continuous (fun t ↦ X t ω))
    (hX : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω-X t ω)
      (Real.toNNReal ((ρ s t)^2)) P) (K : ℕ) :
    P {ω | ∃ s t : ℝ, ρ s t < 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K < |X s ω-X t ω|} ≤ ENNReal.ofReal (60/(2:ℝ)^K) := by
  simp_rw [strict_modulus_iff_rational _ _ hρc (hXc _) _ _]
  have h := GaussianRegularity.countable_gaussian_modulus
    (P := P) (T := ℚ) (fun t ↦ F t) (fun t ↦ (hF t).1) (fun t ↦ (hF t).2)
    (fun s t ↦ ρ s t) (fun s t ↦ hρ0 s t) (fun s t ↦ hρsym s t)
    (fun s t u ↦ hρtri s t u) (fun s t ↦ hdom s t)
    (fun t ↦ X t) (fun s t ↦ hX s t) K
  rw [GaussianChaining.modulus_budget_eq,GaussianChaining.modulus_failure_eq] at h
  apply le_trans (measure_mono ?_) h
  rintro ω ⟨s,t,hst,hv⟩
  exact ⟨s,t,hst.le,hv⟩

end ContinuousModulus
end ResidualProcesses
