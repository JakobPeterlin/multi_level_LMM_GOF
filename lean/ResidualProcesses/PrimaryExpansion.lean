import ResidualProcesses.PrimaryCorrection
import ResidualProcesses.StochasticBounds

/-! The uniform primary expansion from E1--E4. The coefficient and
estimator may depend arbitrarily on the same data. Stochastic bounds
come from weak convergence and finite-valued measurable coefficients,
not moment or independence assumptions. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace PrimaryExpansion

open BoundedProcesses PrimaryCorrection StochasticBounds

theorem coefficient_score_replacement
    {Ω I p : Type*} [MeasurableSpace Ω] [Fintype p]
    [MeasurableSpace (p → BoundedPath I)] [BorelSpace (p → BoundedPath I)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (An : ℕ → Ω → p → BoundedPath I) (A : Ω → p → BoundedPath I)
    (hA : AEMeasurable A P) (rootError T : ℕ → Ω → p → ℝ)
    (hAn : Small (fun _ ↦ P) (fun n ω ↦ An n ω-A ω))
    (hroot : Small (fun _ ↦ P) (fun n ω ↦ rootError n ω-T n ω))
    (hT : Bounded (fun _ ↦ P) T) :
    Small (fun _ ↦ P) (fun n ω ↦ correction (An n ω) (rootError n ω)-correction (A ω) (T n ω)) := by
  have hr : Bounded (fun _ ↦ P) rootError := by
    simpa only [sub_add_cancel] using
      bounded_add (fun _ ↦ P) _ T (small_bounded (fun _ ↦ P) _ hroot) hT
  have hbA := stationary_bounded P A hA
  have hfirst := small_bilinear (fun _ ↦ P) (fun n ω ↦ An n ω-A ω) rootError
    correction (Fintype.card p : ℝ) (by positivity) correction_norm_le hAn hr
  have hsecond := small_bilinear (fun _ ↦ P) (fun n ω ↦ rootError n ω-T n ω) (fun _ ↦ A)
    (fun t a ↦ correction a t) (Fintype.card p : ℝ) (by positivity)
    (fun t a ↦ (correction_norm_le a t).trans_eq (by ring)) hroot hbA
  have heq (n : ℕ) (ω : Ω) :
      correction (An n ω-A ω) (rootError n ω)+correction (A ω) (rootError n ω-T n ω) =
      correction (An n ω) (rootError n ω)-correction (A ω) (T n ω) := by
    rw [correction_sub_left,correction_sub_right]
    abel
  simpa only [heq] using small_add (fun _ ↦ P) _ _ hfirst hsecond

/-- The uniform expansion uses precisely the coefficient and score
errors and the two plug-in remainders. Weak convergence in E1 supplies
the only stochastic bound needed for the score. -/
theorem primary_uniform_expansion
    {Ω Ω' I p : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype p]
    [MeasurableSpace (p → BoundedPath I)] [BorelSpace (p → BoundedPath I)]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (W fitted Rord Rcov : ℕ → Ω → BoundedPath I)
    (An : ℕ → Ω → p → BoundedPath I) (A : Ω → p → BoundedPath I)
    (hA : AEMeasurable A P) (rootError T : ℕ → Ω → p → ℝ) (Tlim : Ω' → p → ℝ)
    (hT : TendstoInDistribution T atTop Tlim (fun _ ↦ P) Q)
    (hAn : Small (fun _ ↦ P) (fun n ω ↦ An n ω-A ω))
    (hroot : Small (fun _ ↦ P) (fun n ω ↦ rootError n ω-T n ω))
    (hord : Small (fun _ ↦ P) Rord) (hcov : Small (fun _ ↦ P) Rcov)
    (hid : ∀ n ω, fitted n ω = W n ω-correction (An n ω) (rootError n ω)+Rord n ω+Rcov n ω) :
    ∀ ε : ℝ, 0 < ε → Tendsto
      (fun n ↦ P {ω | ε < dist (fitted n ω) (W n ω-correction (A ω) (T n ω))})
      atTop (𝓝 0) := by
  have hcorr := coefficient_score_replacement P An A hA rootError T hAn hroot
    (bounded_of_distribution_limit (fun _ ↦ P) Q T Tlim hT)
  have hneg : Small (fun _ ↦ P) (fun n ω ↦
      -(correction (An n ω) (rootError n ω)-correction (A ω) (T n ω))) := by
    simpa only [StochasticBounds.Small,norm_neg] using hcorr
  have hs := small_add (fun _ ↦ P) _ Rcov (small_add (fun _ ↦ P) _ Rord hneg hord) hcov
  intro ε hε
  have heq (n : ℕ) (ω : Ω) : fitted n ω-(W n ω-correction (A ω) (T n ω)) =
      -(correction (An n ω) (rootError n ω)-correction (A ω) (T n ω))+Rord n ω+Rcov n ω := by
    rw [hid]
    abel
  simpa only [dist_eq_norm,heq] using hs ε hε

/-- The joint finite-dimensional assumption is mapped through the
fixed-effect correction. No joint function-space convergence is assumed. -/
theorem corrected_finite_limit
    {Ω Ω' I p S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype p] [Fintype S]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure Ω') [IsProbabilityMeasure Q]
    (W : ℕ → Ω → BoundedPath I) (An : ℕ → Ω → p → BoundedPath I)
    (T : ℕ → Ω → p → ℝ) (G : Ω' → BoundedPath I)
    (A : Ω' → p → BoundedPath I) (Tlim : Ω' → p → ℝ) (t : S → I)
    (hjoint : TendstoInDistribution
      (fun n ω ↦ ((fun s ↦ W n ω (t s)), T n ω, (fun s j ↦ An n ω j (t s)))) atTop
      (fun ω ↦ ((fun s ↦ G ω (t s)), Tlim ω, (fun s j ↦ A ω j (t s)))) P Q) :
    TendstoInDistribution
      (fun n ω s ↦ (W n ω-correction (An n ω) (T n ω)) (t s)) atTop
      (fun ω s ↦ (G ω-correction (A ω) (Tlim ω)) (t s)) P Q := by
  have hc : Continuous (fun z : (S → ℝ) × (p → ℝ) × (S → p → ℝ) ↦
      fun s ↦ z.1 s-∑ j, z.2.2 s j*z.2.1 j) := by fun_prop
  simpa only [Function.comp_def,lp.coeFn_sub,Pi.sub_apply,correction_apply] using
    hjoint.continuous_comp hc

end PrimaryExpansion
end ResidualProcesses
