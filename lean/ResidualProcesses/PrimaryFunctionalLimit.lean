import ResidualProcesses.PrimaryApproximation
import ResidualProcesses.OuterApproximation
import ResidualProcesses.TightTransformations

/-! The general primary transfer theorem. E2 supplies only joint finite
laws. Tight coefficients, the oracle limit and vanishing plug-in errors
derive finite approximation and the full fitted-process limit. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace PrimaryFunctionalLimit

open BoundedProcesses PrimaryCorrection StochasticBounds PrimaryExpansion
open PrimaryApproximation TightFiniteLimits

theorem estimated_primary_functional_limit
    {Ω Ω' I p : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Nonempty I] [Fintype p]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    [MeasurableSpace (p → BoundedPath I)] [BorelSpace (p → BoundedPath I)]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (W fitted Rord Rcov : ℕ → Ω → BoundedPath I)
    (An : ℕ → Ω → p → BoundedPath I) (A : Ω → p → BoundedPath I)
    (rootError T : ℕ → Ω → p → ℝ)
    (G : Ω' → BoundedPath I) (Alim : Ω' → p → BoundedPath I) (Tlim : Ω' → p → ℝ)
    (hWm : ∀ n t, Measurable (fun ω ↦ W n ω t))
    (hAnm : ∀ n j t, Measurable (fun ω ↦ An n ω j t)) (hTm : ∀ n, Measurable (T n))
    (hA : Measurable A) (hG : Measurable G) (hAlim : Measurable Alim) (hTlim : Measurable Tlim)
    (htA : IsTightMeasureSet {P.map A}) (htG : IsTightMeasureSet {Q.map G})
    (htAlim : IsTightMeasureSet {Q.map Alim})
    (hWlim : ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
      Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean P (W n) f) atTop (𝓝 (∫ ω, f (G ω) ∂Q)))
    (hT : TendstoInDistribution T atTop Tlim (fun _ ↦ P) Q)
    (hAn : StochasticBounds.Small (fun _ ↦ P) (fun n ω ↦ An n ω-A ω))
    (hroot : StochasticBounds.Small (fun _ ↦ P) (fun n ω ↦ rootError n ω-T n ω))
    (hord : StochasticBounds.Small (fun _ ↦ P) Rord) (hcov : StochasticBounds.Small (fun _ ↦ P) Rcov)
    (hjoint : ∀ S : Finset I, TendstoInDistribution
      (fun n ω ↦ ((fun s : S ↦ W n ω s.val), T n ω, (fun (s : S) j ↦ An n ω j s.val))) atTop
      (fun ω ↦ ((fun s : S ↦ G ω s.val), Tlim ω, (fun (s : S) j ↦ Alim ω j s.val)))
      (fun _ ↦ P) Q)
    (hid : ∀ n ω, fitted n ω = W n ω-correction (An n ω) (rootError n ω)+Rord n ω+Rcov n ω) :
    ∃ Y : Ω' → BoundedPath I,
      Measurable Y ∧ IsTightMeasureSet {Q.map Y} ∧
      Y =ᵐ[Q] (fun ω ↦ G ω-correction (Alim ω) (Tlim ω)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto
        (fun n ↦ P {ω | ε < dist (fitted n ω) (W n ω-correction (A ω) (T n ω))}) atTop (𝓝 0)) ∧
      ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
        Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean P (fitted n) f) atTop
          (𝓝 (∫ ω, f (Y ω) ∂Q)) := by
  obtain ⟨Y,hY,htY,heqY⟩ := TightTransformations.corrected_candidate Q G Alim Tlim
    hG hAlim hTlim htG htAlim
  have hexpand := primary_uniform_expansion P Q W fitted Rord Rcov An A hA.aemeasurable
    rootError T Tlim hT hAn hroot hord hcov hid
  refine ⟨Y,hY,htY,heqY,hexpand,?_⟩
  have hbT := bounded_of_distribution_limit (fun _ ↦ P) Q T Tlim hT
  have hWapprox := OuterApproximation.finite_approximation_of_outer_limit (fun _ ↦ P) Q W G
    hG htG hWlim
  let X := fun n ω ↦ W n ω-correction (An n ω) (T n ω)
  let Z := fun n ω ↦ W n ω-correction (A ω) (T n ω)
  have hZapprox : FiniteApproximation (fun _ ↦ P) Z :=
    approximation_sub (fun _ ↦ P) W _ hWapprox (correction_finite_approximation P A hA htA T hbT)
  have hsmall := small_bilinear (fun _ ↦ P) (fun n ω ↦ An n ω-A ω) T correction
    (Fintype.card p : ℝ) (by positivity) correction_norm_le hAn hbT
  have hdist (n : ℕ) (ω : Ω) : dist (X n ω) (Z n ω) =
      ‖correction (An n ω-A ω) (T n ω)‖ := by
    rw [correction_sub_left,dist_eq_norm]
    have heq : X n ω-Z n ω = -(correction (An n ω) (T n ω)-correction (A ω) (T n ω)) := by
      dsimp [X,Z]
      abel
    rw [heq,norm_neg]
  have hXZ : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P {ω | δ < dist (X n ω) (Z n ω)}) atTop (𝓝 0) := by
    intro δ hδ
    simpa only [hdist] using hsmall δ hδ
  have hXapprox := approximation_of_uniform_replacement (fun _ ↦ P) X Z hZapprox hXZ
  have hXm (n : ℕ) (t : I) : Measurable (fun ω ↦ X n ω t) := by
    simp only [X,lp.coeFn_sub,Pi.sub_apply,correction_apply]
    apply (hWm n t).sub
    apply Finset.measurable_sum
    intro j hj
    exact (hAnm n j t).mul ((measurable_pi_apply j).comp (hTm n))
  have hfinite (S : Finset I) : TendstoInDistribution
      (fun n ω (s : S) ↦ X n ω s.val) atTop (fun ω (s : S) ↦ Y ω s.val) (fun _ ↦ P) Q := by
    have hf := corrected_finite_limit (fun _ ↦ P) Q W An T G Alim Tlim
      (fun s : S ↦ s.val) (hjoint S)
    apply hf.congr (fun _ ↦ EventuallyEq.rfl)
    filter_upwards [heqY] with ω hω
    funext s
    exact congrArg (fun z : BoundedPath I ↦ z s.val) hω.symm
  have hXlim := functional_limit_of_finite_approximation (fun _ ↦ P) Q X Y hXm hY htY hXapprox hfinite
  have hZlim : ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
      Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean P (Z n) f) atTop
        (𝓝 (∫ ω, f (Y ω) ∂Q)) := by
    apply OuterWeakConvergence.bounded_continuous_limit_transfer (fun _ ↦ P) Q Z X Y
      (fun g hg ↦ hg.measurable.comp hY) ?_ hXlim
    intro δ hδ
    simpa only [dist_comm] using hXZ δ hδ
  exact OuterWeakConvergence.bounded_continuous_limit_transfer (fun _ ↦ P) Q fitted Z Y
    (fun g hg ↦ hg.measurable.comp hY) hexpand hZlim

end PrimaryFunctionalLimit
end ResidualProcesses
