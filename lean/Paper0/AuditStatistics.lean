import Paper0.AuditLimits
import ResidualProcesses.PValues
import ResidualProcesses.MonteCarlo
import ResidualProcesses.DataDrivenRanks
import ResidualProcesses.WeakRankCalibration
import ResidualProcesses.MeanFunction
import ResidualProcesses.Consistency

/-! **Audit of assumed hypotheses (16 November 2026): statistics, `p`-values, ranks, detection.**

Concrete instances in which every hypothesis of the formal counterpart holds at once.

* `pvalue_instance`: `PValues.pvalue_uniform` (Proposition `prop:pvalues`(iii)) for a standard
  normal statistic, its exact `p`-value and the standard normal limit law.
* `mc_instance`: `MonteCarlo.mc_rejection_limit` (the Monte Carlo part of `prop:pvalues`(iii))
  with standard normal secondary statistics, so that the conditional exceedance probability is
  exactly `1 − Φ(T)`.
* `rank_instance`: `DataDrivenRanks.exchangeable_rank_bounds` (Proposition
  `prop:finite-rank-main`) for the point mass at the zero array (all entries tied, `g = |ι|`).
* `minp_instance`: `WeakRankCalibration.minp_exchangeable` (Proposition `prop:finite-rank-main`
  for the minimum-`p` value of `B + 1` exchangeable rows over five scales) for the point mass at
  the zero array; its no-ties premise is part of the conclusion (an implication), not a hypothesis.
* `mean_function_instance`: `MeanFunction.mean_function_indicator` (Proposition
  `prop:mean-function`) with `Ω = 0`.
* `power_instance`: `Consistency.consistency_projected_indicator` (Theorem `thm:power`) for
  deterministic paths with `n → ∞`, no fixed effects, the mean function `1` and `c = 1/2`.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal NNReal

namespace P0
namespace Audit

open ResidualProcesses PValues OuterWeakConvergence OuterExpectation

theorem cdfReal_gaussian : cdfReal (gaussianReal 0 1) = cdf (gaussianReal 0 1) := by
  funext x; rw [cdf_eq_real]; rfl

theorem cdfReal_gaussian_continuous : Continuous (cdfReal (gaussianReal 0 1)) := by
  rw [cdfReal_gaussian]; exact GaussianCDF.continuous_gaussian_cdf 0 1 one_ne_zero

theorem upperMean_id (h : BoundedContinuousFunction ℝ ℝ) :
    boundedUpperMean (gaussianReal 0 1) (fun x : ℝ ↦ x) h = ∫ x, h x ∂gaussianReal 0 1 :=
  bounded_upper_mean_eq_integral _ _ h h.continuous.measurable

/-- **`prop:pvalues`(iii), ideal `p`-value.** All hypotheses of `pvalue_uniform` hold for the
standard normal statistic `T = x` on `(ℝ, N(0,1))`, its exact `p`-value `1 − Φ(T)` and `ρ = N(0,1)`. -/
theorem pvalue_instance (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun _ : ℕ ↦ upperMean (gaussianReal 0 1)
      (Set.indicator {x : ℝ | 1 - cdfReal (gaussianReal 0 1) x ≤ α} (fun _ ↦ (1 : ℝ)))) atTop (𝓝 α) :=
  (pvalue_uniform (gaussianReal 0 1) (fun _ x ↦ x) (fun _ x ↦ 1 - cdfReal (gaussianReal 0 1) x)
    (gaussianReal 0 1) cdfReal_gaussian_continuous
    (fun h ↦ by simp only [upperMean_id]; exact tendsto_const_nhds)
    (fun ε hε ↦ by simp [not_lt.mpr hε.le]) hα).1

/-- The exceedance probability of a standard normal secondary statistic is `1 − Φ`. -/
theorem exceedance_eq (x : ℝ) :
    (gaussianReal 0 1).real {ξ | x ≤ ξ} = 1 - cdfReal (gaussianReal 0 1) x := by
  have : NullSingletonClass (gaussianReal 0 (1 : ℝ≥0)) := nullSingletonClass_gaussianReal one_ne_zero
  have h1 : {ξ : ℝ | x ≤ ξ} = (Set.Iio x)ᶜ := by ext; simp
  rw [h1, measureReal_compl measurableSet_Iio, probReal_univ, cdfReal,
    ← measureReal_congr Iio_ae_eq_Iic]

/-- **`prop:pvalues`(iii), Monte Carlo `p`-value with fixed `B`.** All hypotheses of
`mc_rejection_limit` hold with standard normal primary and secondary statistics. -/
theorem mc_instance (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (B : ℕ) :
    Tendsto (fun _ : ℕ ↦ upperMean (gaussianReal 0 1) (fun x ↦
        (Measure.pi (fun _ : Fin B ↦ gaussianReal 0 1)).real
          {ξs | Consistency.mcPValue B x (fun ξ : ℝ ↦ ξ) ξs ≤ α}))
      atTop (𝓝 ((Nat.floor (α * ((B : ℝ) + 1)) : ℝ) / ((B : ℝ) + 1))) :=
  MonteCarlo.mc_rejection_limit (gaussianReal 0 1) (Ξ := fun _ ↦ ℝ) (fun _ ↦ gaussianReal 0 1)
    (fun _ _ ξ ↦ ξ) (fun _ _ ↦ measurable_id) (fun _ x ↦ x) (gaussianReal 0 1)
    cdfReal_gaussian_continuous (fun h ↦ by simp only [upperMean_id]; exact tendsto_const_nhds)
    (fun ε hε ↦ by simp [exceedance_eq, not_lt.mpr hε.le]) hα B

/-- **`prop:finite-rank-main`.** The hypotheses of `exchangeable_rank_bounds` hold for the point
mass at the zero array (exchangeable; every tie class has at most `|ι|` members). -/
theorem rank_instance (k : ℕ) (hk : k ≤ 2) :
    ((k : ℝ≥0∞) + 1) ≤ (2 : ℝ≥0∞) * Measure.dirac (0 : Fin 2 → ℝ)
        {M | DataDrivenRanks.rank M 0 ≤ k} + 2 ∧
      (2 : ℝ≥0∞) * Measure.dirac (0 : Fin 2 → ℝ) {M | DataDrivenRanks.rank M 0 ≤ k} ≤ k := by
  have h := DataDrivenRanks.exchangeable_rank_bounds (ι := Fin 2) (Measure.dirac 0)
    (fun σ ↦ by rw [MeasureTheory.Measure.map_dirac' (by fun_prop)]; rfl) 0 k 2 (by simpa using hk)
    (Eventually.of_forall fun M v ↦ by simpa using Finset.card_le_univ (DataDrivenRanks.tieClass M v))
  simpa using h

/-- **`prop:finite-rank-main`.** The hypotheses of `minp_exchangeable` (exchangeable rows,
`0 ≤ α < 1`) hold for the point mass at the zero array of `B + 1` rows and five scales. -/
theorem minp_instance (B : ℕ) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (Measure.dirac (0 : Fin (B + 1) → Fin 5 → ℝ)).real
        {V | (DataDrivenRanks.rank (FiniteRankCalibration.scaleScore V) 0 : ℝ) / (B + 1 : ℕ) ≤ α} ≤
      (⌊α * (B + 1 : ℕ)⌋₊ : ℝ) / (B + 1 : ℕ) :=
  (WeakRankCalibration.minp_exchangeable B (Measure.dirac 0)
    (fun σ ↦ by rw [MeasureTheory.Measure.map_dirac' (by fun_prop)]; rfl) hα0 hα1).1

/-- **`prop:mean-function`.** The hypothesis `Ω ⪰ 0` of `mean_function_indicator` holds for
`Ω = 0` (any design, bias and fitted-value maps). -/
theorem mean_function_instance {n : ℕ} {κ : Type*} [Fintype κ] (B J : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) κ ℝ) (β : κ → ℝ) (μ : Fin n → ℝ) (σ t : ℝ) :
    MeanFunction.meanFunction (fun x ↦ threshold x 0) B J 0 X β μ σ t =
      (∑ i, (MeanFunction.bias B X β μ σ i *
          (RandomLMMKernels.standardNormalLaw (Fin n)).real
            {ξ | MeanFunction.fitted J 0 X β μ ξ i ≤ t}
        - MeanFunction.markCovariance B J 0 σ i *
          gaussianPDFReal (MeanFunction.condMean J X β μ i)
            (MeanFunction.condVariance J 0 i).toNNReal t)) / n :=
  MeanFunction.mean_function_indicator B J 0 X β μ σ PosSemidef.zero t

/-- The bounded path with value `a` at the single threshold. -/
noncomputable def constPath (a : ℝ) : BoundedProcesses.BoundedPath Unit := lp.single ∞ () a

theorem constPath_apply (a : ℝ) (t : Unit) : constPath a t = a := by
  cases t; simp [constPath]

/-- **`thm:power`.** All hypotheses of `consistency_projected_indicator` ((S0), (P0), (S1),
`√n → ∞`, (P1)–(P3)) hold at once for the deterministic primary path `√n` at the single
threshold (mean function `1`, `c = 1/2`, `n = m + 1` observations, no fixed effects, a point
mass as sample space). -/
theorem power_instance : ∃ p : Prop, p := by
  have hsq : ∀ m : ℕ, Real.sqrt ((m : ℝ) + 1) / Real.sqrt ((m : ℝ) + 1) - 1 = 0 := fun m ↦ by
    rw [div_self (by positivity), sub_self]
  have h0 : ∀ x : Fin 0 → ℝ, ‖x‖ = 0 := fun x ↦ by rw [Subsingleton.elim x 0, norm_zero]
  have h0' : ∀ x : Fin 0 → BoundedProcesses.BoundedPath Unit, ‖x‖ = 0 :=
    fun x ↦ by rw [Subsingleton.elim x 0, norm_zero]
  exact ⟨_, Consistency.consistency_projected_indicator (Ω := Unit) (I := Unit) (q := Fin 0)
    (E := fun _ ↦ Unit) (fun _ ↦ 0) (fun m ↦ m + 1) (fun _ ↦ 0) (Measure.dirac ())
    (fun _ _ ↦ ()) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 1)
    (fun _ _ ↦ 0) (fun _ _ _ ↦ 0)
    (fun m _ ↦ constPath (Real.sqrt ((m + 1 : ℕ) : ℝ)))
    (fun m _ ↦ constPath (Real.sqrt ((m + 1 : ℕ) : ℝ))) (fun _ _ _ ↦ 1) (fun _ _ ↦ ())
    (1 / 2) (by norm_num)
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
