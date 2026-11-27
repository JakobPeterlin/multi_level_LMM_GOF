import ResidualProcesses.Consistency
import ResidualProcesses.FiniteGridStatistics

/-! **Theorem `thm:power` for the implemented Kolmogorov–Smirnov statistic.**

The implemented statistic is the maximum of the path over the fitted
ordering values, a finite grid that depends on the data and grows with the
sample. For indicator weights that maximum is the whole-line supremum
(`lem:implemented-indicator`), so `Consistency` already covers it. For a
finite smoothing scale it can be smaller, and the divergence of the
whole-line supremum does not by itself give the divergence of the
implemented statistic.

Condition (P1-G), visibility on the fitted grid: some data-dependent grid
point `g_n` has `n^{-1/2}|Ŵ_n(g_n) − Ŵ_n(t_n)| → 0` in probability, where
`t_n` is the threshold of (P1). Under (P1)–(P3) and (P1-G) the grid
statistic exceeds `(c/2)√n` with probability tending to one. The grid
statistic of a reference path is bounded by its whole-line supremum, so the
conditional tightness of `Consistency.secondary_statistic_tight` transfers,
and the conditional `p`-value and the Monte Carlo `p`-value of the
implemented test tend to zero in probability.

The grid has `N m` points, which are elements of the index set `I` of the
paths; the fitted-value grid of the paper is the case in which the
thresholds of these points are the `N m` fitted ordering values. Nothing
below uses that special case, so the results hold for every data-dependent
grid of that size. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Finset
open scoped ENNReal NNReal BigOperators MatrixOrder

set_option autoImplicit false

namespace ResidualProcesses
namespace FittedGridConsistency

open BoundedProcesses PrimaryCorrection SecondaryProcesses StochasticBounds SecondaryIndicator
open Consistency

section Abstract

variable {Ω I : Type*} {Ξ : ℕ → Type*} [MeasurableSpace Ω] [∀ m, MeasurableSpace (Ξ m)]

/-- The values of a path at the points of a finite grid. Its supremum norm
is the implemented Kolmogorov–Smirnov statistic. -/
def gridValues {N : ℕ} (f : BoundedPath I) (g : Fin N → I) : Fin N → ℝ := fun i ↦ f (g i)

/-- A grid value is bounded by the grid statistic. -/
theorem abs_gridValues_le_norm {N : ℕ} (f : BoundedPath I) (g : Fin N → I) (i : Fin N) :
    |f (g i)| ≤ ‖gridValues f g‖ := by
  have h := norm_le_pi_norm (gridValues f g) i
  simpa only [gridValues, Real.norm_eq_abs] using h

/-- The grid statistic is at most the whole-line supremum. -/
theorem norm_gridValues_le {N : ℕ} (f : BoundedPath I) (g : Fin N → I) :
    ‖gridValues f g‖ ≤ ‖f‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg f)]
  intro i
  simpa only [gridValues, Real.norm_eq_abs] using abs_apply_le_norm f (g i)

theorem abs_div_sub_div (x y r : ℝ) (hr : 0 < r) : |x/r-y/r| = |x-y|/r := by
  rw [← sub_div, abs_div, abs_of_pos hr]

/-- The deterministic inequality behind the divergence: concentration,
plug-in and grid visibility each cost `c/6`. Here `wg` and `wt` are the
fitted path at the grid point and at the threshold, `a` is the oracle path
at the threshold, `mm` the mean function there and `r = √n`. -/
theorem grid_lower_bound (wg wt a mm r c : ℝ) (hr : 0 < r) (hm : c ≤ |mm|)
    (hcon : |a/r-mm| ≤ c/6) (hplug : |wt-a|/r ≤ c/6) (hvis : |wg-wt|/r ≤ c/6) :
    (c/2)*r ≤ |wg| := by
  have h1 : |mm|-|a/r| ≤ |a/r-mm| := by
    rw [abs_sub_comm (a/r) mm]
    exact abs_sub_abs_le_abs_sub mm (a/r)
  have h2 : |a/r|-|wt/r| ≤ |wt-a|/r := by
    rw [← abs_div_sub_div wt a r hr, abs_sub_comm (wt/r) (a/r)]
    exact abs_sub_abs_le_abs_sub (a/r) (wt/r)
  have h3 : |wt/r|-|wg/r| ≤ |wg-wt|/r := by
    rw [← abs_div_sub_div wg wt r hr, abs_sub_comm (wg/r) (wt/r)]
    exact abs_sub_abs_le_abs_sub (wt/r) (wg/r)
  have h4 : c/2 ≤ |wg/r| := by linarith
  rw [abs_div, abs_of_pos hr] at h4
  exact (le_div_iff₀ hr).mp h4

/-- **The implemented statistic diverges** under (P1)–(P3) and (P1-G): on
the complement of four vanishing events,
`max_i |Ŵ(g_i)| ≥ |Ŵ(g_n)| ≥ (c/2)√n`. The grid and the witness `index`
may depend on the data. -/
theorem primary_grid_statistic_diverges (P : Measure Ω) (N : ℕ → ℕ)
    (What Wstar : ℕ → Ω → BoundedPath I) (mfun : ℕ → Ω → I → ℝ) (tn : ℕ → Ω → I)
    (grid : (m : ℕ) → Ω → Fin (N m) → I) (index : (m : ℕ) → Ω → Fin (N m))
    (c : ℝ) (hc : 0 < c)
    (hP1 : Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0))
    (hP2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0))
    (hP3 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0))
    (hG : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |What m ω (grid m ω (index m ω))-What m ω (tn m ω)|/Real.sqrt (N m)})
      atTop (𝓝 0)) :
    Tendsto (fun m ↦ P {ω | ‖gridValues (What m ω) (grid m ω)‖ < (c/2)*Real.sqrt (N m)})
      atTop (𝓝 0) := by
  refine transfer_off_bad P _
    (fun m ↦ {ω | |mfun m ω (tn m ω)| < c} ∪
      {ω | c/6 < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|} ∪
      {ω | c/6 < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)})
    (fun m ↦ {ω | c/6 <
      |What m ω (grid m ω (index m ω))-What m ω (tn m ω)|/Real.sqrt (N m)})
    ?_ ?_ (hG (c/6) (by positivity))
  · intro m ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon
    obtain ⟨⟨⟨hm, hs⟩, hd⟩, hv⟩ := hcon
    change ‖gridValues (What m ω) (grid m ω)‖ < (c/2)*Real.sqrt (N m) at hω
    have hr : 0 < Real.sqrt (N m : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (index m ω).pos)
    have hp : |What m ω (tn m ω)-Wstar m ω (tn m ω)|/Real.sqrt (N m) ≤ c/6 := by
      have h' : |What m ω (tn m ω)-Wstar m ω (tn m ω)| ≤ ‖What m ω-Wstar m ω‖ := by
        have h := abs_apply_le_norm (What m ω-Wstar m ω) (tn m ω)
        simpa using h
      exact (div_le_div_of_nonneg_right h' hr.le).trans hd
    have hb := grid_lower_bound (What m ω (grid m ω (index m ω))) (What m ω (tn m ω))
      (Wstar m ω (tn m ω)) (mfun m ω (tn m ω)) (Real.sqrt (N m)) c hr hm hs hp hv
    have hle := abs_gridValues_le_norm (What m ω) (grid m ω) (index m ω)
    linarith
  · exact tendsto_zero_of_subset_union₃ P _
      (fun m ↦ {ω | |mfun m ω (tn m ω)| < c})
      (fun m ↦ {ω | c/6 < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|})
      (fun m ↦ {ω | c/6 < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)})
      (fun _ ↦ le_rfl) hP1 (hP2 (c/6) (by positivity)) (hP3 (c/6) (by positivity))

/-- When the grid statistic attains the whole-line supremum, as it does for
indicator weights (`lem:implemented-indicator`), (P1)–(P3) suffice and
(P1-G) is not needed. -/
theorem primary_grid_statistic_diverges_of_attained (P : Measure Ω) (N : ℕ → ℕ)
    (What Wstar : ℕ → Ω → BoundedPath I) (mfun : ℕ → Ω → I → ℝ) (tn : ℕ → Ω → I)
    (grid : (m : ℕ) → Ω → Fin (N m) → I) (c : ℝ) (hc : 0 < c)
    (hatt : ∀ m ω, ‖What m ω‖ ≤ ‖gridValues (What m ω) (grid m ω)‖)
    (hP1 : Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0))
    (hP2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0))
    (hP3 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0)) :
    Tendsto (fun m ↦ P {ω | ‖gridValues (What m ω) (grid m ω)‖ < (c/2)*Real.sqrt (N m)})
      atTop (𝓝 0) := by
  have h := primary_statistic_diverges P N What Wstar mfun tn c hc hP1 hP2 hP3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    (fun m ↦ measure_mono ?_)
  intro ω hω
  exact lt_of_le_of_lt (hatt m ω) hω

/-- **Conditional tightness transfers to the grid statistic**, which is
bounded by the whole-line supremum of the same reference path. -/
theorem grid_tight_of_path_tight (P : Measure Ω) (ν : (m : ℕ) → Measure (Ξ m)) (N : ℕ → ℕ)
    (Wsec : (m : ℕ) → Ω → Ξ m → BoundedPath I) (grid : (m : ℕ) → Ω → Fin (N m) → I)
    (h : ∀ η η' : ℝ, 0 < η → 0 < η' → ∃ R : ℝ, ∀ᶠ m in atTop,
      P {ω | ENNReal.ofReal η < ν m {ξ | R < ‖Wsec m ω ξ‖}} < ENNReal.ofReal η') :
    ∀ η η' : ℝ, 0 < η → 0 < η' → ∃ R : ℝ, ∀ᶠ m in atTop,
      P {ω | ENNReal.ofReal η <
        ν m {ξ | R < ‖gridValues (Wsec m ω ξ) (grid m ω)‖}} < ENNReal.ofReal η' := by
  intro η η' hη hη'
  obtain ⟨R, hR⟩ := h η η' hη hη'
  refine ⟨R, hR.mono fun m hm ↦ lt_of_le_of_lt (measure_mono ?_) hm⟩
  intro ω hω
  change ENNReal.ofReal η < ν m {ξ | R < ‖gridValues (Wsec m ω ξ) (grid m ω)‖} at hω
  change ENNReal.ofReal η < ν m {ξ | R < ‖Wsec m ω ξ‖}
  refine lt_of_lt_of_le hω (measure_mono ?_)
  intro ξ hξ
  change R < ‖gridValues (Wsec m ω ξ) (grid m ω)‖ at hξ
  change R < ‖Wsec m ω ξ‖
  exact lt_of_lt_of_le hξ (norm_gridValues_le _ _)

/-- A real number as a path on a one-point index set, so that the rank
arguments of `Consistency`, which are stated for supremum norms of paths,
apply to arbitrary scalar statistics. -/
noncomputable def statisticPath (x : ℝ) : BoundedPath Unit :=
  embedFinite (fun i : Unit ↦ i) (fun _ : Unit ↦ x)

theorem statisticPath_norm (x : ℝ) : ‖statisticPath x‖ = |x| := by
  apply le_antisymm
  · apply lp.norm_le_of_forall_le (abs_nonneg x)
    intro i
    exact le_rfl
  · exact abs_apply_le_norm (statisticPath x) ()

/-- **The conditional `p`-value of the implemented test tends to zero in
probability** when its statistic diverges and the reference grid statistic
is conditionally tight. -/
theorem grid_pvalue_tendsto_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : (m : ℕ) → Measure (Ξ m)) [∀ m, IsProbabilityMeasure (ν m)] (N : ℕ → ℕ)
    (What : ℕ → Ω → BoundedPath I) (Wsec : (m : ℕ) → Ω → Ξ m → BoundedPath I)
    (grid : (m : ℕ) → Ω → Fin (N m) → I) (c : ℝ) (hc : 0 < c)
    (hN : Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop)
    (hprim : Tendsto (fun m ↦ P {ω |
      ‖gridValues (What m ω) (grid m ω)‖ < (c/2)*Real.sqrt (N m)}) atTop (𝓝 0))
    (htight : ∀ η η' : ℝ, 0 < η → 0 < η' → ∃ R : ℝ, ∀ᶠ m in atTop,
      P {ω | ENNReal.ofReal η <
        ν m {ξ | R < ‖gridValues (Wsec m ω ξ) (grid m ω)‖}} < ENNReal.ofReal η') :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      ν m {ξ | ‖gridValues (What m ω) (grid m ω)‖ ≤
        ‖gridValues (Wsec m ω ξ) (grid m ω)‖}}) atTop (𝓝 0) := by
  have hp := pvalue_tendsto_zero P ν N
    (fun m ω ↦ statisticPath ‖gridValues (What m ω) (grid m ω)‖)
    (fun m ω ξ ↦ statisticPath ‖gridValues (Wsec m ω ξ) (grid m ω)‖) c hc hN
  have hp' := hp (by simpa only [statisticPath_norm, abs_norm] using hprim)
    (by simpa only [statisticPath_norm, abs_norm] using htight)
  simpa only [statisticPath_norm, abs_norm] using hp'

/-- **The Monte Carlo `p`-value of the implemented test rejects with
probability tending to one** at any level `α` with `α(B+1) ≥ 1`. -/
theorem grid_mc_pvalue_rejects (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : (m : ℕ) → Measure (Ξ m)) [∀ m, IsProbabilityMeasure (ν m)] (N : ℕ → ℕ)
    (What : ℕ → Ω → BoundedPath I) (Wsec : (m : ℕ) → Ω → Ξ m → BoundedPath I)
    (grid : (m : ℕ) → Ω → Fin (N m) → I)
    (hp : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      ν m {ξ | ‖gridValues (What m ω) (grid m ω)‖ ≤
        ‖gridValues (Wsec m ω ξ) (grid m ω)‖}}) atTop (𝓝 0))
    (B : ℕ) (α : ℝ) (hα : 1 ≤ α*((B:ℝ)+1)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      Measure.pi (fun _ : Fin B ↦ ν m) {ξs | α <
        mcPValue B ‖gridValues (What m ω) (grid m ω)‖
          (fun ξ ↦ ‖gridValues (Wsec m ω ξ) (grid m ω)‖) ξs}}) atTop (𝓝 0) := by
  have h := mc_pvalue_rejects P ν
    (fun m ω ↦ statisticPath ‖gridValues (What m ω) (grid m ω)‖)
    (fun m ω ξ ↦ statisticPath ‖gridValues (Wsec m ω ξ) (grid m ω)‖)
  have h' := h (by simpa only [statisticPath_norm, abs_norm] using hp) B α hα
  simpa only [statisticPath_norm, abs_norm] using h'

/-- **Visibility from a Lipschitz weight.** For a weight `σ` with Lipschitz
constant `L`, two thresholds `g` and `t`, ordering values `y` and marks `e`,
`|Σ_i {σ(y_i − g) − σ(y_i − t)} e_i| ≤ L |g − t| Σ_i |e_i|`. Divided by `n`
this is the sufficient condition for (P1-G) at a finite scale. -/
theorem lipschitz_visibility {N : ℕ} (σ : ℝ → ℝ) (L : ℝ)
    (hL : ∀ x y : ℝ, |σ x-σ y| ≤ L * |x-y|) (y e : Fin N → ℝ) (g t : ℝ) :
    |∑ i, (σ (y i-g)-σ (y i-t))*e i| ≤ L * |g-t| * ∑ i, |e i| := by
  calc
    |∑ i, (σ (y i-g)-σ (y i-t))*e i| ≤ ∑ i, |(σ (y i-g)-σ (y i-t))*e i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, L * |g-t| * |e i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      have h := hL (y i-g) (y i-t)
      have h2 : y i-g-(y i-t) = t-g := by ring
      rw [h2, abs_sub_comm t g] at h
      exact h
    _ = L * |g-t| * ∑ i, |e i| := by rw [Finset.mul_sum]

end Abstract

section Concrete

open LMMOracle GeneralProjection LMMWhitening LMMGlobalOracle RandomLMMKernels SmoothWeights

variable {Ω I q : Type*} {E : ℕ → Type*} [MeasurableSpace Ω] [Fintype q] [DecidableEq q]

/-- The hypotheses of `Consistency.consistency_of_secondary` together with
(P1-G); the conclusion is the vanishing of the conditional `p`-value of
the implemented Kolmogorov–Smirnov test. -/
theorem grid_consistency_of_secondary (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ)
    (Wlead Wsec : (m : ℕ) → Ω → (Fin (N m) → ℝ) → BoundedPath I)
    (Ahat : ℕ → Ω → q → BoundedPath I)
    (Ssharp Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ) (Bad : ℕ → Set Ω)
    (What Wstar : ℕ → Ω → BoundedPath I) (mfun : ℕ → Ω → I → ℝ) (tn : ℕ → Ω → I)
    (grid : (m : ℕ) → Ω → Fin (N m) → I) (index : (m : ℕ) → Ω → Fin (N m))
    (c : ℝ) (hc : 0 < c)
    (hBad : Tendsto (fun m ↦ P (Bad m)) atTop (𝓝 0))
    (hsup : ∀ m ω, ω ∉ Bad m → ∀ K : ℕ, standardNormalLaw (Fin (N m))
      {ξ | ∃ s, 96*(K:ℝ)+160 < |Wlead m ω ξ s|} ≤ ENNReal.ofReal (60/(2:ℝ)^K))
    (hid : ∀ m ω, ω ∉ Bad m → ∀ ξ, Wsec m ω ξ = Wlead m ω ξ-correction (Ahat m ω) (Ssharp m ω ξ))
    (hA : Bounded (fun _ ↦ P) Ahat)
    (hS1t : ∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < standardNormalLaw (Fin (N m)) {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0))
    (hS1l : ∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < standardNormalLaw (Fin (N m))
        {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0))
    (hN : Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop)
    (hP1 : Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0))
    (hP2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0))
    (hP3 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0))
    (hG : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |What m ω (grid m ω (index m ω))-What m ω (tn m ω)|/Real.sqrt (N m)})
      atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      standardNormalLaw (Fin (N m)) {ξ | ‖gridValues (What m ω) (grid m ω)‖ ≤
        ‖gridValues (Wsec m ω ξ) (grid m ω)‖}}) atTop (𝓝 0) := by
  apply grid_pvalue_tendsto_zero P (fun m ↦ standardNormalLaw (Fin (N m))) N What Wsec grid c hc hN
    (primary_grid_statistic_diverges P N What Wstar mfun tn grid index c hc hP1 hP2 hP3 hG)
  exact grid_tight_of_path_tight P _ N Wsec grid
    (tight_transfer_off_bad P _ Wsec
      (fun m ω ξ ↦ Wlead m ω ξ-correction (Ahat m ω) (Ssharp m ω ξ)) Bad hBad hid
      (secondary_statistic_tight P _ Wlead Ahat Ssharp Tsharp Bad hBad hsup hA hS1t hS1l))

/-- **Theorem `thm:power`, implemented statistic, for the `O_S`
smooth-weight process** (finite `λ`). The reference process is the paper's
construction from the Gaussian pseudo-outcome, GLS re-estimation and the
primary fitted ordering; the null hypothesis is not assumed. -/
theorem grid_consistency_projected_smooth (w : Weight) (t : I → ℝ) (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ)
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (What Wstar : ℕ → Ω → BoundedPath I) (mfun : ℕ → Ω → I → ℝ) (tn : ℕ → Ω → I)
    (grid : (m : ℕ) → Ω → Fin (N m) → I) (index : (m : ℕ) → Ω → Fin (N m))
    (c : ℝ) (hc : 0 < c) :
    let Qm := fun m ω ↦ residualMatrix (G m (D m ω))
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wsec := fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω)
      (secondaryMarks (Qm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ SmoothMatrices.path w t (uhat m ω)
      (coefficientMarks (Qm m ω) (Xd m (D m ω)) (σhat m ω) j)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    -- (S0)
    Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0) →
    -- (P0)
    Bounded (fun _ ↦ P) Ahat →
    -- (S1)
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    (∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    -- growing sample and (P1)–(P3)
    Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop →
    Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0)) →
    -- (P1-G)
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |What m ω (grid m ω (index m ω))-What m ω (tn m ω)|/Real.sqrt (N m)})
      atTop (𝓝 0)) →
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      ν m {ξ | ‖gridValues (What m ω) (grid m ω)‖ ≤
        ‖gridValues (Wsec m ω ξ) (grid m ω)‖}}) atTop (𝓝 0) := by
  intro Qm Vhat Wsec Ssharp Ahat ν hfit hA hS1t hS1l hN hP1 hP2 hP3 hG
  let Bad : ℕ → Set Ω := fun m ↦ {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}
  have hgood (m : ℕ) (ω : Ω) (hω : ω ∉ Bad m) : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
    by_contra h
    exact hω h
  exact grid_consistency_of_secondary P N
    (fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω) (leadingMarks (Qm m ω) (Vhat m ω) ξ))
    Wsec Ahat Ssharp Tsharp Bad What Wstar mfun tn grid index c hc hfit
    (fun m ω hω K ↦ AnchoredSupremum.leading_smooth_projected_sup_tail w t (G m (D m ω))
      (Λhat m ω) (hgood m ω hω).2 (uhat m ω) K)
    (fun m ω hω ξ ↦ path_identity (SecondarySmooth.smoothLinear w t (uhat m ω)) _ _ _ _ _
      (hgood m ω hω).1.ne' ξ)
    hA hS1t hS1l hN hP1 hP2 hP3 hG

/-- **Theorem `thm:power`, implemented statistic, for the `F` smooth-weight
process** (finite `λ`). -/
theorem grid_consistency_whitened_smooth (w : Weight) (t : I → ℝ) (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ)
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (What Wstar : ℕ → Ω → BoundedPath I) (mfun : ℕ → Ω → I → ℝ) (tn : ℕ → Ω → I)
    (grid : (m : ℕ) → Ω → Fin (N m) → I) (index : (m : ℕ) → Ω → Fin (N m))
    (c : ℝ) (hc : 0 < c) :
    let Bm := fun m ω ↦ whitening (G m (D m ω)) (Λhat m ω)
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wsec := fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω)
      (secondaryMarks (Bm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ SmoothMatrices.path w t (uhat m ω)
      (coefficientMarks (Bm m ω) (Xd m (D m ω)) (σhat m ω) j)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0) →
    Bounded (fun _ ↦ P) Ahat →
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    (∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop →
    Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |What m ω (grid m ω (index m ω))-What m ω (tn m ω)|/Real.sqrt (N m)})
      atTop (𝓝 0)) →
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      ν m {ξ | ‖gridValues (What m ω) (grid m ω)‖ ≤
        ‖gridValues (Wsec m ω ξ) (grid m ω)‖}}) atTop (𝓝 0) := by
  intro Bm Vhat Wsec Ssharp Ahat ν hfit hA hS1t hS1l hN hP1 hP2 hP3 hG
  let Bad : ℕ → Set Ω := fun m ↦ {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}
  have hgood (m : ℕ) (ω : Ω) (hω : ω ∉ Bad m) : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
    by_contra h
    exact hω h
  exact grid_consistency_of_secondary P N
    (fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω) (leadingMarks (Bm m ω) (Vhat m ω) ξ))
    Wsec Ahat Ssharp Tsharp Bad What Wstar mfun tn grid index c hc hfit
    (fun m ω hω K ↦ AnchoredSupremum.leading_smooth_whitened_sup_tail w t (G m (D m ω))
      (Λhat m ω) (hgood m ω hω).2 (uhat m ω) K)
    (fun m ω hω ξ ↦ path_identity (SecondarySmooth.smoothLinear w t (uhat m ω)) _ _ _ _ _
      (hgood m ω hω).1.ne' ξ)
    hA hS1t hS1l hN hP1 hP2 hP3 hG

end Concrete

end FittedGridConsistency
end ResidualProcesses
