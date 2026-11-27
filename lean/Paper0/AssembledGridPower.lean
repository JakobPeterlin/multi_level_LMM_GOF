import Paper0.OrderedPower
import ResidualProcesses.FittedGridConsistency

/-! **Theorem `thm:power`** (sections/si-detection.tex; main-text
`thm:consistency-main`), the clause on the grid statistic `K_n` at a finite
scale under (P1-G), for Gaussian draws and for rotations.

`P0.OrderedPower.ks` proves the whole-line Kolmogorov–Smirnov case from
(P1)–(P3) with the tail bound `P0.ProjectedConsistency.tail`.  The grid
statistic of a path is the maximum of its absolute values over a
data-dependent grid of `n` points of the index set (the fitted ordering
values in the paper).  Two formal pieces were available separately:
`ResidualProcesses.FittedGridConsistency.primary_grid_statistic_diverges`
(the primary grid statistic exceeds `(c/2)√n` under (P1)–(P3) and (P1-G)) and
`ResidualProcesses.FittedGridConsistency.norm_gridValues_le` (a grid statistic
is at most the whole-line supremum).  This module combines them with `tail`
and with the rank argument `P0.ProjectedConsistency.power`:

* `grid_tail`: the tail bound of `tail` holds a fortiori for the secondary
  grid statistic, for every grid, every ordering and all data;
* `grid_ks`: the grid analogue of `P0.OrderedPower.ks`. -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal

namespace P0.AssembledGridPower

open ResidualProcesses BoundedProcesses ProjectedLikelihood RandomLMMKernels
  GaussianSubspaces OrderedGaussianBound TildeCalibration ProjectedConsistency

variable {Ω J T : Type*} [MeasurableSpace Ω] [Fintype J]

/-- **Theorem `thm:power`, the secondary grid statistic.**  For every `n`,
every ordering, every grid `g` (of any size) and all data, the grid statistic
of the secondary path of a Gaussian draw (`rotation = false`) or of a rotation
(`rotation = true`) satisfies the tail bound of the whole-line supremum:
`P^#{K(Ŵ^#) ≥ a} ≤ 2|J|/a²`.

Combines `P0.ProjectedConsistency.tail` with
`ResidualProcesses.FittedGridConsistency.norm_gridValues_le` (`K_n(w) ≤ T_KS(w)`). -/
theorem grid_tail {N k M : ℕ} (w : J × T → Fin N → ℝ) (hw : ∀ t i, 0≤w t i ∧ w t i≤1)
    (W : Matrix (Fin N) (Fin k) ℝ) (hr : 0<noiseDimension W (noFixed N))
    (order : J → Fin N ≃ Fin N) (sorted : ∀ j t, Antitone (w (j,t) ∘ order j))
    (rotation : Bool) (g : Fin M → J × T) {a : ℝ} (ha : 0<a) :
    (standardNormalLaw (Fin N)).real
      {z | a ≤ ‖FittedGridConsistency.gridValues (paths w hw (marks rotation W z)) g‖} ≤
        2*Fintype.card J/a^2 := by
  refine (measureReal_mono (fun z hz ↦ ?_)).trans (tail w hw W hr order sorted rotation ha)
  change a ≤ ‖FittedGridConsistency.gridValues (paths w hw (marks rotation W z)) g‖ at hz
  exact hz.trans (FittedGridConsistency.norm_gridValues_le _ _)

/-- **Theorem `thm:power`, grid statistic at a finite scale under (P1-G), for
Gaussian draws (`rotation = false`) and rotations (`rotation = true`)**: the
grid analogue of `P0.OrderedPower.ks`.

Setting as in `P0.OrderedPower.ks`: sample size `N n → ∞`, design `W n` with
residual rank eventually positive, weights `w n x` with values in `[0,1]`,
antitone along the ordering of each column, primary path `obs n x`,
pseudo-true path `oracle n x`, mean function `mean n x` and thresholds
`tn n x`.  The grid `grid n x` has `N n` points of the index set and may depend
on the data, as may the witness `index n x` of (P1-G).

Hypotheses: (P1), (P2), (P3) as in `ks`, and (P1-G):
`n^{-1/2}|Ŵ(g_n) − Ŵ(t_n)| → 0` in probability.  The measurability inputs
`mo`, `ms` are those of `ks`, for the grid statistics.

Conclusions, with `K_n` the grid statistic:
1. `K_n(Ŵ_n) ≥ (c/2)√n` with probability tending to one;
2. the conditional `p`-value `P^#{K_n(Ŵ_n^#) ≥ K_n(Ŵ_n)}` tends to zero in
   probability;
3. the Monte Carlo `p`-value with `B` draws exceeds `α` with probability
   tending to zero whenever `α(B+1) ≥ 1`.

Combines
`ResidualProcesses.FittedGridConsistency.primary_grid_statistic_diverges`
(primary statistic), `grid_tail` (hence `P0.ProjectedConsistency.tail` and
`FittedGridConsistency.norm_gridValues_le`; secondary statistic) and
`P0.ProjectedConsistency.power` (the `p`-values). -/
theorem grid_ks (P : Measure Ω) [IsProbabilityMeasure P] (N k : ℕ → ℕ)
    (W : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (w : (n : ℕ) → Ω → J × T → Fin (N n) → ℝ) (hw : ∀ n x t i, 0≤w n x t i ∧ w n x t i≤1)
    (order : ∀ n, Ω → J → Fin (N n) ≃ Fin (N n))
    (sort : ∀ n x j t, Antitone (w n x (j,t) ∘ order n x j))
    (rank : ∀ᶠ n in atTop, 0<noiseDimension (W n) (noFixed (N n))) (rotation : Bool)
    (large : Tendsto N atTop atTop)
    (obs oracle : ℕ → Ω → BoundedPath (J × T)) (mean : ℕ → Ω → J × T → ℝ)
    (tn : ℕ → Ω → J × T)
    (grid : (n : ℕ) → Ω → Fin (N n) → J × T) (index : (n : ℕ) → Ω → Fin (N n))
    (c : ℝ) (hc : 0<c)
    (P1 : Tendsto (fun n ↦ P {x | |mean n x (tn n x)| < c}) atTop (𝓝 0))
    (P2 : ∀ ε>0, Tendsto (fun n ↦ P {x |
      ε < |oracle n x (tn n x)/Real.sqrt (N n)-mean n x (tn n x)|}) atTop (𝓝 0))
    (P3 : ∀ ε>0, Tendsto (fun n ↦ P {x |
      ε < ‖obs n x-oracle n x‖/Real.sqrt (N n)}) atTop (𝓝 0))
    (P1G : ∀ ε>0, Tendsto (fun n ↦ P {x |
      ε < |obs n x (grid n x (index n x))-obs n x (tn n x)|/Real.sqrt (N n)}) atTop (𝓝 0))
    (mo : ∀ n, Measurable fun x ↦ ‖FittedGridConsistency.gridValues (obs n x) (grid n x)‖)
    (ms : ∀ n, Measurable fun z : Ω × (Fin (N n) → ℝ) ↦
      ‖FittedGridConsistency.gridValues
        (paths (w n z.1) (hw n z.1) (marks rotation (W n) z.2)) (grid n z.1)‖)
    (B : ℕ) (α : ℝ) (hα : 1≤α*((B:ℝ)+1)) :
    Tendsto (fun n ↦ P {x | ‖FittedGridConsistency.gridValues (obs n x) (grid n x)‖ <
      (c/2)*Real.sqrt (N n)}) atTop (𝓝 0) ∧
    (∀ ε>0, Tendsto (fun n ↦ P {x | ENNReal.ofReal ε < standardNormalLaw (Fin (N n))
      {a | ‖FittedGridConsistency.gridValues (obs n x) (grid n x)‖ ≤
        ‖FittedGridConsistency.gridValues
          (paths (w n x) (hw n x) (marks rotation (W n) a)) (grid n x)‖}}) atTop (𝓝 0)) ∧
    Tendsto (fun n ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin (N n)))))
      {z | α < Consistency.mcPValue B
        ‖FittedGridConsistency.gridValues (obs n z.1) (grid n z.1)‖
        (fun a ↦ ‖FittedGridConsistency.gridValues
          (paths (w n z.1) (hw n z.1) (marks rotation (W n) a)) (grid n z.1)‖) z.2})
      atTop (𝓝 0) := by
  have prim : Tendsto (fun n ↦ P {x |
      ‖FittedGridConsistency.gridValues (obs n x) (grid n x)‖ < (c/2)*Real.sqrt (N n)})
      atTop (𝓝 0) :=
    FittedGridConsistency.primary_grid_statistic_diverges P N obs oracle mean tn grid index
      c hc P1 P2 P3 P1G
  refine ⟨prim, ?_⟩
  let a n := (c/2)*Real.sqrt (N n)
  let C := 2*(Fintype.card J:ℝ)/(c/2)^2
  let rate n := C/(N n)
  have cv : Tendsto rate atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp large)
  have mo' : ∀ n, Measurable fun x ↦ ‖FittedGridConsistency.statisticPath
      ‖FittedGridConsistency.gridValues (obs n x) (grid n x)‖‖ := by
    intro n
    simpa only [FittedGridConsistency.statisticPath_norm, abs_norm] using mo n
  have ms' : ∀ n, Measurable fun z : Ω × (Fin (N n) → ℝ) ↦
      ‖FittedGridConsistency.statisticPath ‖FittedGridConsistency.gridValues
        (paths (w n z.1) (hw n z.1) (marks rotation (W n) z.2)) (grid n z.1)‖‖ := by
    intro n
    simpa only [FittedGridConsistency.statisticPath_norm, abs_norm] using ms n
  have hs : Tendsto (fun n ↦ P {x | ‖FittedGridConsistency.statisticPath
      ‖FittedGridConsistency.gridValues (obs n x) (grid n x)‖‖ < a n}) atTop (𝓝 0) := by
    simpa only [FittedGridConsistency.statisticPath_norm, abs_norm] using prim
  have hr : ∀ ε>0, Tendsto (fun n ↦ P {_x : Ω | ε < rate n}) atTop (𝓝 0) := by
    intro ε he
    apply tendsto_congr' _ |>.mpr tendsto_const_nhds
    filter_upwards [cv.eventually (gt_mem_nhds he)] with n hn
    simp [not_lt_of_ge hn.le]
  have bound : ∀ᶠ n in atTop, ∀ x : Ω, (standardNormalLaw (Fin (N n))).real
      {z | a n ≤ ‖FittedGridConsistency.statisticPath ‖FittedGridConsistency.gridValues
        (paths (w n x) (hw n x) (marks rotation (W n) z)) (grid n x)‖‖} ≤ rate n := by
    filter_upwards [rank,large.eventually (eventually_gt_atTop 0)] with n hr hn
    intro x
    have h := grid_tail (w n x) (hw n x) (W n) hr (order n x) (sort n x) rotation (grid n x)
      (a:=a n) (mul_pos (half_pos hc) (Real.sqrt_pos.mpr (by exact_mod_cast hn)))
    simp only [FittedGridConsistency.statisticPath_norm, abs_norm]
    apply h.trans_eq
    simp only [a,rate,C,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),div_div]
  have key := power P (fun n ↦ standardNormalLaw (Fin (N n)))
    (fun n x ↦ FittedGridConsistency.statisticPath
      ‖FittedGridConsistency.gridValues (obs n x) (grid n x)‖)
    (fun n x z ↦ FittedGridConsistency.statisticPath ‖FittedGridConsistency.gridValues
      (paths (w n x) (hw n x) (marks rotation (W n) z)) (grid n x)‖)
    mo' ms' a (fun n _ ↦ rate n) hs hr bound B α hα
  simpa only [FittedGridConsistency.statisticPath_norm, abs_norm] using key

end P0.AssembledGridPower
