import Paper0.AssembledGridPower
import ResidualProcesses.TiedIndicatorStatistics

/-! **Theorem `thm:consistency-main` / `thm:power`, grid KS statistic with
indicator weights, without (P1-G)**, for Gaussian draws and rotations.

Printed claim: the consistency conclusions hold for the grid KS statistic
"with indicator weights without further conditions", because for an indicator
path with the fitted ordering the maximum over the fitted ordering values is
the supremum over all thresholds (Lemma `lem:implemented-indicator`).

`P0.AssembledGridPower.grid_ks` covers the grid statistic under (P1-G) for an
abstract primary path.  Here the primary path is the actual indicator path of
a mark vector `r` at the ordering values `u`,
`t ↦ c ∑_i 1{u_i ≤ t} r_i` (`TiedIndicatorStatistics.thresholdProcess`), and the
grid is the set of the ordering values:

* `indicator_norm_le_grid`: the supremum of such a path over all thresholds is
  at most (hence equal to) its maximum over the grid, from
  `TiedIndicatorStatistics.ks_eq_grouped_max`;
* `grid_ks_of_primary`: the secondary and `p`-value steps of `grid_ks`, for any
  grid on which the primary grid statistic is known to diverge;
* `grid_ks_indicator`: the printed clause, from (P1)–(P3) alone. -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal

namespace P0.AssembledGridIndicator

open ResidualProcesses BoundedProcesses ProjectedLikelihood RandomLMMKernels
  GaussianSubspaces OrderedGaussianBound TildeCalibration ProjectedConsistency

/-- **Lemma `lem:implemented-indicator`, as an attainment statement.**  A
bounded path on the thresholds that is the indicator path
`t ↦ c ∑_i 1{u_i ≤ t} r_i` of a mark vector `r` at the ordering values `u` has
supremum norm at most its maximum over the grid of the ordering values.

From `TiedIndicatorStatistics.ks_eq_grouped_max` (the supremum over all
thresholds is the maximum over the empty prefix and the ordering values). -/
theorem indicator_norm_le_grid {n : ℕ} (c : ℝ) (u r : Fin n → ℝ) (f : BoundedPath (Unit × ℝ))
    (hf : ∀ t, f ((), t) = TiedIndicatorStatistics.thresholdProcess c u r t) :
    ‖f‖ ≤ ‖FittedGridConsistency.gridValues f (fun i ↦ ((), u i))‖ := by
  apply lp.norm_le_of_forall_le (norm_nonneg _)
  rintro ⟨⟨⟩, t⟩
  rw [Real.norm_eq_abs, hf t]
  refine (le_ciSup (TiedIndicatorStatistics.thresholdProcess_bounded c u r) t).trans ?_
  rw [TiedIndicatorStatistics.ks_eq_grouped_max]
  apply ciSup_le
  intro i
  cases i with
  | none =>
    change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    exact norm_nonneg _
  | some i =>
    have h := FittedGridConsistency.abs_gridValues_le_norm f (fun i ↦ ((), u i)) i
    rw [hf (u i)] at h
    exact h

variable {Ω J T : Type*} [MeasurableSpace Ω] [Fintype J]

/-- The secondary and `p`-value steps of `P0.AssembledGridPower.grid_ks`, for
any data-dependent grid on which the primary grid statistic exceeds `(c/2)√n`
with probability tending to one (`prim`).  Used below with `prim` supplied by
`FittedGridConsistency.primary_grid_statistic_diverges_of_attained`.

Combines `P0.AssembledGridPower.grid_tail` with
`P0.ProjectedConsistency.power`. -/
theorem grid_ks_of_primary (P : Measure Ω) [IsProbabilityMeasure P] (N k : ℕ → ℕ)
    (W : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (w : (n : ℕ) → Ω → J × T → Fin (N n) → ℝ) (hw : ∀ n x t i, 0≤w n x t i ∧ w n x t i≤1)
    (order : ∀ n, Ω → J → Fin (N n) ≃ Fin (N n))
    (sort : ∀ n x j t, Antitone (w n x (j,t) ∘ order n x j))
    (rank : ∀ᶠ n in atTop, 0<noiseDimension (W n) (noFixed (N n))) (rotation : Bool)
    (large : Tendsto N atTop atTop)
    (obs : ℕ → Ω → BoundedPath (J × T))
    (grid : (n : ℕ) → Ω → Fin (N n) → J × T)
    (c : ℝ) (hc : 0<c)
    (prim : Tendsto (fun n ↦ P {x |
      ‖FittedGridConsistency.gridValues (obs n x) (grid n x)‖ < (c/2)*Real.sqrt (N n)})
      atTop (𝓝 0))
    (mo : ∀ n, Measurable fun x ↦ ‖FittedGridConsistency.gridValues (obs n x) (grid n x)‖)
    (ms : ∀ n, Measurable fun z : Ω × (Fin (N n) → ℝ) ↦
      ‖FittedGridConsistency.gridValues
        (paths (w n z.1) (hw n z.1) (marks rotation (W n) z.2)) (grid n z.1)‖)
    (B : ℕ) (α : ℝ) (hα : 1≤α*((B:ℝ)+1)) :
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
    have h := AssembledGridPower.grid_tail (w n x) (hw n x) (W n) hr (order n x) (sort n x)
      rotation (grid n x) (a:=a n)
      (mul_pos (half_pos hc) (Real.sqrt_pos.mpr (by exact_mod_cast hn)))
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

/-- **Theorem `thm:consistency-main`, grid KS statistic with indicator weights,
without (P1-G), for Gaussian draws (`rotation = false`) and rotations
(`rotation = true`).**

Setting as in `P0.OrderedPower.ks`, for one column (index set `Unit × ℝ`: the
thresholds are the real numbers).  The primary path `obs n x` is the indicator
path of the marks `r n x` at the ordering values `u n x` with the factor
`cn n x` (`hobs`; in the paper `cn = n^{-1/2}`, `u` the fitted ordering values
and `r` the primary marks), and the grid is the set of the ordering values.
The weights `w n x` of the secondary paths are any weights in `[0,1]` that are
antitone along the ordering, in particular the same indicator weights.

Hypotheses: (P1), (P2), (P3) as in `ks`; no (P1-G).  The measurability inputs
`mo`, `ms` are those of `ks`, for the grid statistics.

Conclusions, with `K_n` the grid statistic: `K_n(Ŵ_n) ≥ (c/2)√n` with
probability tending to one; the conditional `p`-value
`P^#{K_n(Ŵ_n^#) ≥ K_n(Ŵ_n)}` tends to zero in probability; the Monte Carlo
`p`-value with `B` draws exceeds `α` with probability tending to zero whenever
`α(B+1) ≥ 1`.

Combines `indicator_norm_le_grid` (Lemma `lem:implemented-indicator`),
`FittedGridConsistency.primary_grid_statistic_diverges_of_attained` and
`grid_ks_of_primary` (hence `P0.ProjectedConsistency.tail` and `power`). -/
theorem grid_ks_indicator (P : Measure Ω) [IsProbabilityMeasure P] (N k : ℕ → ℕ)
    (W : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (w : (n : ℕ) → Ω → Unit × ℝ → Fin (N n) → ℝ)
    (hw : ∀ n x t i, 0≤w n x t i ∧ w n x t i≤1)
    (order : ∀ n, Ω → Unit → Fin (N n) ≃ Fin (N n))
    (sort : ∀ n x j t, Antitone (w n x (j,t) ∘ order n x j))
    (rank : ∀ᶠ n in atTop, 0<noiseDimension (W n) (noFixed (N n))) (rotation : Bool)
    (large : Tendsto N atTop atTop)
    (cn : ℕ → Ω → ℝ) (u r : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (obs oracle : ℕ → Ω → BoundedPath (Unit × ℝ)) (mean : ℕ → Ω → Unit × ℝ → ℝ)
    (tn : ℕ → Ω → Unit × ℝ)
    (hobs : ∀ n x t, obs n x ((), t) =
      TiedIndicatorStatistics.thresholdProcess (cn n x) (u n x) (r n x) t)
    (c : ℝ) (hc : 0<c)
    (P1 : Tendsto (fun n ↦ P {x | |mean n x (tn n x)| < c}) atTop (𝓝 0))
    (P2 : ∀ ε>0, Tendsto (fun n ↦ P {x |
      ε < |oracle n x (tn n x)/Real.sqrt (N n)-mean n x (tn n x)|}) atTop (𝓝 0))
    (P3 : ∀ ε>0, Tendsto (fun n ↦ P {x |
      ε < ‖obs n x-oracle n x‖/Real.sqrt (N n)}) atTop (𝓝 0))
    (mo : ∀ n, Measurable fun x ↦
      ‖FittedGridConsistency.gridValues (obs n x) (fun i ↦ ((), u n x i))‖)
    (ms : ∀ n, Measurable fun z : Ω × (Fin (N n) → ℝ) ↦
      ‖FittedGridConsistency.gridValues
        (paths (w n z.1) (hw n z.1) (marks rotation (W n) z.2)) (fun i ↦ ((), u n z.1 i))‖)
    (B : ℕ) (α : ℝ) (hα : 1≤α*((B:ℝ)+1)) :
    Tendsto (fun n ↦ P {x |
      ‖FittedGridConsistency.gridValues (obs n x) (fun i ↦ ((), u n x i))‖ <
        (c/2)*Real.sqrt (N n)}) atTop (𝓝 0) ∧
    (∀ ε>0, Tendsto (fun n ↦ P {x | ENNReal.ofReal ε < standardNormalLaw (Fin (N n))
      {a | ‖FittedGridConsistency.gridValues (obs n x) (fun i ↦ ((), u n x i))‖ ≤
        ‖FittedGridConsistency.gridValues
          (paths (w n x) (hw n x) (marks rotation (W n) a)) (fun i ↦ ((), u n x i))‖}})
      atTop (𝓝 0)) ∧
    Tendsto (fun n ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin (N n)))))
      {z | α < Consistency.mcPValue B
        ‖FittedGridConsistency.gridValues (obs n z.1) (fun i ↦ ((), u n z.1 i))‖
        (fun a ↦ ‖FittedGridConsistency.gridValues
          (paths (w n z.1) (hw n z.1) (marks rotation (W n) a))
          (fun i ↦ ((), u n z.1 i))‖) z.2})
      atTop (𝓝 0) := by
  have prim := FittedGridConsistency.primary_grid_statistic_diverges_of_attained P N obs oracle
    mean tn (fun n x i ↦ ((), u n x i)) c hc
    (fun n x ↦ indicator_norm_le_grid (cn n x) (u n x) (r n x) (obs n x) (hobs n x)) P1 P2 P3
  exact ⟨prim, grid_ks_of_primary P N k W w hw order sort rank rotation large obs
    (fun n x i ↦ ((), u n x i)) c hc prim mo ms B α hα⟩

end P0.AssembledGridIndicator
