import Paper0.FibrePathLaw

/-! Subsequence arguments for conditional paths. A single subsequence works
for the covariance at every pair of dense thresholds and for the countably
many controls for the fitted and oracle orderings. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal
namespace P0.EnvironmentPaths

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private def dominate (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => b 0
  | k+1 => max (b (k+1)) (dominate b k+1)

private theorem dominate_bound (b : ℕ → ℕ) (k : ℕ) : b k ≤ dominate b k := by
  cases k with
  | zero => rfl
  | succ k => exact le_max_left _ _

/-- Convergence in probability of each coordinate yields simultaneous
almost sure convergence along a further subsequence. The coordinates
need neither be independent nor defined on a common exceptional set. -/
theorem extract {E : ℕ → Type*} [∀ j, PseudoEMetricSpace (E j)]
    (x : (j n : ℕ) → Ω → E j) (y : (j : ℕ) → Ω → E j)
    (h : ∀ j, TendstoInMeasure P (x j) atTop (y j))
    (ns : ℕ → ℕ) (hs : StrictMono ns) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ ω ∂P, ∀ j,
      Tendsto (fun m ↦ x j (ns (k m)) ω) atTop (𝓝 (y j ω)) := by
  classical
  have cv j := (h j).comp hs.tendsto_atTop
  let N j m := ExistsSeqTendstoAe.seqTendstoAeSeq (cv j) m
  let b m := (range (m+1)).sup (fun j ↦ N j m)
  let k := dominate b
  have mono : StrictMono k := strictMono_nat_of_lt_succ (fun m ↦
    (Nat.lt_succ_self (k m)).trans_le (le_max_right _ _))
  refine ⟨k,mono,ae_all_iff.mpr fun j ↦ ?_⟩
  let u := fun m : ℕ ↦ ((2:ℝ≥0∞)⁻¹)^m
  let A := fun m ↦ {ω | j ≤ m ∧ u m ≤ edist (x j (ns (k m)) ω) (y j ω)}
  have bound (m : ℕ) : P (A m) ≤ u m := by
    by_cases jm : j ≤ m
    · have hm : N j m ≤ k m := (Finset.le_sup (f:=fun i ↦ N i m) (mem_range.mpr (by omega : j < m+1))).trans (dominate_bound b m)
      exact (measure_mono (fun ω hw ↦ hw.2)).trans (ExistsSeqTendstoAe.seqTendstoAeSeq_spec (cv j) m (k m) hm)
    · simp [A,jm]
  have geom : (∑' m, u m) ≠ ∞ := by
    simp [u,ENNReal.tsum_geometric, ENNReal.one_sub_inv_two]
  filter_upwards [ae_eventually_notMem (ne_top_of_le_ne_top geom (ENNReal.tsum_le_tsum bound))] with ω hω
  apply EMetric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨l,hl⟩ := ENNReal.exists_inv_two_pow_lt hε.ne'
  filter_upwards [hω,eventually_ge_atTop j,eventually_ge_atTop l] with m hm jm lm
  have small : edist (x j (ns (k m)) ω) (y j ω) < u m := lt_of_not_ge (fun hh ↦ hm ⟨jm,hh⟩)
  exact small.trans_le ((pow_le_pow_right_of_le_one' (by simp : (2:ℝ≥0∞)⁻¹≤1) lm).trans hl.le)

/-- Every frozen subsequence with converging coordinates gives the same
conditional comparison. The output convergence is in probability in the
original random environment. -/
theorem transfer [IsFiniteMeasure P] {E : ℕ → Type*} [∀ j, PseudoEMetricSpace (E j)]
    (x : (j n : ℕ) → Ω → E j) (y : (j : ℕ) → Ω → E j)
    (h : ∀ j, TendstoInMeasure P (x j) atTop (y j))
    (gap : ℕ → Ω → ℝ) (mg : ∀ n, AEStronglyMeasurable (gap n) P)
    (fibre : ∀ᵐ ω ∂P, ∀ ns : ℕ → ℕ, StrictMono ns →
      (∀ j, Tendsto (fun m ↦ x j (ns m) ω) atTop (𝓝 (y j ω))) →
      Tendsto (fun m ↦ gap (ns m) ω) atTop (𝓝 0)) :
    TendstoInMeasure P gap atTop (fun _ ↦ 0) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff mg).mpr
  intro ns hs
  obtain ⟨k,hk,hω⟩ := extract x y h ns hs
  refine ⟨k,hk,?_⟩
  filter_upwards [hω,fibre] with ω he hf
  exact hf (ns ∘ k) (hs.comp hk) he

end P0.EnvironmentPaths
