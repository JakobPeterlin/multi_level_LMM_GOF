import Paper0.OrderedPower
import Paper0.IntegratedSignal
import ResidualProcesses.FittedGridConsistency

/-! **Theorem `thm:consistency-main` / `thm:power`, root CvM statistic, for
Gaussian draws and rotations** (the sentence after the theorem in
sections/detection.tex and the paragraph "Root-CvM statistics" of
sections/si-detection.tex).

Printed claim: with (P1) and (P2) replaced by the integrated signal condition
`P{∫ m_n² dμ_n ≥ c_m} → 1` and uniform concentration
`sup_t |n⁻¹ σ(y*, t)ᵀ e* − m_n(t)| → 0` in probability, and with (P3), the
consistency conclusions hold for the root CvM statistic `‖W‖_{L²(μ_n)}` of any
data-measurable probability measure `μ_n` on the thresholds; for the secondary
draws `‖Ŵ^#‖_{L²(μ_n)} ≤ T_KS(Ŵ^#)` because `μ_n` is a probability measure, so
the bound on the secondary supremum transfers.

The pieces were separate: `P0.IntegratedSignal.primary` (the primary lower
bound), `P0.IntegratedSignal.bound` (the root CvM statistic is at most the
supremum), `P0.ProjectedConsistency.tail` (the secondary supremum, Gaussian
draws and rotations) and `P0.ProjectedConsistency.power` (the `p`-values).
`rotation_cvm` combines them, as `P0.OrderedPower.ks` does for KS. -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal

namespace P0.AssembledPowerRotationCvm

open ResidualProcesses BoundedProcesses ProjectedLikelihood RandomLMMKernels
  GaussianSubspaces OrderedGaussianBound TildeCalibration ProjectedConsistency

variable {Ω J T : Type*} [MeasurableSpace Ω]

/-- `P0.ProjectedConsistency.power` for nonnegative real statistics (through
the one-point paths `FittedGridConsistency.statisticPath`). -/
theorem scalar_power {A : ℕ → Type*} [∀ n, MeasurableSpace (A n)]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : ∀ n, Measure (A n))
    [∀ n, IsProbabilityMeasure (Q n)]
    (t : ℕ → Ω → ℝ) (s : (n : ℕ) → Ω → A n → ℝ) (ht : ∀ n x, 0 ≤ t n x)
    (hs0 : ∀ n x a, 0 ≤ s n x a)
    (mt : ∀ n, Measurable (t n)) (ms : ∀ n, Measurable fun z : Ω × A n ↦ s n z.1 z.2)
    (signal : ℕ → ℝ) (rate : ℕ → Ω → ℝ)
    (hs : Tendsto (fun n ↦ P {z | t n z < signal n}) atTop (𝓝 0))
    (hr : ∀ ε>0, Tendsto (fun n ↦ P {z | ε < rate n z}) atTop (𝓝 0))
    (bound : ∀ᶠ n in atTop, ∀ z, (Q n).real {a | signal n ≤ s n z a} ≤ rate n z)
    (B : ℕ) (α : ℝ) (hα : 1 ≤ α*((B:ℝ)+1)) :
    (∀ ε>0, Tendsto (fun n ↦ P {z | ENNReal.ofReal ε < Q n {a | t n z ≤ s n z a}})
      atTop (𝓝 0)) ∧
    Tendsto (fun n ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ Q n)))
      {z | α < Consistency.mcPValue B (t n z.1) (s n z.1) z.2}) atTop (𝓝 0) := by
  have et n x : ‖FittedGridConsistency.statisticPath (t n x)‖ = t n x := by
    rw [FittedGridConsistency.statisticPath_norm,abs_of_nonneg (ht n x)]
  have es n x a : ‖FittedGridConsistency.statisticPath (s n x a)‖ = s n x a := by
    rw [FittedGridConsistency.statisticPath_norm,abs_of_nonneg (hs0 n x a)]
  have h := ProjectedConsistency.power P Q
    (fun n x ↦ FittedGridConsistency.statisticPath (t n x))
    (fun n x a ↦ FittedGridConsistency.statisticPath (s n x a))
    (by simpa only [et] using mt) (by simpa only [es] using ms) signal rate
    (by simpa only [et] using hs) hr (by simpa only [es] using bound) B α hα
  simp only [et,es] at h
  exact h

variable [Fintype J] [MeasurableSpace J] [MeasurableSpace T]

/-- **Theorem `thm:consistency-main`, root CvM, Gaussian draws
(`rotation = false`) and rotations (`rotation = true`).**

Setting as in `P0.OrderedPower.ks`.  The root CvM statistic of a path is
`‖·‖_{L²(μ_n)}` (`P0.IntegratedSignal.root`) for a data-dependent probability
measure `μ_n = Qt n x` on the index set of the paths (the `J` columns and the
thresholds), in particular the fitted-grid measure.

Printed hypotheses: the integrated signal condition `P{∫ m_n² dμ_n < c} → 0`
(`signal`), uniform concentration `sup_t |n^{-1/2} W_n*(t) − m_n(t)| → 0`
(`concentration`) and (P3).  Measurability inputs: `mw` (the weights are
measurable in the threshold), `hobs` and `hmean` (the primary path and the
mean function are in `L²(μ_n)`, as in `P0.IntegratedSignal.primary`), and
`mo`, `ms` (`P0.ProjectedConsistency.power`).

Conclusion: the conditional probability that a secondary root CvM statistic
reaches the primary one tends to zero in probability, and the Monte Carlo
`p`-value with fixed `B`, `α(B+1) ≥ 1`, exceeds `α` with probability tending to
zero.

Combines `P0.IntegratedSignal.primary`, `P0.IntegratedSignal.bound`,
`P0.ProjectedConsistency.tail` and `P0.ProjectedConsistency.power`. -/
theorem rotation_cvm (P : Measure Ω) [IsProbabilityMeasure P] (N k : ℕ → ℕ)
    (W : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (w : (n : ℕ) → Ω → J × T → Fin (N n) → ℝ) (hw : ∀ n x t i, 0≤w n x t i ∧ w n x t i≤1)
    (mw : ∀ n x i, Measurable fun t : J × T ↦ w n x t i)
    (order : ∀ n, Ω → J → Fin (N n) ≃ Fin (N n))
    (sort : ∀ n x j t, Antitone (w n x (j,t) ∘ order n x j))
    (rank : ∀ᶠ n in atTop, 0<noiseDimension (W n) (noFixed (N n))) (rotation : Bool)
    (large : Tendsto N atTop atTop)
    (Qt : ℕ → Ω → Measure (J × T)) [∀ n x, IsProbabilityMeasure (Qt n x)]
    (obs oracle : ℕ → Ω → BoundedPath (J × T)) (mean : ℕ → Ω → J × T → ℝ)
    (hobs : ∀ n x, AEStronglyMeasurable (fun t ↦ obs n x t) (Qt n x))
    (hmean : ∀ n x, MemLp (mean n x) 2 (Qt n x))
    (c : ℝ) (hc : 0<c)
    (signal : Tendsto (fun n ↦ P {x | (∫ t, (mean n x t)^2 ∂Qt n x) < c}) atTop (𝓝 0))
    (concentration : ∀ ε>0, Tendsto (fun n ↦ P {x | ∃ t,
      ε < |oracle n x t/Real.sqrt (N n)-mean n x t|}) atTop (𝓝 0))
    (P3 : ∀ ε>0, Tendsto (fun n ↦ P {x | ε < ‖obs n x-oracle n x‖/Real.sqrt (N n)})
      atTop (𝓝 0))
    (mo : ∀ n, Measurable fun x ↦ IntegratedSignal.root (Qt n x) (fun t ↦ obs n x t))
    (ms : ∀ n, Measurable fun z : Ω × (Fin (N n) → ℝ) ↦ IntegratedSignal.root (Qt n z.1)
      (fun t ↦ paths (w n z.1) (hw n z.1) (marks rotation (W n) z.2) t))
    (B : ℕ) (α : ℝ) (hα : 1≤α*((B:ℝ)+1)) :
    let Q := fun n ↦ standardNormalLaw (Fin (N n))
    let C := fun n x ↦ IntegratedSignal.root (Qt n x) (fun t ↦ obs n x t)
    let S := fun n x a ↦ IntegratedSignal.root (Qt n x)
      (fun t ↦ paths (w n x) (hw n x) (marks rotation (W n) a) t)
    (∀ ε>0, Tendsto (fun n ↦ P {x | ENNReal.ofReal ε < Q n {a | C n x≤S n x a}})
      atTop (𝓝 0)) ∧
    Tendsto (fun n ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ Q n)))
      {z | α < Consistency.mcPValue B (C n z.1) (S n z.1) z.2}) atTop (𝓝 0) := by
  intro Q C S
  let b := Real.sqrt c/2
  have hb : 0 < b := div_pos (Real.sqrt_pos.mpr hc) (by norm_num)
  have replacement : ∀ ε>0, Tendsto (fun n ↦ P {x | ∃ t,
      ε < |(Real.sqrt (N n))⁻¹*obs n x t-oracle n x t/Real.sqrt (N n)|}) atTop (𝓝 0) := by
    intro ε he
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (P3 ε he)
      (fun _ ↦ zero_le)
    intro n; apply measure_mono; rintro x ⟨t,ht⟩
    apply ht.trans_le
    rw [inv_mul_eq_div,← sub_div,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have h := lp.norm_apply_le_norm (by simp) (obs n x-oracle n x) t
    simpa [Real.norm_eq_abs] using h
  have hf n x : MemLp (fun t ↦ obs n x t) 2 (Qt n x) :=
    MemLp.of_bound (hobs n x) ‖obs n x‖
      (ae_of_all _ fun t ↦ lp.norm_apply_le_norm (by simp) _ t)
  have prim := IntegratedSignal.primary P Qt (fun n x t ↦ obs n x t)
    (fun n x t ↦ oracle n x t/Real.sqrt (N n))
    mean (fun n ↦ (Real.sqrt (N n))⁻¹) (fun n ↦ by positivity) hf hmean hc signal
    concentration replacement
  have hs : Tendsto (fun n ↦ P {x | C n x < b*Real.sqrt (N n)}) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds prim (fun _ ↦ zero_le)
    intro n; apply measure_mono; intro x hx
    change C n x < b*Real.sqrt (N n) at hx
    change (Real.sqrt (N n))⁻¹*C n x < b
    have r0 : 0 ≤ C n x := Real.sqrt_nonneg _
    have sN : 0 < Real.sqrt (N n) := by
      rcases (Real.sqrt_nonneg (N n)).lt_or_eq with h | h
      · exact h
      · rw [← h,mul_zero] at hx; linarith
    rw [inv_mul_lt_iff₀ sN]; linarith
  -- the secondary root CvM statistic is at most the secondary supremum
  have hsec n x (v : Fin (N n) → ℝ) :
      MemLp (fun t ↦ paths (w n x) (hw n x) v t) 2 (Qt n x) := by
    have hm : Measurable (fun t ↦ paths (w n x) (hw n x) v t) := by
      simp only [OrderedGaussianBound.eval, dotProduct]
      exact measurable_const.mul
        (Finset.measurable_sum _ (fun i _ ↦ (mw n x i).mul measurable_const))
    exact MemLp.of_bound hm.aestronglyMeasurable ‖paths (w n x) (hw n x) v‖
      (ae_of_all _ fun t ↦ lp.norm_apply_le_norm (by simp) _ t)
  let K := 2*(Fintype.card J:ℝ)/b^2
  let rate n := K/(N n)
  have cv : Tendsto rate atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp large)
  have hr : ∀ ε>0, Tendsto (fun n ↦ P {_x : Ω | ε < rate n}) atTop (𝓝 0) := by
    intro ε he
    apply tendsto_congr' _ |>.mpr tendsto_const_nhds
    filter_upwards [cv.eventually (gt_mem_nhds he)] with n hn
    simp [not_lt_of_ge hn.le]
  apply scalar_power P Q C S (fun n x ↦ Real.sqrt_nonneg _) (fun n x a ↦ Real.sqrt_nonneg _)
    mo ms (fun n ↦ b*Real.sqrt (N n)) (fun n _ ↦ rate n) hs hr _ B α hα
  filter_upwards [rank,large.eventually (eventually_gt_atTop 0)] with n hrn hn
  intro x
  have h := tail (w n x) (hw n x) (W n) hrn (order n x) (sort n x) rotation
    (a:=b*Real.sqrt (N n)) (mul_pos hb (Real.sqrt_pos.mpr (by exact_mod_cast hn)))
  refine ((measureReal_mono (fun a ha ↦ ?_)).trans h).trans_eq ?_
  · change b*Real.sqrt (N n) ≤ S n x a at ha
    exact ha.trans (IntegratedSignal.bound (Qt n x) _ (hsec n x _) (norm_nonneg _)
      (fun t ↦ Consistency.abs_apply_le_norm _ t))
  · simp only [rate,K,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),div_div]

end P0.AssembledPowerRotationCvm
