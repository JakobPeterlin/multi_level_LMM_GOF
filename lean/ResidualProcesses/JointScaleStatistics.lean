import ResidualProcesses.JointScaleSecondary
import ResidualProcesses.WeakRankCalibration

/-! **Corollary `cor:data-driven-minp`**: from the joint process limits of part (a) to the
statistic-level hypotheses `hprim`, `hsec` of parts (b) and (c).

Let `Φ_j : ℓ^∞(I) → ℝ` be the statistic at scale `j` (for example the whole-line
Kolmogorov–Smirnov statistic `‖w‖_∞`).  The statistic vector of a joint path is
`statVec Φ x = (Φ_j(x_j))_j`; if every `Φ_j` is 1-Lipschitz, the vector map is 1-Lipschitz
from the joint supremum norm to the maximum norm on `ℝ^J`.

* `stat_primary`: joint outer weak convergence of the primary paths to a measurable limit
  `Y` gives `hprim` for the (measurable) primary statistic vectors, with limit law
  `Q = law(statVec Φ Y)` (continuity of `Φ_j` suffices);
* `stat_conditional`: the conditional bounded-Lipschitz limit of the joint secondary paths
  (with a deterministic limit law, as in Proposition `prop:pvalues`) gives `hsec` for the
  secondary statistic vectors (1-Lipschitz `Φ_j`);
* `minp_fixed_of_processes`, `minp_growing_of_processes`: end-to-end, joint process limits
  imply the conclusions of `WeakRankCalibration.minp_fixed` (fixed `B`: limit and
  `max{0,k+1−m}/N ≤ π ≤ k/N`) and `minp_growing` (`B_n → ∞`: uniform `p̂`), assuming the
  limiting marginal cdfs are continuous;
* `ks_*`: the whole-line KS instances;
* `law_replacement`, `conditional_replacement`, `minp_fixed_implemented`,
  `minp_growing_implemented`: implemented statistics that differ from the ideal ones by
  `o_p(1)` (primary) and conditionally `o_p(1)` (secondary) at every scale inherit the
  calibration.  These approximation hypotheses are stated explicitly; they are what the
  per-scale proofs of `prop:implemented-pvalues` establish from coverage, equicontinuity
  and integration conditions, which are not re-derived here. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ResidualProcesses
namespace JointScaleStatistics

open BoundedProcesses OuterWeakConvergence JointScaleIndex JointScalePrimary

section StatVec

variable {J I : Type*} [Fintype J]

/-- The vector of per-scale statistics of a joint path. -/
noncomputable def statVec (Φ : J → BoundedPath I → ℝ) (x : BoundedPath (JointIndex J I)) :
    J → ℝ :=
  fun j ↦ Φ j (slice j x)

omit [Fintype J] in
theorem statVec_apply (Φ : J → BoundedPath I → ℝ) (x : BoundedPath (JointIndex J I)) (j : J) :
    statVec Φ x j = Φ j (slice j x) := rfl

omit [Fintype J] in
theorem statVec_continuous {Φ : J → BoundedPath I → ℝ} (hΦ : ∀ j, Continuous (Φ j)) :
    Continuous (statVec Φ) :=
  continuous_pi (fun j ↦ (hΦ j).comp (slice_continuous j))

/-- The statistic vector of 1-Lipschitz statistics is 1-Lipschitz. -/
theorem statVec_lipschitz {Φ : J → BoundedPath I → ℝ} (hΦ : ∀ j, LipschitzWith 1 (Φ j)) :
    LipschitzWith 1 (statVec Φ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro j
  calc dist (Φ j (slice j x)) (Φ j (slice j y)) ≤ 1 * dist (slice j x) (slice j y) := by
        simpa only [NNReal.coe_one] using (hΦ j).dist_le_mul (slice j x) (slice j y)
    _ ≤ dist x y := by rw [one_mul]; exact dist_slice_le j x y

/-- The whole-line Kolmogorov–Smirnov statistic vector `(‖x_j‖_∞)_j`. -/
noncomputable def ksVec (x : BoundedPath (JointIndex J I)) : J → ℝ :=
  statVec (fun _ w ↦ ‖w‖) x

omit [Fintype J] in
theorem ksVec_apply (x : BoundedPath (JointIndex J I)) (j : J) : ksVec x j = ‖slice j x‖ := rfl

omit [Fintype J] in
theorem ks_lipschitz : ∀ _j : J, LipschitzWith 1 (fun w : BoundedPath I ↦ ‖w‖) :=
  fun _ ↦ lipschitzWith_one_norm

end StatVec

section Transfer

variable {J I : Type*} [Fintype J]
  [MeasurableSpace (BoundedPath (JointIndex J I))] [BorelSpace (BoundedPath (JointIndex J I))]
  {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- **Primary statistics.**  Joint outer weak convergence of the primary paths gives
convergence in law of the statistic vector, in the form `hprim` of
`WeakRankCalibration.minp_fixed`. -/
theorem stat_primary (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (X : ℕ → Ω → BoundedPath (JointIndex J I)) (Y : Ω' → BoundedPath (JointIndex J I))
    (hY : Measurable Y)
    (hconv : ∀ f : BoundedContinuousFunction (BoundedPath (JointIndex J I)) ℝ,
      Tendsto (fun n ↦ boundedUpperMean (P n) (X n) f) atTop (𝓝 (∫ ω, f (Y ω) ∂Q')))
    (Φ : J → BoundedPath I → ℝ) (hΦ : ∀ j, Continuous (Φ j))
    (hXm : ∀ n, Measurable (fun ω ↦ statVec Φ (X n ω))) :
    ∀ f : (J → ℝ) →ᵇ ℝ, Tendsto (fun n ↦ ∫ ω, f (statVec Φ (X n ω)) ∂P n) atTop
      (𝓝 (∫ x, f x ∂(Q'.map (fun ω ↦ statVec Φ (Y ω))))) := by
  intro f
  have hc := statVec_continuous hΦ
  have hYm : Measurable (fun ω ↦ statVec Φ (Y ω)) := hc.measurable.comp hY
  rw [integral_map hYm.aemeasurable f.continuous.aestronglyMeasurable]
  have heq (n : ℕ) : ∫ ω, f (statVec Φ (X n ω)) ∂P n =
      boundedUpperMean (P n) (X n) (f.compContinuous ⟨statVec Φ, hc⟩) := by
    rw [← boundedUpperMean_comp,
      bounded_upper_mean_eq_integral _ _ _ (f.continuous.measurable.comp (hXm n))]
  simp only [heq]
  exact hconv _

/-- **Secondary statistics.**  The conditional bounded-Lipschitz limit of the joint secondary
paths, with a deterministic limit law, gives the conditional bounded-Lipschitz limit of the
secondary statistic vectors, in the form `hsec` of `WeakRankCalibration.minp_fixed`. -/
theorem stat_conditional {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (P : ℕ → Measure Ω) (ν : (n : ℕ) → Measure (Ξ n)) (Q' : Measure Ω')
    (Xs : (n : ℕ) → Ω → Ξ n → BoundedPath (JointIndex J I)) (hXs : ∀ n ω, Measurable (Xs n ω))
    (Y : Ω' → BoundedPath (JointIndex J I)) (hY : Measurable Y)
    (hconv : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω |
      ∃ h : BoundedContinuousFunction (BoundedPath (JointIndex J I)) ℝ,
        LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (Xs n ω ξ) ∂ν n) - ∫ x, h (Y x) ∂Q'|}) atTop (𝓝 0))
    (Φ : J → BoundedPath I → ℝ) (hΦ : ∀ j, LipschitzWith 1 (Φ j))
    (L : ℕ → Kernel Ω (J → ℝ)) (hL : ∀ n ω, L n ω = (ν n).map (fun ξ ↦ statVec Φ (Xs n ω ξ))) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω |
      ∃ h : (J → ℝ) →ᵇ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ y, h y ∂(L n ω)) - ∫ y, h y ∂(Q'.map (fun x ↦ statVec Φ (Y x)))|}) atTop
        (𝓝 0) := by
  intro ε hε
  have hl := statVec_lipschitz hΦ
  have hc := hl.continuous
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hconv ε hε)
    (fun _ ↦ zero_le) (fun n ↦ measure_mono ?_)
  rintro ω ⟨h, hh, hb, hgap⟩
  have hXsm : Measurable (fun ξ ↦ statVec Φ (Xs n ω ξ)) := hc.measurable.comp (hXs n ω)
  have hYm : Measurable (fun x ↦ statVec Φ (Y x)) := hc.measurable.comp hY
  refine ⟨h.compContinuous ⟨statVec Φ, hc⟩, ?_, fun y ↦ hb _, ?_⟩
  · have hl' : LipschitzWith 1 (⇑h ∘ statVec Φ) := by simpa only [mul_one] using hh.comp hl
    exact hl'
  · rw [hL n ω, integral_map hXsm.aemeasurable h.continuous.aestronglyMeasurable,
      integral_map hYm.aemeasurable h.continuous.aestronglyMeasurable] at hgap
    exact hgap

end Transfer

section EndToEnd

variable {J I : Type*} [Fintype J] [Nonempty J]
  [MeasurableSpace (BoundedPath (JointIndex J I))] [BorelSpace (BoundedPath (JointIndex J I))]
  {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {Ξ : ℕ → Type*}
  [∀ n, MeasurableSpace (Ξ n)]

/-- **Corollary `cor:data-driven-minp`(b), fixed `B`, from the joint process limits.**
Let the joint primary path converge in the outer weak sense to a measurable `Y`, and the
joint secondary path converge conditionally (bounded-Lipschitz, in outer probability) to the
same deterministic law, the law of `Y`.  Let the per-scale statistics be 1-Lipschitz, the
primary statistic vector measurable, `L n ω` the conditional law of a secondary statistic
vector, and the marginal cdfs of the limiting statistic law continuous.  Then the rejection
probability of the symmetric minimum-`p` rule converges, and its limit `π` satisfies
`max{0, k+1−m}/N ≤ π ≤ k/N`, `k = ⌊αN⌋`, `N = B+1`. -/
theorem minp_fixed_of_processes (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (ν : (n : ℕ) → Measure (Ξ n)) (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (X : ℕ → Ω → BoundedPath (JointIndex J I))
    (Xs : (n : ℕ) → Ω → Ξ n → BoundedPath (JointIndex J I)) (hXs : ∀ n ω, Measurable (Xs n ω))
    (Y : Ω' → BoundedPath (JointIndex J I)) (hY : Measurable Y)
    (hprimproc : ∀ f : BoundedContinuousFunction (BoundedPath (JointIndex J I)) ℝ,
      Tendsto (fun n ↦ boundedUpperMean (P n) (X n) f) atTop (𝓝 (∫ ω, f (Y ω) ∂Q')))
    (hsecproc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω |
      ∃ h : BoundedContinuousFunction (BoundedPath (JointIndex J I)) ℝ,
        LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (Xs n ω ξ) ∂ν n) - ∫ x, h (Y x) ∂Q'|}) atTop (𝓝 0))
    (Φ : J → BoundedPath I → ℝ) (hΦ : ∀ j, LipschitzWith 1 (Φ j))
    (hXm : ∀ n, Measurable (fun ω ↦ statVec Φ (X n ω)))
    (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (hL : ∀ n ω, L n ω = (ν n).map (fun ξ ↦ statVec Φ (Xs n ω ξ)))
    (hcdf : ∀ j, Continuous (PValues.cdfReal
      ((Q'.map (fun x ↦ statVec Φ (Y x))).map (fun z ↦ z j))))
    (B : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (L n) B).real
        {z | ScaleRankLaw.pvalue B (statVec Φ (X n z.1), z.2) ≤ α}) atTop
      (𝓝 (((Q'.map (fun x ↦ statVec Φ (Y x))).prod
        (Measure.pi (fun _ : Fin B ↦ Q'.map (fun x ↦ statVec Φ (Y x))))).real
          {z | ScaleRankLaw.pvalue B z ≤ α})) ∧
    max 0 ((⌊α * (B+1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card J) / (B+1 : ℕ) ≤
      ((Q'.map (fun x ↦ statVec Φ (Y x))).prod
        (Measure.pi (fun _ : Fin B ↦ Q'.map (fun x ↦ statVec Φ (Y x))))).real
          {z | ScaleRankLaw.pvalue B z ≤ α} ∧
    ((Q'.map (fun x ↦ statVec Φ (Y x))).prod
        (Measure.pi (fun _ : Fin B ↦ Q'.map (fun x ↦ statVec Φ (Y x))))).real
          {z | ScaleRankLaw.pvalue B z ≤ α} ≤ (⌊α * (B+1 : ℕ)⌋₊ : ℝ) / (B+1 : ℕ) :=
  WeakRankCalibration.minp_fixed P (fun n ω ↦ statVec Φ (X n ω)) hXm L
    (Q'.map (fun x ↦ statVec Φ (Y x)))
    (stat_primary P Q' X Y hY hprimproc Φ (fun j ↦ (hΦ j).continuous) hXm)
    (stat_conditional P ν Q' Xs hXs Y hY hsecproc Φ hΦ L hL) hcdf B hα0 hα1

/-- **Corollary `cor:data-driven-minp`(c), growing `B`, from the joint process limits.**
Under the hypotheses of `minp_fixed_of_processes`, for every `B_n → ∞`,
`P(p̂_{n,min} ≤ α) → α` for every `0 < α < 1`. -/
theorem minp_growing_of_processes (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (ν : (n : ℕ) → Measure (Ξ n)) (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (X : ℕ → Ω → BoundedPath (JointIndex J I))
    (Xs : (n : ℕ) → Ω → Ξ n → BoundedPath (JointIndex J I)) (hXs : ∀ n ω, Measurable (Xs n ω))
    (Y : Ω' → BoundedPath (JointIndex J I)) (hY : Measurable Y)
    (hprimproc : ∀ f : BoundedContinuousFunction (BoundedPath (JointIndex J I)) ℝ,
      Tendsto (fun n ↦ boundedUpperMean (P n) (X n) f) atTop (𝓝 (∫ ω, f (Y ω) ∂Q')))
    (hsecproc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω |
      ∃ h : BoundedContinuousFunction (BoundedPath (JointIndex J I)) ℝ,
        LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (Xs n ω ξ) ∂ν n) - ∫ x, h (Y x) ∂Q'|}) atTop (𝓝 0))
    (Φ : J → BoundedPath I → ℝ) (hΦ : ∀ j, LipschitzWith 1 (Φ j))
    (hXm : ∀ n, Measurable (fun ω ↦ statVec Φ (X n ω)))
    (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (hL : ∀ n ω, L n ω = (ν n).map (fun ξ ↦ statVec Φ (Xs n ω ξ)))
    (hcdf : ∀ j, Continuous (PValues.cdfReal
      ((Q'.map (fun x ↦ statVec Φ (Y x))).map (fun z ↦ z j))))
    (B : ℕ → ℕ) (hB : Tendsto B atTop atTop) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (L n) (B n)).real
      {z | ScaleRankLaw.pvalue (B n) (statVec Φ (X n z.1), z.2) ≤ α}) atTop (𝓝 α) :=
  WeakRankCalibration.minp_growing P (fun n ω ↦ statVec Φ (X n ω)) hXm L
    (Q'.map (fun x ↦ statVec Φ (Y x)))
    (stat_primary P Q' X Y hY hprimproc Φ (fun j ↦ (hΦ j).continuous) hXm)
    (stat_conditional P ν Q' Xs hXs Y hY hsecproc Φ hΦ L hL) hcdf B hB hα0 hα1

/-- **Whole-line KS, fixed `B`.**  `minp_fixed_of_processes` for the vector of
Kolmogorov–Smirnov statistics `(‖Ŵ_j‖_∞)_j`. -/
theorem ks_minp_fixed (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (ν : (n : ℕ) → Measure (Ξ n)) (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (X : ℕ → Ω → BoundedPath (JointIndex J I))
    (Xs : (n : ℕ) → Ω → Ξ n → BoundedPath (JointIndex J I)) (hXs : ∀ n ω, Measurable (Xs n ω))
    (Y : Ω' → BoundedPath (JointIndex J I)) (hY : Measurable Y)
    (hprimproc : ∀ f : BoundedContinuousFunction (BoundedPath (JointIndex J I)) ℝ,
      Tendsto (fun n ↦ boundedUpperMean (P n) (X n) f) atTop (𝓝 (∫ ω, f (Y ω) ∂Q')))
    (hsecproc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω |
      ∃ h : BoundedContinuousFunction (BoundedPath (JointIndex J I)) ℝ,
        LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (Xs n ω ξ) ∂ν n) - ∫ x, h (Y x) ∂Q'|}) atTop (𝓝 0))
    (hXm : ∀ n, Measurable (fun ω ↦ ksVec (X n ω)))
    (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (hL : ∀ n ω, L n ω = (ν n).map (fun ξ ↦ ksVec (Xs n ω ξ)))
    (hcdf : ∀ j, Continuous (PValues.cdfReal ((Q'.map (fun x ↦ ksVec (Y x))).map (fun z ↦ z j))))
    (B : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (L n) B).real
        {z | ScaleRankLaw.pvalue B (ksVec (X n z.1), z.2) ≤ α}) atTop
      (𝓝 (((Q'.map (fun x ↦ ksVec (Y x))).prod
        (Measure.pi (fun _ : Fin B ↦ Q'.map (fun x ↦ ksVec (Y x))))).real
          {z | ScaleRankLaw.pvalue B z ≤ α})) ∧
    max 0 ((⌊α * (B+1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card J) / (B+1 : ℕ) ≤
      ((Q'.map (fun x ↦ ksVec (Y x))).prod
        (Measure.pi (fun _ : Fin B ↦ Q'.map (fun x ↦ ksVec (Y x))))).real
          {z | ScaleRankLaw.pvalue B z ≤ α} ∧
    ((Q'.map (fun x ↦ ksVec (Y x))).prod
        (Measure.pi (fun _ : Fin B ↦ Q'.map (fun x ↦ ksVec (Y x))))).real
          {z | ScaleRankLaw.pvalue B z ≤ α} ≤ (⌊α * (B+1 : ℕ)⌋₊ : ℝ) / (B+1 : ℕ) :=
  minp_fixed_of_processes P ν Q' X Xs hXs Y hY hprimproc hsecproc (fun _ w ↦ ‖w‖) ks_lipschitz
    hXm L hL hcdf B hα0 hα1

/-- **Whole-line KS, growing `B`.** -/
theorem ks_minp_growing (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (ν : (n : ℕ) → Measure (Ξ n)) (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (X : ℕ → Ω → BoundedPath (JointIndex J I))
    (Xs : (n : ℕ) → Ω → Ξ n → BoundedPath (JointIndex J I)) (hXs : ∀ n ω, Measurable (Xs n ω))
    (Y : Ω' → BoundedPath (JointIndex J I)) (hY : Measurable Y)
    (hprimproc : ∀ f : BoundedContinuousFunction (BoundedPath (JointIndex J I)) ℝ,
      Tendsto (fun n ↦ boundedUpperMean (P n) (X n) f) atTop (𝓝 (∫ ω, f (Y ω) ∂Q')))
    (hsecproc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω |
      ∃ h : BoundedContinuousFunction (BoundedPath (JointIndex J I)) ℝ,
        LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (Xs n ω ξ) ∂ν n) - ∫ x, h (Y x) ∂Q'|}) atTop (𝓝 0))
    (hXm : ∀ n, Measurable (fun ω ↦ ksVec (X n ω)))
    (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (hL : ∀ n ω, L n ω = (ν n).map (fun ξ ↦ ksVec (Xs n ω ξ)))
    (hcdf : ∀ j, Continuous (PValues.cdfReal ((Q'.map (fun x ↦ ksVec (Y x))).map (fun z ↦ z j))))
    (B : ℕ → ℕ) (hB : Tendsto B atTop atTop) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (L n) (B n)).real
      {z | ScaleRankLaw.pvalue (B n) (ksVec (X n z.1), z.2) ≤ α}) atTop (𝓝 α) :=
  minp_growing_of_processes P ν Q' X Xs hXs Y hY hprimproc hsecproc (fun _ w ↦ ‖w‖)
    ks_lipschitz hXm L hL hcdf B hB hα0 hα1

end EndToEnd

section Replacement

variable {J : Type*} [Fintype J] {Ω : Type*} [MeasurableSpace Ω]

/-- A coordinatewise `o_p(1)` difference of two vectors is an `o_p(1)` difference in the
maximum norm. -/
theorem vector_small (P : ℕ → Measure Ω) (X X' : ℕ → Ω → J → ℝ)
    (herr : ∀ j (δ : ℝ), 0 < δ → Tendsto (fun n ↦ P n {ω | δ < |X' n ω j - X n ω j|}) atTop
      (𝓝 0)) :
    ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P n {ω | δ < dist (X' n ω) (X n ω)}) atTop (𝓝 0) := by
  intro δ hδ
  have hsum : Tendsto (fun n ↦ ∑ j, P n {ω | δ < |X' n ω j - X n ω j|}) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun j _ ↦ herr j δ hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    (fun n ↦ ?_)
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le _ _)
  intro ω hω
  have hω' : δ < dist (X' n ω) (X n ω) := hω
  obtain ⟨j, hj⟩ : ∃ j, δ < dist (X' n ω j) (X n ω j) := by
    by_contra hcon
    push Not at hcon
    exact absurd ((dist_pi_le_iff hδ.le).mpr hcon) (not_le.mpr hω')
  rw [Real.dist_eq] at hj
  exact Set.mem_iUnion.mpr ⟨j, hj⟩

/-- **Primary replacement.**  If the ideal statistic vectors converge in law and the
implemented ones differ from them by `o_p(1)` at every scale, the implemented statistic
vectors converge in law to the same limit. -/
theorem law_replacement (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X X' : ℕ → Ω → J → ℝ) (hX : ∀ n, Measurable (X n)) (hX' : ∀ n, Measurable (X' n))
    (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q]
    (hlaw : ∀ f : (J → ℝ) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ ω, f (X n ω) ∂P n) atTop (𝓝 (∫ x, f x ∂Q)))
    (herr : ∀ j (δ : ℝ), 0 < δ → Tendsto (fun n ↦ P n {ω | δ < |X' n ω j - X n ω j|}) atTop
      (𝓝 0)) :
    ∀ f : (J → ℝ) →ᵇ ℝ, Tendsto (fun n ↦ ∫ ω, f (X' n ω) ∂P n) atTop (𝓝 (∫ x, f x ∂Q)) := by
  intro f
  have hY (g : BoundedContinuousFunction (J → ℝ) ℝ) :
      Tendsto (fun n ↦ boundedUpperMean (P n) (X n) g) atTop (𝓝 (∫ x, g (id x) ∂Q)) := by
    simp only [id]
    have heq (n : ℕ) : boundedUpperMean (P n) (X n) g = ∫ ω, g (X n ω) ∂P n :=
      bounded_upper_mean_eq_integral _ _ _ (g.continuous.measurable.comp (hX n))
    simp only [heq]
    exact hlaw g
  have h := bounded_continuous_limit_transfer P Q X' X id
    (fun g hg ↦ hg.measurable) (vector_small P X X' herr) hY f
  have heq (n : ℕ) : boundedUpperMean (P n) (X' n) f = ∫ ω, f (X' n ω) ∂P n :=
    bounded_upper_mean_eq_integral _ _ _ (f.continuous.measurable.comp (hX' n))
  simp only [heq, id] at h
  exact h

/-- **Conditional replacement.**  If the conditional laws of the ideal secondary statistic
vectors converge in bounded-Lipschitz distance, in outer probability, and the implemented
secondary statistics differ from the ideal ones by a conditionally `o_p(1)` amount at every
scale, the conditional laws of the implemented ones converge to the same limit. -/
theorem conditional_replacement {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (P : ℕ → Measure Ω) (ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (T T' : (n : ℕ) → Ω → Ξ n → J → ℝ) (hT : ∀ n ω, Measurable (T n ω))
    (hT' : ∀ n ω, Measurable (T' n ω)) (Q : Measure (J → ℝ))
    (hsec : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω |
      ∃ h : (J → ℝ) →ᵇ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (T n ω ξ) ∂ν n) - ∫ y, h y ∂Q|}) atTop (𝓝 0))
    (herr : ∀ j (δ η : ℝ), 0 < δ → 0 < η → Tendsto (fun n ↦ P n {ω |
      ENNReal.ofReal η < ν n {ξ | δ < |T' n ω ξ j - T n ω ξ j|}}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω |
      ∃ h : (J → ℝ) →ᵇ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (T' n ω ξ) ∂ν n) - ∫ y, h y ∂Q|}) atTop (𝓝 0) := by
  intro ε hε
  set m : ℕ := Fintype.card J with hm
  set δ : ℝ := ε / 4 with hδ
  set η : ℝ := ε / (8 * (m + 1)) with hη
  have hδpos : 0 < δ := by positivity
  have hηpos : 0 < η := by positivity
  have hsum : Tendsto (fun n ↦ P n {ω | ∃ h : (J → ℝ) →ᵇ ℝ, LipschitzWith 1 h ∧
      (∀ y, |h y| ≤ 1) ∧ ε / 2 < |(∫ ξ, h (T n ω ξ) ∂ν n) - ∫ y, h y ∂Q|} +
      ∑ j, P n {ω | ENNReal.ofReal η < ν n {ξ | δ < |T' n ω ξ j - T n ω ξ j|}}) atTop
      (𝓝 0) := by
    have h1 := hsec (ε / 2) (by positivity)
    have h2 : Tendsto (fun n ↦ ∑ j, P n {ω | ENNReal.ofReal η <
        ν n {ξ | δ < |T' n ω ξ j - T n ω ξ j|}}) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        tendsto_finsetSum Finset.univ (fun j _ ↦ herr j δ η hδpos hηpos)
    simpa only [add_zero] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    (fun n ↦ ?_)
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (measure_iUnion_fintype_le _ _)))
  rintro ω ⟨h, hh, hb, hgap⟩
  by_contra hcon
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
    not_lt] at hcon
  obtain ⟨hideal, hloc⟩ := hcon
  -- the ideal discrepancy for the same test
  have hI : |(∫ ξ, h (T n ω ξ) ∂ν n) - ∫ y, h y ∂Q| ≤ ε / 2 := by
    by_contra hc
    exact hideal h ⟨hh, hb, lt_of_not_ge hc⟩
  -- the replacement error
  have hset : MeasurableSet {ξ | δ < ‖T' n ω ξ - T n ω ξ‖} :=
    measurableSet_lt measurable_const (continuous_norm.measurable.comp ((hT' n ω).sub (hT n ω)))
  have hB : Integrable (fun ξ ↦ δ + 2 * ({ξ | δ < ‖T' n ω ξ - T n ω ξ‖}.indicator
      (fun _ ↦ (1:ℝ)) ξ)) (ν n) :=
    (integrable_const _).add (((integrable_const (1:ℝ)).indicator hset).const_mul 2)
  have hbound := SecondaryTransfer.bl_integral_sub_le (ν n) h hh hb (T' n ω) (T n ω) (hT' n ω)
    (hT n ω) _ hB (fun ξ ↦ by
      by_cases hξ : δ < ‖T' n ω ξ - T n ω ξ‖
      · rw [Set.indicator_of_mem (show ξ ∈ {ξ | δ < ‖T' n ω ξ - T n ω ξ‖} from hξ)]
        exact (min_le_left _ _).trans (by linarith)
      · rw [Set.indicator_of_notMem (show ξ ∉ {ξ | δ < ‖T' n ω ξ - T n ω ξ‖} from hξ),
          mul_zero, add_zero, dist_eq_norm]
        exact (min_le_right _ _).trans (le_of_not_gt hξ))
  rw [integral_add (integrable_const _) (((integrable_const (1:ℝ)).indicator hset).const_mul 2),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_indicator_const _ hset, smul_eq_mul, mul_one] at hbound
  -- the tail of the vector replacement error
  have htail : (ν n).real {ξ | δ < ‖T' n ω ξ - T n ω ξ‖} ≤ m * η := by
    have hsub : {ξ | δ < ‖T' n ω ξ - T n ω ξ‖} ⊆
        ⋃ j, {ξ | δ < |T' n ω ξ j - T n ω ξ j|} := by
      intro ξ hξ
      have hξ' : δ < ‖T' n ω ξ - T n ω ξ‖ := hξ
      obtain ⟨j, hj⟩ : ∃ j, δ < ‖(T' n ω ξ - T n ω ξ) j‖ := by
        by_contra hc
        push Not at hc
        exact absurd ((pi_norm_le_iff_of_nonneg hδpos.le).mpr hc) (not_le.mpr hξ')
      rw [Pi.sub_apply, Real.norm_eq_abs] at hj
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
    have h1 : (ν n) {ξ | δ < ‖T' n ω ξ - T n ω ξ‖} ≤ ENNReal.ofReal (m * η) := by
      calc (ν n) {ξ | δ < ‖T' n ω ξ - T n ω ξ‖}
          ≤ ∑ j, (ν n) {ξ | δ < |T' n ω ξ j - T n ω ξ j|} :=
            (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
        _ ≤ ∑ _j : J, ENNReal.ofReal η := Finset.sum_le_sum (fun j _ ↦ hloc j)
        _ = ENNReal.ofReal (m * η) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1
  have hmη : (m:ℝ) * η ≤ ε / 8 := by
    rw [hη]
    have hm1 : (0:ℝ) < m + 1 := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have htri := abs_sub_le (∫ ξ, h (T' n ω ξ) ∂ν n) (∫ ξ, h (T n ω ξ) ∂ν n) (∫ y, h y ∂Q)
  linarith

variable {Ω' : Type*} [MeasurableSpace Ω'] {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
  {I : Type*} [Nonempty J]
  [MeasurableSpace (BoundedPath (JointIndex J I))] [BorelSpace (BoundedPath (JointIndex J I))]

/-- **Implemented statistics, fixed `B`.**  The ideal statistic vectors `statVec Φ` of the
joint primary and secondary paths satisfy the joint process limits; the implemented
statistic vectors `Tprim`, `Tsec` (for example grid KS or empirical root CvM on the fitted
grid) differ from the ideal ones by `o_p(1)` at every scale, and conditionally `o_p(1)` for
the secondary draws.  Then the minimum-`p` rule built from the implemented statistics has
the fixed-`B` limit and bounds of `minp_fixed`, with the ideal limiting law. -/
theorem minp_fixed_implemented (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (X : ℕ → Ω → BoundedPath (JointIndex J I))
    (Xs : (n : ℕ) → Ω → Ξ n → BoundedPath (JointIndex J I)) (hXs : ∀ n ω, Measurable (Xs n ω))
    (Y : Ω' → BoundedPath (JointIndex J I)) (hY : Measurable Y)
    (hprimproc : ∀ f : BoundedContinuousFunction (BoundedPath (JointIndex J I)) ℝ,
      Tendsto (fun n ↦ boundedUpperMean (P n) (X n) f) atTop (𝓝 (∫ ω, f (Y ω) ∂Q')))
    (hsecproc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω |
      ∃ h : BoundedContinuousFunction (BoundedPath (JointIndex J I)) ℝ,
        LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (Xs n ω ξ) ∂ν n) - ∫ x, h (Y x) ∂Q'|}) atTop (𝓝 0))
    (Φ : J → BoundedPath I → ℝ) (hΦ : ∀ j, LipschitzWith 1 (Φ j))
    (hXm : ∀ n, Measurable (fun ω ↦ statVec Φ (X n ω)))
    (Tprim : ℕ → Ω → J → ℝ) (hTprim : ∀ n, Measurable (Tprim n))
    (Tsec : (n : ℕ) → Ω → Ξ n → J → ℝ) (hTsec : ∀ n ω, Measurable (Tsec n ω))
    (herrp : ∀ j (δ : ℝ), 0 < δ → Tendsto (fun n ↦ P n {ω |
      δ < |Tprim n ω j - statVec Φ (X n ω) j|}) atTop (𝓝 0))
    (herrs : ∀ j (δ η : ℝ), 0 < δ → 0 < η → Tendsto (fun n ↦ P n {ω |
      ENNReal.ofReal η < ν n {ξ | δ < |Tsec n ω ξ j - statVec Φ (Xs n ω ξ) j|}}) atTop (𝓝 0))
    (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (hL : ∀ n ω, L n ω = (ν n).map (Tsec n ω))
    (hcdf : ∀ j, Continuous (PValues.cdfReal
      ((Q'.map (fun x ↦ statVec Φ (Y x))).map (fun z ↦ z j))))
    (B : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (L n) B).real
        {z | ScaleRankLaw.pvalue B (Tprim n z.1, z.2) ≤ α}) atTop
      (𝓝 (((Q'.map (fun x ↦ statVec Φ (Y x))).prod
        (Measure.pi (fun _ : Fin B ↦ Q'.map (fun x ↦ statVec Φ (Y x))))).real
          {z | ScaleRankLaw.pvalue B z ≤ α})) ∧
    max 0 ((⌊α * (B+1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card J) / (B+1 : ℕ) ≤
      ((Q'.map (fun x ↦ statVec Φ (Y x))).prod
        (Measure.pi (fun _ : Fin B ↦ Q'.map (fun x ↦ statVec Φ (Y x))))).real
          {z | ScaleRankLaw.pvalue B z ≤ α} ∧
    ((Q'.map (fun x ↦ statVec Φ (Y x))).prod
        (Measure.pi (fun _ : Fin B ↦ Q'.map (fun x ↦ statVec Φ (Y x))))).real
          {z | ScaleRankLaw.pvalue B z ≤ α} ≤ (⌊α * (B+1 : ℕ)⌋₊ : ℝ) / (B+1 : ℕ) := by
  have hc := (statVec_lipschitz hΦ).continuous
  have hprim := stat_primary P Q' X Y hY hprimproc Φ (fun j ↦ (hΦ j).continuous) hXm
  have hprim' := law_replacement P (fun n ω ↦ statVec Φ (X n ω)) Tprim hXm hTprim _ hprim herrp
  -- the ideal conditional statistic limit, in integral form
  have hsec0 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω |
      ∃ h : (J → ℝ) →ᵇ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (statVec Φ (Xs n ω ξ)) ∂ν n) -
          ∫ y, h y ∂(Q'.map (fun x ↦ statVec Φ (Y x)))|}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hsecproc ε hε)
      (fun _ ↦ zero_le) (fun n ↦ measure_mono ?_)
    rintro ω ⟨h, hh, hb, hgap⟩
    have hYm : Measurable (fun x ↦ statVec Φ (Y x)) := hc.measurable.comp hY
    refine ⟨h.compContinuous ⟨statVec Φ, hc⟩, ?_, fun y ↦ hb _, ?_⟩
    · have hl' : LipschitzWith 1 (⇑h ∘ statVec Φ) := by
        simpa only [mul_one] using hh.comp (statVec_lipschitz hΦ)
      exact hl'
    · rw [integral_map hYm.aemeasurable h.continuous.aestronglyMeasurable] at hgap
      exact hgap
  have hsec1 := conditional_replacement P ν (fun n ω ξ ↦ statVec Φ (Xs n ω ξ)) Tsec
    (fun n ω ↦ hc.measurable.comp (hXs n ω)) hTsec _ hsec0 herrs
  have hsec : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω |
      ∃ h : (J → ℝ) →ᵇ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ y, h y ∂(L n ω)) - ∫ y, h y ∂(Q'.map (fun x ↦ statVec Φ (Y x)))|}) atTop
        (𝓝 0) := by
    intro ε hε
    refine (hsec1 ε hε).congr (fun n ↦ ?_)
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, hh, hb, hgap⟩
      refine ⟨h, hh, hb, ?_⟩
      rwa [hL n ω, integral_map (hTsec n ω).aemeasurable h.continuous.aestronglyMeasurable]
    · rintro ⟨h, hh, hb, hgap⟩
      refine ⟨h, hh, hb, ?_⟩
      rwa [hL n ω, integral_map (hTsec n ω).aemeasurable h.continuous.aestronglyMeasurable]
        at hgap
  exact WeakRankCalibration.minp_fixed P Tprim hTprim L (Q'.map (fun x ↦ statVec Φ (Y x)))
    hprim' hsec hcdf B hα0 hα1

/-- **Implemented statistics, growing `B`.** -/
theorem minp_growing_implemented (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (X : ℕ → Ω → BoundedPath (JointIndex J I))
    (Xs : (n : ℕ) → Ω → Ξ n → BoundedPath (JointIndex J I)) (hXs : ∀ n ω, Measurable (Xs n ω))
    (Y : Ω' → BoundedPath (JointIndex J I)) (hY : Measurable Y)
    (hprimproc : ∀ f : BoundedContinuousFunction (BoundedPath (JointIndex J I)) ℝ,
      Tendsto (fun n ↦ boundedUpperMean (P n) (X n) f) atTop (𝓝 (∫ ω, f (Y ω) ∂Q')))
    (hsecproc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω |
      ∃ h : BoundedContinuousFunction (BoundedPath (JointIndex J I)) ℝ,
        LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (Xs n ω ξ) ∂ν n) - ∫ x, h (Y x) ∂Q'|}) atTop (𝓝 0))
    (Φ : J → BoundedPath I → ℝ) (hΦ : ∀ j, LipschitzWith 1 (Φ j))
    (hXm : ∀ n, Measurable (fun ω ↦ statVec Φ (X n ω)))
    (Tprim : ℕ → Ω → J → ℝ) (hTprim : ∀ n, Measurable (Tprim n))
    (Tsec : (n : ℕ) → Ω → Ξ n → J → ℝ) (hTsec : ∀ n ω, Measurable (Tsec n ω))
    (herrp : ∀ j (δ : ℝ), 0 < δ → Tendsto (fun n ↦ P n {ω |
      δ < |Tprim n ω j - statVec Φ (X n ω) j|}) atTop (𝓝 0))
    (herrs : ∀ j (δ η : ℝ), 0 < δ → 0 < η → Tendsto (fun n ↦ P n {ω |
      ENNReal.ofReal η < ν n {ξ | δ < |Tsec n ω ξ j - statVec Φ (Xs n ω ξ) j|}}) atTop (𝓝 0))
    (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (hL : ∀ n ω, L n ω = (ν n).map (Tsec n ω))
    (hcdf : ∀ j, Continuous (PValues.cdfReal
      ((Q'.map (fun x ↦ statVec Φ (Y x))).map (fun z ↦ z j))))
    (B : ℕ → ℕ) (hB : Tendsto B atTop atTop) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (L n) (B n)).real
      {z | ScaleRankLaw.pvalue (B n) (Tprim n z.1, z.2) ≤ α}) atTop (𝓝 α) := by
  have hc := (statVec_lipschitz hΦ).continuous
  have hprim := stat_primary P Q' X Y hY hprimproc Φ (fun j ↦ (hΦ j).continuous) hXm
  have hprim' := law_replacement P (fun n ω ↦ statVec Φ (X n ω)) Tprim hXm hTprim _ hprim herrp
  have hsec0 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω |
      ∃ h : (J → ℝ) →ᵇ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (statVec Φ (Xs n ω ξ)) ∂ν n) -
          ∫ y, h y ∂(Q'.map (fun x ↦ statVec Φ (Y x)))|}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hsecproc ε hε)
      (fun _ ↦ zero_le) (fun n ↦ measure_mono ?_)
    rintro ω ⟨h, hh, hb, hgap⟩
    have hYm : Measurable (fun x ↦ statVec Φ (Y x)) := hc.measurable.comp hY
    refine ⟨h.compContinuous ⟨statVec Φ, hc⟩, ?_, fun y ↦ hb _, ?_⟩
    · have hl' : LipschitzWith 1 (⇑h ∘ statVec Φ) := by
        simpa only [mul_one] using hh.comp (statVec_lipschitz hΦ)
      exact hl'
    · rw [integral_map hYm.aemeasurable h.continuous.aestronglyMeasurable] at hgap
      exact hgap
  have hsec1 := conditional_replacement P ν (fun n ω ξ ↦ statVec Φ (Xs n ω ξ)) Tsec
    (fun n ω ↦ hc.measurable.comp (hXs n ω)) hTsec _ hsec0 herrs
  have hsec : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω |
      ∃ h : (J → ℝ) →ᵇ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ y, h y ∂(L n ω)) - ∫ y, h y ∂(Q'.map (fun x ↦ statVec Φ (Y x)))|}) atTop
        (𝓝 0) := by
    intro ε hε
    refine (hsec1 ε hε).congr (fun n ↦ ?_)
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, hh, hb, hgap⟩
      refine ⟨h, hh, hb, ?_⟩
      rwa [hL n ω, integral_map (hTsec n ω).aemeasurable h.continuous.aestronglyMeasurable]
    · rintro ⟨h, hh, hb, hgap⟩
      refine ⟨h, hh, hb, ?_⟩
      rwa [hL n ω, integral_map (hTsec n ω).aemeasurable h.continuous.aestronglyMeasurable]
        at hgap
  exact WeakRankCalibration.minp_growing P Tprim hTprim L (Q'.map (fun x ↦ statVec Φ (Y x)))
    hprim' hsec hcdf B hB hα0 hα1

end Replacement

end JointScaleStatistics
end ResidualProcesses
