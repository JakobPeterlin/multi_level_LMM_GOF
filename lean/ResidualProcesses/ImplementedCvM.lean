import ResidualProcesses.CDFCvMLimits

/-! The implemented CvM statistic evaluates the path at every raw fitted
ordering value, with multiplicity, and stores the root sum of squares. For a
smooth path its integrating measure is still the empirical raw-ordering
measure: smoothing the path does not smooth the integrating measure.

The finite identities below allow ties.  The asymptotic statements use
raw-cdf convergence and uniform continuity of limit paths in its comparison
semimetric.  Continuity of the scalar null statistic's cdf is a separate
calibration assumption. The root mean square is the normalized version;
its multiplier ranks agree exactly with the stored root sum of squares. -/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace ResidualProcesses
namespace ImplementedCvM

open BoundedProcesses OuterExpectation OuterWeakConvergence CDFCvMLimits
open CDFEquicontinuous CramerVonMises PValues

/-- Squared CvM as computed on the raw sample grid, including duplicate points. -/
noncomputable def gridSquare {n : ℕ} (u : Fin n → ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑ i, (f (u i))^2)/(n : ℝ)

/-- The normalized root mean square, used for the asymptotic functional. -/
noncomputable def gridRoot {n : ℕ} (u : Fin n → ℝ) (f : ℝ → ℝ) : ℝ :=
  Real.sqrt (gridSquare u f)

/-- The root sum of squares actually stored by `process_block!`. -/
noncomputable def gridRSS {n : ℕ} (u : Fin n → ℝ) (f : ℝ → ℝ) : ℝ :=
  Real.sqrt (∑ i, (f (u i))^2)

theorem gridSquare_nonneg {n : ℕ} (u : Fin n → ℝ) (f : ℝ → ℝ) :
    0 ≤ gridSquare u f :=
  div_nonneg (Finset.sum_nonneg (fun _i _ ↦ sq_nonneg _)) (Nat.cast_nonneg n)

/-- No distinctness hypothesis: each observation contributes mass `1/n`. -/
theorem gridSquare_eq_integral {n : ℕ} (u : Fin n → ℝ) (hn : 1 ≤ n) (f : ℝ → ℝ) :
    gridSquare u f = ∫ t, (f t)^2 ∂(empiricalMeasure u hn : Measure ℝ) :=
  (empirical_statistic_eq u hn f).symm

theorem index_integral_eq_gridSquare (ρ : ProbabilityMeasure ℝ) {n : ℕ}
    (u : Fin n → ℝ) (hn : 1 ≤ n) (f : Index ρ → ℝ) :
    (∫ t : Index ρ, (f t)^2
      ∂(indexMeasure ρ (empiricalMeasure u hn) : Measure (Index ρ))) =
      gridSquare u (fun t ↦ f t) := by
  change (∫ t : ℝ, (f t)^2 ∂(empiricalMeasure u hn : Measure ℝ)) = _
  exact empirical_statistic_eq u hn (fun t ↦ f t)

theorem gridRoot_sq {n : ℕ} (u : Fin n → ℝ) (f : ℝ → ℝ) :
    (gridRoot u f)^2 = gridSquare u f := Real.sq_sqrt (gridSquare_nonneg u f)

theorem gridRSS_eq_sqrt_mul_gridRoot {n : ℕ} (u : Fin n → ℝ)
    (hn : 1 ≤ n) (f : ℝ → ℝ) :
    gridRSS u f = Real.sqrt (n : ℝ)*gridRoot u f := by
  rw [gridRSS, gridRoot, ← Real.sqrt_mul (Nat.cast_nonneg n)]
  congr 1
  unfold gridSquare
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- The smooth finite matrix formula is integrated against raw points. -/
theorem smooth_gridSquare_formula {n : ℕ} (w : SmoothWeights.Weight) (u z : Fin n → ℝ) :
    gridSquare u (fun t ↦ SmoothMatrices.path w id u z t) =
      (∑ j, ((Real.sqrt (n : ℝ))⁻¹ * ∑ i, w (u i-u j)*z i)^2)/(n : ℝ) := rfl

/-- Applying the square root preserves every weak ordering, including ties. -/
theorem gridRoot_le_iff {n k : ℕ} (u : Fin n → ℝ) (v : Fin k → ℝ)
    (f g : ℝ → ℝ) :
    gridRoot u f ≤ gridRoot v g ↔ gridSquare u f ≤ gridSquare v g := by
  exact Real.sqrt_le_sqrt_iff (gridSquare_nonneg v g)

/-- Exact multiplier tail probabilities agree for squared and reported CvM. -/
theorem gridRoot_tail_eq {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) (u : Fin n → ℝ) (f : ℝ → ℝ) (g : Ξ → ℝ → ℝ) :
    ν.real {ξ | gridRoot u f ≤ gridRoot u (g ξ)} =
      ν.real {ξ | gridSquare u f ≤ gridSquare u (g ξ)} := by
  congr 1
  ext ξ
  exact gridRoot_le_iff u u f (g ξ)

/-- The stored root sum of squares and the squared empirical integral
have identical ranks at the common sample size. -/
theorem gridRSS_le_iff {n : ℕ} (u : Fin n → ℝ) (hn : 1 ≤ n) (f g : ℝ → ℝ) :
    gridRSS u f ≤ gridRSS u g ↔ gridSquare u f ≤ gridSquare u g := by
  rw [gridRSS_eq_sqrt_mul_gridRoot u hn f, gridRSS_eq_sqrt_mul_gridRoot u hn g,
    mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr (show (0 : ℝ) < n from by exact_mod_cast hn)),
    gridRoot_le_iff]

theorem gridRSS_tail_eq {n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) (u : Fin n → ℝ) (hn : 1 ≤ n) (f : ℝ → ℝ) (g : Ξ → ℝ → ℝ) :
    ν.real {ξ | gridRSS u f ≤ gridRSS u (g ξ)} =
      ν.real {ξ | gridSquare u f ≤ gridSquare u (g ξ)} := by
  congr 1
  ext ξ
  exact gridRSS_le_iff u hn f (g ξ)

/-- The finite Monte Carlo exceedance count, and hence its plus-one p-value,
is unchanged by reporting root mean square. -/
theorem gridRoot_mc_count_eq {n B : ℕ} (u : Fin n → ℝ)
    (f : ℝ → ℝ) (g : Fin B → ℝ → ℝ) :
    (Finset.univ.filter (fun b ↦ gridRoot u f ≤ gridRoot u (g b))).card =
      (Finset.univ.filter (fun b ↦ gridSquare u f ≤ gridSquare u (g b))).card := by
  simp only [gridRoot_le_iff]

theorem gridRSS_mc_count_eq {n B : ℕ} (u : Fin n → ℝ) (hn : 1 ≤ n)
    (f : ℝ → ℝ) (g : Fin B → ℝ → ℝ) :
    (Finset.univ.filter (fun b ↦ gridRSS u f ≤ gridRSS u (g b))).card =
      (Finset.univ.filter (fun b ↦ gridSquare u f ≤ gridSquare u (g b))).card := by
  simp only [gridRSS_le_iff u hn]

noncomputable def sqrtTest (h : BoundedContinuousFunction ℝ ℝ) :
    BoundedContinuousFunction ℝ ℝ := h.compContinuous ⟨Real.sqrt, Real.continuous_sqrt⟩

theorem sqrtTest_apply (h : BoundedContinuousFunction ℝ ℝ) (x : ℝ) :
    sqrtTest h x = h (Real.sqrt x) := rfl

theorem boundedUpperMean_sqrt {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → ℝ)
    (h : BoundedContinuousFunction ℝ ℝ) :
    boundedUpperMean P (fun ω ↦ Real.sqrt (T ω)) h =
      boundedUpperMean P T (sqrtTest h) := by
  rw [bounded_upper_mean_valid_shift P _ h (M := ‖sqrtTest h‖) (fun ω ↦ by
    have hh := (sqrtTest h).neg_norm_le_apply (T ω)
    simp only [sqrtTest_apply] at hh
    linarith)]
  rfl

/-- A uniformly accurate, globally Lipschitz approximation to square root. -/
noncomputable def sqrtClamp (δ x : ℝ) : ℝ := Real.sqrt (max (δ^2) x)

theorem sqrtClamp_close {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |sqrtClamp δ x-Real.sqrt x| ≤ δ := by
  by_cases hx : δ^2 ≤ x
  · simp only [sqrtClamp, max_eq_right hx, sub_self, abs_zero]
    exact hδ.le
  · rw [sqrtClamp, max_eq_left (le_of_not_ge hx), Real.sqrt_sq hδ.le]
    have hb : Real.sqrt x ≤ δ := by
      simpa only [Real.sqrt_sq hδ.le] using Real.sqrt_le_sqrt (le_of_not_ge hx)
    rw [abs_of_nonneg (sub_nonneg.mpr hb)]
    linarith [Real.sqrt_nonneg x]

theorem sqrtClamp_lipschitz {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal (1/δ)) (sqrtClamp δ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hx0 : 0 ≤ max (δ^2) x := (sq_nonneg δ).trans (le_max_left _ _)
  have hy0 : 0 ≤ max (δ^2) y := (sq_nonneg δ).trans (le_max_left _ _)
  have hx : δ ≤ sqrtClamp δ x := by
    calc
      δ = Real.sqrt (δ^2) := (Real.sqrt_sq hδ.le).symm
      _ ≤ sqrtClamp δ x := Real.sqrt_le_sqrt (le_max_left (δ^2) x)
  have hy : 0 ≤ sqrtClamp δ y := Real.sqrt_nonneg _
  have heq : |max (δ^2) x-max (δ^2) y| =
      |sqrtClamp δ x-sqrtClamp δ y| * (sqrtClamp δ x+sqrtClamp δ y) := by
    rw [← Real.sq_sqrt hx0, ← Real.sq_sqrt hy0, sq_sub_sq, abs_mul,
      abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact mul_comm _ _
  have hh : |sqrtClamp δ x-sqrtClamp δ y| * δ ≤ |x-y| := by
    calc
      _ ≤ |sqrtClamp δ x-sqrtClamp δ y| * (sqrtClamp δ x+sqrtClamp δ y) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |max (δ^2) x-max (δ^2) y| := heq.symm
      _ ≤ |x-y| := by
        simpa only [max_comm (δ^2)] using abs_max_sub_max_le_abs x y (δ^2)
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity),
    one_div_mul_eq_div, le_div_iff₀ hδ]
  exact hh

theorem sqrt_test_clamp_close (h : BoundedContinuousFunction ℝ ℝ)
    (hl : LipschitzWith 1 h) {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    |h (Real.sqrt x)-h (sqrtClamp δ x)| ≤ δ := by
  have hh := hl.dist_le_mul (Real.sqrt x) (sqrtClamp δ x)
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hh
  exact hh.trans (by simpa only [abs_sub_comm] using sqrtClamp_close hδ x)

theorem integral_sqrt_clamp_close {Ω : Type*} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (Z : Ω → ℝ) (hZ : Measurable Z)
    (h : BoundedContinuousFunction ℝ ℝ) (hl : LipschitzWith 1 h) (hb : ∀ x, |h x| ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    |(∫ x, h (Real.sqrt (Z x)) ∂Q)-(∫ x, h (sqrtClamp δ (Z x)) ∂Q)| ≤ δ := by
  have h1 := integrable_of_bound Q _ (h.continuous.measurable.comp hZ.sqrt)
    (M := 1) (fun x ↦ hb _)
  have h2 := integrable_of_bound Q _
    (h.continuous.measurable.comp ((sqrtClamp_lipschitz hδ).continuous.measurable.comp hZ))
    (M := 1) (fun x ↦ hb _)
  have hh := abs_integral_sub_le Q _ _ h1 h2 (∅ : Set Ω) MeasurableSet.empty hδ.le
    (M := δ) (fun x ↦ sqrt_test_clamp_close h hl hδ (Z x))
    (fun x _ ↦ sqrt_test_clamp_close h hl hδ (Z x))
  simpa only [Function.comp_def, measureReal_empty, mul_zero, add_zero] using hh

/-- Conditional scalar BL convergence transfers through square root.
The clipping argument is uniform over the entire BL test class. -/
theorem conditional_sqrt {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure Q]
    (ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (S : (n : ℕ) → Ω → Ξ n → ℝ) (Z : Ω' → ℝ)
    (hS : ∀ n ω, Measurable (S n ω)) (hZ : Measurable Z)
    (hcond : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ x, |h x| ≤ 1) ∧
        ε < |(∫ ξ, h (S n ω ξ) ∂ν n)-(∫ x, h (Z x) ∂Q)|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ x, |h x| ≤ 1) ∧
        ε < |(∫ ξ, h (Real.sqrt (S n ω ξ)) ∂ν n)-
          (∫ x, h (Real.sqrt (Z x)) ∂Q)|}) atTop (𝓝 0) := by
  intro ε hε
  let δ := min (ε/4) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδε : δ ≤ ε/4 := min_le_left _ _
  let L := max 1 (1/δ)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hL1 : 1 ≤ L := le_max_left _ _
  have hδL : 1/δ ≤ L := le_max_right _ _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hcond (ε/(4*L)) (by positivity)) (fun _ ↦ bot_le) (fun n ↦ measure_mono ?_)
  rintro ω ⟨h, hl, hb, hgap⟩
  let g : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x ↦ h (sqrtClamp δ x)/L)
      ((h.continuous.comp (sqrtClamp_lipschitz hδ).continuous).div_const L) 1
      (fun x ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hL, div_le_one hL]
        exact (hb _).trans hL1)
  have hg (x : ℝ) : g x = h (sqrtClamp δ x)/L := rfl
  have hgb (x : ℝ) : |g x| ≤ 1 := by
    rw [hg, abs_div, abs_of_pos hL, div_le_one hL]
    exact (hb _).trans hL1
  have hgl : LipschitzWith 1 g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, hg, hg, ← sub_div, abs_div, abs_of_pos hL,
      NNReal.coe_one, one_mul, div_le_iff₀ hL]
    have hh := hl.dist_le_mul (sqrtClamp δ x) (sqrtClamp δ y)
    have hc := (sqrtClamp_lipschitz hδ).dist_le_mul x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hh
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)] at hc
    exact hh.trans (hc.trans (by nlinarith [dist_nonneg (x := x) (y := y)]))
  refine ⟨g, hgl, hgb, ?_⟩
  by_contra hnot
  have hsmall := le_of_not_gt hnot
  simp_rw [hg] at hsmall
  rw [integral_div, integral_div, ← sub_div, abs_div, abs_of_pos hL,
    div_le_iff₀ hL] at hsmall
  have hbound : ε/(4*L)*L = ε/4 := by field_simp
  rw [hbound] at hsmall
  have h1 := integral_sqrt_clamp_close (ν n) (S n ω) (hS n ω) h hl hb hδ
  have h2 := integral_sqrt_clamp_close Q Z hZ h hl hb hδ
  have htri := abs_sub_le
    (∫ ξ, h (Real.sqrt (S n ω ξ)) ∂ν n)
    (∫ ξ, h (sqrtClamp δ (S n ω ξ)) ∂ν n)
    (∫ x, h (Real.sqrt (Z x)) ∂Q)
  have htri2 := abs_sub_le
    (∫ ξ, h (sqrtClamp δ (S n ω ξ)) ∂ν n)
    (∫ x, h (sqrtClamp δ (Z x)) ∂Q)
    (∫ x, h (Real.sqrt (Z x)) ∂Q)
  rw [abs_sub_comm (∫ x, h (sqrtClamp δ (Z x)) ∂Q)] at htri2
  linarith

theorem integral_cvmU_eq_cvm {Ω' I : Type*} [MeasurableSpace Ω']
    [PseudoMetricSpace I] [MeasurableSpace I]
    (Q : Measure Ω') (μ : Measure I) (Y : Ω' → BoundedPath I)
    (hYU : ∀ᵐ x ∂Q, UniformContinuous (fun s ↦ Y x s)) (f : ℝ → ℝ) :
    (∫ x, f (cvmU μ (Y x)) ∂Q) = ∫ x, f (cvm μ (Y x)) ∂Q := by
  apply integral_congr_ae
  filter_upwards [hYU] with x hx
  rw [cvmU_of_uniformContinuous _ hx]

theorem integral_sqrt_cvmU_eq_cvm {Ω' I : Type*} [MeasurableSpace Ω']
    [PseudoMetricSpace I] [MeasurableSpace I]
    (Q : Measure Ω') (μ : Measure I) (Y : Ω' → BoundedPath I)
    (hYU : ∀ᵐ x ∂Q, UniformContinuous (fun s ↦ Y x s)) (f : ℝ → ℝ) :
    (∫ x, f (Real.sqrt (cvmU μ (Y x))) ∂Q) =
      ∫ x, f (Real.sqrt (cvm μ (Y x))) ∂Q :=
  integral_cvmU_eq_cvm Q μ Y hYU (fun x ↦ f (Real.sqrt x))

section Limits

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
  (ρ : ProbabilityMeasure ℝ) (hc : Continuous (cdfReal (ρ : Measure ℝ)))
  [MeasurableSpace (BoundedPath (Index ρ))] [BorelSpace (BoundedPath (Index ρ))]
  (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
  (ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
  (N : ℕ → ℕ) (hN : ∀ n, 1 ≤ N n)
  (u : (n : ℕ) → Ω → Fin (N n) → ℝ)
  (W : ℕ → Ω → BoundedPath (Index ρ))
  (V : (n : ℕ) → Ω → Ξ n → BoundedPath (Index ρ))
  (Y : Ω' → BoundedPath (Index ρ))

include hc hN in
/-- Actual raw-grid squared statistic: the empirical CDF premise is
discharged by `CDFCvMLimits`, not replaced by smooth-cdf convergence. -/
theorem gridSquare_primary_from_raw_cdf
    (hY : Measurable Y) (htY : IsTightMeasureSet {Q.map Y})
    (hYU : ∀ᵐ x ∂Q, UniformContinuous (fun s ↦ Y x s))
    (hWpath : ∀ n ω, Measurable (fun s : Index ρ ↦ W n ω s))
    (hconv : ∀ f : BoundedContinuousFunction (BoundedPath (Index ρ)) ℝ,
      Tendsto (fun n ↦ boundedUpperMean P (W n) f) atTop (𝓝 (∫ x, f (Y x) ∂Q)))
    (hF : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P {ω | ∃ x,
      η < |((Finset.univ.filter (fun i ↦ u n ω i ≤ x)).card : ℝ)/N n-
        cdfReal (ρ : Measure ℝ) x|}) atTop (𝓝 0))
    (h : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n ↦ boundedUpperMean P
      (fun ω ↦ gridSquare (u n ω) (fun t ↦ W n ω t)) h) atTop
      (𝓝 (∫ x, h (cvm (indexMeasure ρ ρ) (Y x)) ∂Q)) := by
  have hh := empirical_primary_from_cdf ρ hc P Q N hN u W Y hY htY hYU hWpath hconv hF h
  simpa only [index_integral_eq_gridSquare] using hh

include hc hN in
/-- The normalized root statistic converges to the square root of the
raw-measure integral. This retains the root before any standardization. -/
theorem gridRoot_primary_from_raw_cdf
    (hY : Measurable Y) (htY : IsTightMeasureSet {Q.map Y})
    (hYU : ∀ᵐ x ∂Q, UniformContinuous (fun s ↦ Y x s))
    (hWpath : ∀ n ω, Measurable (fun s : Index ρ ↦ W n ω s))
    (hconv : ∀ f : BoundedContinuousFunction (BoundedPath (Index ρ)) ℝ,
      Tendsto (fun n ↦ boundedUpperMean P (W n) f) atTop (𝓝 (∫ x, f (Y x) ∂Q)))
    (hF : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P {ω | ∃ x,
      η < |((Finset.univ.filter (fun i ↦ u n ω i ≤ x)).card : ℝ)/N n-
        cdfReal (ρ : Measure ℝ) x|}) atTop (𝓝 0))
    (h : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n ↦ boundedUpperMean P
      (fun ω ↦ gridRoot (u n ω) (fun t ↦ W n ω t)) h) atTop
      (𝓝 (∫ x, h (Real.sqrt (cvm (indexMeasure ρ ρ) (Y x))) ∂Q)) := by
  simp_rw [gridRoot, boundedUpperMean_sqrt]
  exact gridSquare_primary_from_raw_cdf ρ hc P Q N hN u W Y
    hY htY hYU hWpath hconv hF (sqrtTest h)

omit [IsProbabilityMeasure P] in
include hc hN in
/-- Conditional transfer for the same statistic and the same raw grid. -/
theorem gridSquare_conditional_from_raw_cdf
    (hV : ∀ n ω, Measurable (V n ω))
    (hVpath : ∀ n ω ξ, Measurable (fun s : Index ρ ↦ V n ω ξ s))
    (hY : Measurable Y) (htY : IsTightMeasureSet {Q.map Y})
    (hYU : ∀ᵐ x ∂Q, UniformContinuous (fun s ↦ Y x s))
    (hcond : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ f : BoundedContinuousFunction (BoundedPath (Index ρ)) ℝ,
        LipschitzWith 1 f ∧ (∀ y, |f y| ≤ 1) ∧
        ε < |(∫ ξ, f (V n ω ξ) ∂ν n)-(∫ x, f (Y x) ∂Q)|}) atTop (𝓝 0))
    (hF : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P {ω | ∃ x,
      η < |((Finset.univ.filter (fun i ↦ u n ω i ≤ x)).card : ℝ)/N n-
        cdfReal (ρ : Measure ℝ) x|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (gridSquare (u n ω) (fun t ↦ V n ω ξ t)) ∂ν n)-
          (∫ x, h (cvm (indexMeasure ρ ρ) (Y x)) ∂Q)|}) atTop (𝓝 0) := by
  have hh := empirical_conditional_from_cdf ρ hc P Q ν N hN u V Y
    hV hVpath hY htY hYU hcond hF
  simpa only [index_integral_eq_gridSquare] using hh

omit [IsProbabilityMeasure P] in
include hc hN in
/-- Conditional BL convergence of the normalized RMS under the raw-CDF route. -/
theorem gridRoot_conditional_from_raw_cdf
    (hV : ∀ n ω, Measurable (V n ω))
    (hVpath : ∀ n ω ξ, Measurable (fun s : Index ρ ↦ V n ω ξ s))
    (hY : Measurable Y) (htY : IsTightMeasureSet {Q.map Y})
    (hYU : ∀ᵐ x ∂Q, UniformContinuous (fun s ↦ Y x s))
    (hcond : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ f : BoundedContinuousFunction (BoundedPath (Index ρ)) ℝ,
        LipschitzWith 1 f ∧ (∀ y, |f y| ≤ 1) ∧
        ε < |(∫ ξ, f (V n ω ξ) ∂ν n)-(∫ x, f (Y x) ∂Q)|}) atTop (𝓝 0))
    (hF : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P {ω | ∃ x,
      η < |((Finset.univ.filter (fun i ↦ u n ω i ≤ x)).card : ℝ)/N n-
        cdfReal (ρ : Measure ℝ) x|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (gridRoot (u n ω) (fun t ↦ V n ω ξ t)) ∂ν n)-
          (∫ x, h (Real.sqrt (cvm (indexMeasure ρ ρ) (Y x))) ∂Q)|}) atTop (𝓝 0) := by
  let := index_opens_measurable (ρ : Measure ℝ) hc
  have hS : ∀ n ω, Measurable (fun ξ ↦ gridSquare (u n ω) (fun t ↦ V n ω ξ t)) := by
    intro n ω
    simpa only [Function.comp_def, cvmEmp, gridSquare] using
      (cvmEmp_continuous (I := Index ρ) (fun i ↦ (u n ω i : Index ρ))).measurable.comp (hV n ω)
  have hZ : Measurable (fun x ↦ cvmU (indexMeasure ρ ρ) (Y x)) :=
    (cvmU_measurable (I := Index ρ) (indexMeasure ρ ρ : Measure (Index ρ))).comp hY
  have hC := gridSquare_conditional_from_raw_cdf ρ hc P Q ν N hN u V Y
    hV hVpath hY htY hYU hcond hF
  have hC' := conditional_sqrt P Q ν
    (fun n ω ξ ↦ gridSquare (u n ω) (fun t ↦ V n ω ξ t))
    (fun x ↦ cvmU (indexMeasure ρ ρ) (Y x)) hS hZ
    (by simpa only [integral_cvmU_eq_cvm Q (indexMeasure ρ ρ) Y hYU] using hC)
  simpa only [gridRoot, integral_sqrt_cvmU_eq_cvm Q (indexMeasure ρ ρ) Y hYU] using hC'

/-! The calibration bridge uses the law of the Borel version of the
limiting integral; it agrees with the ordinary integral almost surely. -/

noncomputable def limitLaw : Measure ℝ :=
  Q.map (fun x ↦ cvmU (indexMeasure ρ ρ : Measure (Index ρ)) (Y x))

include hc in
theorem limitStatistic_measurable (hY : Measurable Y) :
    Measurable (fun x ↦ cvmU (indexMeasure ρ ρ : Measure (Index ρ)) (Y x)) := by
  let := index_opens_measurable (ρ : Measure ℝ) hc
  exact (cvmU_measurable (indexMeasure ρ ρ)).comp hY

omit [MeasurableSpace (BoundedPath (Index ρ))] [BorelSpace (BoundedPath (Index ρ))] in
theorem limitLaw_probability : IsProbabilityMeasure (limitLaw ρ Q Y) := by
  unfold limitLaw
  infer_instance

omit [IsProbabilityMeasure Q] in
include hc in
theorem integral_limitLaw (hY : Measurable Y)
    (hYU : ∀ᵐ x ∂Q, UniformContinuous (fun s ↦ Y x s))
    (h : BoundedContinuousFunction ℝ ℝ) :
    (∫ x, h x ∂limitLaw ρ Q Y) = ∫ x, h (cvm (indexMeasure ρ ρ) (Y x)) ∂Q := by
  rw [limitLaw, integral_map (limitStatistic_measurable ρ hc Y hY).aemeasurable
    h.continuous.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hYU] with x hx
  rw [cvmU_of_uniformContinuous _ hx]

omit [IsProbabilityMeasure P] in
include hc hN in
/-- The normalized root statistic has the oracle-tail expansion obtained
from raw-CDF and conditional process convergence.  The oracle cdf here is
the law of the squared statistic; root and square have exactly the same ranks. -/
theorem gridRoot_pvalue_expansion
    (hV : ∀ n ω, Measurable (V n ω))
    (hVpath : ∀ n ω ξ, Measurable (fun s : Index ρ ↦ V n ω ξ s))
    (hY : Measurable Y) (htY : IsTightMeasureSet {Q.map Y})
    (hYU : ∀ᵐ x ∂Q, UniformContinuous (fun s ↦ Y x s))
    (hcond : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ f : BoundedContinuousFunction (BoundedPath (Index ρ)) ℝ,
        LipschitzWith 1 f ∧ (∀ y, |f y| ≤ 1) ∧
        ε < |(∫ ξ, f (V n ω ξ) ∂ν n)-(∫ x, f (Y x) ∂Q)|}) atTop (𝓝 0))
    (hF : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P {ω | ∃ x,
      η < |((Finset.univ.filter (fun i ↦ u n ω i ≤ x)).card : ℝ)/N n-
        cdfReal (ρ : Measure ℝ) x|}) atTop (𝓝 0))
    (hcT : Continuous (cdfReal (limitLaw ρ Q Y))) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ε < |(ν n).real {ξ | gridRoot (u n ω) (fun t ↦ W n ω t) ≤
          gridRoot (u n ω) (fun t ↦ V n ω ξ t)}-
        (1-cdfReal (limitLaw ρ Q Y) (gridSquare (u n ω) (fun t ↦ W n ω t)))|})
      atTop (𝓝 0) := by
  let := limitLaw_probability ρ Q Y
  have hS : ∀ n ω, Measurable (fun ξ ↦ gridSquare (u n ω) (fun t ↦ V n ω ξ t)) := by
    intro n ω
    simpa only [Function.comp_def, cvmEmp, gridSquare] using
      (cvmEmp_continuous (I := Index ρ) (fun i ↦ (u n ω i : Index ρ))).measurable.comp (hV n ω)
  have hC := gridSquare_conditional_from_raw_cdf ρ hc P Q ν N hN u V Y
    hV hVpath hY htY hYU hcond hF
  have hC' : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (gridSquare (u n ω) (fun t ↦ V n ω ξ t)) ∂ν n)-
          (∫ x, h x ∂limitLaw ρ Q Y)|}) atTop (𝓝 0) := by
    simpa only [integral_limitLaw ρ hc Q Y hY hYU] using hC
  have hE := pvalue_expansion_in_probability P ν
    (fun n ω ξ ↦ gridSquare (u n ω) (fun t ↦ V n ω ξ t)) hS
    (fun n ω ↦ gridSquare (u n ω) (fun t ↦ W n ω t)) (limitLaw ρ Q Y) hcT hC'
  simpa only [gridRoot_tail_eq] using hE

include hc hN in
/-- Complete calibration for the implemented root-sum-of-squares CvM: primary and
conditional process limits plus raw-CDF convergence imply asymptotically
uniform ideal multiplier p-values when the scalar null limit is continuous. -/
theorem gridRSS_pvalue_uniform
    (hV : ∀ n ω, Measurable (V n ω))
    (hVpath : ∀ n ω ξ, Measurable (fun s : Index ρ ↦ V n ω ξ s))
    (hY : Measurable Y) (htY : IsTightMeasureSet {Q.map Y})
    (hYU : ∀ᵐ x ∂Q, UniformContinuous (fun s ↦ Y x s))
    (hWpath : ∀ n ω, Measurable (fun s : Index ρ ↦ W n ω s))
    (hconv : ∀ f : BoundedContinuousFunction (BoundedPath (Index ρ)) ℝ,
      Tendsto (fun n ↦ boundedUpperMean P (W n) f) atTop (𝓝 (∫ x, f (Y x) ∂Q)))
    (hcond : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ f : BoundedContinuousFunction (BoundedPath (Index ρ)) ℝ,
        LipschitzWith 1 f ∧ (∀ y, |f y| ≤ 1) ∧
        ε < |(∫ ξ, f (V n ω ξ) ∂ν n)-(∫ x, f (Y x) ∂Q)|}) atTop (𝓝 0))
    (hF : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P {ω | ∃ x,
      η < |((Finset.univ.filter (fun i ↦ u n ω i ≤ x)).card : ℝ)/N n-
        cdfReal (ρ : Measure ℝ) x|}) atTop (𝓝 0))
    (hcT : Continuous (cdfReal (limitLaw ρ Q Y)))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ upperMean P (Set.indicator {ω |
      (ν n).real {ξ | gridRSS (u n ω) (fun t ↦ W n ω t) ≤
        gridRSS (u n ω) (fun t ↦ V n ω ξ t)} ≤ α} (fun _ ↦ (1 : ℝ))))
      atTop (𝓝 α) ∧
    Tendsto (fun n ↦ upperMean P (Set.indicator {ω | α <
      (ν n).real {ξ | gridRSS (u n ω) (fun t ↦ W n ω t) ≤
        gridRSS (u n ω) (fun t ↦ V n ω ξ t)}} (fun _ ↦ (1 : ℝ))))
      atTop (𝓝 (1-α)) := by
  let := limitLaw_probability ρ Q Y
  simp_rw [gridRSS_tail_eq _ _ (hN _)]
  have hE := gridRoot_pvalue_expansion ρ hc P Q ν N hN u W V Y
    hV hVpath hY htY hYU hcond hF hcT
  simp_rw [gridRoot_tail_eq] at hE
  apply pvalue_uniform P (fun n ω ↦ gridSquare (u n ω) (fun t ↦ W n ω t))
    (fun n ω ↦ (ν n).real {ξ | gridSquare (u n ω) (fun t ↦ W n ω t) ≤
      gridSquare (u n ω) (fun t ↦ V n ω ξ t)}) (limitLaw ρ Q Y) hcT ?_ hE hα
  intro h
  rw [integral_limitLaw ρ hc Q Y hY hYU h]
  exact gridSquare_primary_from_raw_cdf ρ hc P Q N hN u W Y hY htY hYU hWpath hconv hF h

end Limits

/-! An alternative route uses ordinary Euclidean threshold geometry and
the empirical integration premise (H). It permits compact or gapped raw
ordering supports: paths need not be constant on cdf-flat intervals.
Unlike the preceding route, (H) is an explicit hypothesis here. -/

section Euclidean

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
  [MeasurableSpace (BoundedPath ℝ)] [BorelSpace (BoundedPath ℝ)]
  (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
  (μ : Measure ℝ) [IsProbabilityMeasure μ]
  (ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
  (N : ℕ → ℕ) (u : (n : ℕ) → Ω → Fin (N n) → ℝ)
  (W : ℕ → Ω → BoundedPath ℝ)
  (V : (n : ℕ) → Ω → Ξ n → BoundedPath ℝ)
  (Y : Ω' → BoundedPath ℝ)

/-- The integration premise concerns deterministic bounded equicontinuous
test functions, independently of the primary and secondary processes. -/
def EuclideanIntegration : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → Tendsto (fun n ↦ P {ω |
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ t, |g t| ≤ 1) ∧
      (∀ s t, |s-t| ≤ δ → |g s-g t| ≤ ε/3) ∧
      ε < |(∑ i, g (u n ω i))/(N n : ℝ)-∫ t, g t ∂μ|}) atTop (𝓝 0)

/-- Raw-grid CvM transfer in ordinary threshold geometry. Neither
continuity nor strict monotonicity of the raw ordering cdf is required. -/
theorem gridSquare_primary_euclidean
    (hY : Measurable Y) (htY : IsTightMeasureSet {Q.map Y})
    (hYU : ∀ᵐ x ∂Q, UniformContinuous (fun s ↦ Y x s))
    (hconv : ∀ f : BoundedContinuousFunction (BoundedPath ℝ) ℝ,
      Tendsto (fun n ↦ boundedUpperMean P (W n) f) atTop (𝓝 (∫ x, f (Y x) ∂Q)))
    (hH : EuclideanIntegration P μ N u) (h : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n ↦ boundedUpperMean P
      (fun ω ↦ gridSquare (u n ω) (W n ω)) h) atTop
      (𝓝 (∫ x, h (cvm μ (Y x)) ∂Q)) := by
  apply CramerVonMises.cvm_primary P Q μ N u W Y hY htY hYU hconv ?_ h
  simpa only [EuclideanIntegration, Real.dist_eq] using hH

theorem gridRoot_primary_euclidean
    (hY : Measurable Y) (htY : IsTightMeasureSet {Q.map Y})
    (hYU : ∀ᵐ x ∂Q, UniformContinuous (fun s ↦ Y x s))
    (hconv : ∀ f : BoundedContinuousFunction (BoundedPath ℝ) ℝ,
      Tendsto (fun n ↦ boundedUpperMean P (W n) f) atTop (𝓝 (∫ x, f (Y x) ∂Q)))
    (hH : EuclideanIntegration P μ N u) (h : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n ↦ boundedUpperMean P
      (fun ω ↦ gridRoot (u n ω) (W n ω)) h) atTop
      (𝓝 (∫ x, h (Real.sqrt (cvm μ (Y x))) ∂Q)) := by
  simp_rw [gridRoot, boundedUpperMean_sqrt]
  exact gridSquare_primary_euclidean P Q μ N u W Y hY htY hYU hconv hH (sqrtTest h)

omit [IsProbabilityMeasure P] in
theorem gridSquare_conditional_euclidean
    (hV : ∀ n ω, Measurable (V n ω))
    (hY : Measurable Y) (htY : IsTightMeasureSet {Q.map Y})
    (hYU : ∀ᵐ x ∂Q, UniformContinuous (fun s ↦ Y x s))
    (hcond : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ f : BoundedContinuousFunction (BoundedPath ℝ) ℝ,
        LipschitzWith 1 f ∧ (∀ y, |f y| ≤ 1) ∧
        ε < |(∫ ξ, f (V n ω ξ) ∂ν n)-(∫ x, f (Y x) ∂Q)|}) atTop (𝓝 0))
    (hH : EuclideanIntegration P μ N u) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (gridSquare (u n ω) (V n ω ξ)) ∂ν n)-
          (∫ x, h (cvm μ (Y x)) ∂Q)|}) atTop (𝓝 0) := by
  apply CramerVonMises.cvm_conditional P ν Q μ N u V hV Y hY htY hYU hcond
  simpa only [EuclideanIntegration, Real.dist_eq] using hH

omit [IsProbabilityMeasure P] in
theorem gridRoot_conditional_euclidean
    (hV : ∀ n ω, Measurable (V n ω))
    (hY : Measurable Y) (htY : IsTightMeasureSet {Q.map Y})
    (hYU : ∀ᵐ x ∂Q, UniformContinuous (fun s ↦ Y x s))
    (hcond : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ f : BoundedContinuousFunction (BoundedPath ℝ) ℝ,
        LipschitzWith 1 f ∧ (∀ y, |f y| ≤ 1) ∧
        ε < |(∫ ξ, f (V n ω ξ) ∂ν n)-(∫ x, f (Y x) ∂Q)|}) atTop (𝓝 0))
    (hH : EuclideanIntegration P μ N u) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (gridRoot (u n ω) (V n ω ξ)) ∂ν n)-
          (∫ x, h (Real.sqrt (cvm μ (Y x))) ∂Q)|}) atTop (𝓝 0) := by
  have hS : ∀ n ω, Measurable (fun ξ ↦ gridSquare (u n ω) (V n ω ξ)) := by
    intro n ω
    simpa only [Function.comp_def, cvmEmp, gridSquare] using
      (cvmEmp_continuous (u n ω)).measurable.comp (hV n ω)
  have hZ : Measurable (fun x ↦ cvmU μ (Y x)) := (cvmU_measurable μ).comp hY
  have hC := gridSquare_conditional_euclidean P Q μ ν N u V Y hV hY htY hYU hcond hH
  have hC' := conditional_sqrt P Q ν (fun n ω ξ ↦ gridSquare (u n ω) (V n ω ξ))
    (fun x ↦ cvmU μ (Y x)) hS hZ
    (by simpa only [integral_cvmU_eq_cvm Q μ Y hYU] using hC)
  simpa only [gridRoot, integral_sqrt_cvmU_eq_cvm Q μ Y hYU] using hC'

/-- The scalar null law for the Euclidean route. -/
noncomputable def euclideanLimitLaw : Measure ℝ := Q.map (fun x ↦ cvmU μ (Y x))

omit [IsProbabilityMeasure Q] in
theorem integral_euclideanLimitLaw (hY : Measurable Y)
    (hYU : ∀ᵐ x ∂Q, UniformContinuous (fun s ↦ Y x s))
    (h : BoundedContinuousFunction ℝ ℝ) :
    (∫ x, h x ∂euclideanLimitLaw Q μ Y) = ∫ x, h (cvm μ (Y x)) ∂Q := by
  have hm : Measurable (fun x ↦ cvmU μ (Y x)) := (cvmU_measurable μ).comp hY
  rw [euclideanLimitLaw, integral_map hm.aemeasurable
    h.continuous.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hYU] with x hx
  rw [cvmU_of_uniformContinuous _ hx]

/-- End-to-end calibration in ordinary Euclidean geometry under (H).
The integration and continuity premises are explicit and permit atoms in
the ordering law; only the scalar statistic's null cdf must be continuous. -/
theorem gridRSS_pvalue_uniform_euclidean
    (hN : ∀ n, 1 ≤ N n) (hV : ∀ n ω, Measurable (V n ω))
    (hY : Measurable Y) (htY : IsTightMeasureSet {Q.map Y})
    (hYU : ∀ᵐ x ∂Q, UniformContinuous (fun s ↦ Y x s))
    (hconv : ∀ f : BoundedContinuousFunction (BoundedPath ℝ) ℝ,
      Tendsto (fun n ↦ boundedUpperMean P (W n) f) atTop (𝓝 (∫ x, f (Y x) ∂Q)))
    (hcond : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ f : BoundedContinuousFunction (BoundedPath ℝ) ℝ,
        LipschitzWith 1 f ∧ (∀ y, |f y| ≤ 1) ∧
        ε < |(∫ ξ, f (V n ω ξ) ∂ν n)-(∫ x, f (Y x) ∂Q)|}) atTop (𝓝 0))
    (hH : EuclideanIntegration P μ N u)
    (hcT : Continuous (cdfReal (euclideanLimitLaw Q μ Y)))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n ↦ upperMean P (Set.indicator {ω |
      (ν n).real {ξ | gridRSS (u n ω) (W n ω) ≤ gridRSS (u n ω) (V n ω ξ)} ≤ α}
      (fun _ ↦ (1 : ℝ)))) atTop (𝓝 α) ∧
    Tendsto (fun n ↦ upperMean P (Set.indicator {ω | α <
      (ν n).real {ξ | gridRSS (u n ω) (W n ω) ≤ gridRSS (u n ω) (V n ω ξ)}}
      (fun _ ↦ (1 : ℝ)))) atTop (𝓝 (1-α)) := by
  let : IsProbabilityMeasure (euclideanLimitLaw Q μ Y) := by
    unfold euclideanLimitLaw
    infer_instance
  have hS : ∀ n ω, Measurable (fun ξ ↦ gridSquare (u n ω) (V n ω ξ)) := by
    intro n ω
    simpa only [Function.comp_def, cvmEmp, gridSquare] using
      (cvmEmp_continuous (u n ω)).measurable.comp (hV n ω)
  have hC := gridSquare_conditional_euclidean P Q μ ν N u V Y hV hY htY hYU hcond hH
  have hC' : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (gridSquare (u n ω) (V n ω ξ)) ∂ν n)-
          (∫ x, h x ∂euclideanLimitLaw Q μ Y)|}) atTop (𝓝 0) := by
    simpa only [integral_euclideanLimitLaw Q μ Y hY hYU] using hC
  have hE := pvalue_expansion_in_probability P ν
    (fun n ω ξ ↦ gridSquare (u n ω) (V n ω ξ)) hS
    (fun n ω ↦ gridSquare (u n ω) (W n ω)) (euclideanLimitLaw Q μ Y) hcT hC'
  simp_rw [gridRSS_tail_eq _ _ (hN _)]
  apply pvalue_uniform P (fun n ω ↦ gridSquare (u n ω) (W n ω))
    (fun n ω ↦ (ν n).real {ξ | gridSquare (u n ω) (W n ω) ≤
      gridSquare (u n ω) (V n ω ξ)}) (euclideanLimitLaw Q μ Y) hcT ?_ hE hα
  intro h
  rw [integral_euclideanLimitLaw Q μ Y hY hYU h]
  exact gridSquare_primary_euclidean P Q μ N u W Y hY htY hYU hconv hH h

end Euclidean
end ImplementedCvM
end ResidualProcesses
