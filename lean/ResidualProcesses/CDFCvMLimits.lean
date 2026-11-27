import ResidualProcesses.MeasureCramerVonMises
import ResidualProcesses.CDFGeometry
import ResidualProcesses.SmoothMatrices
import ResidualProcesses.LMMGlobalOracle

/-! Actual applications of the CvM transfer theorems to uniformly convergent
ordering cdfs. The index copy retains the usual measurable sets of the real
line and carries the cdf comparison semimetric. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace ResidualProcesses
namespace CDFCvMLimits

open PValues CDFEquicontinuous CDFGeometry BoundedProcesses OuterWeakConvergence

/-- Real thresholds with the comparison geometry of the limiting cdf. -/
def Index (_ρ : Measure ℝ) := ℝ

instance (ρ : Measure ℝ) : MeasurableSpace (Index ρ) := inferInstanceAs (MeasurableSpace ℝ)

noncomputable instance (ρ : Measure ℝ) : PseudoMetricSpace (Index ρ) :=
  cdfPseudoMetric (fun x : Index ρ ↦ cdfReal ρ x) 1 1 one_pos one_le_two

theorem index_dist (ρ : Measure ℝ) (s t : Index ρ) :
    dist s t = Real.sqrt |cdfReal ρ s-cdfReal ρ t| := by
  change cdfDistance (fun x : Index ρ ↦ cdfReal ρ x) 1 1 s t = _
  simp [cdfDistance, Real.sqrt_eq_rpow, one_div]

def ofReal (ρ : Measure ℝ) (x : ℝ) : Index ρ := x

theorem index_opens_measurable (ρ : Measure ℝ) (hc : Continuous (cdfReal ρ)) :
    OpensMeasurableSpace (Index ρ) := by
  have hcont : Continuous (ofReal ρ) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x))
      (ε^2) (sq_pos_of_pos hε)
    refine ⟨δ, hδ, ?_⟩
    intro y hy
    rw [index_dist]
    apply (Real.sqrt_lt (abs_nonneg _) hε.le).mpr
    simpa only [Real.dist_eq, ofReal] using hd hy
  apply opensMeasurableSpace_iff_forall_measurableSet.mpr
  intro S hS
  exact (hS.preimage hcont).measurableSet

/-- Threshold measurability of every smooth finite-sample path is a
structural property, independent of estimation or asymptotic assumptions. -/
theorem smooth_path_measurable {n : ℕ} (ρ : Measure ℝ)
    (w : SmoothWeights.Weight) (u z : Fin n → ℝ) :
    Measurable (fun s : Index ρ ↦ SmoothMatrices.path w (fun t ↦ (t : ℝ)) u z s) := by
  convert! (SmoothWeights.process_continuous w u z).measurable using 1

/-- The same threshold measurability holds for every indicator path,
including fitted and multiplier residual vectors. -/
theorem indicator_path_measurable {n : ℕ} (ρ : Measure ℝ) (u z : Fin n → ℝ) :
    Measurable (fun s : Index ρ ↦ LMMGlobalOracle.oraclePath (fun t ↦ (t : ℝ)) u z s) := by
  have hp : (fun s : Index ρ ↦ LMMGlobalOracle.oraclePath (fun t ↦ (t : ℝ)) u z s) =
      (fun s : Index ρ ↦ LMMIndicatorOracle.indicatorProcess u z s) := by
    funext s
    exact LMMGlobalOracle.oracle_path_apply _ u z s
  rw [hp]
  unfold LMMIndicatorOracle.indicatorProcess
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i _
  exact (ConditionalIndicators.random_threshold_measurable _ _ measurable_const
    (show Measurable (fun t : Index ρ ↦ (t : ℝ)) from measurable_id)).mul_const _

/-- Measures are copied without changing their measurable sets or integrals. -/
def indexMeasure (ρ : Measure ℝ) (μ : ProbabilityMeasure ℝ) : ProbabilityMeasure (Index ρ) := μ

/-- The CDF estimate is applied to the exact hypothesis of the measure CvM theorem. -/
theorem measure_good_events {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : ProbabilityMeasure ℝ) (hc : Continuous (cdfReal (ρ : Measure ℝ)))
    (μ : ℕ → Ω → ProbabilityMeasure ℝ)
    (hF : ∀ η : ℝ, 0 < η → Tendsto (fun m ↦ P {ω | ∃ x,
      η < |(μ m ω : Measure ℝ).real (Set.Iic x)-cdfReal (ρ : Measure ℝ) x|}) atTop (𝓝 0))
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    Tendsto (fun m ↦ P {ω | ¬ MeasureCramerVonMises.goodEvent (I := Index ρ)
      (indexMeasure ρ ρ : Measure (Index ρ)) ε δ (indexMeasure ρ (μ m ω))}) atTop (𝓝 0) := by
  simp_rw [MeasureCramerVonMises.goodEvent]
  push Not
  simp_rw [index_dist]
  convert! integral_convergence_of_cdf P (ρ : Measure ℝ) hc μ hF hε hδ using 1

/-- The empirical CDF theorem also supplies the corrected discrete CvM premise. -/
theorem empirical_good_events {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : ProbabilityMeasure ℝ) (hc : Continuous (cdfReal (ρ : Measure ℝ)))
    (N : ℕ → ℕ) (hN : ∀ m, 1 ≤ N m) (pts : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (hF : ∀ η : ℝ, 0 < η → Tendsto (fun m ↦ P {ω | ∃ x, η <
      |((Finset.univ.filter (fun i ↦ pts m ω i ≤ x)).card : ℝ)/N m-cdfReal (ρ : Measure ℝ) x|})
      atTop (𝓝 0))
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    Tendsto (fun m ↦ P {ω | ¬ CramerVonMises.goodEvent (I := Index ρ)
      (indexMeasure ρ ρ : Measure (Index ρ)) ε δ (fun i ↦ (pts m ω i : Index ρ))}) atTop (𝓝 0) := by
  simp_rw [CramerVonMises.goodEvent]
  push Not
  simp_rw [index_dist]
  convert! equicontinuous_convergence_of_cdf' P
    (ρ : Measure ℝ) hc N hN pts hF hε hδ using 1

/-- The primary CvM conclusion, with its CDF premise discharged rather
than assumed as an unconnected equicontinuity condition. -/
theorem primary_from_cdf {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ρ : ProbabilityMeasure ℝ) (hc : Continuous (cdfReal (ρ : Measure ℝ)))
    [MeasurableSpace (BoundedPath (Index ρ))] [BorelSpace (BoundedPath (Index ρ))]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (μ : ℕ → Ω → ProbabilityMeasure ℝ)
    (W : ℕ → Ω → BoundedPath (Index ρ)) (Y : Ω' → BoundedPath (Index ρ))
    (hY : Measurable Y) (htY : IsTightMeasureSet {Q.map Y})
    (hYU : ∀ᵐ x ∂Q, UniformContinuous (fun s ↦ Y x s))
    (hWpath : ∀ n ω, Measurable (fun s : Index ρ ↦ W n ω s))
    (hconv : ∀ f : BoundedContinuousFunction (BoundedPath (Index ρ)) ℝ,
      Tendsto (fun n ↦ boundedUpperMean P (W n) f) atTop (𝓝 (∫ x, f (Y x) ∂Q)))
    (hF : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P {ω | ∃ x,
      η < |(μ n ω : Measure ℝ).real (Set.Iic x)-cdfReal (ρ : Measure ℝ) x|}) atTop (𝓝 0))
    (h : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n ↦ boundedUpperMean P
      (fun ω ↦ ∫ s : Index ρ, (W n ω s)^2 ∂(indexMeasure ρ (μ n ω) : Measure (Index ρ))) h)
      atTop (𝓝 (∫ x, h (CramerVonMises.cvm (indexMeasure ρ ρ) (Y x)) ∂Q)) := by
  let := index_opens_measurable (ρ : Measure ℝ) hc
  have hg := fun ε δ hε hδ ↦ measure_good_events P ρ hc μ hF ε δ hε hδ
  have hlim := MeasureCramerVonMises.cvm_primary (I := Index ρ) P Q
    (indexMeasure ρ ρ) (fun n ω ↦ indexMeasure ρ (μ n ω)) W Y hY htY hYU hconv
    (by
      intro ε δ hε hδ
      have hh := hg ε δ hε hδ
      simp_rw [MeasureCramerVonMises.goodEvent] at hh
      push Not at hh
      exact hh) h
  simpa only [MeasureCramerVonMises.measureCvm_eq_integral _ _ (hWpath _ _)] using hlim

/-- The conditional CvM conclusion for the same fitted measures and
limiting cdf. The supremum over bounded-Lipschitz tests is retained. -/
theorem conditional_from_cdf {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (ρ : ProbabilityMeasure ℝ) (hc : Continuous (cdfReal (ρ : Measure ℝ)))
    [MeasurableSpace (BoundedPath (Index ρ))] [BorelSpace (BoundedPath (Index ρ))]
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure Q]
    (ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (μ : ℕ → Ω → ProbabilityMeasure ℝ)
    (W : (n : ℕ) → Ω → Ξ n → BoundedPath (Index ρ)) (Y : Ω' → BoundedPath (Index ρ))
    (hW : ∀ n ω, Measurable (W n ω))
    (hWpath : ∀ n ω ξ, Measurable (fun s : Index ρ ↦ W n ω ξ s))
    (hY : Measurable Y) (htY : IsTightMeasureSet {Q.map Y})
    (hYU : ∀ᵐ x ∂Q, UniformContinuous (fun s ↦ Y x s))
    (hcond : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ f : BoundedContinuousFunction (BoundedPath (Index ρ)) ℝ,
        LipschitzWith 1 f ∧ (∀ y, |f y| ≤ 1) ∧
        ε < |(∫ ξ, f (W n ω ξ) ∂ν n)-(∫ x, f (Y x) ∂Q)|}) atTop (𝓝 0))
    (hF : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P {ω | ∃ x,
      η < |(μ n ω : Measure ℝ).real (Set.Iic x)-cdfReal (ρ : Measure ℝ) x|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (∫ s : Index ρ, (W n ω ξ s)^2
          ∂(indexMeasure ρ (μ n ω) : Measure (Index ρ))) ∂ν n)-
          (∫ x, h (CramerVonMises.cvm (indexMeasure ρ ρ) (Y x)) ∂Q)|}) atTop (𝓝 0) := by
  let := index_opens_measurable (ρ : Measure ℝ) hc
  have hlim := MeasureCramerVonMises.cvm_conditional (I := Index ρ) P ν Q
    (indexMeasure ρ ρ) (fun n ω ↦ indexMeasure ρ (μ n ω)) W hW Y hY htY hYU hcond
    (by
      intro ε δ hε hδ
      have hh := measure_good_events P ρ hc μ hF ε δ hε hδ
      simp_rw [MeasureCramerVonMises.goodEvent] at hh
      push Not at hh
      exact hh)
  simpa only [MeasureCramerVonMises.measureCvm_eq_integral _ _ (hWpath _ _ _)] using hlim

/-- The actual smoothed ordering measure, rather than the empirical
measure of the unsmoothed fitted points. -/
noncomputable def smoothMeasure {n : ℕ} (w : SmoothWeights.Weight) (u : Fin n → ℝ)
    (hn : n ≠ 0) : ProbabilityMeasure ℝ :=
  ⟨(SmoothWeights.stieltjes w u).measure,
    StieltjesFunction.isProbabilityMeasure _ (SmoothWeights.mean_limit_bot w u)
      (SmoothWeights.mean_limit_top w u hn)⟩

theorem smoothMeasure_cdf {n : ℕ} (w : SmoothWeights.Weight) (u : Fin n → ℝ)
    (hn : n ≠ 0) (t : ℝ) :
    (smoothMeasure w u hn : Measure ℝ).real (Set.Iic t) = SmoothWeights.mean w u t := by
  rw [measureReal_def]
  change ((SmoothWeights.stieltjes w u).measure (Set.Iic t)).toReal = _
  rw [StieltjesFunction.measure_Iic _ (SmoothWeights.mean_limit_bot w u), sub_zero]
  exact ENNReal.toReal_ofReal (SmoothWeights.mean_bounds w u t).1

/-- (S2) for smooth weights gives the precise fitted-measure CDF premise
in both preceding limit theorems. -/
theorem smooth_cdf_convergence {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : ProbabilityMeasure ℝ) (w : SmoothWeights.Weight)
    (N : ℕ → ℕ) (hN : ∀ n, N n ≠ 0) (u : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (hF : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P {ω | ∃ t,
      η < |SmoothWeights.mean w (u n ω) t-cdfReal (ρ : Measure ℝ) t|}) atTop (𝓝 0)) :
    ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P {ω | ∃ t,
      η < |(smoothMeasure w (u n ω) (hN n) : Measure ℝ).real (Set.Iic t)-
        cdfReal (ρ : Measure ℝ) t|}) atTop (𝓝 0) := by
  simpa only [smoothMeasure_cdf] using hF

/-- Bundled empirical ordering measure for positive sample sizes. -/
noncomputable def empiricalMeasure {n : ℕ} (u : Fin n → ℝ) (hn : 1 ≤ n) : ProbabilityMeasure ℝ :=
  ⟨empMeasure u, empMeasure_isProbabilityMeasure hn u⟩

theorem empiricalMeasure_cdf {n : ℕ} (u : Fin n → ℝ) (hn : 1 ≤ n) (t : ℝ) :
    (empiricalMeasure u hn : Measure ℝ).real (Set.Iic t) =
      ((Finset.univ.filter (fun i ↦ u i ≤ t)).card : ℝ)/n :=
  empMeasure_real_Iic u t

theorem empirical_statistic_eq {n : ℕ} (u : Fin n → ℝ) (hn : 1 ≤ n) (f : ℝ → ℝ) :
    (∫ t, (f t)^2 ∂(empiricalMeasure u hn : Measure ℝ)) = (∑ i, (f (u i))^2)/n :=
  integral_empMeasure u (fun t ↦ (f t)^2)


/-- The smooth ordering measure is substituted in the complete primary CvM limit. -/
theorem smooth_primary_from_cdf {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ρ : ProbabilityMeasure ℝ) (hc : Continuous (cdfReal (ρ : Measure ℝ)))
    [MeasurableSpace (BoundedPath (Index ρ))] [BorelSpace (BoundedPath (Index ρ))]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (w : SmoothWeights.Weight) (N : ℕ → ℕ) (hN : ∀ n, N n ≠ 0)
    (u : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (W : ℕ → Ω → BoundedPath (Index ρ)) (Y : Ω' → BoundedPath (Index ρ))
    (hY : Measurable Y) (htY : IsTightMeasureSet {Q.map Y})
    (hYU : ∀ᵐ x ∂Q, UniformContinuous (fun s ↦ Y x s))
    (hWpath : ∀ n ω, Measurable (fun s : Index ρ ↦ W n ω s))
    (hconv : ∀ f : BoundedContinuousFunction (BoundedPath (Index ρ)) ℝ,
      Tendsto (fun n ↦ boundedUpperMean P (W n) f) atTop (𝓝 (∫ x, f (Y x) ∂Q)))
    (hF : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P {ω | ∃ x,
      η < |SmoothWeights.mean w (u n ω) x-cdfReal (ρ : Measure ℝ) x|}) atTop (𝓝 0))
    (h : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n ↦ boundedUpperMean P
      (fun ω ↦ ∫ s : Index ρ, (W n ω s)^2 ∂(indexMeasure ρ (smoothMeasure w (u n ω) (hN n)) : Measure (Index ρ))) h)
      atTop (𝓝 (∫ x, h (CramerVonMises.cvm (indexMeasure ρ ρ) (Y x)) ∂Q)) := by
  apply primary_from_cdf ρ hc P Q (fun n ω ↦ smoothMeasure w (u n ω) (hN n)) W Y hY htY hYU hWpath hconv (h := h)
  simpa only [smoothMeasure_cdf] using hF

/-- The empirical ordering measure is substituted in the complete primary CvM limit. -/
theorem empirical_primary_from_cdf {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ρ : ProbabilityMeasure ℝ) (hc : Continuous (cdfReal (ρ : Measure ℝ)))
    [MeasurableSpace (BoundedPath (Index ρ))] [BorelSpace (BoundedPath (Index ρ))]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (N : ℕ → ℕ) (hN : ∀ n, 1 ≤ N n)
    (u : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (W : ℕ → Ω → BoundedPath (Index ρ)) (Y : Ω' → BoundedPath (Index ρ))
    (hY : Measurable Y) (htY : IsTightMeasureSet {Q.map Y})
    (hYU : ∀ᵐ x ∂Q, UniformContinuous (fun s ↦ Y x s))
    (hWpath : ∀ n ω, Measurable (fun s : Index ρ ↦ W n ω s))
    (hconv : ∀ f : BoundedContinuousFunction (BoundedPath (Index ρ)) ℝ,
      Tendsto (fun n ↦ boundedUpperMean P (W n) f) atTop (𝓝 (∫ x, f (Y x) ∂Q)))
    (hF : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P {ω | ∃ x,
      η < |((Finset.univ.filter (fun i ↦ u n ω i ≤ x)).card : ℝ)/N n-cdfReal (ρ : Measure ℝ) x|}) atTop (𝓝 0))
    (h : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n ↦ boundedUpperMean P
      (fun ω ↦ ∫ s : Index ρ, (W n ω s)^2 ∂(indexMeasure ρ (empiricalMeasure (u n ω) (hN n)) : Measure (Index ρ))) h)
      atTop (𝓝 (∫ x, h (CramerVonMises.cvm (indexMeasure ρ ρ) (Y x)) ∂Q)) := by
  apply primary_from_cdf ρ hc P Q (fun n ω ↦ empiricalMeasure (u n ω) (hN n)) W Y hY htY hYU hWpath hconv (h := h)
  simpa only [empiricalMeasure_cdf] using hF

/-- The smooth ordering measure is substituted in the complete conditional CvM limit. -/
theorem smooth_conditional_from_cdf {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (ρ : ProbabilityMeasure ℝ) (hc : Continuous (cdfReal (ρ : Measure ℝ)))
    [MeasurableSpace (BoundedPath (Index ρ))] [BorelSpace (BoundedPath (Index ρ))]
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure Q]
    (ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (w : SmoothWeights.Weight) (N : ℕ → ℕ) (hN : ∀ n, N n ≠ 0)
    (u : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (W : (n : ℕ) → Ω → Ξ n → BoundedPath (Index ρ)) (Y : Ω' → BoundedPath (Index ρ))
    (hW : ∀ n ω, Measurable (W n ω))
    (hWpath : ∀ n ω ξ, Measurable (fun s : Index ρ ↦ W n ω ξ s))
    (hY : Measurable Y) (htY : IsTightMeasureSet {Q.map Y})
    (hYU : ∀ᵐ x ∂Q, UniformContinuous (fun s ↦ Y x s))
    (hcond : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ f : BoundedContinuousFunction (BoundedPath (Index ρ)) ℝ,
        LipschitzWith 1 f ∧ (∀ y, |f y| ≤ 1) ∧
        ε < |(∫ ξ, f (W n ω ξ) ∂ν n)-(∫ x, f (Y x) ∂Q)|}) atTop (𝓝 0))
    (hF : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P {ω | ∃ x,
      η < |SmoothWeights.mean w (u n ω) x-cdfReal (ρ : Measure ℝ) x|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (∫ s : Index ρ, (W n ω ξ s)^2
          ∂(indexMeasure ρ (smoothMeasure w (u n ω) (hN n)) : Measure (Index ρ))) ∂ν n)-
          (∫ x, h (CramerVonMises.cvm (indexMeasure ρ ρ) (Y x)) ∂Q)|}) atTop (𝓝 0) := by
  apply conditional_from_cdf ρ hc P Q ν (fun n ω ↦ smoothMeasure w (u n ω) (hN n)) W Y hW hWpath hY htY hYU hcond
  simpa only [smoothMeasure_cdf] using hF

/-- The empirical ordering measure is substituted in the complete conditional CvM limit. -/
theorem empirical_conditional_from_cdf {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {Ξ : ℕ → Type*} [∀ n, MeasurableSpace (Ξ n)]
    (ρ : ProbabilityMeasure ℝ) (hc : Continuous (cdfReal (ρ : Measure ℝ)))
    [MeasurableSpace (BoundedPath (Index ρ))] [BorelSpace (BoundedPath (Index ρ))]
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure Q]
    (ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (N : ℕ → ℕ) (hN : ∀ n, 1 ≤ N n)
    (u : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (W : (n : ℕ) → Ω → Ξ n → BoundedPath (Index ρ)) (Y : Ω' → BoundedPath (Index ρ))
    (hW : ∀ n ω, Measurable (W n ω))
    (hWpath : ∀ n ω ξ, Measurable (fun s : Index ρ ↦ W n ω ξ s))
    (hY : Measurable Y) (htY : IsTightMeasureSet {Q.map Y})
    (hYU : ∀ᵐ x ∂Q, UniformContinuous (fun s ↦ Y x s))
    (hcond : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ f : BoundedContinuousFunction (BoundedPath (Index ρ)) ℝ,
        LipschitzWith 1 f ∧ (∀ y, |f y| ≤ 1) ∧
        ε < |(∫ ξ, f (W n ω ξ) ∂ν n)-(∫ x, f (Y x) ∂Q)|}) atTop (𝓝 0))
    (hF : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P {ω | ∃ x,
      η < |((Finset.univ.filter (fun i ↦ u n ω i ≤ x)).card : ℝ)/N n-cdfReal (ρ : Measure ℝ) x|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (∫ s : Index ρ, (W n ω ξ s)^2
          ∂(indexMeasure ρ (empiricalMeasure (u n ω) (hN n)) : Measure (Index ρ))) ∂ν n)-
          (∫ x, h (CramerVonMises.cvm (indexMeasure ρ ρ) (Y x)) ∂Q)|}) atTop (𝓝 0) := by
  apply conditional_from_cdf ρ hc P Q ν (fun n ω ↦ empiricalMeasure (u n ω) (hN n)) W Y hW hWpath hY htY hYU hcond
  simpa only [empiricalMeasure_cdf] using hF

end CDFCvMLimits
end ResidualProcesses
