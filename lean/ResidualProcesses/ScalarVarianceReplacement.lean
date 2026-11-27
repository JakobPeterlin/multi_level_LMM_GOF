import ResidualProcesses.GaussianSmallBalls
import ResidualProcesses.SingleRankReplacement

/-! Scalar Gaussian variance replacement with triangular sampling laws.
The fitted denominator may depend arbitrarily on the numerator. Uniform
cdf and independent-cutoff bounds do not grow with the reference size. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
namespace ResidualProcesses
namespace ScalarVarianceReplacement
open StochasticBounds LikelihoodPrediction
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Identically distributed triangular variables are stochastically bounded. -/
theorem same_law_bounded (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → ℝ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hX : ∀ n, HasLaw (X n) ρ (P n)) : Bounded P X := by
  intro η hη
  obtain ⟨K,hK,hb⟩ := stationary_bounded ρ id measurable_id.aemeasurable η hη
  obtain ⟨j,hj⟩ := hb.exists
  refine ⟨K,hK,Eventually.of_forall (fun n ↦ ?_)⟩
  rw [(hX n).measure_eq (p := fun x : ℝ ↦ K < ‖x‖) (by measurability)]
  exact hj

/-- Slutsky replacement in probability without independence of a fitted
noise estimate and the original contrast. -/
theorem quotient_small (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X D : ℕ → Ω → ℝ) (d : ℝ) (hd : 0 < d)
    (hX : Bounded P X) (hD : Converges P D d) :
    Small P (fun n ω ↦ X n ω/Real.sqrt (D n ω)-X n ω/Real.sqrt d) := by
  have hc : ContinuousAt (fun z : ℝ ↦ (Real.sqrt z)⁻¹) d :=
    Real.continuous_sqrt.continuousAt.inv₀ (Real.sqrt_pos.mpr hd).ne'
  have hs := continuous_transfer P D d hD _ hc
  have hh := small_mul_bounded P _ X hs hX
  convert hh using 1
  funext n ω
  dsimp only
  ring

/-- A translated absolute Gaussian band is contained in two ordinary
Gaussian bands. The density bound is uniform in its centre. -/
theorem absolute_band (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (v : ℝ≥0) (hv : v ≠ 0)
    (hX : HasLaw X (gaussianReal 0 v) P) (x r : ℝ) (hr : 0 ≤ r) :
    P.real {ω | |abs (X ω) - x| ≤ r} ≤ 4*r/Real.sqrt (2*Real.pi*(v : ℝ)) := by
  have hm := gaussianReal_sub_const hX x
  have hp := gaussianReal_add_const hX x
  have hb (a : ℝ) := GaussianSmallBalls.interval_density_bound a v hv r hr
  have h1 := hm.measureReal_eq (p := fun z : ℝ ↦ |z| ≤ r) (by measurability)
  have h2 := hp.measureReal_eq (p := fun z : ℝ ↦ |z| ≤ r) (by measurability)
  have hsub : {ω | |abs (X ω) - x| ≤ r} ⊆
      {ω | |X ω-x| ≤ r} ∪ {ω | |X ω+x| ≤ r} := by
    intro ω hω
    change |abs (X ω)-x| ≤ r at hω
    change |X ω-x| ≤ r ∨ |X ω+x| ≤ r
    by_cases h : 0 ≤ X ω
    · exact Or.inl (by simpa only [abs_of_nonneg h] using hω)
    · apply Or.inr
      have he : -X ω-x=-(X ω+x) := by ring
      simpa only [abs_of_neg (lt_of_not_ge h),he,abs_neg] using hω
  have hh := (measureReal_mono (μ := P) hsub (by finiteness)).trans (measureReal_union_le _ _)
  rw [h1,h2] at hh
  calc
    _ ≤ 2*r/Real.sqrt (2*Real.pi*(v : ℝ))+2*r/Real.sqrt (2*Real.pi*(v : ℝ)) :=
      hh.trans (add_le_add (hb (0-x)) (hb (0+x)))
    _ = _ := by ring

/-- A small coupled error and a fixed nondegenerate Gaussian law imply
uniform cdf convergence of the absolute statistics. -/
theorem absolute_cdf (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X Y : ℕ → Ω → ℝ) (v : ℝ≥0) (hv : v ≠ 0)
    (hY : ∀ n, HasLaw (Y n) (gaussianReal 0 v) (P n))
    (hsmall : Small P (fun n ω ↦ X n ω-Y n ω)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x : ℝ,
      |(P n).real {ω | |X n ω| ≤ x}-(gaussianReal 0 v).real {z | |z| ≤ x}| ≤ η := by
  intro η hη
  let c := Real.sqrt (2*Real.pi*(v : ℝ))
  have hc : 0 < c := by
    have hvp : (0 : ℝ) < v := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
    dsimp [c]
    positivity
  let r := η*c/8
  have hr : 0 < r := by dsimp [r]; positivity
  have he := ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞) |>.comp (hsmall r hr)
  have he' : Tendsto (fun n ↦ (P n).real {ω | r < |X n ω-Y n ω|}) atTop (𝓝 0) := by
    simpa only [Measure.real,Real.norm_eq_abs,ENNReal.toReal_zero,Function.comp_def] using he
  filter_upwards [he'.eventually (gt_mem_nhds (by positivity : (0 : ℝ)<η/2))] with n hn
  intro x
  have hb := StatisticReplacement.cdf_coupling_bound (P n) (fun ω ↦ |X n ω|) (fun ω ↦ |Y n ω|) x r
  have hmono : (P n).real {ω | r < |abs (X n ω) - abs (Y n ω)|} ≤
      (P n).real {ω | r < |X n ω-Y n ω|} := by
    apply measureReal_mono _ (by finiteness)
    intro ω hω
    change r < |abs (X n ω)-abs (Y n ω)| at hω
    exact lt_of_lt_of_le hω (abs_abs_sub_abs_le_abs_sub _ _)
  have hac := absolute_band (P n) (Y n) v hv (hY n) x r hr.le
  have hLaw := (hY n).measureReal_eq (p := fun z : ℝ ↦ |z| ≤ x) (by measurability)
  rw [hLaw] at hb
  have hrc : 4*r/c=η/2 := by dsimp [r]; field_simp; ring
  change _ ≤ 4*r/c at hac
  rw [hrc] at hac
  linarith

/-- Fitted-noise division has exactly the asserted Gaussian-variance
approximation, uniformly over all absolute-value thresholds. -/
theorem gaussian_quotient_cdf (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X D : ℕ → Ω → ℝ) (t d : ℝ) (ht : 0 < t) (hd : 0 < d)
    (hX : ∀ n, HasLaw (X n) (gaussianReal 0 (Real.toNNReal t)) (P n))
    (hD : Converges P D d) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x : ℝ,
      |(P n).real {ω | |X n ω/Real.sqrt (D n ω)| ≤ x}-
        (gaussianReal 0 (Real.toNNReal (t/d))).real {z | |z| ≤ x}| ≤ η := by
  have he : Real.toNNReal t/NNReal.mk ((Real.sqrt d)^2) (sq_nonneg _)=Real.toNNReal (t/d) := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_div,Real.coe_toNNReal t ht.le,NNReal.coe_mk,Real.sq_sqrt hd.le,
      Real.coe_toNNReal (t/d) (div_pos ht hd).le]
  have hl n : HasLaw (fun ω ↦ X n ω/Real.sqrt d) (gaussianReal 0 (Real.toNNReal (t/d))) (P n) := by
    simpa only [zero_div,he] using gaussianReal_div_const (hX n) (Real.sqrt d)
  apply absolute_cdf P _ _ (Real.toNNReal (t/d)) (by exact ne_of_gt (Real.toNNReal_pos.mpr (div_pos ht hd))) hl
  exact quotient_small P X D d hd (same_law_bounded P X _ hX) hD
end ScalarVarianceReplacement
end ResidualProcesses
