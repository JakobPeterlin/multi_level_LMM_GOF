import Paper0.FixedPrediction

/-! Theorem `thm:fixed-path` (sections/fixed-order.tex) as one statement.

The limit theorem `P0.FixedPathLimit.fixed_prediction_limit` is stated for an
abstract fitted family `Fit` over an abstract `Design`.  Here the design and the
fit are the printed ones: bounded design rows, a slope estimator with error
`o_p(n^{-1/6})`, scales that are constants or `c/I_n` with `I_n` a difference of
two empirical percentiles of the predictions, and an oracle range bounded away
from zero.  The combination with `P0.FixedPrediction.fit` and
`P0.EmpiricalPercentile.span_stable` and the derivation of `Design.bounded`
are carried out in this file. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped ENNReal BoundedContinuousFunction
namespace P0.AssembledFixedPath
open ResidualProcesses
open P0.SmoothFamily (Time)
open P0.OracleExperiments (Sample Design)
open P0.FixedPrediction (Scale prediction)

variable {J H Ω Δ : Type*} [MetricSpace J] [Fintype J] [Nonempty J] [Fintype H]
  [MeasurableSpace Ω] [MeasurableSpace Δ] {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]
  {Q : ℕ → Measure Δ} [∀ n, IsProbabilityMeasure (Q n)]
  {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]

/-- The central range of a vector of `n` predictions: the difference of two
empirical percentiles.  The percentile rules (ranks and interpolation fraction)
are given at every positive sample size; the empty sample gets range zero. -/
noncomputable def centralRange (lower upper : (n : ℕ) → 0 < n → EmpiricalPercentile.Rule n)
    (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  if h : 0 < n then EmpiricalPercentile.value (upper n h) x - EmpiricalPercentile.value (lower n h) x
  else 0

/-- The central range moves by at most twice the largest change of a prediction
(`P0.EmpiricalPercentile.span_stable` at every sample size). -/
theorem centralRange_stable (lower upper : (n : ℕ) → 0 < n → EmpiricalPercentile.Rule n)
    (n : ℕ) (x y : Fin n → ℝ) (d : ℝ) (hd : 0 ≤ d) (h : ∀ i, |y i-x i| ≤ d) :
    |centralRange lower upper n y-centralRange lower upper n x| ≤ 2*d := by
  unfold centralRange
  split_ifs with hn
  · exact EmpiricalPercentile.span_stable (lower n hn) (upper n hn) x y h
  · simpa using mul_nonneg zero_le_two hd

/-- Argument of the smooth weight of observation `i` in column `j` at the left
end of the threshold interval, for the slope vector `γ`: the scale times the
prediction `x̃ᵢᵀγ` minus `start`. -/
noncomputable def offset (Z : (n : ℕ) → Fin n → H → ℝ) (sc : J → Scale)
    (span : (n : ℕ) → (Fin n → ℝ) → ℝ) (start : ℝ) (n : ℕ) (γ : H → ℝ) (j : J) (i : Fin n) : ℝ :=
  (sc j).atRange (span n (prediction (Z n) γ)) * (prediction (Z n) γ i-start)

/-- Change of that argument per unit of the threshold parameter `t ∈ [0,1]`. -/
noncomputable def slope (Z : (n : ℕ) → Fin n → H → ℝ) (sc : J → Scale)
    (span : (n : ℕ) → (Fin n → ℝ) → ℝ) (width : ℝ) (n : ℕ) (γ : H → ℝ) (j : J) : ℝ :=
  -((sc j).atRange (span n (prediction (Z n) γ)))*width

omit [MetricSpace J] [Fintype J] [Nonempty J] in
/-- The weights are the quintic at scale times prediction minus threshold,
the threshold being `start+width*t`. -/
theorem weights_eq (Z : (n : ℕ) → Fin n → H → ℝ) (sc : J → Scale)
    (span : (n : ℕ) → (Fin n → ℝ) → ℝ) (start width : ℝ) (n : ℕ) (γ : H → ℝ)
    (t : J × Time) (i : Fin n) :
    SmoothFamily.weights (offset Z sc span start n γ) (slope Z sc span width n γ) t i =
      QuinticSmoothing.base ((sc t.1).atRange (span n (prediction (Z n) γ)) *
        (prediction (Z n) γ i-(start+width*t.2.val))) := by
  unfold SmoothFamily.weights offset slope
  congr 1; ring

/-- The path of all columns for the slope vector `γ` and the standardised
errors (or draws) `e`: at `(j,t)` it is `n^{-1/2} ∑ᵢ wᵢ (R e)ᵢ` with the weights
of `weights_eq`.  `γ` the true slopes gives the oracle path, `γ` the estimated
slopes the fitted path. -/
noncomputable def path (G : (n : ℕ) → Matrix (Fin n) (κ n) ℝ) (Z : (n : ℕ) → Fin n → H → ℝ)
    (sc : J → Scale) (span : (n : ℕ) → (Fin n → ℝ) → ℝ) (start width : ℝ) (n : ℕ)
    (γ : H → ℝ) (e : Fin n → ℝ) : C(J × Time,ℝ) :=
  SmoothFamily.coordinate (ProjectedScore.marks (G n) e) (offset Z sc span start n γ)
    (slope Z sc span width n γ)

private theorem atRange_bounded (s : Scale) {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 2*u ≤ r → |s.atRange r| ≤ C := by
  cases s with
  | fixed c => exact ⟨|c|,abs_nonneg c,fun r _ ↦ le_rfl⟩
  | relative c =>
    refine ⟨|c|/(2*u),by positivity,fun r hr ↦ ?_⟩
    have hr0 : 0 < r := by linarith
    change |c/r| ≤ _
    rw [abs_div,abs_of_pos hr0]
    exact div_le_div_of_nonneg_left (abs_nonneg c) (by positivity) hr

omit [MetricSpace J] [Nonempty J] in
/-- An oracle range that is eventually bounded below makes the oracle slopes
bounded over all sample sizes and columns: this is the field `Design.bounded`. -/
theorem slope_bounded (Z : (n : ℕ) → Fin n → H → ℝ) (g : H → ℝ) (sc : J → Scale)
    (span : (n : ℕ) → (Fin n → ℝ) → ℝ) (width : ℝ) {u : ℝ} (hu : 0 < u)
    (positive : ∀ᶠ n in atTop, 2*u ≤ span n (prediction (Z n) g)) :
    ∃ L ≥ 0, ∀ n j, |slope Z sc span width n g j| ≤ L := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp positive
  choose C hC0 hC using fun j ↦ atRange_bounded (sc j) hu
  let A : J → ℝ := fun j ↦ C j+∑ m ∈ Finset.range N,
    |(sc j).atRange (span m (prediction (Z m) g))|
  have hA0 : ∀ j, 0 ≤ A j := fun j ↦
    add_nonneg (hC0 j) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hA : ∀ n j, |(sc j).atRange (span n (prediction (Z n) g))| ≤ A j := by
    intro n j
    by_cases hn : N ≤ n
    · exact (hC j _ (hN n hn)).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    · have h := Finset.single_le_sum
        (f := fun m ↦ |(sc j).atRange (span m (prediction (Z m) g))|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (not_le.mp hn))
      exact h.trans (le_add_of_nonneg_left (hC0 j))
  refine ⟨(∑ j, A j) * |width|,
    mul_nonneg (Finset.sum_nonneg fun j _ ↦ hA0 j) (abs_nonneg _),fun n j ↦ ?_⟩
  have h1 : |slope Z sc span width n g j| =
      |(sc j).atRange (span n (prediction (Z n) g))| * |width| := by
    unfold slope; rw [abs_mul,abs_neg]
  rw [h1]
  exact mul_le_mul_of_nonneg_right ((hA n j).trans
    (Finset.single_le_sum (f := A) (fun j _ ↦ hA0 j) (Finset.mem_univ j))) (abs_nonneg _)

/-- The oracle design of the theorem as a `Design`: design matrices `G`, the
oracle arguments of the weights, and the limit kernel `K` with the two
conditions of the printed display (kernel convergence and diffuse projected
coefficients). -/
noncomputable def design (G : (n : ℕ) → Matrix (Fin n) (κ n) ℝ) (Z : (n : ℕ) → Fin n → H → ℝ)
    (g : H → ℝ) (sc : J → Scale) (span : (n : ℕ) → (Fin n → ℝ) → ℝ) (start width : ℝ)
    (K : J × Time → J × Time → ℝ)
    (hb : ∃ L ≥ 0, ∀ n j, |slope Z sc span width n g j| ≤ L)
    (gram : ∀ s t, Tendsto (fun (n : ℕ) ↦ (n:ℝ)⁻¹ *
      (SmoothFamily.weights (offset Z sc span start n g) (slope Z sc span width n g) s ⬝ᵥ
        (GeneralProjection.residualMatrix (G n) *ᵥ
          SmoothFamily.weights (offset Z sc span start n g) (slope Z sc span width n g) t)))
      atTop (𝓝 (K s t)))
    (diffuse : ∀ t (δ:ℝ), 0<δ → ∀ᶠ (n : ℕ) in atTop, ∀ i, |(Real.sqrt n)⁻¹ *
      (GeneralProjection.residualMatrix (G n) *ᵥ
        SmoothFamily.weights (offset Z sc span start n g) (slope Z sc span width n g) t) i| ≤ δ) :
    Design J κ where
  matrix := G
  offset := fun n ↦ offset Z sc span start n g
  slope := fun n ↦ slope Z sc span width n g
  bounded := hb
  kernel := K
  gram := gram
  diffuse := diffuse

/-- **Theorem `thm:fixed-path`, assembled.**

Printed hypotheses.  `G n` are the design matrices of the fitted columns
(`residualMatrix (G n)` is `R`), `Z n` the design rows without intercept, bounded
by `B`; `g` the slopes and `gh n` their estimators with error `o_p(n^{-1/6})`;
each scale `sc j` is a constant or `c/I_n` with `I_n` the range between two
empirical percentiles of the predictions measured from the intercept
(`centralRange lower upper`), the oracle range being eventually at least `2u > 0`;
thresholds are `start+width*t`, `t ∈ [0,1]`; `gram` and `diffuse` are the two
conditions of the printed display, at every threshold; the standardised errors
`s` are independent, centred, of variance one, with fourth moments bounded by
`M`; the residual rank tends to infinity.

Conclusions, those of `P0.FixedPathLimit.fixed_prediction_limit` for the paths
`path … γ e` of this file: there is a probability law `law` and a measurable
continuous path `W` under it, centred Gaussian with kernel `K` at every finite
list of points; the studentised fitted path minus the oracle path tends to zero
in probability in supremum norm; the pair (oracle, studentised fitted) converges
jointly to `(W,W)`; and for fresh draws with any common law of mean zero and
variance one (`fresh : Sample Q`), the conditional law of the fitted secondary
path given the data converges to the law of `W` in bounded-Lipschitz distance,
in probability.

Combines `P0.FixedPathLimit.fixed_prediction_limit` with the fit
`P0.FixedPrediction.fit`, the percentile stability
`P0.EmpiricalPercentile.span_stable` (through `centralRange_stable`) and
`slope_bounded`, which derives `Design.bounded` from the lower bound on the
oracle range. -/
theorem fixed_path (G : (n : ℕ) → Matrix (Fin n) (κ n) ℝ) (Z : (n : ℕ) → Fin n → H → ℝ)
    (g : H → ℝ) (gh : ℕ → Ω → H → ℝ) (sc : J → Scale)
    (lower upper : (n : ℕ) → 0 < n → EmpiricalPercentile.Rule n) (start width : ℝ)
    {B u : ℝ} (hu : 0 < u) (hz : ∀ n i h, |Z n i h| ≤ B)
    (positive : ∀ᶠ n in atTop, 2*u ≤ centralRange lower upper n (prediction (Z n) g))
    (rate : ∀ d>0, Tendsto (fun n ↦ P n {x | ∃ h, d/(n:ℝ)^(1/6:ℝ) < |gh n x h-g h|})
      atTop (𝓝 0))
    (K : J × Time → J × Time → ℝ)
    (gram : ∀ s t, Tendsto (fun (n : ℕ) ↦ (n:ℝ)⁻¹ *
      (SmoothFamily.weights (offset Z sc (centralRange lower upper) start n g)
          (slope Z sc (centralRange lower upper) width n g) s ⬝ᵥ
        (GeneralProjection.residualMatrix (G n) *ᵥ
          SmoothFamily.weights (offset Z sc (centralRange lower upper) start n g)
            (slope Z sc (centralRange lower upper) width n g) t)))
      atTop (𝓝 (K s t)))
    (diffuse : ∀ t (δ:ℝ), 0<δ → ∀ᶠ (n : ℕ) in atTop, ∀ i, |(Real.sqrt n)⁻¹ *
      (GeneralProjection.residualMatrix (G n) *ᵥ
        SmoothFamily.weights (offset Z sc (centralRange lower upper) start n g)
          (slope Z sc (centralRange lower upper) width n g) t) i| ≤ δ)
    (s : Sample P) (M : ℝ)
    (hi : ∀ n i, Integrable (fun ω ↦ (s.error n ω i)^4) (P n))
    (h4 : ∀ n i, ∫ ω, (s.error n ω i)^4 ∂P n ≤ M)
    (rank : Tendsto (fun n ↦ (GeneralProjection.residualMatrix (G n)).trace) atTop atTop) :
    ∃ (q : ℕ → J × Time) (law : Measure (ℕ → ℝ)) (W : (ℕ → ℝ) → C(J × Time,ℝ)),
      IsProbabilityMeasure law ∧ Measurable W ∧ DenseRange q ∧
      (∀ (k : ℕ) (t : Fin k → J × Time),
        law.map (fun ω i ↦ W ω (t i)) =
          FiniteGaussianLaws.centeredLaw (fun i j ↦ K (t i) (t j))) ∧
      (let a n (ω : Ω) := (Real.sqrt (StudentisedPath.residualEnergy (G n) (s.error n ω)))⁻¹
       StochasticBounds.Small P (fun n ω ↦
         a n ω • path G Z sc (centralRange lower upper) start width n (gh n ω) (s.error n ω) -
           path G Z sc (centralRange lower upper) start width n g (s.error n ω)) ∧
       ∀ f : C(J × Time,ℝ) × C(J × Time,ℝ) →ᵇ ℝ, Tendsto (fun n ↦
         OuterWeakConvergence.boundedUpperMean (P n) (fun ω ↦
           (path G Z sc (centralRange lower upper) start width n g (s.error n ω),
            a n ω • path G Z sc (centralRange lower upper) start width n (gh n ω) (s.error n ω))) f)
         atTop (𝓝 (∫ ω, f (W ω,W ω) ∂law))) ∧
      ∀ (fresh : Sample Q) (μ : Measure ℝ) [IsProbabilityMeasure μ],
        (∀ n i, (Q n).map (fun ω ↦ fresh.error n ω i)=μ) → ∀ η>0,
          Tendsto (fun n ↦ P n {x | η < RadialGeneral.blDistance
            ((Q n).map (fun ω ↦ path G Z sc (centralRange lower upper) start width n (gh n x)
              (fresh.error n ω))) (law.map W)}) atTop (𝓝 0) := by
  have hb := slope_bounded Z g sc (centralRange lower upper) width hu positive
  let D : Design J κ := design G Z g sc (centralRange lower upper) start width K hb gram diffuse
  let F : FixedPathLimit.Fit P D (Option H) :=
    FixedPrediction.fit D Z g gh sc (centralRange lower upper) start width
      (max B 0) (∑ h, |g h|) u (le_max_right _ _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hu
      (fun n i h ↦ (hz n i h).trans (le_max_left _ _))
      (fun j ↦ Finset.single_le_sum (f := fun h ↦ |g h|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ j))
      (centralRange_stable lower upper) positive (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) rate
  obtain ⟨q,C,hq,hfin,hprim,hsec⟩ :=
    FixedPathLimit.fixed_prediction_limit (Q := Q) F s M hi h4 rank
  exact ⟨q,C.law,C.path,C.probability,C.measurable,hq,hfin,hprim,hsec⟩

end P0.AssembledFixedPath
