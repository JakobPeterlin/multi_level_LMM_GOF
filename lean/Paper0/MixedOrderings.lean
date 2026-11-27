import Paper0.ConditionalPaths
import Paper0.OrderedGaussianBound

/-! The realised experiment of Theorem 6 for arbitrary combinations of
indicator and quintic weights. Orderings, projected weights and scales
may all vary with the data. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset Set
open scoped ENNReal
namespace P0.MixedOrderings
open ResidualProcesses GeneralProjection GaussianLinear QuinticSmoothing
open SmoothFamily RightContinuousPaths ConditionalPaths MixedColumnModulus
variable {Ω J : Type*} [MeasurableSpace Ω] [MetricSpace J] [Fintype J] [Nonempty J]

structure Family (Ω J : Type*) [MeasurableSpace Ω] where
  N : ℕ → ℕ
  width : ℕ → ℕ
  design : (n : ℕ) → Ω → Matrix (Fin (N n)) (Fin (width n)) ℝ
  indicator : J → Bool
  order : (n : ℕ) → Ω → J → Fin (N n) → ℝ
  scale : ℕ → Ω → J → ℝ
  order_meas : ∀ n j i, Measurable (fun x ↦ order n x j i)
  scale_meas : ∀ n j, Measurable (fun x ↦ scale n x j)
  projection_meas : ∀ n i j, Measurable (fun x ↦ residualMatrix (design n x) i j)

namespace Family
set_option linter.unusedSectionVars false
variable (D : Family Ω J)
noncomputable def weight (n : ℕ) (x : Ω) (p : J × Time) (i : Fin (D.N n)) :=
  if D.indicator p.1 then threshold (D.order n x p.1 i) p.2.val
    else base (D.scale n x p.1*D.order n x p.1 i + (-D.scale n x p.1)*p.2.val)

theorem bounds n x p i : 0≤D.weight n x p i ∧ D.weight n x p i≤1 := by
  unfold weight; split
  · unfold threshold; split <;> norm_num
  · exact base_bounds _

noncomputable def path (n : ℕ) (x : Ω) (z : Fin (D.N n) → ℝ) :=
  OrderedGaussianBound.paths (D.weight n x) (D.bounds n x) (residualMatrix (D.design n x) *ᵥ z)
noncomputable def row (n : ℕ) (x : Ω) (p : J × Time) (i : Fin (D.N n)) :=
  (Real.sqrt (D.N n))⁻¹*(residualMatrix (D.design n x) *ᵥ D.weight n x p) i

theorem coordinate n x z p : D.path n x z p=∑ i, D.row n x p i*z i := by
  rw [path,OrderedGaussianBound.eval,dotProduct_mulVec,← mulVec_transpose,residual_matrix_symmetric]
  unfold row dotProduct; rw [mul_sum]; apply sum_congr rfl; intro i _; ring

theorem weight_meas n p i : Measurable (fun x ↦ D.weight n x p i) := by
  unfold weight; split
  · unfold threshold; exact measurable_const.ite (measurableSet_le (D.order_meas n p.1 i) measurable_const) measurable_const
  · exact base_contDiff.continuous.measurable.comp (((D.scale_meas n p.1).mul (D.order_meas n p.1 i)).add
      ((D.scale_meas n p.1).neg.mul_const _))

theorem row_meas n p i : Measurable (fun x ↦ D.row n x p i) := by
  unfold row mulVec dotProduct
  exact (Finset.measurable_sum univ (fun j _ ↦ (D.projection_meas n i j).mul (D.weight_meas n p j))).const_mul _

theorem right_continuous n x z : Regular (D.path n x z) := by
  let v := ProjectedScore.marks (D.design n x) z
  apply finite_sum (D.weight n x) v _ (fun p ↦ ?_)
  · intro i j t
    cases h : D.indicator j with
    | true => simpa only [weight,h,ite_true,threshold] using indicator_regular (D.order n x j i) t
    | false =>
      simp only [weight,h,Bool.false_eq_true,ite_false]
      exact (base_contDiff.continuous.comp (continuous_const.add (continuous_const.mul continuous_subtype_val))).continuousWithinAt
  · rw [path,OrderedGaussianBound.eval]; unfold v ProjectedScore.marks dotProduct; rw [mul_sum]
    apply sum_congr rfl; intro i _; ring

noncomputable abbrev experiment : Experiment Ω J where
  N := D.N
  path := D.path
  continuous n x := (OrderedGaussianBound.paths _ _).continuous.comp
    (residualMatrix (D.design n x)).mulVecLin.toContinuousLinearMap.continuous
  regular := D.right_continuous
  measurable n j q := by
    simp_rw [D.coordinate]
    exact Finset.measurable_sum _ (fun i _ ↦ ((D.row_meas _ _ _).comp measurable_fst).mul ((measurable_pi_apply _).comp measurable_snd))
  row := D.row
  coordinate := D.coordinate

theorem smooth_eq (n : ℕ) (x : Ω) (z : Fin (D.N n) → ℝ) (j : J) (notind : D.indicator j=false) (t : Time) :
    D.path n x z (j,t) = SmoothOracleModulus.path (ProjectedScore.marks (D.design n x) z)
      (fun i ↦ D.scale n x j*D.order n x j i) (-D.scale n x j) t := by
  rw [path,OrderedGaussianBound.eval]
  unfold SmoothOracleModulus.path ScoreEnvelope.score ProjectedScore.marks dotProduct
  simp only [weight,notind,Bool.false_eq_true,ite_false,mul_sum]
  apply sum_congr rfl; intro i _; ring

theorem indicator_eq (n : ℕ) (x : Ω) (z : Fin (D.N n) → ℝ) (j : J) (ind : D.indicator j=true) (t : Time) :
    D.path n x z (j,t) = linearProcess (projectedCoefficient (D.order n x j) (residualProjection (D.design n x)))
      (fun i (z : Fin (D.N n) → ℝ) ↦ z i) t z := by
  rw [D.coordinate]; unfold linearProcess row projectedCoefficient indicatorVector
  rw [← residual_matrix_apply]
  have e : D.weight n x (j,t) = fun i ↦ threshold (D.order n x j i) t.val := by funext; simp [weight,ind]
  rw [e]; rfl

/-- The joint modulus on a realised subsequence, with a CDF condition only
for indicator columns and a compact scale bound only for smooth columns. -/
theorem modulus (x : Ω) (s : ℕ → ℕ)
    (F : ∀ n, Measure (Fin (D.N n) → ℝ)) [∀ n, IsProbabilityMeasure (F n)]
    (lp : ∀ n i, MemLp (fun z : Fin (D.N n) → ℝ ↦ z i) 2 (F n))
    (iso : ∀ n i j, (∫ z, z i*z j ∂F n)=if i=j then 1 else 0)
    (smooth : ∀ j, D.indicator j=false → ∃ L≥0, ∀ᶠ n in atTop, |D.scale (s n) x j|≤L)
    (inds : ∀ j, D.indicator j=true →
      (∀ n, iIndepFun (fun i (z : Fin (D.N n) → ℝ) ↦ z i) (F n)) ∧
      (∃ M>0, ∀ n i, HasSubgaussianMGF (fun z : Fin (D.N n) → ℝ ↦ z i) (Real.toNNReal (M^2)) (F n)) ∧
      (∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧
        TendstoUniformlyOn (fun n ↦ indicatorCdf (D.order (s n) x j)) f atTop (Icc 0 1)))
    {ε η : ℝ} (he : 0<ε) (ha : 0<η) : ∃ δ>0, ∀ᶠ n in atTop,
      F (s n) ((D.path (s n) x) ⁻¹' FibrePathLaw.oscillates δ ε) < ENNReal.ofReal η := by
  apply MixedColumnModulus.joint (fun n ↦ F (s n)) (fun n z t ↦ D.path (s n) x z t) _ he ha
  intro j
  cases h : D.indicator j with
  | false =>
    obtain ⟨L,hl,b⟩ := smooth j h
    simp_rw [D.smooth_eq _ _ _ _ h]
    apply MixedColumnModulus.smooth _ (fun n ↦ D.design (s n) x) (fun _ ↦ id)
      (fun n ↦ lp (s n)) (fun n ↦ iso (s n)) _ _ hl
    simpa only [abs_neg] using b
  | true =>
    obtain ⟨ind,⟨M,hm,mg⟩,f,hf,cv⟩ := inds j h
    simp_rw [D.indicator_eq _ _ _ _ h]
    exact MixedColumnModulus.indicator _ (fun n ↦ D.design (s n) x) _ _ (fun n ↦ ind (s n))
      M hm (fun n ↦ mg (s n)) f hf cv

end Family
end P0.MixedOrderings
