import ResidualProcesses.GaussianLinear
import ResidualProcesses.ConditionalModulus
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-! Measurable finite representatives connect real-indexed indicator
processes to the conditional Gaussian modulus. This avoids treating an
uncountable supremum as measurable without a proof. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped BigOperators NNReal ENNReal
open ResidualProcesses.GaussianLinear

namespace ResidualProcesses
namespace ConditionalIndicators

variable {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]

/-- An indicator with both a random observation and random threshold is
measurable. -/
theorem random_threshold_measurable (u t : E → ℝ) (hu : Measurable u) (ht : Measurable t) :
    Measurable (fun e ↦ threshold (u e) (t e)) := by
  exact Measurable.ite (measurableSet_le hu ht) measurable_const measurable_const

theorem pattern_representative_measurable {n : ℕ} (u : E → Fin n → ℝ)
    (hu : ∀ i, Measurable (fun e ↦ u e i)) (i : Option (Fin n)) :
    Measurable (fun e ↦ GaussianLinear.patternRepresentative (u e) i) := by
  cases i with
  | none =>
    change Measurable (fun e ↦ -(∑ i, |u e i|)-1)
    exact ((Finset.measurable_sum univ (fun i _ ↦ continuous_abs.measurable.comp (hu i))).neg).sub_const 1
  | some i => exact hu i

theorem random_indicator_vector_measurable {n : ℕ} (u : E → Fin n → ℝ)
    (hu : ∀ i, Measurable (fun e ↦ u e i)) (t : E → ℝ) (ht : Measurable t) :
    Measurable (fun e ↦ GaussianLinear.indicatorVector (u e) (t e)) := by
  exact (WithLp.measurable_toLp 2 _).comp
    (Measurable.of_eval (fun i ↦ random_threshold_measurable _ _ (hu i) ht))

theorem random_projected_coefficient_measurable {n : ℕ} (u : E → Fin n → ℝ)
    (hu : ∀ i, Measurable (fun e ↦ u e i))
    (Q : E → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hQ : Measurable Q) (t : E → ℝ) (ht : Measurable t) :
    Measurable (fun e ↦ GaussianLinear.projectedCoefficient (u e) (Q e) (t e)) := by
  unfold GaussianLinear.projectedCoefficient
  have hc : Continuous (fun p : (EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) ↦ p.1 p.2) := by fun_prop
  exact (measurable_const (a := (Real.sqrt (n:ℝ))⁻¹)).smul (hc.measurable.comp
    (hQ.prodMk (random_indicator_vector_measurable u hu t ht)))

/-- A linear statistic with measurable random coefficients is jointly
measurable in the environment and the Gaussian observation. -/
theorem random_linear_process_measurable {n : ℕ}
    (a : E → EuclideanSpace ℝ (Fin n)) (ha : Measurable a)
    (Z : Fin n → E × Ω → ℝ) (hZ : ∀ i, Measurable (Z i)) :
    Measurable (fun p : E × Ω ↦ ∑ i, a p.1 i*Z i p) := by
  apply Finset.measurable_sum
  intro i _
  have hai : Measurable (fun e ↦ a e i) :=
    (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp ha)
  exact (hai.comp measurable_fst).mul (hZ i)

/-- The real-indexed covariance-modulus event is measurable: it equals
the finite event at the `n+1` explicit pattern representatives. -/
theorem indicator_modulus_measurable {n : ℕ} (u : E → Fin n → ℝ)
    (hu : ∀ i, Measurable (fun e ↦ u e i))
    (Q : E → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hQ : Measurable Q) (Z : Fin n → E × Ω → ℝ) (hZ : ∀ i, Measurable (Z i))
    (r b : ℝ) :
    MeasurableSet {p : E × Ω | ∃ s t : ℝ,
      dist (projectedCoefficient (u p.1) (Q p.1) s)
        (projectedCoefficient (u p.1) (Q p.1) t) ≤ r ∧
      b < |linearProcess (projectedCoefficient (u p.1) (Q p.1)) Z s p-
        linearProcess (projectedCoefficient (u p.1) (Q p.1)) Z t p|} := by
  let a (i : Option (Fin n)) (e : E) :=
    projectedCoefficient (u e) (Q e) (patternRepresentative (u e) i)
  have ha (i : Option (Fin n)) : Measurable (a i) :=
    random_projected_coefficient_measurable u hu Q hQ _
      (pattern_representative_measurable u hu i)
  let X (i : Option (Fin n)) (p : E × Ω) := ∑ j, a i p.1 j*Z j p
  have hX (i : Option (Fin n)) : Measurable (X i) :=
    random_linear_process_measurable (a i) (ha i) Z hZ
  let ρ (e : E) (i j : Option (Fin n)) := dist (a i e) (a j e)
  have hρ (i j : Option (Fin n)) : Measurable (fun e ↦ ρ e i j) := (ha i).dist (ha j)
  have heq : {p : E × Ω | ∃ s t : ℝ,
      dist (projectedCoefficient (u p.1) (Q p.1) s)
        (projectedCoefficient (u p.1) (Q p.1) t) ≤ r ∧
      b < |linearProcess (projectedCoefficient (u p.1) (Q p.1)) Z s p-
        linearProcess (projectedCoefficient (u p.1) (Q p.1)) Z t p|} =
      {p : E × Ω | ∃ i j, ρ p.1 i j ≤ r ∧ b < |X i p-X j p|} := by
    ext p
    exact indicator_pair_reduction (u p.1) (fun v w ↦
      dist ((Real.sqrt (n:ℝ))⁻¹ • Q p.1 v) ((Real.sqrt (n:ℝ))⁻¹ • Q p.1 w) ≤ r ∧
      b < |(∑ i, ((Real.sqrt (n:ℝ))⁻¹ • Q p.1 v) i*Z i p)-
        (∑ i, ((Real.sqrt (n:ℝ))⁻¹ • Q p.1 w) i*Z i p)|)
  rw [heq]
  exact ConditionalModulus.finite_modulus_measurable X hX ρ hρ r b

/-- The actual random-ordering projected indicator process satisfies the
unconditional bound after integrating its Gaussian conditional law.
Measurability of the supremum event is proved above, rather than assumed. -/
theorem conditional_projected_indicator_modulus
    {ν : Measure E} [IsProbabilityMeasure ν]
    (κ : Kernel E Ω) [IsMarkovKernel κ]
    {n : ℕ} (u : E → Fin n → ℝ) (hu : ∀ i, Measurable (fun e ↦ u e i))
    (Q : E → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hQ : Measurable Q)
    (hidem : ∀ e x, Q e (Q e x) = Q e x)
    (hsymm : ∀ e x y, inner ℝ (Q e x) y = inner ℝ x (Q e y))
    (Z : Fin n → E × Ω → ℝ) (hmZ : ∀ i, Measurable (Z i))
    (hi : ∀ e, iIndepFun (fun i ω ↦ Z i (e,ω)) (κ e))
    (hZ : ∀ e i, HasLaw (fun ω ↦ Z i (e,ω)) (gaussianReal 0 1) (κ e)) (K : ℕ) :
    (ν ⊗ₘ κ) {p : E × Ω | ∃ s t : ℝ,
      dist (projectedCoefficient (u p.1) (Q p.1) s)
        (projectedCoefficient (u p.1) (Q p.1) t) ≤ 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K <
        |linearProcess (projectedCoefficient (u p.1) (Q p.1)) Z s p-
          linearProcess (projectedCoefficient (u p.1) (Q p.1)) Z t p|} ≤
      ENNReal.ofReal (60/(2:ℝ)^K) := by
  rw [Measure.compProd_apply (indicator_modulus_measurable u hu Q hQ Z hmZ _ _)]
  calc
    _ ≤ ∫⁻ _e, ENNReal.ofReal (60/(2:ℝ)^K) ∂ν := by
      apply lintegral_mono
      intro e
      exact projected_indicator_modulus (u e) (Q e) (hidem e) (hsymm e)
        (fun i ω ↦ Z i (e,ω)) (hi e) (hZ e) K
    _ = _ := by simp

/-- The deterministic-metric comparison bound for the real-indexed
indicator process. The event on the left is measured by outer probability;
no joint measurability of the deterministic comparison metric is required. -/
theorem projected_comparison_metric_bound
    {ν : Measure E} [IsProbabilityMeasure ν]
    (κ : Kernel E Ω) [IsMarkovKernel κ]
    {n : ℕ} (u : E → Fin n → ℝ) (hu : ∀ i, Measurable (fun e ↦ u e i))
    (Q : E → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hQ : Measurable Q)
    (hidem : ∀ e x, Q e (Q e x) = Q e x)
    (hsymm : ∀ e x y, inner ℝ (Q e x) y = inner ℝ x (Q e y))
    (Z : Fin n → E × Ω → ℝ) (hmZ : ∀ i, Measurable (Z i))
    (hi : ∀ e, iIndepFun (fun i ω ↦ Z i (e,ω)) (κ e))
    (hZ : ∀ e i, HasLaw (fun ω ↦ Z i (e,ω)) (gaussianReal 0 1) (κ e))
    (d : ℝ → ℝ → ℝ) (hd0 : ∀ s t, 0 ≤ d s t)
    (ζ : E → ℝ) (hmζ : Measurable ζ)
    (hcmp : ∀ e s t,
      (dist (projectedCoefficient (u e) (Q e) s) (projectedCoefficient (u e) (Q e) t))^2 ≤
        (d s t)^2+ζ e) (K : ℕ) :
    (ν ⊗ₘ κ) {p : E × Ω | ∃ s t : ℝ, d s t ≤ (1/(2:ℝ)^K)/2 ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K <
        |linearProcess (projectedCoefficient (u p.1) (Q p.1)) Z s p-
          linearProcess (projectedCoefficient (u p.1) (Q p.1)) Z t p|} ≤
      ν {e | ((1/(2:ℝ)^K)/2)^2 < ζ e}+ENNReal.ofReal (60/(2:ℝ)^K) := by
  exact ConditionalModulus.outer_comparison_transfer κ
    (fun e s t ↦ dist (projectedCoefficient (u e) (Q e) s) (projectedCoefficient (u e) (Q e) t))
    (fun t p ↦ linearProcess (projectedCoefficient (u p.1) (Q p.1)) Z t p)
    d hd0 ζ hmζ hcmp (by positivity)
    (conditional_projected_indicator_modulus κ u hu Q hQ hidem hsymm Z hmZ hi hZ K)

/-- The global oracle equicontinuity conclusion on the whole real index
set, derived for projected indicator arrays with random orderings. Sample
sizes may grow arbitrarily. The covariance error is the O3 input; the
outer-probability modulus conclusion is proved, not postulated. -/
theorem projected_indicator_array_equicontinuity
    (N : ℕ → ℕ) (νn : ℕ → Measure E) [∀ n, IsProbabilityMeasure (νn n)]
    (κn : ℕ → Kernel E Ω) [∀ n, IsMarkovKernel (κn n)]
    (u : ∀ n, E → Fin (N n) → ℝ) (hu : ∀ n i, Measurable (fun e ↦ u n e i))
    (Q : ∀ n, E → EuclideanSpace ℝ (Fin (N n)) →L[ℝ] EuclideanSpace ℝ (Fin (N n)))
    (hQ : ∀ n, Measurable (Q n))
    (hidem : ∀ n e x, Q n e (Q n e x) = Q n e x)
    (hsymm : ∀ n e x y, inner ℝ (Q n e x) y = inner ℝ x (Q n e y))
    (Z : ∀ n, Fin (N n) → E × Ω → ℝ) (hmZ : ∀ n i, Measurable (Z n i))
    (hi : ∀ n e, iIndepFun (fun i ω ↦ Z n i (e,ω)) (κn n e))
    (hZ : ∀ n e i, HasLaw (fun ω ↦ Z n i (e,ω)) (gaussianReal 0 1) (κn n e))
    (d : ℝ → ℝ → ℝ) (hd0 : ∀ s t, 0 ≤ d s t)
    (ζ : ℕ → E → ℝ) (hmζ : ∀ n, Measurable (ζ n))
    (hcmp : ∀ n e s t,
      (dist (projectedCoefficient (u n e) (Q n e) s)
        (projectedCoefficient (u n e) (Q n e) t))^2 ≤ (d s t)^2+ζ n e)
    (hζ : ∀ r : ℝ, 0 < r →
      Tendsto (fun n ↦ νn n {e | r < ζ n e}) atTop (𝓝 0))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      (νn n ⊗ₘ κn n) {p : E × Ω | ∃ s t : ℝ, d s t ≤ δ ∧
        ε < |linearProcess (projectedCoefficient (u n p.1) (Q n p.1)) (Z n) s p-
          linearProcess (projectedCoefficient (u n p.1) (Q n p.1)) (Z n) t p|} <
        ENNReal.ofReal η := by
  have hηhalf : 0 < η/2 := by positivity
  obtain ⟨K,hb,hp⟩ := GaussianChaining.exists_modulus_scale hε hηhalf
  rw [GaussianChaining.modulus_budget_eq] at hb
  rw [GaussianChaining.modulus_failure_eq] at hp
  let δ := (1/(2:ℝ)^K)/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,?_⟩
  have htail := (hζ (δ^2) (sq_pos_of_pos hδ)).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hηhalf))
  filter_upwards [htail] with n hn
  have hbound := projected_comparison_metric_bound (ν := νn n) (κn n)
    (u n) (hu n) (Q n) (hQ n) (hidem n) (hsymm n) (Z n) (hmZ n) (hi n) (hZ n)
    d hd0 (ζ n) (hmζ n) (hcmp n) K
  have hsub : {p : E × Ω | ∃ s t : ℝ, d s t ≤ δ ∧
      ε < |linearProcess (projectedCoefficient (u n p.1) (Q n p.1)) (Z n) s p-
        linearProcess (projectedCoefficient (u n p.1) (Q n p.1)) (Z n) t p|} ⊆
      {p : E × Ω | ∃ s t : ℝ, d s t ≤ δ ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K <
        |linearProcess (projectedCoefficient (u n p.1) (Q n p.1)) (Z n) s p-
          linearProcess (projectedCoefficient (u n p.1) (Q n p.1)) (Z n) t p|} := by
    rintro p ⟨s,t,hst,hval⟩
    exact ⟨s,t,hst,hb.trans hval⟩
  calc
    _ ≤ νn n {e | δ^2 < ζ n e}+ENNReal.ofReal (60/(2:ℝ)^K) :=
      (measure_mono hsub).trans hbound
    _ < ENNReal.ofReal (η/2)+ENNReal.ofReal (η/2) := ENNReal.add_lt_add hn hp
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add hηhalf.le hηhalf.le]
      congr 1
      ring

end ConditionalIndicators
end ResidualProcesses
