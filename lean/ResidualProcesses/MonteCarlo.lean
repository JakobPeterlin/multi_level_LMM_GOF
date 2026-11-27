import ResidualProcesses.PValues
import ResidualProcesses.Consistency
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! Monte Carlo p-values (Proposition `prop:pvalues`, part (iii)).
With `B` independent secondary draws the Monte Carlo p-value is
`(1 + #{b : T ≤ S ξ_b})/(B+1)`. Conditionally on the data the number of
draws reaching the statistic is binomial with success probability the
conditional p-value `p`, so the conditional rejection probability at level
`α` is the binomial distribution function `g_k(p) = P(Bin(B,p) < k)` with
`k = ⌊α(B+1)⌋`. Since `∫_0^1 g_k = k/(B+1)` and `p` is asymptotically
uniform, the rejection probability converges to `⌊α(B+1)⌋/(B+1)`. -/

open MeasureTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace ResidualProcesses
namespace MonteCarlo

open OuterExpectation OuterWeakConvergence PValues Consistency

/-! ### The binomial law of the number of hits -/

section Binomial

variable {Ξ : Type*} {B : ℕ}

/-- The event that the draws hitting `A` are exactly those indexed by `J`
is a cylinder set. -/
theorem hitSet_eq_pi (A : Set Ξ) [DecidablePred (· ∈ A)] (J : Finset (Fin B)) :
    {ξs : Fin B → Ξ | univ.filter (fun b ↦ ξs b ∈ A) = J} =
      Set.univ.pi (fun b ↦ if b ∈ J then A else Aᶜ) := by
  ext ξs
  simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Finset.ext_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine forall_congr' fun b ↦ ?_
  split_ifs with hb
  · simp [hb]
  · simp [hb]

theorem measurableSet_ite_compl [MeasurableSpace Ξ] {A : Set Ξ} (hA : MeasurableSet A) (J : Finset (Fin B))
    (b : Fin B) : MeasurableSet (if b ∈ J then A else Aᶜ) := by
  split_ifs
  · exact hA
  · exact hA.compl

/-- The product measure of a cylinder set with `A` on `J` and `Aᶜ` off `J`. -/
theorem pi_cylinder_measure [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν] (A : Set Ξ)
    (J : Finset (Fin B)) :
    Measure.pi (fun _ : Fin B ↦ ν) (Set.univ.pi (fun b ↦ if b ∈ J then A else Aᶜ)) =
      ν A ^ J.card * ν Aᶜ ^ (B - J.card) := by
  rw [Measure.pi_pi]
  simp_rw [apply_ite ν]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]

/-- The event of exactly `j` hits is the disjoint union over the `j`-subsets `J`
of the cylinder events. -/
theorem countSet_eq_biUnion (A : Set Ξ) [DecidablePred (· ∈ A)] (j : ℕ) :
    {ξs : Fin B → Ξ | (univ.filter (fun b ↦ ξs b ∈ A)).card = j} =
      ⋃ J ∈ powersetCard j (univ : Finset (Fin B)),
        {ξs : Fin B → Ξ | univ.filter (fun b ↦ ξs b ∈ A) = J} := by
  ext ξs
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ,
    true_and, exists_prop, exists_eq_right']

theorem hitSet_pairwiseDisjoint (A : Set Ξ) [DecidablePred (· ∈ A)] (s : Finset (Finset (Fin B))) :
    Set.PairwiseDisjoint (↑s) (fun J ↦
      {ξs : Fin B → Ξ | univ.filter (fun b ↦ ξs b ∈ A) = J}) := by
  intro J _ J' _ hJJ'
  rw [Function.onFun, Set.disjoint_left]
  intro ξs h1 h2
  simp only [Set.mem_ofPred_eq] at h1 h2
  exact hJJ' (h1.symm.trans h2)

theorem measurableSet_hitSet [MeasurableSpace Ξ] {A : Set Ξ} [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (J : Finset (Fin B)) :
    MeasurableSet {ξs : Fin B → Ξ | univ.filter (fun b ↦ ξs b ∈ A) = J} := by
  rw [hitSet_eq_pi]
  exact MeasurableSet.univ_pi (measurableSet_ite_compl hA J)

theorem measurableSet_countSet [MeasurableSpace Ξ] {A : Set Ξ} [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (j : ℕ) :
    MeasurableSet {ξs : Fin B → Ξ | (univ.filter (fun b ↦ ξs b ∈ A)).card = j} := by
  rw [countSet_eq_biUnion]
  exact Finset.measurableSet_biUnion _ (fun J _ ↦ measurableSet_hitSet hA J)

theorem measure_compl_eq_ofReal [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν] {A : Set Ξ}
    (hA : MeasurableSet A) : ν Aᶜ = ENNReal.ofReal (1 - ν.real A) := by
  have hu : ν.real Set.univ = 1 := by simp
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν Aᶜ), ← measureReal_def, measureReal_compl hA, hu]

/-- **Proposition `prop:pvalues`**, part (iii), Monte Carlo, binomial law:
under the product of `B` copies of `ν`, the number of draws falling in a
measurable set `A` with `p = ν(A)` is binomial `Bin(B, p)`. -/
theorem binomial_count_law [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν] {A : Set Ξ}
    [DecidablePred (· ∈ A)] (hA : MeasurableSet A) (B j : ℕ) :
    Measure.pi (fun _ : Fin B ↦ ν) {ξs | (univ.filter (fun b ↦ ξs b ∈ A)).card = j} =
      ENNReal.ofReal ((B.choose j : ℝ) * ν.real A ^ j * (1 - ν.real A) ^ (B - j)) := by
  have hp0 : 0 ≤ ν.real A := measureReal_nonneg
  have hp1 : ν.real A ≤ 1 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  rw [countSet_eq_biUnion,
    measure_biUnion_finset (hitSet_pairwiseDisjoint A _) (fun J _ ↦ measurableSet_hitSet hA J)]
  have hterm : ∀ J ∈ powersetCard j (univ : Finset (Fin B)),
      Measure.pi (fun _ : Fin B ↦ ν) {ξs : Fin B → Ξ | univ.filter (fun b ↦ ξs b ∈ A) = J} =
        ENNReal.ofReal (ν.real A ^ j * (1 - ν.real A) ^ (B - j)) := by
    intro J hJ
    rw [Finset.mem_powersetCard] at hJ
    rw [hitSet_eq_pi, pi_cylinder_measure, hJ.2, measure_compl_eq_ofReal ν hA,
      ← ENNReal.ofReal_toReal (measure_ne_top ν A), ← measureReal_def,
      ENNReal.ofReal_mul (pow_nonneg hp0 _), ENNReal.ofReal_pow hp0,
      ENNReal.ofReal_pow (by linarith)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]

/-- The binomial law, in real form. -/
theorem binomial_count_law_real [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν] {A : Set Ξ}
    [DecidablePred (· ∈ A)] (hA : MeasurableSet A) (B j : ℕ) :
    (Measure.pi (fun _ : Fin B ↦ ν)).real {ξs | (univ.filter (fun b ↦ ξs b ∈ A)).card = j} =
      (B.choose j : ℝ) * ν.real A ^ j * (1 - ν.real A) ^ (B - j) := by
  have hp0 : 0 ≤ ν.real A := measureReal_nonneg
  have hp1 : ν.real A ≤ 1 := by
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  rw [measureReal_def, binomial_count_law ν hA B j, ENNReal.toReal_ofReal]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
    (pow_nonneg (by linarith) _)

/-- The binomial distribution function `P(Bin(B,u) < k)`. -/
noncomputable def binomCDF (B k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ range k, (B.choose j : ℝ) * u ^ j * (1 - u) ^ (B - j)

theorem countSet_lt_eq_biUnion (A : Set Ξ) [DecidablePred (· ∈ A)] (k : ℕ) :
    {ξs : Fin B → Ξ | (univ.filter (fun b ↦ ξs b ∈ A)).card < k} =
      ⋃ j ∈ range k, {ξs : Fin B → Ξ | (univ.filter (fun b ↦ ξs b ∈ A)).card = j} := by
  ext ξs
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop, exists_eq_right']

/-- **Proposition `prop:pvalues`**, part (iii), Monte Carlo, binomial
distribution function: the probability of fewer than `k` hits is
`binomCDF B k (ν A)`. -/
theorem binomial_cdf_law [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν] {A : Set Ξ}
    [DecidablePred (· ∈ A)] (hA : MeasurableSet A) (B k : ℕ) :
    (Measure.pi (fun _ : Fin B ↦ ν)).real {ξs | (univ.filter (fun b ↦ ξs b ∈ A)).card < k} =
      binomCDF B k (ν.real A) := by
  rw [countSet_lt_eq_biUnion, measureReal_biUnion_finset]
  · unfold binomCDF
    exact Finset.sum_congr rfl (fun j _ ↦ binomial_count_law_real ν hA B j)
  · intro j _ j' _ hjj'
    rw [Function.onFun, Set.disjoint_left]
    intro ξs h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    exact hjj' (h1.symm.trans h2)
  · exact fun j _ ↦ measurableSet_countSet hA j

end Binomial

/-! ### The Beta integral and the mean of the binomial distribution function -/

/-- `∫_0^1 u^j (1-u)^m du = j! m!/(j+m+1)!`, from Mathlib's Beta function. -/
theorem integral_pow_mul_one_sub_pow (j m : ℕ) :
    ∫ u in (0:ℝ)..1, u ^ j * (1 - u) ^ m =
      (j.factorial : ℝ) * m.factorial / (j + m + 1).factorial := by
  have hs : 0 < Complex.re ((j:ℂ) + 1) := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
    positivity
  have ht : 0 < Complex.re ((m:ℂ) + 1) := by
    simp only [Complex.add_re, Complex.natCast_re, Complex.one_re]
    positivity
  have hβ := Complex.Gamma_mul_Gamma_eq_betaIntegral hs ht
  rw [Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    show (j:ℂ) + 1 + ((m:ℂ) + 1) = ((j + m + 1 : ℕ) : ℂ) + 1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial] at hβ
  have hβ' : Complex.betaIntegral ((j:ℂ) + 1) ((m:ℂ) + 1) =
      ((∫ u in (0:ℝ)..1, u ^ j * (1 - u) ^ m : ℝ) : ℂ) := by
    unfold Complex.betaIntegral
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [add_sub_cancel_right, Complex.cpow_natCast]
    push_cast
    ring
  rw [hβ'] at hβ
  have hfac : ((j + m + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have : ((∫ u in (0:ℝ)..1, u ^ j * (1 - u) ^ m : ℝ) : ℂ) =
      (((j.factorial : ℝ) * m.factorial / (j + m + 1).factorial : ℝ) : ℂ) := by
    push_cast
    rw [eq_div_iff hfac]
    linear_combination -hβ
  exact_mod_cast this

/-- Each Bernstein term integrates to `1/(B+1)`. -/
theorem choose_mul_integral (B j : ℕ) (hj : j ≤ B) :
    (B.choose j : ℝ) * ∫ u in (0:ℝ)..1, u ^ j * (1 - u) ^ (B - j) = 1 / ((B:ℝ) + 1) := by
  rw [integral_pow_mul_one_sub_pow, Nat.add_sub_cancel' hj]
  have h1 : ((B.choose j * j.factorial * (B - j).factorial : ℕ) : ℝ) = (B.factorial : ℝ) := by
    rw [Nat.choose_mul_factorial_mul_factorial hj]
  push_cast at h1
  rw [Nat.factorial_succ]
  push_cast
  have hB : (0:ℝ) < B + 1 := by positivity
  have hf : (0:ℝ) < B.factorial := by exact_mod_cast Nat.factorial_pos B
  field_simp
  linear_combination h1

/-- **Proposition `prop:pvalues`**, part (iii), Monte Carlo, Beta integral:
the binomial distribution function `P(Bin(B,u) < k)` has mean `k/(B+1)`
over a uniform `u`, for `k ≤ B+1`. -/
theorem binomial_cdf_integral (B k : ℕ) (hk : k ≤ B + 1) :
    ∫ u in (0:ℝ)..1, binomCDF B k u = (k:ℝ) / ((B:ℝ) + 1) := by
  unfold binomCDF
  rw [intervalIntegral.integral_finsetSum (fun j _ ↦ (by fun_prop : Continuous
    (fun u : ℝ ↦ (B.choose j : ℝ) * u ^ j * (1 - u) ^ (B - j))).intervalIntegrable _ _)]
  have hterm : ∀ j ∈ range k,
      ∫ u in (0:ℝ)..1, (B.choose j : ℝ) * u ^ j * (1 - u) ^ (B - j) = 1 / ((B:ℝ) + 1) := by
    intro j hj
    rw [Finset.mem_range] at hj
    simp_rw [mul_assoc]
    rw [intervalIntegral.integral_const_mul]
    exact choose_mul_integral B j (by omega)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-! ### Elementary properties of the binomial distribution function -/

theorem binomCDF_continuous (B k : ℕ) : Continuous (binomCDF B k) := by
  unfold binomCDF
  fun_prop

theorem binomCDF_nonneg (B k : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) : 0 ≤ binomCDF B k u := by
  unfold binomCDF
  refine Finset.sum_nonneg (fun j _ ↦ ?_)
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu.1 _))
    (pow_nonneg (by linarith [hu.2]) _)

theorem binomCDF_le_one (B k : ℕ) (hk : k ≤ B + 1) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    binomCDF B k u ≤ 1 := by
  unfold binomCDF
  calc ∑ j ∈ range k, (B.choose j : ℝ) * u ^ j * (1 - u) ^ (B - j)
      ≤ ∑ j ∈ range (B + 1), (B.choose j : ℝ) * u ^ j * (1 - u) ^ (B - j) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
          (fun j _ _ ↦ ?_)
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu.1 _))
          (pow_nonneg (by linarith [hu.2]) _)
    _ = (u + (1 - u)) ^ B := by
        rw [add_pow]
        refine Finset.sum_congr rfl (fun j _ ↦ ?_)
        ring
    _ = 1 := by simp

/-- Clamping to `[0,1]`. -/
noncomputable def clamp (u : ℝ) : ℝ := max 0 (min 1 u)

theorem clamp_mem (u : ℝ) : clamp u ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clamp_of_mem {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) : clamp u = u := by
  unfold clamp
  rw [min_eq_right hu.2, max_eq_right hu.1]

theorem clamp_lipschitz : LipschitzWith 1 clamp :=
  (LipschitzWith.id.const_min 1).const_max 0

theorem abs_clamp_sub_clamp_le (x y : ℝ) : |clamp x - clamp y| ≤ |x - y| := by
  have := clamp_lipschitz.dist_le_mul x y
  rwa [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at this

theorem clamp_continuous : Continuous clamp := clamp_lipschitz.continuous

/-- Uniform continuity of the clamped binomial distribution function. -/
theorem binomCDF_clamp_uniform (B k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ x y : ℝ, |x - y| ≤ ε →
      |binomCDF B k (clamp x) - binomCDF B k (clamp y)| ≤ δ := by
  obtain ⟨ε, hε, hεu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      ((binomCDF_continuous B k).continuousOn (s := Set.Icc (0:ℝ) 1))) δ hδ
  refine ⟨ε / 2, by positivity, fun x y hxy ↦ ?_⟩
  have := hεu (clamp x) (clamp_mem x) (clamp y) (clamp_mem y) (by
    rw [Real.dist_eq]
    linarith [abs_clamp_sub_clamp_le x y])
  rw [Real.dist_eq] at this
  exact this.le

/-! ### The conditional rejection probability -/

/-- The Monte Carlo p-value is at most `α` iff fewer than `⌊α(B+1)⌋` draws
reach the statistic. -/
theorem mcPValue_le_iff {Ξ : Type*} (B : ℕ) (T : ℝ) (S : Ξ → ℝ) (ξs : Fin B → Ξ) (α : ℝ) :
    mcPValue B T S ξs ≤ α ↔
      (univ.filter (fun b ↦ ξs b ∈ {ξ | T ≤ S ξ})).card < Nat.floor (α * ((B:ℝ) + 1)) := by
  classical
  unfold mcPValue
  simp only [Set.mem_ofPred_eq]
  have hB : (0:ℝ) < (B:ℝ) + 1 := by positivity
  rw [div_le_iff₀ hB, Nat.lt_iff_add_one_le]
  by_cases hα : 0 ≤ α * ((B:ℝ) + 1)
  · rw [Nat.le_floor_iff hα]
    push_cast
    constructor <;> intro h <;> linarith
  · rw [not_le] at hα
    rw [Nat.floor_of_nonpos hα.le]
    constructor
    · intro h
      exfalso
      have : (0:ℝ) ≤ ((univ.filter (fun b ↦ T ≤ S (ξs b))).card : ℝ) := Nat.cast_nonneg _
      linarith
    · intro h
      omega

/-- **Proposition `prop:pvalues`**, part (iii), Monte Carlo, deterministic
form: the conditional probability that the Monte Carlo p-value is at most
`α` is the binomial distribution function `P(Bin(B,p) < ⌊α(B+1)⌋)` evaluated
at the conditional p-value `p = ν{T ≤ S}`. -/
theorem mc_rejection_probability_of_measurable {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (B : ℕ) (T : ℝ) (S : Ξ → ℝ) (hS : Measurable S)
    (α : ℝ) :
    (Measure.pi (fun _ : Fin B ↦ ν)).real {ξs | mcPValue B T S ξs ≤ α} =
      binomCDF B (Nat.floor (α * ((B:ℝ) + 1))) (ν.real {ξ | T ≤ S ξ}) := by
  classical
  have hA : MeasurableSet {ξ | T ≤ S ξ} := measurableSet_le measurable_const hS
  simp_rw [mcPValue_le_iff]
  exact binomial_cdf_law ν hA B _

/-- **Proposition `prop:pvalues`**, part (iii), Monte Carlo, conditional
rejection probability: along the sequence, with `k = ⌊α(B+1)⌋`, the
conditional probability of `p̂ ≤ α` is `g_k(p_m(ω))`, where `p_m` is the
conditional p-value and `g_k(u) = P(Bin(B,u) < k)`. -/
theorem mc_rejection_probability {Ω : Type*} [MeasurableSpace Ω]
    {Ξ : ℕ → Type*} [∀ m, MeasurableSpace (Ξ m)]
    (ν : (m : ℕ) → Measure (Ξ m)) [∀ m, IsProbabilityMeasure (ν m)]
    (Sm : (m : ℕ) → Ω → Ξ m → ℝ) (hSm : ∀ m ω, Measurable (Sm m ω)) (Tm : ℕ → Ω → ℝ)
    (B : ℕ) (α : ℝ) (m : ℕ) (ω : Ω) :
    (Measure.pi (fun _ : Fin B ↦ ν m)).real {ξs | mcPValue B (Tm m ω) (Sm m ω) ξs ≤ α} =
      binomCDF B (Nat.floor (α * ((B:ℝ) + 1)))
        ((ν m).real {ξ | Tm m ω ≤ Sm m ω ξ}) :=
  mc_rejection_probability_of_measurable (ν m) B (Tm m ω) (Sm m ω) (hSm m ω) α

/-! ### The uniform law of the oracle p-value -/

theorem cdfReal_mem_Icc (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (x : ℝ) :
    cdfReal ρ x ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨measureReal_nonneg, ?_⟩
  unfold cdfReal
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- The oracle p-value `1 - Φ(x)` has the uniform law on `[0,1]` under `ρ`. -/
theorem map_tail_eq_uniform (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hc : Continuous (cdfReal ρ)) :
    ρ.map (fun x ↦ 1 - cdfReal ρ x) = volume.restrict (Set.Icc (0:ℝ) 1) := by
  have hφ : Measurable (fun x ↦ 1 - cdfReal ρ x) := (continuous_const.sub hc).measurable
  refine Measure.ext_of_Iic _ _ (fun a ↦ ?_)
  rw [Measure.map_apply hφ measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge a 0 with ha | ha
  · have h1 : (fun x ↦ 1 - cdfReal ρ x) ⁻¹' Set.Iic a = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      linarith [(cdfReal_mem_Icc ρ x).2]
    have h2 : Set.Iic a ∩ Set.Icc (0:ℝ) 1 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false, iff_false,
        not_and, not_le]
      intro hx hx0
      linarith
    rw [h1, h2]
    simp
  rcases le_or_gt a 1 with ha1 | ha1
  · have h1 := (tail_probability_transform ρ hc ⟨ha, ha1⟩).1
    have h2 : Set.Iic a ∩ Set.Icc (0:ℝ) 1 = Set.Icc 0 a := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨h, h0, _⟩
        exact ⟨h0, h⟩
      · rintro ⟨h0, h⟩
        exact ⟨h, h0, h.trans ha1⟩
    rw [h2, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_toReal (measure_ne_top ρ _),
      ← measureReal_def]
    congr 1
  · have h1 : (fun x ↦ 1 - cdfReal ρ x) ⁻¹' Set.Iic a = Set.univ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
      linarith [(cdfReal_mem_Icc ρ x).1]
    have h2 : Set.Iic a ∩ Set.Icc (0:ℝ) 1 = Set.Icc 0 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨_, h⟩
        exact h
      · rintro ⟨h0, h⟩
        exact ⟨h.trans ha1.le, h0, h⟩
    rw [h1, h2, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, measure_univ]

/-- Integrals of continuous functions of the oracle p-value against `ρ` are
integrals over `[0,1]`. -/
theorem integral_tail_eq (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hc : Continuous (cdfReal ρ)) (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ x, g (1 - cdfReal ρ x) ∂ρ = ∫ u in (0:ℝ)..1, g u := by
  have hφ : Measurable (fun x ↦ 1 - cdfReal ρ x) := (continuous_const.sub hc).measurable
  rw [← integral_map hφ.aemeasurable hg.measurable.aestronglyMeasurable, map_tail_eq_uniform ρ hc,
    intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-! ### The limit of the Monte Carlo rejection probability -/

theorem floor_le_succ {α : ℝ} (hα : α < 1) (B : ℕ) : Nat.floor (α * ((B:ℝ) + 1)) ≤ B + 1 := by
  apply Nat.floor_le_of_le
  push_cast
  have hB : (0:ℝ) < (B:ℝ) + 1 := by positivity
  nlinarith

/-- **Proposition `prop:pvalues`**, part (iii), Monte Carlo, the limit: if the
primary statistic has the outer weak limit `ρ` with continuous distribution
function and the conditional p-value `p_m` (with values in `[0,1]`) is
asymptotically equal in probability to the oracle tail probability
`1 - Φ(T_m)`, then for `k = ⌊α(B+1)⌋` the outer expectation of the
conditional rejection probability `g_k(p_m)` converges to `k/(B+1)`. -/
theorem mc_pvalue_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Tm pm : ℕ → Ω → ℝ) (hpm : ∀ m ω, pm m ω ∈ Set.Icc (0:ℝ) 1)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hc : Continuous (cdfReal ρ))
    (hT : ∀ h : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun m ↦ boundedUpperMean P (Tm m) h) atTop (𝓝 (∫ x, h x ∂ρ)))
    (hp : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ P {ω | ε < |pm m ω - (1 - cdfReal ρ (Tm m ω))|}) atTop (𝓝 0))
    {α : ℝ} (hα : α ∈ Set.Ioo (0:ℝ) 1) (B : ℕ) :
    Tendsto (fun m ↦ upperMean P (fun ω ↦ binomCDF B (Nat.floor (α * ((B:ℝ) + 1))) (pm m ω)))
      atTop (𝓝 ((Nat.floor (α * ((B:ℝ) + 1)) : ℝ) / ((B:ℝ) + 1))) := by
  set k := Nat.floor (α * ((B:ℝ) + 1)) with hk
  have hkB : k ≤ B + 1 := floor_le_succ hα.2 B
  -- the clamped binomial distribution function
  set G : ℝ → ℝ := fun u ↦ binomCDF B k (clamp u) with hG
  have hG0 : ∀ u, 0 ≤ G u := fun u ↦ binomCDF_nonneg B k (clamp_mem u)
  have hG1 : ∀ u, G u ≤ 1 := fun u ↦ binomCDF_le_one B k hkB (clamp_mem u)
  have hGc : Continuous G := (binomCDF_continuous B k).comp clamp_continuous
  -- the test function of the statistic
  let h : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ G (1 - cdfReal ρ x))
      (hGc.comp (continuous_const.sub hc)) 1 (fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG0 _)]
        exact hG1 _)
  have h_apply : ∀ x, h x = G (1 - cdfReal ρ x) := fun x ↦ rfl
  have hlim := upper_mean_test_tendsto P Tm ρ hT h (fun x ↦ hG0 _)
  have hint : ∫ x, h x ∂ρ = (k:ℝ) / ((B:ℝ) + 1) := by
    simp_rw [h_apply]
    rw [integral_tail_eq ρ hc G hGc, ← binomial_cdf_integral B k hkB]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    simp only [hG, clamp_of_mem hu]
  rw [hint] at hlim
  have heq : ∀ m, (fun ω ↦ binomCDF B k (pm m ω)) = fun ω ↦ G (pm m ω) := by
    intro m
    funext ω
    simp only [hG, clamp_of_mem (hpm m ω)]
  -- the metric argument
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨ε, hε, hGε⟩ := binomCDF_clamp_uniform B k (δ := η / 3) (by positivity)
  have hB : Tendsto (fun m ↦ P.real {ω | ε < |pm m ω - (1 - cdfReal ρ (Tm m ω))|}) atTop
      (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hp ε hε)
    simpa [measureReal_def, Function.comp_def] using h
  filter_upwards [Metric.tendsto_nhds.mp hlim (η / 3) (by positivity),
    Metric.tendsto_nhds.mp hB (η / 3) (by positivity)] with m hm1 hm2
  have hI := upper_mean_abs_sub_le P (fun ω ↦ G (pm m ω)) (fun ω ↦ h (Tm m ω))
    (fun ω ↦ hG0 _) (fun ω ↦ hG1 _) (fun ω ↦ hG0 _) (fun ω ↦ hG1 _)
    (ε := η / 3) (by positivity) {ω | ε < |pm m ω - (1 - cdfReal ρ (Tm m ω))|}
    (fun ω hω ↦ by
      rw [Set.mem_ofPred_eq, not_lt] at hω
      rw [h_apply]
      exact hGε _ _ hω)
  rw [heq m, Real.dist_eq]
  rw [Real.dist_eq] at hm1
  rw [Real.dist_eq, sub_zero] at hm2
  have hm2' := (abs_lt.mp hm2).2
  calc |upperMean P (fun ω ↦ G (pm m ω)) - (k:ℝ) / ((B:ℝ) + 1)|
      ≤ |upperMean P (fun ω ↦ G (pm m ω)) - upperMean P (fun ω ↦ h (Tm m ω))| +
        |upperMean P (fun ω ↦ h (Tm m ω)) - (k:ℝ) / ((B:ℝ) + 1)| := abs_sub_le _ _ _
    _ < η := by linarith

/-- **Proposition `prop:pvalues`**, part (iii), Monte Carlo: under the null
hypothesis (primary statistic with outer weak limit `ρ` with continuous
distribution function, conditional p-value asymptotically equal in
probability to the oracle tail probability), the outer expectation of the
conditional probability that the Monte Carlo p-value with `B` draws is at
most `α` converges to `⌊α(B+1)⌋/(B+1)`. -/
theorem mc_rejection_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Ξ : ℕ → Type*} [∀ m, MeasurableSpace (Ξ m)]
    (ν : (m : ℕ) → Measure (Ξ m)) [∀ m, IsProbabilityMeasure (ν m)]
    (Sm : (m : ℕ) → Ω → Ξ m → ℝ) (hSm : ∀ m ω, Measurable (Sm m ω)) (Tm : ℕ → Ω → ℝ)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hc : Continuous (cdfReal ρ))
    (hT : ∀ h : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun m ↦ boundedUpperMean P (Tm m) h) atTop (𝓝 (∫ x, h x ∂ρ)))
    (hp : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m ↦ P {ω | ε < |(ν m).real {ξ | Tm m ω ≤ Sm m ω ξ} -
        (1 - cdfReal ρ (Tm m ω))|}) atTop (𝓝 0))
    {α : ℝ} (hα : α ∈ Set.Ioo (0:ℝ) 1) (B : ℕ) :
    Tendsto (fun m ↦ upperMean P (fun ω ↦
        (Measure.pi (fun _ : Fin B ↦ ν m)).real {ξs | mcPValue B (Tm m ω) (Sm m ω) ξs ≤ α}))
      atTop (𝓝 ((Nat.floor (α * ((B:ℝ) + 1)) : ℝ) / ((B:ℝ) + 1))) := by
  simp_rw [mc_rejection_probability ν Sm hSm Tm B α]
  refine mc_pvalue_limit P Tm (fun m ω ↦ (ν m).real {ξ | Tm m ω ≤ Sm m ω ξ}) (fun m ω ↦ ?_)
    ρ hc hT hp hα B
  refine ⟨measureReal_nonneg, ?_⟩
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

end MonteCarlo
end ResidualProcesses
