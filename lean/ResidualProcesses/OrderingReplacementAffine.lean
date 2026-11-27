import ResidualProcesses.OrderingReplacementSmooth
import ResidualProcesses.OrderingReplacementIndicator
import ResidualProcesses.WeightedSupremum
import ResidualProcesses.TextFacts
import ResidualProcesses.HalfspacePatterns
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! **Ordering replacement, indicator weights, affine perturbations** (Theorem
"Ordering replacement, indicator weights, affine perturbations"). The marks are
`Γ ξ` with `ξ ~ N(0, I_n)` and `Γ` a contraction; the fitted ordering is
`ŷ = y + W ζ` with a data-dependent perturbation matrix `W` (independent of the
marks together with `y`) and a root-`n` coefficient `ζ` that may depend on
everything; `n^{-κ} max |W_{ij}| = O_p(1)` for some `0 ≤ κ < 1/2`, and the
band condition (D_{1/2−κ}) holds for the oracle fitted values. The ordering
remainder `R(t) = n^{-1/2} ∑ᵢ (1{ŷᵢ ≤ t} − 1{yᵢ ≤ t}) ēᵢ`, `ē = Γ ξ − B_X d`,
vanishes uniformly in `t` in outer probability.

The proof follows the paper. The increment vector `δ(s, ζ)` is determined by
the indicator pattern pair of `(s, ζ)`, and the number of pattern pairs is at
most `(2n+1)^{card D + 2}` (the halfspace count of `HalfspacePatterns`). On
the band event every admissible increment vector has squared Euclidean length
at most `v_n = C' n^{κ−1/2}` after scaling by `n^{-1/2}`; a Gaussian union
bound over the finitely many pattern vectors at the logarithmic level
`x_n = √(2 v_n (card D + 3) log(2n+1))` gives the conditional tail `2/(2n+1)`,
which is transferred to the data space through the independence of `(y, W)`
and the marks. Measurability of the bad event comes from a rational reduction:
every pattern pair is realized by a rational threshold and a rational
direction. The deterministic part `B_X d` is handled by Cauchy–Schwarz. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped ENNReal

namespace ResidualProcesses
namespace OrderingReplacementAffine

open StochasticBounds RandomLMMKernels LMMGlobalOracle LMMIndicatorOracle
open OrderingReplacementSmooth OrderingReplacementIndicator HalfspacePatterns

/-! ### Indicator increments of an affinely perturbed ordering -/

section Increments

variable {n : ℕ} {D : Type*} [Fintype D]

/-- The perturbed ordering value `yᵢ + Wᵢ ⬝ ζ`. -/
def perturbed (y : Fin n → ℝ) (W : Fin n → D → ℝ) (i : Fin n) (ζ : D → ℝ) : ℝ :=
  y i + W i ⬝ᵥ ζ

theorem continuous_perturbed (y : Fin n → ℝ) (W : Fin n → D → ℝ) (i : Fin n) :
    Continuous (fun ζ : D → ℝ ↦ perturbed y W i ζ) := by
  unfold perturbed dotProduct
  exact continuous_const.add
    (continuous_finsetSum _ (fun j _ ↦ continuous_const.mul (continuous_apply j)))

/-- The indicator increment `1{yᵢ + Wᵢ ⬝ ζ ≤ s} − 1{yᵢ ≤ s}`. -/
noncomputable def incr (y : Fin n → ℝ) (W : Fin n → D → ℝ) (s : ℝ) (ζ : D → ℝ) (i : Fin n) :
    ℝ :=
  threshold (perturbed y W i ζ) s - threshold (y i) s

/-- The indicator pattern pair of the threshold `s` and the direction `ζ`. -/
noncomputable def patternOf (y : Fin n → ℝ) (W : Fin n → D → ℝ) (s : ℝ) (ζ : D → ℝ) :
    (Fin n → Bool) × (Fin n → Bool) :=
  (fun i ↦ decide (perturbed y W i ζ ≤ s), fun i ↦ decide (y i ≤ s))

theorem patternOf_mem (y : Fin n → ℝ) (W : Fin n → D → ℝ) (s : ℝ) (ζ : D → ℝ) :
    patternOf y W s ζ ∈ patternPairs y W :=
  ⟨(s, ζ), rfl⟩

/-- The increment vector determined by a pattern pair. -/
noncomputable def patternVec (b : (Fin n → Bool) × (Fin n → Bool)) : Fin n → ℝ :=
  fun i ↦ (if b.1 i then 1 else 0) - (if b.2 i then 1 else 0)

/-- The pattern pair determines the increment vector. -/
theorem incr_eq_patternVec (y : Fin n → ℝ) (W : Fin n → D → ℝ) (s : ℝ) (ζ : D → ℝ) :
    incr y W s ζ = patternVec (patternOf y W s ζ) := by
  funext i
  simp only [incr, patternVec, patternOf, threshold, decide_eq_true_eq]

theorem incr_abs_le_one (y : Fin n → ℝ) (W : Fin n → D → ℝ) (s : ℝ) (ζ : D → ℝ) (i : Fin n) :
    |incr y W s ζ i| ≤ 1 := by
  unfold incr threshold
  split_ifs <;> norm_num

/-- A nonzero increment confines `yᵢ` to the band of width `|Wᵢ ⬝ ζ|` around `s`. -/
theorem incr_band (y : Fin n → ℝ) (W : Fin n → D → ℝ) (s : ℝ) (ζ : D → ℝ) (i : Fin n)
    (h : incr y W s ζ i ≠ 0) : |y i - s| ≤ |W i ⬝ᵥ ζ| := by
  unfold incr perturbed threshold at h
  by_cases h1 : y i + W i ⬝ᵥ ζ ≤ s <;> by_cases h2 : y i ≤ s
  · simp [h1, h2] at h
  · rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]
    linarith
  · rw [abs_of_nonpos (by linarith), abs_of_pos (by linarith)]
    linarith
  · simp [h1, h2] at h

/-- Entrywise bound on the affine perturbation in the supremum norms. -/
theorem abs_dot_le (W : Fin n → D → ℝ) (ζ : D → ℝ) (i : Fin n) :
    |W i ⬝ᵥ ζ| ≤ Fintype.card D * (‖W‖ * ‖ζ‖) := by
  have hW (j : D) : |W i j| ≤ ‖W‖ := by
    have h1 := norm_le_pi_norm W i
    have h2 := norm_le_pi_norm (W i) j
    rw [Real.norm_eq_abs] at h2
    linarith
  have hζ (j : D) : |ζ j| ≤ ‖ζ‖ := by
    have := norm_le_pi_norm ζ j
    rwa [Real.norm_eq_abs] at this
  calc |W i ⬝ᵥ ζ| = |∑ j, W i j * ζ j| := rfl
    _ ≤ ∑ j, |W i j * ζ j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : D, ‖W‖ * ‖ζ‖ := by
        apply sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hW j) (hζ j) (abs_nonneg _) (norm_nonneg _)
    _ = Fintype.card D * (‖W‖ * ‖ζ‖) := by
        rw [sum_const, card_univ, nsmul_eq_mul]

/-- **Band ⇒ variance**: the squared Euclidean length of the scaled increment vector is at
most the relative size of the band of width `ρ` around `s`. -/
theorem sum_sq_incr_le (y : Fin n → ℝ) (W : Fin n → D → ℝ) (s : ℝ) (ζ : D → ℝ) (ρ : ℝ)
    (hρ : ∀ i, |W i ⬝ᵥ ζ| ≤ ρ) :
    ∑ i, ((Real.sqrt (n:ℝ))⁻¹ * incr y W s ζ i)^2 ≤
      ((Finset.univ.filter (fun i ↦ |y i - s| ≤ ρ)).card : ℝ) / (n:ℝ) := by
  have hsq : ∑ i, (incr y W s ζ i)^2 ≤
      ((Finset.univ.filter (fun i ↦ |y i - s| ≤ ρ)).card : ℝ) := by
    rw [← Finset.sum_boole]
    apply sum_le_sum
    intro i _
    by_cases hi : |y i - s| ≤ ρ
    · simp only [hi, ↓reduceIte]
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (incr_abs_le_one y W s ζ i)
    · have h0 : incr y W s ζ i = 0 := by
        by_contra hne
        exact hi ((incr_band y W s ζ i hne).trans (hρ i))
      simp [h0, hi]
  have hn : ((Real.sqrt (n:ℝ))⁻¹)^2 = ((n:ℝ))⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc ∑ i, ((Real.sqrt (n:ℝ))⁻¹ * incr y W s ζ i)^2
      = ((n:ℝ))⁻¹ * ∑ i, (incr y W s ζ i)^2 := by
        simp only [mul_pow, hn, mul_sum]
    _ ≤ ((n:ℝ))⁻¹ * ((Finset.univ.filter (fun i ↦ |y i - s| ≤ ρ)).card : ℝ) :=
        mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = _ := by rw [div_eq_inv_mul]

end Increments

/-! ### Rational reduction: every pattern pair has a rational witness -/

section Rational

variable {n : ℕ} {D : Type*} [Fintype D]

theorem le_iff_of_abs_sub_lt (a b s : ℝ) (hb : b ≠ s) (h : |a - b| < |b - s|) :
    (a ≤ s ↔ b ≤ s) := by
  rcases lt_or_gt_of_ne hb with hlt | hgt
  · rw [abs_of_neg (show b - s < 0 by linarith), abs_lt] at h
    exact iff_of_true (by linarith [h.2]) hlt.le
  · rw [abs_of_pos (show 0 < b - s by linarith), abs_lt] at h
    exact iff_of_false (not_le.mpr (by linarith [h.1])) (not_le.mpr hgt)

/-- **Rational reduction**: every pattern pair is realized by a rational threshold and a
rational direction. The threshold is moved slightly to the right so that no ordering value
is hit, and the strict inequalities persist on a neighbourhood of the direction. -/
theorem exists_rat_pattern (y : Fin n → ℝ) (W : Fin n → D → ℝ) (s : ℝ) (ζ : D → ℝ) :
    ∃ (s' : ℚ) (ζ' : D → ℚ),
      patternOf y W (s' : ℝ) (fun j ↦ (ζ' j : ℝ)) = patternOf y W s ζ := by
  classical
  /- The finitely many ordering values. -/
  obtain ⟨V, hV⟩ : ∃ V : Finset ℝ,
      V = (univ.image (fun i ↦ perturbed y W i ζ)) ∪ univ.image y := ⟨_, rfl⟩
  obtain ⟨V', hV'⟩ : ∃ V' : Finset ℝ, V' = insert (s + 1) (V.filter (fun w ↦ s < w)) :=
    ⟨_, rfl⟩
  have hV'ne : V'.Nonempty := by
    rw [hV']
    exact insert_nonempty _ _
  have hs₁ : s < V'.min' hV'ne := by
    rw [Finset.lt_min'_iff]
    intro w hw
    rw [hV', mem_insert, mem_filter] at hw
    rcases hw with h | h
    · rw [h]
      linarith
    · exact h.2
  obtain ⟨s', hs'1, hs'2⟩ := exists_rat_btwn hs₁
  have hkey : ∀ w ∈ V, (w ≤ s' ↔ w ≤ s) ∧ w ≠ s' := by
    intro w hw
    by_cases hws : w ≤ s
    · exact ⟨iff_of_true (by linarith) hws, by linarith⟩
    · have hws' : s < w := not_le.mp hws
      have hmem : w ∈ V' := by
        rw [hV']
        exact mem_insert_of_mem (mem_filter.mpr ⟨hw, hws'⟩)
      have hle : V'.min' hV'ne ≤ w := Finset.min'_le V' w hmem
      exact ⟨iff_of_false (not_le.mpr (by linarith)) hws, by linarith⟩
  have hgV (i : Fin n) : perturbed y W i ζ ∈ V := by
    rw [hV]
    exact mem_union_left _ (mem_image_of_mem _ (mem_univ i))
  have hyV (i : Fin n) : y i ∈ V := by
    rw [hV]
    exact mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  /- The open neighbourhood of `ζ` on which the strict inequalities persist. -/
  have hUo : IsOpen (⋂ i, {ζ'' : D → ℝ |
      |perturbed y W i ζ'' - perturbed y W i ζ| < |perturbed y W i ζ - s'|}) :=
    isOpen_iInter_of_finite (fun i ↦ isOpen_lt
      (continuous_abs.comp ((continuous_perturbed y W i).sub continuous_const)) continuous_const)
  have hζU : ζ ∈ ⋂ i, {ζ'' : D → ℝ |
      |perturbed y W i ζ'' - perturbed y W i ζ| < |perturbed y W i ζ - s'|} := by
    rw [Set.mem_iInter]
    intro i
    show |perturbed y W i ζ - perturbed y W i ζ| < |perturbed y W i ζ - s'|
    rw [sub_self, abs_zero]
    exact abs_pos.mpr (sub_ne_zero.mpr (hkey _ (hgV i)).2)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds hζU)
  have hq : ∀ j, ∃ q : ℚ, ζ j - δ < q ∧ (q : ℝ) < ζ j + δ :=
    fun j ↦ exists_rat_btwn (by linarith)
  choose ζ' hζ' using hq
  have hζ'U : (fun j ↦ (ζ' j : ℝ)) ∈ ⋂ i, {ζ'' : D → ℝ |
      |perturbed y W i ζ'' - perturbed y W i ζ| < |perturbed y W i ζ - s'|} := by
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro j
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [(hζ' j).1, (hζ' j).2]
  rw [Set.mem_iInter] at hζ'U
  refine ⟨s', ζ', ?_⟩
  simp only [patternOf, Prod.mk.injEq]
  constructor
  · funext i
    rw [decide_eq_decide]
    have h1 : perturbed y W i (fun j ↦ (ζ' j : ℝ)) ≤ s' ↔ perturbed y W i ζ ≤ s' :=
      le_iff_of_abs_sub_lt _ _ _ (hkey _ (hgV i)).2 (hζ'U i)
    exact h1.trans (hkey _ (hgV i)).1
  · funext i
    rw [decide_eq_decide]
    exact (hkey _ (hyV i)).1

end Rational

/-! ### The bad event and its measurability -/

section BadSet

/-- The bad event in the data `((y, W), e)`: a rational threshold and direction whose scaled
increment vector has squared length at most `v` while the marked sum exceeds `x`. -/
def badSet (n : ℕ) (D : Type*) [Fintype D] (v x : ℝ) :
    Set (((Fin n → ℝ) × (Fin n → D → ℝ)) × (Fin n → ℝ)) :=
  {q | ∃ (s : ℚ) (ζ : D → ℚ),
    ∑ i, ((Real.sqrt (n:ℝ))⁻¹ * incr q.1.1 q.1.2 (s:ℝ) (fun j ↦ (ζ j : ℝ)) i)^2 ≤ v ∧
    x < |(Real.sqrt (n:ℝ))⁻¹ * ∑ i, incr q.1.1 q.1.2 (s:ℝ) (fun j ↦ (ζ j : ℝ)) i * q.2 i|}

variable {n : ℕ} {D : Type*} [Fintype D]

theorem incr_measurable (s : ℝ) (ζ : D → ℝ) (i : Fin n) :
    Measurable (fun q : ((Fin n → ℝ) × (Fin n → D → ℝ)) × (Fin n → ℝ) ↦
      incr q.1.1 q.1.2 s ζ i) := by
  have h1 : Measurable (fun q : ((Fin n → ℝ) × (Fin n → D → ℝ)) × (Fin n → ℝ) ↦ q.1.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
  have h2 : Measurable (fun q : ((Fin n → ℝ) × (Fin n → D → ℝ)) × (Fin n → ℝ) ↦
      q.1.2 i ⬝ᵥ ζ) := by
    simp only [dotProduct]
    exact Finset.measurable_sum _ (fun j _ ↦ ((measurable_pi_apply j).comp
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))).mul_const _)
  unfold incr perturbed
  exact (ConditionalIndicators.random_threshold_measurable _ _ (h1.add h2) measurable_const).sub
    (ConditionalIndicators.random_threshold_measurable _ _ h1 measurable_const)

/-- The bad event is a countable union of measurable events. -/
theorem badSet_measurable (v x : ℝ) : MeasurableSet (badSet n D v x) := by
  have heq : badSet n D v x = ⋃ q : ℚ × (D → ℚ),
      ({p : ((Fin n → ℝ) × (Fin n → D → ℝ)) × (Fin n → ℝ) |
        ∑ i, ((Real.sqrt (n:ℝ))⁻¹ * incr p.1.1 p.1.2 (q.1:ℝ) (fun j ↦ (q.2 j : ℝ)) i)^2 ≤ v} ∩
       {p | x < |(Real.sqrt (n:ℝ))⁻¹ *
          ∑ i, incr p.1.1 p.1.2 (q.1:ℝ) (fun j ↦ (q.2 j : ℝ)) i * p.2 i|}) := by
    ext p
    simp only [badSet, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Prod.exists]
  rw [heq]
  refine MeasurableSet.iUnion (fun q ↦ ?_)
  refine (measurableSet_le ?_ measurable_const).inter (measurableSet_lt measurable_const ?_)
  · exact Finset.measurable_sum _ (fun i _ ↦ ((incr_measurable _ _ i).const_mul _).pow_const 2)
  · apply continuous_abs.measurable.comp
    apply Measurable.const_mul
    exact Finset.measurable_sum _ (fun i _ ↦ (incr_measurable _ _ i).mul
      ((measurable_pi_apply i).comp measurable_snd))

end BadSet

/-! ### The Gaussian union bound over the pattern vectors -/

section Gaussian

variable {n : ℕ} {D : Type*} [Fintype D]

/-- **Gaussian union bound** over a finite set of coefficient vectors of squared length at
most `v`: each weighted sum of the contracted marks is sub-Gaussian with variance proxy `v`. -/
theorem union_tail (Γ : Matrix (Fin n) (Fin n) ℝ)
    (hΓ : ∀ x : Fin n → ℝ, (Γ.transpose *ᵥ x) ⬝ᵥ (Γ.transpose *ᵥ x) ≤ x ⬝ᵥ x)
    (S : Finset (Fin n → ℝ)) (v : ℝ) (hv : 0 < v) (hS : ∀ c ∈ S, ∑ i, (c i)^2 ≤ v)
    (x : ℝ) (hx : 0 ≤ x) :
    standardNormalLaw (Fin n) {ξ | ∃ c ∈ S, x < |∑ i, c i * (Γ *ᵥ ξ) i|} ≤
      ENNReal.ofReal ((S.card : ℝ) * (2 * Real.exp (-x^2 / (2 * v)))) := by
  have hc : ∀ c ∈ S, standardNormalLaw (Fin n) {ξ | x < |∑ i, c i * (Γ *ᵥ ξ) i|} ≤
      ENNReal.ofReal (2 * Real.exp (-x^2 / (2 * v))) := by
    intro c hcS
    have hsg := GaussianLinear.weighted_sum_subgaussian (P := standardNormalLaw (Fin n))
      (fun j (ξ : Fin n → ℝ) ↦ ξ j) (standard_normal_independent (Fin n))
      standard_normal_coordinate_law (Γ.transpose *ᵥ c)
    have hle : Real.toNNReal (∑ j, ((Γ.transpose *ᵥ c) j)^2) ≤ Real.toNNReal v := by
      apply Real.toNNReal_le_toNNReal
      calc ∑ j, ((Γ.transpose *ᵥ c) j)^2 = (Γ.transpose *ᵥ c) ⬝ᵥ (Γ.transpose *ᵥ c) := by
            simp only [dotProduct, sq]
        _ ≤ c ⬝ᵥ c := hΓ c
        _ = ∑ i, (c i)^2 := by simp only [dotProduct, sq]
        _ ≤ v := hS c hcS
    have htail := GaussianChaining.subgaussian_abs_tail
      (GaussianChaining.subgaussian_mono hsg hle) hx
    rw [Real.coe_toNNReal v hv.le] at htail
    refine le_trans (measure_mono ?_) htail
    intro ξ hξ
    show x ≤ |∑ j, (Γ.transpose *ᵥ c) j * ξ j|
    rw [← WeightedSupremum.dot_mulVec_eq]
    exact le_of_lt hξ
  calc standardNormalLaw (Fin n) {ξ | ∃ c ∈ S, x < |∑ i, c i * (Γ *ᵥ ξ) i|}
      = standardNormalLaw (Fin n) (⋃ c ∈ S, {ξ | x < |∑ i, c i * (Γ *ᵥ ξ) i|}) := by
        congr 1
        ext ξ
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    _ ≤ ∑ c ∈ S, standardNormalLaw (Fin n) {ξ | x < |∑ i, c i * (Γ *ᵥ ξ) i|} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _c ∈ S, ENNReal.ofReal (2 * Real.exp (-x^2 / (2 * v))) :=
        sum_le_sum (fun c hcS ↦ hc c hcS)
    _ = ENNReal.ofReal ((S.card : ℝ) * (2 * Real.exp (-x^2 / (2 * v)))) := by
        rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]

/-- **The conditional tail of the bad event** given the data `(y, W)`: the admissible
increment vectors are among the finitely many pattern vectors. -/
theorem section_tail (Γ : Matrix (Fin n) (Fin n) ℝ)
    (hΓ : ∀ x : Fin n → ℝ, (Γ.transpose *ᵥ x) ⬝ᵥ (Γ.transpose *ᵥ x) ≤ x ⬝ᵥ x)
    (a : (Fin n → ℝ) × (Fin n → D → ℝ)) (v x : ℝ) (hv : 0 < v) (hx : 0 ≤ x) :
    standardNormalLaw (Fin n) {ξ | (a, Γ *ᵥ ξ) ∈ badSet n D v x} ≤
      ENNReal.ofReal (((patternPairs a.1 a.2).ncard : ℝ) * (2 * Real.exp (-x^2 / (2 * v)))) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin n → ℝ), S =
      ((patternPairs_finite a.1 a.2).toFinset.image
        (fun b ↦ (Real.sqrt (n:ℝ))⁻¹ • patternVec b)).filter (fun c ↦ ∑ i, (c i)^2 ≤ v) :=
    ⟨_, rfl⟩
  have hcard : S.card ≤ (patternPairs a.1 a.2).ncard := by
    rw [Set.ncard_eq_toFinset_card _ (patternPairs_finite a.1 a.2), hS]
    exact (card_filter_le _ _).trans card_image_le
  have hsub : {ξ | (a, Γ *ᵥ ξ) ∈ badSet n D v x} ⊆
      {ξ | ∃ c ∈ S, x < |∑ i, c i * (Γ *ᵥ ξ) i|} := by
    intro ξ hξ
    simp only [badSet, Set.mem_ofPred_eq] at hξ
    obtain ⟨s, ζ, h1, h2⟩ := hξ
    refine ⟨(Real.sqrt (n:ℝ))⁻¹ • patternVec (patternOf a.1 a.2 (s:ℝ) (fun j ↦ (ζ j : ℝ))),
      ?_, ?_⟩
    · rw [hS, mem_filter]
      refine ⟨mem_image_of_mem _
        ((patternPairs_finite a.1 a.2).mem_toFinset.mpr (patternOf_mem _ _ _ _)), ?_⟩
      simpa only [Pi.smul_apply, smul_eq_mul, ← incr_eq_patternVec] using h1
    · simpa only [Pi.smul_apply, smul_eq_mul, ← incr_eq_patternVec, mul_assoc, ← mul_sum]
        using h2
  refine (measure_mono hsub).trans ((union_tail Γ hΓ S v hv ?_ x hx).trans ?_)
  · intro c hc
    rw [hS, mem_filter] at hc
    exact hc.2
  · apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast hcard

/-- **Transfer of the conditional tail to the data space** through the independence of
`(y, W)` and the marks `Γ ξ`, with a uniform bound `M` on the pattern counts. -/
theorem badSet_tail_transfer {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (ξ : Ω → Fin n → ℝ) (hξm : Measurable ξ) (hξ : P.map ξ = standardNormalLaw (Fin n))
    (Γ : Matrix (Fin n) (Fin n) ℝ)
    (hΓ : ∀ x : Fin n → ℝ, (Γ.transpose *ᵥ x) ⬝ᵥ (Γ.transpose *ᵥ x) ≤ x ⬝ᵥ x)
    (y : Ω → Fin n → ℝ) (hy : Measurable y) (W : Ω → Fin n → D → ℝ) (hW : Measurable W)
    (hind : IndepFun (fun ω ↦ (y ω, W ω)) (fun ω ↦ Γ *ᵥ ξ ω) P)
    (M : ℝ) (_hM : 0 ≤ M)
    (hcount : ∀ a : (Fin n → ℝ) × (Fin n → D → ℝ), ((patternPairs a.1 a.2).ncard : ℝ) ≤ M)
    (v x : ℝ) (hv : 0 < v) (hx : 0 ≤ x) :
    P {ω | ((y ω, W ω), Γ *ᵥ ξ ω) ∈ badSet n D v x} ≤
      ENNReal.ofReal (M * (2 * Real.exp (-x^2 / (2 * v)))) := by
  have hΓm : Measurable (fun z : Fin n → ℝ ↦ Γ *ᵥ z) :=
    (continuous_const.matrix_mulVec continuous_id).measurable
  have hmap : P.map (fun ω ↦ Γ *ᵥ ξ ω) = (P.map ξ).map (fun z ↦ Γ *ᵥ z) := by
    rw [Measure.map_map hΓm hξm]
    rfl
  have hE := badSet_measurable (n := n) (D := D) v x
  exact indep_tail_transfer P (fun ω ↦ (y ω, W ω)) (fun ω ↦ Γ *ᵥ ξ ω) (hy.prodMk hW)
    (hΓm.comp hξm) hind _ hE _ (fun a ↦ by
      rw [hmap, hξ, Measure.map_apply hΓm (hE.preimage measurable_prodMk_left)]
      refine (section_tail Γ hΓ a v x hv hx).trans ?_
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (hcount a) (by positivity))

end Gaussian

/-! ### The logarithmic tail level -/

section Levels

/-- `n^a log(2n+1) → 0` for `a < 0`, from `log x ≤ x^ε/ε`. -/
theorem tendsto_rpow_mul_log (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (a : ℝ) (ha : a < 0) :
    Tendsto (fun m ↦ (N m : ℝ)^a * Real.log (2 * (N m : ℝ) + 1)) atTop (𝓝 0) := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = -a/2 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hlim : Tendsto (fun m ↦ (3:ℝ)^ε/ε * (N m : ℝ)^(-ε)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop hε0).comp
      (tendsto_natCast_atTop_atTop.comp hN)).const_mul ((3:ℝ)^ε/ε)
    rwa [mul_zero] at this
  have hev : ∀ᶠ m in atTop, 1 ≤ N m := hN.eventually (eventually_ge_atTop 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [hev] with m hm
    have hn : (1:ℝ) ≤ N m := by exact_mod_cast hm
    exact mul_nonneg (Real.rpow_nonneg (by linarith) a) (Real.log_nonneg (by linarith))
  · filter_upwards [hev] with m hm
    have hn : (1:ℝ) ≤ N m := by exact_mod_cast hm
    have hn0 : (0:ℝ) < N m := by linarith
    have hlog : Real.log (2 * (N m:ℝ) + 1) ≤ (2 * (N m:ℝ) + 1)^ε / ε :=
      Real.log_le_rpow_div (by linarith) hε0
    have h2 : (2 * (N m:ℝ) + 1)^ε ≤ (3:ℝ)^ε * (N m:ℝ)^ε := by
      rw [← Real.mul_rpow (by norm_num) hn0.le]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hε0.le
    have h3 : (N m:ℝ)^a * (N m:ℝ)^ε = (N m:ℝ)^(-ε) := by
      rw [← Real.rpow_add hn0]
      congr 1
      rw [hε]
      ring
    calc (N m:ℝ)^a * Real.log (2 * (N m:ℝ) + 1)
        ≤ (N m:ℝ)^a * ((2 * (N m:ℝ) + 1)^ε / ε) :=
          mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hn0.le a)
      _ ≤ (N m:ℝ)^a * ((3:ℝ)^ε * (N m:ℝ)^ε / ε) := by
          apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hn0.le a)
          exact div_le_div_of_nonneg_right h2 hε0.le
      _ = (3:ℝ)^ε/ε * ((N m:ℝ)^a * (N m:ℝ)^ε) := by ring
      _ = (3:ℝ)^ε/ε * (N m:ℝ)^(-ε) := by rw [h3]

/-- The union bound at the logarithmic level `x = √(2 v (K+1) log(2n+1))` equals `2/(2n+1)`. -/
theorem tail_value (n K : ℕ) (v : ℝ) (hv : 0 < v) :
    (2 * (n:ℝ) + 1)^K * (2 * Real.exp (-(Real.sqrt (2 * v * ((K:ℝ) + 1) *
      Real.log (2 * (n:ℝ) + 1)))^2 / (2 * v))) = 2 / (2 * (n:ℝ) + 1) := by
  have hpos : (0:ℝ) < 2 * n + 1 := by positivity
  have hlog : 0 ≤ Real.log (2 * (n:ℝ) + 1) := Real.log_nonneg (by linarith)
  rw [Real.sq_sqrt (mul_nonneg (by positivity) hlog)]
  have h1 : -(2 * v * ((K:ℝ) + 1) * Real.log (2 * (n:ℝ) + 1)) / (2 * v) =
      -(((K + 1 : ℕ) : ℝ) * Real.log (2 * (n:ℝ) + 1)) := by
    push_cast
    field_simp
  rw [h1, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpos, pow_succ]
  field_simp

end Levels

/-! ### The main theorem -/

section Main

theorem measure_union₅_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A B C D E : Set α) : μ (A ∪ B ∪ C ∪ D ∪ E) ≤ μ A + μ B + μ C + μ D + μ E := by
  refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  exact measure_union_le _ _

variable {Ω I D : Type*} [MeasurableSpace Ω] [Fintype D]

set_option linter.unusedVariables false in
/-- **Ordering replacement, indicator weights, affine perturbations**, with the pattern
count as an explicit hypothesis. The fitted ordering is `ŷ = y + W ζ` with `√n ζ = O_p(1)`
and `n^{-κ} max |W_{ij}| = O_p(1)`, `0 ≤ κ < 1/2`; the data `(y, W)` are independent of
the contracted Gaussian marks `Γ ξ`; the band condition (D_{1/2−κ}) holds for the oracle
fitted values; and `ē = Γ ξ − B_X d` with `√n d = O_p(1)` and the normalized design bound
on `B_X`. Then the ordering remainder vanishes uniformly in the index set, in outer
probability. (The sign condition `0 ≤ κ` only normalizes the rate and is not used by the
proof.) -/
theorem ordering_replacement_indicator_affine_of_count
    (P : Measure Ω) [IsProbabilityMeasure P]
    (t : I → ℝ) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (p : ℕ)
    (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ < 1/2)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (Γ : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hΓ : ∀ m (x : Fin (N m) → ℝ), ((Γ m).transpose *ᵥ x) ⬝ᵥ ((Γ m).transpose *ᵥ x) ≤ x ⬝ᵥ x)
    (y : (m : ℕ) → Ω → Fin (N m) → ℝ) (hy : ∀ m, Measurable (y m))
    (W : (m : ℕ) → Ω → Fin (N m) → D → ℝ) (hW : ∀ m, Measurable (W m))
    (hind : ∀ m, IndepFun (fun ω ↦ (y m ω, W m ω)) (fun ω ↦ Γ m *ᵥ ξ m ω) P)
    (ζ : (m : ℕ) → Ω → D → ℝ)
    (hζ : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • ζ m ω))
    (hWmax : Bounded (fun _ ↦ P) (fun m ω ↦ ((N m : ℝ) ^ κ)⁻¹ * ‖W m ω‖))
    (hband : ∀ c : ℝ, 0 < c → ∃ C : ℝ, Tendsto (fun m ↦ P {ω | ∃ s : ℝ,
        C * (N m : ℝ) ^ ((1:ℝ)/2 + κ) <
          ((Finset.univ.filter (fun i ↦ |y m ω i - s| ≤ c * (N m : ℝ) ^ (κ - (1:ℝ)/2))).card : ℝ)})
        atTop (𝓝 0))
    (hcount : ∀ (n : ℕ) (y₀ : Fin n → ℝ) (W₀ : Fin n → D → ℝ),
        (patternPairs y₀ W₀).ncard ≤ (2 * n + 1) ^ (Fintype.card D + 2))
    (d : (m : ℕ) → Ω → Fin p → ℝ)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • d m ω))
    (BX : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CB : ℝ) (hCB : 0 ≤ CB)
    (hBX : ∀ m (v : Fin p → ℝ), ∑ i, ((BX m *ᵥ v) i)^2 ≤ CB^2 * (N m : ℝ) * ∑ j, (v j)^2) :
    let yhat := fun m ω ↦ y m ω + (fun i ↦ W m ω i ⬝ᵥ ζ m ω)
    let ebar := fun m ω ↦ Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω
    Small (fun _ ↦ P) (fun m ω ↦ oraclePath t (yhat m ω) (ebar m ω) -
      oraclePath t (y m ω) (ebar m ω)) := by
  intro yhat ebar ε hε
  apply tendsto_zero_of_eventually_le
  intro η hη
  have hη5 : 0 < η/5 := by positivity
  /- Levels for the coefficient and the perturbation matrix. -/
  obtain ⟨c₁, hc₁, hζev⟩ := hζ (η/5) hη5
  obtain ⟨c₂, hc₂, hWev⟩ := hWmax (η/5) hη5
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = Fintype.card D * c₁ * c₂ + 1 := ⟨_, rfl⟩
  have hc'0 : 0 < c' := by rw [hc']; positivity
  obtain ⟨C, hC⟩ := hband c' hc'0
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = max C 1 := ⟨_, rfl⟩
  have hC'1 : 1 ≤ C' := by rw [hC']; exact le_max_right _ _
  have hC'0 : 0 < C' := by linarith
  have hCC' : C ≤ C' := by rw [hC']; exact le_max_left _ _
  /- The variance proxy `v_n = C' n^{κ-1/2}` and the logarithmic level `x_n`. -/
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℝ, v = fun m ↦ C' * (N m : ℝ) ^ (κ - (1:ℝ)/2) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, x = fun m ↦ Real.sqrt (2 * v m *
      (((Fintype.card D + 2 : ℕ) : ℝ) + 1) * Real.log (2 * (N m : ℝ) + 1)) := ⟨_, rfl⟩
  have hvlim : Tendsto v atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by linarith : (0:ℝ) < 1/2 - κ)).comp
      (tendsto_natCast_atTop_atTop.comp hN)).const_mul C'
    rw [mul_zero] at h
    refine h.congr (fun m ↦ ?_)
    rw [hv]
    simp only [Function.comp_apply]
    rw [show -((1:ℝ)/2 - κ) = κ - (1:ℝ)/2 by ring]
  have hsqrtv : Tendsto (fun m ↦ Real.sqrt (v m)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hvlim
    rwa [Real.sqrt_zero] at this
  have hxlim : Tendsto x atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_mul_log N hN (κ - (1:ℝ)/2) (by linarith)).const_mul
      (2 * C' * (((Fintype.card D + 2 : ℕ) : ℝ) + 1))
    rw [mul_zero] at h1
    have h2 : Tendsto (fun m ↦ 2 * v m * (((Fintype.card D + 2 : ℕ) : ℝ) + 1) *
        Real.log (2 * (N m : ℝ) + 1)) atTop (𝓝 0) := by
      refine h1.congr (fun m ↦ ?_)
      rw [hv]
      ring
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
    rw [Real.sqrt_zero] at h3
    rw [hx]
    exact h3
  /- The deterministic `B_X d` contribution. -/
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Ω → ℝ, T = fun m ω ↦ Real.sqrt (v m) *
      (CB * Real.sqrt (p:ℝ) * ‖Real.sqrt (N m : ℝ) • d m ω‖) := ⟨_, rfl⟩
  have hTs : Small (fun _ ↦ P) T := by
    rw [hT]
    exact small_mul_bounded _ _ _ (small_of_tendsto_zero _ _ hsqrtv)
      (bounded_const_mul _ _ (bounded_norm _ _ hd) _)
  /- The bad-event bound `2/(2n+1)`. -/
  have h2n : Tendsto (fun m ↦ (2:ℝ) / (2 * (N m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (((tendsto_natCast_atTop_atTop.comp hN).const_mul_atTop two_pos).atTop_add
        tendsto_const_nhds)
  /- Eventually all the exceptional events are small. -/
  filter_upwards [hN.eventually (eventually_ge_atTop 1), hζev, hWev,
    hC.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη5)),
    (hTs (ε/2) (by positivity)).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη5)),
    hxlim.eventually (gt_mem_nhds (by positivity : (0:ℝ) < ε/2)),
    h2n.eventually (gt_mem_nhds hη5)] with m hm1 hζm hWm hCm hTm hxm h2nm
  have hn1 : (1:ℝ) ≤ N m := by exact_mod_cast hm1
  have hn0 : (0:ℝ) < N m := by linarith
  have hvpos : 0 < v m := by
    rw [hv]
    exact mul_pos hC'0 (Real.rpow_pos_of_pos hn0 _)
  have hx0 : 0 ≤ x m := by
    rw [hx]
    exact Real.sqrt_nonneg _
  /- The bad event has probability at most `2/(2n+1) ≤ η/5`. -/
  have hbad : P {ω | ((y m ω, W m ω), Γ m *ᵥ ξ m ω) ∈ badSet (N m) D (v m) (x m)} ≤
      ENNReal.ofReal (η/5) := by
    refine (badSet_tail_transfer P (ξ m) (hξm m) (hξ m) (Γ m) (hΓ m) (y m) (hy m) (W m) (hW m)
      (hind m) ((2 * (N m : ℝ) + 1) ^ (Fintype.card D + 2)) (by positivity) (fun a ↦ ?_)
      (v m) (x m) hvpos hx0).trans ?_
    · exact_mod_cast hcount (N m) a.1 a.2
    · have hval := tail_value (N m) (Fintype.card D + 2) (v m) hvpos
      rw [hx, hval]
      exact ENNReal.ofReal_le_ofReal h2nm.le
  /- The supremum event lies in the union of the five exceptional events. -/
  have hsub : {ω | ε < ‖oraclePath t (yhat m ω) (ebar m ω) - oraclePath t (y m ω) (ebar m ω)‖} ⊆
      {ω | c₁ < ‖Real.sqrt (N m : ℝ) • ζ m ω‖} ∪
      {ω | c₂ < ‖((N m : ℝ) ^ κ)⁻¹ * ‖W m ω‖‖} ∪
      {ω | ∃ s : ℝ, C * (N m : ℝ) ^ ((1:ℝ)/2 + κ) <
        ((Finset.univ.filter (fun i ↦ |y m ω i - s| ≤ c' * (N m : ℝ) ^ (κ - (1:ℝ)/2))).card : ℝ)} ∪
      {ω | ε/2 < ‖T m ω‖} ∪
      {ω | ((y m ω, W m ω), Γ m *ᵥ ξ m ω) ∈ badSet (N m) D (v m) (x m)} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_exists] at hcon
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hcon
    apply h5
    /- The witness threshold. -/
    have hω' : ε < ‖oraclePath t (yhat m ω) (ebar m ω) - oraclePath t (y m ω) (ebar m ω)‖ := hω
    obtain ⟨i₀, hi₀⟩ := Consistency.exists_coord_of_norm_gt _ hε.le hω'
    simp only [lp.coeFn_sub, Pi.sub_apply, oracle_path_apply] at hi₀
    /- The increment representation of the remainder. -/
    have hrep : indicatorProcess (yhat m ω) (ebar m ω) (t i₀) -
        indicatorProcess (y m ω) (ebar m ω) (t i₀) =
        (Real.sqrt (N m : ℝ))⁻¹ *
          ∑ i, incr (y m ω) (W m ω) (t i₀) (ζ m ω) i * (Γ m *ᵥ ξ m ω) i -
        (Real.sqrt (N m : ℝ))⁻¹ *
          ∑ i, incr (y m ω) (W m ω) (t i₀) (ζ m ω) i * (BX m *ᵥ d m ω) i := by
      simp only [yhat, ebar, indicatorProcess, incr, perturbed, Pi.add_apply, Pi.sub_apply,
        mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      ring
    rw [hrep] at hi₀
    /- The band of the perturbation. -/
    have hζn : ‖ζ m ω‖ ≤ c₁ / Real.sqrt (N m : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hn0)]
      linarith [h1]
    have hWn : ‖W m ω‖ ≤ c₂ * (N m : ℝ) ^ κ := by
      have hκpos : 0 < (N m : ℝ) ^ κ := Real.rpow_pos_of_pos hn0 κ
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hκpos.le) (norm_nonneg _)),
        inv_mul_le_iff₀ hκpos] at h2
      linarith [h2]
    have hρ : ∀ i, |W m ω i ⬝ᵥ ζ m ω| ≤ c' * (N m : ℝ) ^ (κ - (1:ℝ)/2) := by
      intro i
      refine (abs_dot_le (W m ω) (ζ m ω) i).trans ?_
      have hpow : (N m : ℝ) ^ κ / Real.sqrt (N m : ℝ) = (N m : ℝ) ^ (κ - (1:ℝ)/2) := by
        rw [Real.rpow_sub hn0, Real.sqrt_eq_rpow]
      have hprod : ‖W m ω‖ * ‖ζ m ω‖ ≤ c₂ * (N m : ℝ) ^ κ * (c₁ / Real.sqrt (N m : ℝ)) :=
        mul_le_mul hWn hζn (norm_nonneg _) (by positivity)
      calc (Fintype.card D : ℝ) * (‖W m ω‖ * ‖ζ m ω‖)
          ≤ Fintype.card D * (c₂ * (N m : ℝ) ^ κ * (c₁ / Real.sqrt (N m : ℝ))) :=
            mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
        _ = (Fintype.card D * c₁ * c₂) * ((N m : ℝ) ^ κ / Real.sqrt (N m : ℝ)) := by ring
        _ = (Fintype.card D * c₁ * c₂) * (N m : ℝ) ^ (κ - (1:ℝ)/2) := by rw [hpow]
        _ ≤ c' * (N m : ℝ) ^ (κ - (1:ℝ)/2) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hn0.le _)
            rw [hc']
            linarith
    /- The variance bound from the band condition. -/
    have hvar : ∑ i, ((Real.sqrt (N m : ℝ))⁻¹ * incr (y m ω) (W m ω) (t i₀) (ζ m ω) i)^2 ≤
        v m := by
      refine (sum_sq_incr_le (y m ω) (W m ω) (t i₀) (ζ m ω) _ hρ).trans ?_
      have hpow : (N m : ℝ) ^ ((1:ℝ)/2 + κ) / (N m : ℝ) = (N m : ℝ) ^ (κ - (1:ℝ)/2) := by
        rw [show (1:ℝ)/2 + κ = (κ - (1:ℝ)/2) + 1 by ring, Real.rpow_add_one hn0.ne',
          mul_div_assoc, div_self hn0.ne', mul_one]
      rw [hv]
      calc ((Finset.univ.filter (fun i ↦ |y m ω i - t i₀| ≤
              c' * (N m : ℝ) ^ (κ - (1:ℝ)/2))).card : ℝ) / (N m : ℝ)
          ≤ C * (N m : ℝ) ^ ((1:ℝ)/2 + κ) / (N m : ℝ) :=
            div_le_div_of_nonneg_right (h3 (t i₀)) hn0.le
        _ = C * (N m : ℝ) ^ (κ - (1:ℝ)/2) := by rw [mul_div_assoc, hpow]
        _ ≤ C' * (N m : ℝ) ^ (κ - (1:ℝ)/2) :=
            mul_le_mul_of_nonneg_right hCC' (Real.rpow_nonneg hn0.le _)
    /- The `B_X d` term by Cauchy–Schwarz. -/
    have hBle : |(Real.sqrt (N m : ℝ))⁻¹ *
        ∑ i, incr (y m ω) (W m ω) (t i₀) (ζ m ω) i * (BX m *ᵥ d m ω) i| ≤ T m ω := by
      have hcs : |(Real.sqrt (N m : ℝ))⁻¹ *
          ∑ i, incr (y m ω) (W m ω) (t i₀) (ζ m ω) i * (BX m *ᵥ d m ω) i| ≤
          ∑ i, |(Real.sqrt (N m : ℝ))⁻¹ * incr (y m ω) (W m ω) (t i₀) (ζ m ω) i| *
            |(BX m *ᵥ d m ω) i| := by
        rw [mul_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ ↦ ?_))
        rw [← mul_assoc, abs_mul]
      have hl2 : l2 (fun i ↦ (Real.sqrt (N m : ℝ))⁻¹ * incr (y m ω) (W m ω) (t i₀) (ζ m ω) i) ≤
          Real.sqrt (v m) := by
        rw [l2_eq]
        exact Real.sqrt_le_sqrt hvar
      calc |(Real.sqrt (N m : ℝ))⁻¹ *
            ∑ i, incr (y m ω) (W m ω) (t i₀) (ζ m ω) i * (BX m *ᵥ d m ω) i|
          ≤ _ := hcs
        _ ≤ l2 (fun i ↦ (Real.sqrt (N m : ℝ))⁻¹ * incr (y m ω) (W m ω) (t i₀) (ζ m ω) i) *
            l2 (BX m *ᵥ d m ω) := sum_abs_mul_abs_le _ _
        _ ≤ Real.sqrt (v m) * (CB * Real.sqrt (p:ℝ) * ‖Real.sqrt (N m : ℝ) • d m ω‖) :=
            mul_le_mul hl2 (l2_mulVec_le_norm_smul (BX m) CB hCB (hBX m) (d m ω))
              (l2_nonneg _) (Real.sqrt_nonneg _)
        _ = T m ω := by rw [hT]
    have hT4 : T m ω ≤ ε/2 := by
      rw [Real.norm_eq_abs] at h4
      exact (le_abs_self _).trans h4
    have hAgt : x m < |(Real.sqrt (N m : ℝ))⁻¹ *
        ∑ i, incr (y m ω) (W m ω) (t i₀) (ζ m ω) i * (Γ m *ᵥ ξ m ω) i| := by
      have htri := abs_sub ((Real.sqrt (N m : ℝ))⁻¹ *
          ∑ i, incr (y m ω) (W m ω) (t i₀) (ζ m ω) i * (Γ m *ᵥ ξ m ω) i)
        ((Real.sqrt (N m : ℝ))⁻¹ *
          ∑ i, incr (y m ω) (W m ω) (t i₀) (ζ m ω) i * (BX m *ᵥ d m ω) i)
      linarith [hi₀, hBle, hT4, hxm]
    /- The rational reduction. -/
    obtain ⟨s', ζ', hpat⟩ := exists_rat_pattern (y m ω) (W m ω) (t i₀) (ζ m ω)
    have hincr : incr (y m ω) (W m ω) (s' : ℝ) (fun j ↦ (ζ' j : ℝ)) =
        incr (y m ω) (W m ω) (t i₀) (ζ m ω) := by
      rw [incr_eq_patternVec, incr_eq_patternVec, hpat]
    simp only [badSet, Set.mem_ofPred_eq]
    refine ⟨s', ζ', ?_, ?_⟩
    · simpa only [hincr] using hvar
    · simpa only [hincr] using hAgt
  /- Assemble. -/
  refine ((measure_mono hsub).trans (measure_union₅_le _ _ _ _ _ _)).trans ?_
  refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add hζm.le hWm.le) hCm.le)
    hTm.le) hbad) (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

set_option linter.unusedVariables false in
/-- **Theorem (ordering replacement, indicator weights, affine perturbations).** The pattern
count is supplied by the halfspace bound of `HalfspacePatterns`. -/
theorem ordering_replacement_indicator_affine
    (P : Measure Ω) [IsProbabilityMeasure P]
    (t : I → ℝ) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (p : ℕ)
    (κ : ℝ) (hκ0 : 0 ≤ κ) (hκ : κ < 1/2)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (Γ : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hΓ : ∀ m (x : Fin (N m) → ℝ), ((Γ m).transpose *ᵥ x) ⬝ᵥ ((Γ m).transpose *ᵥ x) ≤ x ⬝ᵥ x)
    (y : (m : ℕ) → Ω → Fin (N m) → ℝ) (hy : ∀ m, Measurable (y m))
    (W : (m : ℕ) → Ω → Fin (N m) → D → ℝ) (hW : ∀ m, Measurable (W m))
    (hind : ∀ m, IndepFun (fun ω ↦ (y m ω, W m ω)) (fun ω ↦ Γ m *ᵥ ξ m ω) P)
    (ζ : (m : ℕ) → Ω → D → ℝ)
    (hζ : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • ζ m ω))
    (hWmax : Bounded (fun _ ↦ P) (fun m ω ↦ ((N m : ℝ) ^ κ)⁻¹ * ‖W m ω‖))
    (hband : ∀ c : ℝ, 0 < c → ∃ C : ℝ, Tendsto (fun m ↦ P {ω | ∃ s : ℝ,
        C * (N m : ℝ) ^ ((1:ℝ)/2 + κ) <
          ((Finset.univ.filter (fun i ↦ |y m ω i - s| ≤ c * (N m : ℝ) ^ (κ - (1:ℝ)/2))).card : ℝ)})
        atTop (𝓝 0))
    (d : (m : ℕ) → Ω → Fin p → ℝ)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • d m ω))
    (BX : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CB : ℝ) (hCB : 0 ≤ CB)
    (hBX : ∀ m (v : Fin p → ℝ), ∑ i, ((BX m *ᵥ v) i)^2 ≤ CB^2 * (N m : ℝ) * ∑ j, (v j)^2) :
    let yhat := fun m ω ↦ y m ω + (fun i ↦ W m ω i ⬝ᵥ ζ m ω)
    let ebar := fun m ω ↦ Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω
    Small (fun _ ↦ P) (fun m ω ↦ oraclePath t (yhat m ω) (ebar m ω) -
      oraclePath t (y m ω) (ebar m ω)) :=
  ordering_replacement_indicator_affine_of_count P t N hN p κ hκ0 hκ ξ hξm hξ Γ hΓ y hy W hW
    hind ζ hζ hWmax hband (fun _ y₀ W₀ ↦ ncard_patternPairs_le y₀ W₀) d hd BX CB hCB hBX

end Main

end OrderingReplacementAffine
end ResidualProcesses
