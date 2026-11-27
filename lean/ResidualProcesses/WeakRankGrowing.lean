import ResidualProcesses.WeakRankJoint

/-! Growing-`B` calibration of the symmetric minimum-`p` rule
(`cor:data-driven-minp`(c), main-text `cor:scale-main`).

Notation: `Φ_j` is the limiting marginal distribution function at scale `j`
(`margCdf`), `M = min_j {1 − Φ_j(T_j)}` (`minTail`), and `H` is the
distribution function of `M` under the limit law `Q` (`minCdf`).

* `minTail_atomless`: the law of `M` is atomless, whatever the dependence
  across scales, because each `1 − Φ_j(T_j)` is uniform;
* `minCdf_uniform`: `H(M)` is uniform on `[0,1]`;
* `pvalue_close`: deterministic sandwich.  If every column's empirical
  distribution function is uniformly within `d` of `Φ_j` and the empirical
  distribution function of the ideal minima is uniformly within `e` of `H`,
  the symmetric minimum-`p` value is within `e + η` of `H(M_0)`, where `η` is
  the oscillation of `H` over intervals of length `2d`;
* `grid_bound`: a finite grid controls a monotone approximation of a continuous
  distribution function uniformly (both tails included);
* `count_chebyshev`, `freq_tendsto`: conditional Chebyshev bounds make the
  empirical frequency of each continuity set converge, for any `B_n → ∞`;
* `growing_pvalue_tendsto`: `P(p̂ ≤ α) → α` for `0 < α < 1`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace ResidualProcesses
namespace WeakRankGrowing

open WeakRankContinuity WeakRankJoint DataDrivenRanks FiniteRankCalibration ScaleRankStability

/-- If `{f ≤ c}` and `{f < c}` have the same finite mass, the level set is null. -/
theorem level_null {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) (hf : Measurable f) (c a : ℝ) (h1 : μ.real {x | f x ≤ c} = a)
    (h2 : μ.real {x | f x < c} = a) : μ {x | f x = c} = 0 := by
  have hsplit : {x | f x ≤ c} = {x | f x < c} ∪ {x | f x = c} := by
    ext x
    simp only [mem_ofPred_eq, mem_union]
    exact le_iff_lt_or_eq
  have hdisj : Disjoint {x | f x < c} {x | f x = c} := by
    rw [Set.disjoint_left]
    intro x hx hx'
    simp only [mem_ofPred_eq] at hx hx'
    linarith
  have hu := measureReal_union (μ := μ) hdisj (measurableSet_eq_fun hf measurable_const)
  rw [← hsplit, h1, h2] at hu
  have hz : μ.real {x | f x = c} = 0 := by linarith
  rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hz
  exact hz.resolve_right (measure_ne_top _ _)

section Ideal

variable {J : Type*} [Fintype J] [Nonempty J]

/-- The limiting marginal distribution function `Φ_j` at scale `j`. -/
noncomputable def margCdf (Q : Measure (J → ℝ)) (j : J) : ℝ → ℝ :=
  PValues.cdfReal (Q.map (fun x ↦ x j))

/-- `M = min_j {1 − Φ_j(T_j)}`, as a function of the statistic vector. -/
noncomputable def minTail (Q : Measure (J → ℝ)) (x : J → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j ↦ 1 - margCdf Q j (x j))

/-- `H`, the distribution function of `M` under `Q`. -/
noncomputable def minCdf (Q : Measure (J → ℝ)) : ℝ → ℝ :=
  PValues.cdfReal (Q.map (minTail Q))

theorem minTail_continuous (Q : Measure (J → ℝ)) (hcdf : ∀ j, Continuous (margCdf Q j)) :
    Continuous (minTail Q) :=
  Continuous.finset_inf'_apply _ (fun j _ ↦ continuous_const.sub ((hcdf j).comp (continuous_apply j)))

/-- Each `1 − Φ_j(T_j)` has no atoms. -/
theorem tail_level_null (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hc : Continuous (PValues.cdfReal ρ)) (s : ℝ) :
    ρ {t | 1 - PValues.cdfReal ρ t = s} = 0 := by
  by_cases hs : s ∈ Icc (0 : ℝ) 1
  · obtain ⟨hle, hlt⟩ := PValues.tail_probability_transform ρ hc hs
    exact level_null ρ (fun t ↦ 1 - PValues.cdfReal ρ t) (continuous_const.sub hc).measurable
      s s hle hlt
  · have hempty : {t | 1 - PValues.cdfReal ρ t = s} = ∅ := by
      ext t
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      apply hs
      have h0 := PValues.cdfReal_nonneg ρ t
      have h1 := PValues.cdfReal_le_one ρ t
      constructor <;> linarith
    rw [hempty, measure_empty]

/-- **The law of `M` is atomless**, regardless of the dependence across scales. -/
theorem minTail_atomless (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q]
    (hcdf : ∀ j, Continuous (margCdf Q j)) : NullSingletonClass (Q.map (minTail Q)) := by
  constructor
  intro s
  rw [Measure.map_apply (minTail_continuous Q hcdf).measurable (measurableSet_singleton s)]
  have hsub : minTail Q ⁻¹' {s} ⊆ ⋃ j, {x : J → ℝ | 1 - margCdf Q j (x j) = s} := by
    intro x hx
    simp only [mem_preimage, mem_singleton_iff] at hx
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j ↦ 1 - margCdf Q j (x j))
    simp only [mem_iUnion, mem_ofPred_eq]
    exact ⟨j, by rw [← hj]; exact hx⟩
  refine measure_mono_null hsub (measure_iUnion_null (fun j ↦ ?_))
  have hm : Measurable (fun x : J → ℝ ↦ x j) := measurable_pi_apply j
  have hcj : Continuous (PValues.cdfReal (Q.map (fun x : J → ℝ ↦ x j))) := hcdf j
  have hset : MeasurableSet {t : ℝ | 1 - PValues.cdfReal (Q.map (fun x : J → ℝ ↦ x j)) t = s} :=
    measurableSet_eq_fun (continuous_const.sub hcj).measurable measurable_const
  have h := tail_level_null (Q.map (fun x ↦ x j)) hcj s
  rw [Measure.map_apply hm hset] at h
  exact h

theorem minCdf_continuous (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q]
    (hcdf : ∀ j, Continuous (margCdf Q j)) : Continuous (minCdf Q) := by
  have := minTail_atomless Q hcdf
  exact GaussianSeminorm.atomless_cdf_continuous _

/-- **`H(M)` is uniform on `[0,1]`.** -/
theorem minCdf_uniform (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q]
    (hcdf : ∀ j, Continuous (margCdf Q j)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Q.real {x | minCdf Q (minTail Q x) ≤ u} = u ∧ Q.real {x | minCdf Q (minTail Q x) < u} = u := by
  have hc : Continuous (PValues.cdfReal (Q.map (minTail Q))) := minCdf_continuous Q hcdf
  obtain ⟨h1, h2⟩ := PValues.probability_integral_transform (Q.map (minTail Q)) hc hu
  have hm := (minTail_continuous Q hcdf).measurable
  rw [Measure.real, Measure.map_apply hm (measurableSet_le hc.measurable measurable_const)] at h1
  rw [Measure.real, Measure.map_apply hm (measurableSet_lt hc.measurable measurable_const)] at h2
  exact ⟨h1, h2⟩

/-- Level sets of `H(M)` are null, so `{H(M) ≤ c}` is a continuity set. -/
theorem minCdf_level_null (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q]
    (hcdf : ∀ j, Continuous (margCdf Q j)) (c : ℝ) :
    Q (frontier {x | minCdf Q (minTail Q x) ≤ c}) = 0 := by
  have hcont : Continuous (fun x ↦ minCdf Q (minTail Q x)) :=
    (minCdf_continuous Q hcdf).comp (minTail_continuous Q hcdf)
  refine measure_mono_null (frontier_le_subset_eq hcont continuous_const) ?_
  by_cases hc : c ∈ Icc (0 : ℝ) 1
  · obtain ⟨h1, h2⟩ := minCdf_uniform Q hcdf hc
    exact level_null Q (fun x ↦ minCdf Q (minTail Q x)) hcont.measurable c c h1 h2
  · have hempty : {x | minCdf Q (minTail Q x) = c} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro h
      apply hc
      have h0 := PValues.cdfReal_nonneg (Q.map (minTail Q)) (minTail Q x)
      have h1 := PValues.cdfReal_le_one (Q.map (minTail Q)) (minTail Q x)
      unfold minCdf at h
      constructor <;> linarith
    rw [hempty, measure_empty]

end Ideal

section Deterministic

variable {J : Type*} [Fintype J]

/-- The fraction of the rows of an array that lie in `A`. -/
noncomputable def freq {N : ℕ} (A : Set (J → ℝ)) (V : Fin N → J → ℝ) : ℝ :=
  (∑ r, A.indicator (fun _ ↦ (1 : ℝ)) (V r)) / N

omit [Fintype J] in
theorem indicator_one_nonneg' (A : Set (J → ℝ)) (y : J → ℝ) :
    0 ≤ A.indicator (fun _ ↦ (1 : ℝ)) y := by
  by_cases h : y ∈ A
  · rw [indicator_of_mem h]; norm_num
  · rw [indicator_of_notMem h]

omit [Fintype J] in
theorem indicator_one_le_one' (A : Set (J → ℝ)) (y : J → ℝ) :
    A.indicator (fun _ ↦ (1 : ℝ)) y ≤ 1 := by
  by_cases h : y ∈ A
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h]; norm_num

omit [Fintype J] in
theorem freq_nonneg {N : ℕ} (A : Set (J → ℝ)) (V : Fin N → J → ℝ) : 0 ≤ freq A V := by
  unfold freq
  exact div_nonneg (Finset.sum_nonneg (fun r _ ↦ indicator_one_nonneg' A (V r))) (Nat.cast_nonneg N)

omit [Fintype J] in
theorem freq_le_one {N : ℕ} (A : Set (J → ℝ)) (V : Fin N → J → ℝ) : freq A V ≤ 1 := by
  unfold freq
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  · rw [div_le_one (by exact_mod_cast hN)]
    calc (∑ r, A.indicator (fun _ ↦ (1 : ℝ)) (V r)) ≤ ∑ _r : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum (fun r _ ↦ indicator_one_le_one' A (V r))
      _ = N := by simp

omit [Fintype J] in
theorem freq_mono {N : ℕ} {A A' : Set (J → ℝ)} (h : A ⊆ A') (V : Fin N → J → ℝ) :
    freq A V ≤ freq A' V := by
  unfold freq
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply Finset.sum_le_sum
  intro r _
  exact indicator_le_indicator_of_subset h (fun _ ↦ zero_le_one) _

/-- A rank as a sum of comparison indicators. -/
theorem rank_eq_sum {N : ℕ} (M : Fin N → ℝ) (b : Fin N) :
    (rank M b : ℝ) = ∑ r, if M r ≤ M b then (1 : ℝ) else 0 := by
  unfold rank
  rw [Finset.card_filter]
  push_cast
  rfl

omit [Fintype J] in
/-- The marginal upper rank, divided by `N`, is one minus the fraction of
column entries strictly below the row's entry. -/
theorem rank_col {N : ℕ} (V : Fin N → J → ℝ) (j : J) (b : Fin N) :
    (rank (fun r ↦ -V r j) b : ℝ) / N = 1 - freq {x | x j < V b j} V := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos b
  rw [rank_eq_sum, freq, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hN.ne',
    ← Finset.sum_add_distrib]
  have hpt : ∀ r, ((if -V r j ≤ -V b j then (1 : ℝ) else 0) +
      {x : J → ℝ | x j < V b j}.indicator (fun _ ↦ (1 : ℝ)) (V r)) = 1 := by
    intro r
    by_cases h : V r j < V b j
    · have hn : ¬ -V r j ≤ -V b j := by rw [neg_le_neg_iff]; exact not_le.mpr h
      rw [indicator_of_mem (show V r ∈ {x : J → ℝ | x j < V b j} from h)]
      simp only [hn, ↓reduceIte]
      norm_num
    · have hp : -V r j ≤ -V b j := by rw [neg_le_neg_iff]; exact le_of_not_gt h
      rw [indicator_of_notMem (show V r ∉ {x : J → ℝ | x j < V b j} from h)]
      simp only [hp, ↓reduceIte]
      norm_num
  simp only [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

theorem inf'_close {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f g : ι → ℝ) (d : ℝ)
    (h : ∀ i ∈ s, |f i - g i| ≤ d) : |s.inf' hs f - s.inf' hs g| ≤ d := by
  obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_inf' hs f
  obtain ⟨k, hk, hgk⟩ := Finset.exists_mem_eq_inf' hs g
  have h1 : s.inf' hs f ≤ f k := Finset.inf'_le f hk
  have h2 : s.inf' hs g ≤ g i := Finset.inf'_le g hi
  have hi' := abs_le.mp (h i hi)
  have hk' := abs_le.mp (h k hk)
  rw [abs_le]
  constructor <;> linarith

variable [Nonempty J]

/-- The minimum marginal rank, divided by `N`, is uniformly close to the ideal
minimum when every column's empirical distribution function is. -/
theorem score_close (Q : Measure (J → ℝ)) {N : ℕ} (V : Fin N → J → ℝ) {d : ℝ}
    (hcol : ∀ j t, |freq {y : J → ℝ | y j < t} V - margCdf Q j t| ≤ d) (b : Fin N) :
    |scaleScore V b / N - minTail Q (V b)| ≤ d := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos b
  have he : scaleScore V b / N =
      Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (rank (fun r ↦ -V r j) b : ℝ) / N) := by
    unfold scaleScore
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j ↦ (rank (fun r ↦ -V r j) b : ℝ))
    obtain ⟨j₁, -, hj₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j ↦ (rank (fun r ↦ -V r j) b : ℝ) / N)
    rw [hj₀, hj₁]
    apply le_antisymm
    · have := Finset.inf'_le (fun j ↦ (rank (fun r ↦ -V r j) b : ℝ)) (Finset.mem_univ j₁)
      rw [hj₀] at this
      exact div_le_div_of_nonneg_right this hN.le
    · have := Finset.inf'_le (fun j ↦ (rank (fun r ↦ -V r j) b : ℝ) / N) (Finset.mem_univ j₀)
      rw [hj₁] at this
      exact this
  rw [he]
  apply inf'_close
  intro j _
  rw [rank_col V j b]
  have h := hcol j (V b j)
  have heq : 1 - freq {x : J → ℝ | x j < V b j} V - (1 - margCdf Q j (V b j)) =
      -(freq {y : J → ℝ | y j < V b j} V - margCdf Q j (V b j)) := by ring
  rw [heq, abs_neg]
  exact h

/-- **Deterministic sandwich for the symmetric minimum-`p` value.** -/
theorem pvalue_close (Q : Measure (J → ℝ)) (B : ℕ) (x : J → ℝ) (v : Fin B → J → ℝ)
    {d e η : ℝ}
    (hcol : ∀ j t, |freq {y : J → ℝ | y j < t} (array B x v) - margCdf Q j t| ≤ d)
    (hemp : ∀ s, |freq {y | minTail Q y ≤ s} (array B x v) - minCdf Q s| ≤ e)
    (hmod : ∀ s s', |s - s'| ≤ 2*d → |minCdf Q s - minCdf Q s'| ≤ η) :
    |ScaleRankLaw.pvalue B (x, v) - minCdf Q (minTail Q x)| ≤ e + η := by
  set V := array B x v with hV
  have hN : (0 : ℝ) < ((B+1 : ℕ) : ℝ) := by positivity
  have hV0 : V 0 = x := rfl
  have hclose : ∀ r, |scaleScore V r / ((B+1 : ℕ) : ℝ) - minTail Q (V r)| ≤ d :=
    fun r ↦ score_close Q V hcol r
  have hd : 0 ≤ d := (abs_nonneg _).trans (hclose 0)
  have hp : ScaleRankLaw.pvalue B (x, v) =
      (∑ r, if scaleScore V r ≤ scaleScore V 0 then (1 : ℝ) else 0) / ((B+1 : ℕ) : ℝ) := by
    rw [ScaleRankLaw.pvalue, rank_eq_sum]
  have h0 := abs_le.mp (hclose 0)
  rw [hV0] at h0
  -- the score comparison is sandwiched between ideal comparisons
  have hlow : freq {y | minTail Q y ≤ minTail Q x - 2*d} V ≤ ScaleRankLaw.pvalue B (x, v) := by
    rw [hp, freq]
    apply div_le_div_of_nonneg_right _ hN.le
    apply Finset.sum_le_sum
    intro r _
    by_cases hr : minTail Q (V r) ≤ minTail Q x - 2*d
    · rw [indicator_of_mem (show V r ∈ {y | minTail Q y ≤ minTail Q x - 2*d} from hr)]
      have h1 := abs_le.mp (hclose r)
      have : scaleScore V r / ((B+1 : ℕ) : ℝ) ≤ scaleScore V 0 / ((B+1 : ℕ) : ℝ) := by linarith
      simp only [(div_le_div_iff_of_pos_right hN).mp this, ↓reduceIte, le_refl]
    · rw [indicator_of_notMem (show V r ∉ {y | minTail Q y ≤ minTail Q x - 2*d} from hr)]
      split_ifs <;> norm_num
  have hup : ScaleRankLaw.pvalue B (x, v) ≤ freq {y | minTail Q y ≤ minTail Q x + 2*d} V := by
    rw [hp, freq]
    apply div_le_div_of_nonneg_right _ hN.le
    apply Finset.sum_le_sum
    intro r _
    by_cases hr : scaleScore V r ≤ scaleScore V 0
    · simp only [hr, ↓reduceIte]
      have h1 := abs_le.mp (hclose r)
      have : scaleScore V r / ((B+1 : ℕ) : ℝ) ≤ scaleScore V 0 / ((B+1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hr hN.le
      rw [indicator_of_mem (show V r ∈ {y | minTail Q y ≤ minTail Q x + 2*d} by
        simp only [mem_ofPred_eq]; linarith)]
    · simp only [hr, ↓reduceIte]
      exact indicator_one_nonneg' _ _
  have he1 := abs_le.mp (hemp (minTail Q x - 2*d))
  have he2 := abs_le.mp (hemp (minTail Q x + 2*d))
  have hm1 := abs_le.mp (hmod (minTail Q x - 2*d) (minTail Q x) (by
    rw [show minTail Q x - 2*d - minTail Q x = -(2*d) by ring, abs_neg, abs_of_nonneg (by linarith)]))
  have hm2 := abs_le.mp (hmod (minTail Q x + 2*d) (minTail Q x) (by
    rw [show minTail Q x + 2*d - minTail Q x = 2*d by ring, abs_of_nonneg (by linarith)]))
  rw [abs_le]
  constructor <;> linarith

/-- **A finite grid controls a monotone approximation of a continuous
distribution function uniformly**, including both tails. -/
theorem grid_bound (F : ℝ → ℝ) (hmono : Monotone F) (hc : Continuous F)
    (h0 : ∀ x, 0 ≤ F x) (h1 : ∀ x, F x ≤ 1)
    (hbot : Tendsto F atBot (𝓝 0)) (htop : Tendsto F atTop (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset ℝ, ∀ G : ℝ → ℝ, Monotone G → (∀ x, 0 ≤ G x) → (∀ x, G x ≤ 1) →
      (∀ t ∈ T, |G t - F t| ≤ ε) → ∀ x, |G x - F x| ≤ 2*ε := by
  obtain ⟨δ, hδ, -, hδF⟩ := PValues.uniformly_continuous_of_limits F hmono hc h0 h1 hbot htop hε
  obtain ⟨a, ha⟩ := (hbot.eventually (ge_mem_nhds (by linarith : (0 : ℝ) < ε))).exists
  obtain ⟨b, hb⟩ := ((htop.eventually (le_mem_nhds (by linarith : 1 - ε < (1 : ℝ)))).and
    (eventually_ge_atTop a)).exists
  set K : ℕ := ⌈(b - a)/δ⌉₊ with hK
  refine ⟨(Finset.range (K+1)).image (fun i : ℕ ↦ a + i*δ), ?_⟩
  intro G hG hG0 hG1 hgrid
  have hpt : ∀ i ≤ K, |G (a + i*δ) - F (a + i*δ)| ≤ ε := fun i hi ↦
    hgrid _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
  have hKb : b ≤ a + K*δ := by
    have := Nat.le_ceil ((b - a)/δ)
    rw [← hK] at this
    have h2 := (div_le_iff₀ hδ).mp this
    linarith
  intro x
  by_cases hxa : x < a
  · -- left tail
    have hga := abs_le.mp (hpt 0 (Nat.zero_le K))
    simp only [Nat.cast_zero, zero_mul, add_zero] at hga
    have hFx : F x ≤ F a := hmono hxa.le
    have hGx : G x ≤ G a := hG hxa.le
    have := h0 x
    have := hG0 x
    rw [abs_le]; constructor <;> linarith
  by_cases hxb : a + K*δ ≤ x
  · -- right tail
    have hgK := abs_le.mp (hpt K le_rfl)
    have hFb : F b ≤ F (a + K*δ) := hmono hKb
    have hFx : F (a + K*δ) ≤ F x := hmono hxb
    have hGx : G (a + K*δ) ≤ G x := hG hxb
    have := h1 x
    have := hG1 x
    rw [abs_le]; constructor <;> linarith
  · -- interior: between two consecutive grid points
    push Not at hxa hxb
    set i : ℕ := ⌊(x - a)/δ⌋₊ with hi
    have hnn : 0 ≤ (x - a)/δ := div_nonneg (by linarith) hδ.le
    have hil : (i : ℝ) ≤ (x - a)/δ := Nat.floor_le hnn
    have hiu : (x - a)/δ < i + 1 := Nat.lt_floor_add_one _
    have hlo : a + i*δ ≤ x := by
      have := (le_div_iff₀ hδ).mp hil
      linarith
    have hhi : x < a + (i+1)*δ := by
      have := (div_lt_iff₀ hδ).mp hiu
      linarith
    have hiK : i < K := by
      by_contra hcon
      push Not at hcon
      have : (K : ℝ) ≤ i := by exact_mod_cast hcon
      have : a + K*δ ≤ a + i*δ := by nlinarith
      linarith
    have hg1 := abs_le.mp (hpt i hiK.le)
    have hg2 := abs_le.mp (hpt (i+1) hiK)
    push_cast at hg2
    have hGlo : G (a + i*δ) ≤ G x := hG hlo
    have hGhi : G x ≤ G (a + (i+1)*δ) := hG hhi.le
    have hFlo := abs_le.mp (hδF x (a + i*δ) (by
      rw [abs_of_nonneg (by linarith)]
      nlinarith))
    have hFhi := abs_le.mp (hδF (a + (i+1)*δ) x (by
      rw [abs_of_nonneg (by linarith)]
      nlinarith))
    rw [abs_le]; constructor <;> linarith

end Deterministic


section Probabilistic

variable {J : Type*} [Fintype J]

omit [Fintype J] in
theorem freq_array (A : Set (J → ℝ)) (B : ℕ) (x : J → ℝ) (v : Fin B → J → ℝ) :
    freq A (array B x v) = (A.indicator (fun _ ↦ (1 : ℝ)) x +
      ∑ b, A.indicator (fun _ ↦ (1 : ℝ)) (v b)) / (B+1 : ℕ) := by
  rw [freq, Fin.sum_univ_succ]
  rfl

theorem freq_array_measurable {Ω : Type*} [MeasurableSpace Ω] {A : Set (J → ℝ)}
    (hA : MeasurableSet A) (B : ℕ) (X : Ω → J → ℝ) (hX : Measurable X) :
    Measurable (fun z : Ω × (Fin B → J → ℝ) ↦ freq A (array B (X z.1) z.2)) := by
  have harr : Measurable (fun z : Ω × (Fin B → J → ℝ) ↦ array B (X z.1) z.2) :=
    (WeakRankJoint.array_continuous B).measurable.comp
      ((hX.comp measurable_fst).prodMk measurable_snd)
  unfold freq
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro r _
  exact (measurable_const.indicator hA).comp ((measurable_pi_apply r).comp harr)

/-- **Conditional Chebyshev bound** for the number of `B` independent draws from
`ρ` that fall in `A`. -/
theorem count_chebyshev {E : Type*} [MeasurableSpace E] (ρ : Measure E) [IsProbabilityMeasure ρ]
    {A : Set E} (hA : MeasurableSet A) (B : ℕ) {c : ℝ} (hc : 0 < c) :
    (Measure.pi (fun _ : Fin B ↦ ρ))
        {v | c ≤ |(∑ b, A.indicator (fun _ ↦ (1 : ℝ)) (v b)) - B * ρ.real A|} ≤
      ENNReal.ofReal (B / c^2) := by
  set f : E → ℝ := A.indicator (fun _ ↦ (1 : ℝ)) with hfdef
  have hfm : Measurable f := measurable_const.indicator hA
  have hf01 : ∀ y, 0 ≤ f y ∧ f y ≤ 1 := by
    intro y
    by_cases hy : y ∈ A
    · simp [hfdef, indicator_of_mem hy]
    · simp [hfdef, indicator_of_notMem hy]
  have hfL : MemLp f 2 ρ := MemLp.of_bound hfm.aestronglyMeasurable 1
    (Eventually.of_forall (fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf01 y).1]; exact (hf01 y).2))
  set S : (Fin B → E) → ℝ := ∑ b, fun v ↦ f (v b) with hSdef
  have hSapp : ∀ v, S v = ∑ b, f (v b) := by
    intro v; rw [hSdef, Finset.sum_apply]
  have hcomp : ∀ b : Fin B, MemLp (fun v : Fin B → E ↦ f (v b)) 2 (Measure.pi (fun _ ↦ ρ)) :=
    fun b ↦ hfL.comp_measurePreserving (measurePreserving_eval _ b)
  have hSL : MemLp S 2 (Measure.pi (fun _ : Fin B ↦ ρ)) :=
    memLp_finsetSum' _ (fun b _ ↦ hcomp b)
  have hvar : Var[S; Measure.pi (fun _ : Fin B ↦ ρ)] ≤ B := by
    rw [hSdef, variance_sum_pi (μ := fun _ : Fin B ↦ ρ) (X := fun _ ↦ f) (fun _ ↦ hfL)]
    have hv : Var[f; ρ] ≤ 1 := by
      refine (variance_le_expectation_sq hfm.aestronglyMeasurable).trans ?_
      calc (∫ y, (f ^ 2) y ∂ρ) ≤ ∫ _y, (1 : ℝ) ∂ρ := by
            apply integral_mono (hfL.integrable_sq) (integrable_const 1)
            intro y
            nlinarith [hf01 y]
        _ = 1 := by simp
    calc (∑ _b : Fin B, Var[f; ρ]) ≤ ∑ _b : Fin B, (1 : ℝ) := Finset.sum_le_sum (fun _ _ ↦ hv)
      _ = B := by simp
  have hmean : (∫ v, S v ∂Measure.pi (fun _ : Fin B ↦ ρ)) = B * ρ.real A := by
    simp_rw [hSapp]
    rw [integral_finsetSum _ (fun b _ ↦ (hcomp b).integrable (by norm_num))]
    have hb : ∀ b : Fin B, (∫ v, f (v b) ∂Measure.pi (fun _ : Fin B ↦ ρ)) = ρ.real A := by
      intro b
      rw [← integral_map (measurable_pi_apply b).aemeasurable hfm.aestronglyMeasurable,
        (measurePreserving_eval (fun _ : Fin B ↦ ρ) b).map_eq, hfdef,
        integral_indicator_const _ hA, smul_eq_mul, mul_one]
    simp only [hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcheb := meas_ge_le_variance_div_sq hSL hc
  rw [hmean] at hcheb
  have hset : {v : Fin B → E | c ≤ |(∑ b, A.indicator (fun _ ↦ (1 : ℝ)) (v b)) - B * ρ.real A|} =
      {v | c ≤ |S v - B * ρ.real A|} := by
    ext v; simp only [mem_ofPred_eq, hSapp, hfdef]
  rw [hset]
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_right hvar (by positivity)

omit [Fintype J] in
/-- The deterministic step: a large deviation of the array frequency forces a
large deviation of the secondary count, once the primary row and the
conditional probability error are small. -/
theorem freq_deviation (B : ℕ) (x : J → ℝ) (v : Fin B → J → ℝ) (A : Set (J → ℝ)) (p q ε : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hpq : |p - q| ≤ ε/3) (hN : 2 / ((B+1 : ℕ) : ℝ) ≤ ε/3)
    (hdev : ε < |freq A (array B x v) - q|) :
    ((B+1 : ℕ) : ℝ) * ε / 3 ≤ |(∑ b, A.indicator (fun _ ↦ (1 : ℝ)) (v b)) - B * p| := by
  have hNpos : (0 : ℝ) < ((B+1 : ℕ) : ℝ) := by positivity
  rw [freq_array] at hdev
  set S := ∑ b, A.indicator (fun _ ↦ (1 : ℝ)) (v b) with hS
  set ix := A.indicator (fun _ ↦ (1 : ℝ)) x with hix
  have hix01 : 0 ≤ ix ∧ ix ≤ 1 := ⟨indicator_one_nonneg' A x, indicator_one_le_one' A x⟩
  have hNcast : ((B+1 : ℕ) : ℝ) = B + 1 := by push_cast; ring
  have h2 : 2 ≤ ((B+1 : ℕ) : ℝ) * ε / 3 := by
    have := (div_le_iff₀ hNpos).mp hN
    linarith
  by_contra hcon
  push Not at hcon
  have hkey : (ix + S) / ((B+1 : ℕ) : ℝ) - q =
      (ix + (S - B*p) + B*(p - q) - q) / ((B+1 : ℕ) : ℝ) := by
    rw [hNcast]; field_simp; ring
  rw [hkey, abs_div, abs_of_pos hNpos, lt_div_iff₀ hNpos] at hdev
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have habs : |ix + (S - B*p) + B*(p - q) - q| ≤ ix + |S - B*p| + B*|p - q| + q := by
    have h1 := abs_add_le (ix + (S - B*p) + B*(p - q)) (-q)
    have h2' := abs_add_le (ix + (S - B*p)) (B*(p - q))
    have h3 := abs_add_le ix (S - B*p)
    rw [abs_neg, abs_of_nonneg hq0] at h1
    rw [abs_mul, abs_of_nonneg hB] at h2'
    rw [abs_of_nonneg hix01.1] at h3
    rw [← sub_eq_add_neg] at h1
    linarith
  have hBp : B*|p - q| ≤ B*(ε/3) := mul_le_mul_of_nonneg_left hpq hB
  rw [hNcast] at h2 hcon hdev
  nlinarith

variable {Ω : Type*} [MeasurableSpace Ω]

omit [Fintype J] in
/-- Events depending on the data only have their data probability. -/
theorem experiment_fst (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)] (B n : ℕ) {T : Set Ω}
    (hT : MeasurableSet T) :
    experiment P L B n {z | z.1 ∈ T} = P n T := by
  have he : {z : Ω × (Fin B → J → ℝ) | z.1 ∈ T} = T ×ˢ univ := by ext z; simp
  rw [he, experiment, Measure.compProd_apply_prod hT MeasurableSet.univ]
  simp

/-- **Empirical frequencies of a continuity set converge**, for every
`B_n → ∞` and without any relation between `B_n` and the sample size. -/
theorem freq_tendsto (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → J → ℝ) (hX : ∀ n, Measurable (X n))
    (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q]
    (hsec : ConditionalContinuity P (fun n ω ↦ L n ω) Q)
    (B : ℕ → ℕ) (hB : Tendsto B atTop atTop) {A : Set (J → ℝ)} (hA : MeasurableSet A)
    (hfr : Q (frontier A) = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ experiment P L (B n) n
      {z | ε < |freq A (array (B n) (X n z.1) z.2) - Q.real A|}) atTop (𝓝 0) := by
  set q := Q.real A with hq
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hq1 : q ≤ 1 := measureReal_le_one
  have hN : Tendsto (fun n ↦ ((B n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hB)
  -- the Chebyshev term
  have hcheb : Tendsto (fun n ↦ ENNReal.ofReal (9 / (((B n + 1 : ℕ) : ℝ) * ε^2))) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (9 : ℝ) / ε^2)).div_atTop hN
    have h' : Tendsto (fun n ↦ 9 / (((B n + 1 : ℕ) : ℝ) * ε^2)) atTop (𝓝 0) := by
      refine h.congr (fun n ↦ ?_)
      field_simp
    simpa using ENNReal.tendsto_ofReal h'
  have hprob := hsec A hA hfr (ε/3) (by positivity)
  have hupper := hcheb.add hprob
  rw [add_zero] at hupper
  have hlarge : ∀ᶠ n in atTop, 2 / ((B n + 1 : ℕ) : ℝ) ≤ ε/3 := by
    have h2 : Tendsto (fun n ↦ 2 / ((B n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hN
    exact (h2.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < ε/3))).mono (fun n h ↦ h)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall (fun _ ↦ zero_le))
  filter_upwards [hlarge] with n hn
  have hmeasS : MeasurableSet {z : Ω × (Fin (B n) → J → ℝ) |
      ε < |freq A (array (B n) (X n z.1) z.2) - q|} :=
    measurableSet_lt measurable_const
      (((freq_array_measurable hA (B n) (X n) (hX n)).sub measurable_const).abs)
  set G : Set Ω := {ω | ε/3 < |(L n ω).real A - q|} with hG
  have hGm : MeasurableSet G :=
    measurableSet_lt measurable_const
      (((WeakRankJoint.kernel_real_measurable (L n) hA).sub measurable_const).abs)
  rw [experiment, Measure.compProd_apply hmeasS]
  calc (∫⁻ ω, (VectorReferenceKernel.rows (L n) (B n) ω)
          (Prod.mk ω ⁻¹' {z | ε < |freq A (array (B n) (X n z.1) z.2) - q|}) ∂P n)
      ≤ ∫⁻ ω, (ENNReal.ofReal (9 / (((B n + 1 : ℕ) : ℝ) * ε^2)) +
          G.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) ∂P n := by
        apply lintegral_mono
        intro ω
        dsimp only
        rw [VectorReferenceKernel.rows_apply]
        by_cases hω : ω ∈ G
        · rw [indicator_of_mem hω]
          exact prob_le_one.trans le_add_self
        · rw [indicator_of_notMem hω, add_zero]
          have hpq : |(L n ω).real A - q| ≤ ε/3 := le_of_not_gt hω
          have hsub : Prod.mk ω ⁻¹' {z : Ω × (Fin (B n) → J → ℝ) |
              ε < |freq A (array (B n) (X n z.1) z.2) - q|} ⊆
              {v | ((B n + 1 : ℕ) : ℝ) * ε / 3 ≤
                |(∑ b, A.indicator (fun _ ↦ (1 : ℝ)) (v b)) - (B n) * (L n ω).real A|} := by
            intro v hv
            exact freq_deviation (B n) (X n ω) v A ((L n ω).real A) q ε hq0 hq1 hpq hn hv
          refine (measure_mono hsub).trans ((count_chebyshev (L n ω) hA (B n)
            (by positivity : (0 : ℝ) < ((B n + 1 : ℕ) : ℝ) * ε / 3)).trans ?_)
          apply ENNReal.ofReal_le_ofReal
          have hNpos : (0 : ℝ) < ((B n + 1 : ℕ) : ℝ) := by positivity
          have hBN : ((B n : ℕ) : ℝ) ≤ ((B n + 1 : ℕ) : ℝ) := by push_cast; linarith
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hε2 : 0 < ε^2 := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hBN (le_of_lt (mul_pos hNpos hε2))]
    _ = ENNReal.ofReal (9 / (((B n + 1 : ℕ) : ℝ) * ε^2)) + P n G := by
        rw [lintegral_add_left measurable_const, lintegral_const, lintegral_indicator_const hGm,
          measure_univ, mul_one, one_mul]

end Probabilistic


section Growing

variable {J : Type*} [Fintype J] [Nonempty J] {Ω : Type*} [MeasurableSpace Ω]

omit [Fintype J] [Nonempty J] in
theorem col_set_measurable (j : J) (t : ℝ) : MeasurableSet {y : J → ℝ | y j < t} :=
  measurableSet_lt (measurable_pi_apply j) measurable_const

omit [Fintype J] [Nonempty J] in
theorem col_set_frontier (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q]
    (hcdf : ∀ j, Continuous (margCdf Q j)) (j : J) (t : ℝ) :
    Q (frontier {y : J → ℝ | y j < t}) = 0 := by
  refine measure_mono_null (frontier_lt_subset_eq (continuous_apply j) continuous_const) ?_
  have hcj : Continuous (PValues.cdfReal (Q.map (fun x : J → ℝ ↦ x j))) := hcdf j
  have hatom := WeakRankJoint.nullSingleton_of_cdf_continuous (Q.map (fun x : J → ℝ ↦ x j)) hcj
  have h := hatom.measure_singleton t
  rw [Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton t)] at h
  exact h

omit [Fintype J] [Nonempty J] in
theorem col_set_prob (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q]
    (hcdf : ∀ j, Continuous (margCdf Q j)) (j : J) (t : ℝ) :
    Q.real {y : J → ℝ | y j < t} = margCdf Q j t := by
  have hcj : Continuous (PValues.cdfReal (Q.map (fun x : J → ℝ ↦ x j))) := hcdf j
  have h := PValues.cdfReal_Iio (Q.map (fun x : J → ℝ ↦ x j)) hcj t
  rw [Measure.real, Measure.map_apply (measurable_pi_apply j) measurableSet_Iio] at h
  exact h

theorem min_set_measurable (Q : Measure (J → ℝ)) (hcdf : ∀ j, Continuous (margCdf Q j)) (s : ℝ) :
    MeasurableSet {y : J → ℝ | minTail Q y ≤ s} :=
  measurableSet_le (minTail_continuous Q hcdf).measurable measurable_const

theorem min_set_frontier (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q]
    (hcdf : ∀ j, Continuous (margCdf Q j)) (s : ℝ) :
    Q (frontier {y : J → ℝ | minTail Q y ≤ s}) = 0 := by
  refine measure_mono_null (frontier_le_subset_eq (minTail_continuous Q hcdf) continuous_const) ?_
  have hatom := minTail_atomless Q hcdf
  have h := hatom.measure_singleton s
  rw [Measure.map_apply (minTail_continuous Q hcdf).measurable (measurableSet_singleton s)] at h
  exact h

theorem min_set_prob (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q]
    (hcdf : ∀ j, Continuous (margCdf Q j)) (s : ℝ) :
    Q.real {y : J → ℝ | minTail Q y ≤ s} = minCdf Q s := by
  unfold minCdf PValues.cdfReal
  rw [Measure.real, Measure.real, Measure.map_apply (minTail_continuous Q hcdf).measurable
    measurableSet_Iic]
  rfl

/-- Finitely many vanishing probabilities have a vanishing union probability. -/
theorem finite_union_tendsto {ι : Type*} {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    (μ : (n : ℕ) → Measure (α n)) (I : Finset ι) (E : (n : ℕ) → ι → Set (α n))
    (h : ∀ i ∈ I, Tendsto (fun n ↦ μ n (E n i)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ μ n (⋃ i ∈ I, E n i)) atTop (𝓝 0) := by
  have hsum := tendsto_finsetSum I h
  simp only [Finset.sum_const_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) (fun n ↦ measure_biUnion_finset_le I (E n))

/-- **Growing-`B` calibration of the symmetric minimum-`p` rule.**  For every
sequence `B_n → ∞` and every `0 < α < 1`, `P(p̂_{n,min} ≤ α) → α`. -/
theorem growing_pvalue_tendsto (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → J → ℝ) (hX : ∀ n, Measurable (X n))
    (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q]
    (hprim : ContinuitySetConverges P X Q) (hsec : ConditionalContinuity P (fun n ω ↦ L n ω) Q)
    (hcdf : ∀ j, Continuous (margCdf Q j))
    (B : ℕ → ℕ) (hB : Tendsto B atTop atTop) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n ↦ (experiment P L (B n) n).real
      {z | ScaleRankLaw.pvalue (B n) (X n z.1, z.2) ≤ α}) atTop (𝓝 α) := by
  have hHc := minCdf_continuous Q hcdf
  have hHm : Monotone (minCdf Q) := PValues.cdfReal_mono _
  have hH0 : ∀ s, 0 ≤ minCdf Q s := PValues.cdfReal_nonneg _
  have hH1 : ∀ s, minCdf Q s ≤ 1 := PValues.cdfReal_le_one _
  have hHbot := PValues.tendsto_cdfReal_atBot (Q.map (minTail Q))
  have hHtop := PValues.tendsto_cdfReal_atTop (Q.map (minTail Q))
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η := min (ε/8) (min α (1-α) / 4) with hηdef
  have hηpos : 0 < η := lt_min (by positivity) (div_pos (lt_min hα0 (by linarith)) (by norm_num))
  have hη8 : η ≤ ε/8 := min_le_left _ _
  have hηα : η ≤ α/4 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hη1α : η ≤ (1-α)/4 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  obtain ⟨δ, hδ, -, hδH⟩ :=
    PValues.uniformly_continuous_of_limits (minCdf Q) hHm hHc hH0 hH1 hHbot hHtop hηpos
  -- finite grids
  have hgc : ∀ j, ∃ T : Finset ℝ, ∀ G : ℝ → ℝ, Monotone G → (∀ x, 0 ≤ G x) → (∀ x, G x ≤ 1) →
      (∀ t ∈ T, |G t - margCdf Q j t| ≤ δ/4) → ∀ x, |G x - margCdf Q j x| ≤ 2*(δ/4) :=
    fun j ↦ grid_bound (margCdf Q j) (PValues.cdfReal_mono _) (hcdf j)
      (PValues.cdfReal_nonneg _) (PValues.cdfReal_le_one _) (PValues.tendsto_cdfReal_atBot _)
      (PValues.tendsto_cdfReal_atTop _) (by positivity)
  choose T hT using hgc
  obtain ⟨S, hS⟩ := grid_bound (minCdf Q) hHm hHc hH0 hH1 hHbot hHtop
    (by positivity : (0 : ℝ) < η/2)
  -- the exceptional events
  set colBad : (n : ℕ) → Set (Ω × (Fin (B n) → J → ℝ)) := fun n ↦
    ⋃ jt ∈ (Finset.univ : Finset J).sigma T, {z | δ/4 <
      |freq {y : J → ℝ | y jt.1 < jt.2} (array (B n) (X n z.1) z.2) -
        Q.real {y : J → ℝ | y jt.1 < jt.2}|} with hcolBad
  set empBad : (n : ℕ) → Set (Ω × (Fin (B n) → J → ℝ)) := fun n ↦
    ⋃ s ∈ S, {z | η/2 < |freq {y | minTail Q y ≤ s} (array (B n) (X n z.1) z.2) -
      Q.real {y | minTail Q y ≤ s}|} with hempBad
  have hcol0 : Tendsto (fun n ↦ experiment P L (B n) n (colBad n)) atTop (𝓝 0) := by
    apply finite_union_tendsto (fun n ↦ experiment P L (B n) n)
    intro jt _
    exact freq_tendsto P X hX L Q hsec B hB (col_set_measurable jt.1 jt.2)
      (col_set_frontier Q hcdf jt.1 jt.2) (by positivity)
  have hemp0 : Tendsto (fun n ↦ experiment P L (B n) n (empBad n)) atTop (𝓝 0) := by
    apply finite_union_tendsto (fun n ↦ experiment P L (B n) n)
    intro s _
    exact freq_tendsto P X hX L Q hsec B hB (min_set_measurable Q hcdf s)
      (min_set_frontier Q hcdf s) (by positivity)
  have hbad0 : Tendsto (fun n ↦ (experiment P L (B n) n).real (colBad n ∪ empBad n))
      atTop (𝓝 0) := by
    have h := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hcol0.add hemp0) (fun _ ↦ zero_le) (fun n ↦ measure_union_le _ _)
    have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    simp only [Function.comp_def, ENNReal.toReal_zero] at h'
    exact h'
  -- the good event: the p-value is within `2η` of `H(M_0)`
  have hgood : ∀ n z, z ∉ colBad n ∪ empBad n →
      |ScaleRankLaw.pvalue (B n) (X n z.1, z.2) - minCdf Q (minTail Q (X n z.1))| ≤ η + η := by
    intro n z hz
    simp only [mem_union, not_or] at hz
    obtain ⟨hzc, hze⟩ := hz
    apply pvalue_close Q (B n) (X n z.1) z.2 (d := δ/2)
    · intro j t
      have hG := hT j (fun t ↦ freq {y : J → ℝ | y j < t} (array (B n) (X n z.1) z.2))
        (fun t t' htt' ↦ freq_mono (fun y (hy : y j < t) ↦ lt_of_lt_of_le hy htt') _)
        (fun t ↦ freq_nonneg _ _) (fun t ↦ freq_le_one _ _) ?_ t
      · linarith
      · intro t ht
        have hnot : z ∉ {z : Ω × (Fin (B n) → J → ℝ) | δ/4 <
            |freq {y : J → ℝ | y j < t} (array (B n) (X n z.1) z.2) -
              Q.real {y : J → ℝ | y j < t}|} := by
          intro hmem
          apply hzc
          simp only [hcolBad, mem_iUnion]
          exact ⟨⟨j, t⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ j, ht⟩, hmem⟩
        simp only [mem_ofPred_eq, not_lt] at hnot
        rwa [col_set_prob Q hcdf] at hnot
    · intro s
      have hG := hS (fun s ↦ freq {y | minTail Q y ≤ s} (array (B n) (X n z.1) z.2))
        (fun s s' hss' ↦ freq_mono (fun y (hy : minTail Q y ≤ s) ↦ hy.trans hss') _)
        (fun s ↦ freq_nonneg _ _) (fun s ↦ freq_le_one _ _) ?_ s
      · linarith
      · intro s hs
        have hnot : z ∉ {z : Ω × (Fin (B n) → J → ℝ) | η/2 <
            |freq {y | minTail Q y ≤ s} (array (B n) (X n z.1) z.2) -
              Q.real {y | minTail Q y ≤ s}|} := by
          intro hmem
          apply hze
          simp only [hempBad, mem_iUnion]
          exact ⟨s, hs, hmem⟩
        simp only [mem_ofPred_eq, not_lt] at hnot
        rwa [min_set_prob Q hcdf] at hnot
    · intro s s' hss'
      exact hδH s s' (by linarith)
  -- the primary probabilities
  have hprimc : ∀ c ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ (experiment P L (B n) n).real
      {z | minCdf Q (minTail Q (X n z.1)) ≤ c}) atTop (𝓝 c) := by
    intro c hc
    have hcont : Continuous (fun x ↦ minCdf Q (minTail Q x)) := hHc.comp (minTail_continuous Q hcdf)
    have hmeas : MeasurableSet {x : J → ℝ | minCdf Q (minTail Q x) ≤ c} :=
      measurableSet_le hcont.measurable measurable_const
    have h := hprim _ hmeas (minCdf_level_null Q hcdf c)
    rw [(minCdf_uniform Q hcdf hc).1] at h
    refine h.congr (fun n ↦ ?_)
    rw [Measure.real, Measure.real, ← experiment_fst P L (B n) n ((hX n) hmeas)]
    rfl
  have hup := hprimc (α + 2*η) ⟨by linarith, by linarith⟩
  have hlo := hprimc (α - 2*η) ⟨by linarith, by linarith⟩
  have hev1 := hup.eventually (gt_mem_nhds (by linarith : α + 2*η < α + 2*η + η))
  have hev2 := hlo.eventually (lt_mem_nhds (by linarith : α - 2*η - η < α - 2*η))
  have hev3 := hbad0.eventually (gt_mem_nhds hηpos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev1.and (hev2.and hev3))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN n hn
  have hsub1 : {z : Ω × (Fin (B n) → J → ℝ) | ScaleRankLaw.pvalue (B n) (X n z.1, z.2) ≤ α} ⊆
      {z | minCdf Q (minTail Q (X n z.1)) ≤ α + 2*η} ∪ (colBad n ∪ empBad n) := by
    intro z hz
    by_cases hb : z ∈ colBad n ∪ empBad n
    · exact Or.inr hb
    · left
      have hg := abs_le.mp (hgood n z hb)
      simp only [mem_ofPred_eq] at hz ⊢
      linarith
  have hsub2 : {z : Ω × (Fin (B n) → J → ℝ) | minCdf Q (minTail Q (X n z.1)) ≤ α - 2*η} ⊆
      {z | ScaleRankLaw.pvalue (B n) (X n z.1, z.2) ≤ α} ∪ (colBad n ∪ empBad n) := by
    intro z hz
    by_cases hb : z ∈ colBad n ∪ empBad n
    · exact Or.inr hb
    · left
      have hg := abs_le.mp (hgood n z hb)
      simp only [mem_ofPred_eq] at hz ⊢
      linarith
  have hu := (measureReal_mono (μ := experiment P L (B n) n) hsub1 (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  have hl := (measureReal_mono (μ := experiment P L (B n) n) hsub2 (measure_ne_top _ _)).trans
    (measureReal_union_le _ _)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Growing

end WeakRankGrowing
end ResidualProcesses
