import ResidualProcesses.AnchoredSupremum

/-! **Theorem `thm:power` (consistency under fixed alternatives).**

Abstract form. The primary Kolmogorov–Smirnov statistic `‖Ŵ_n‖` exceeds
`(c/2)√n` with probability tending to one under (P1)–(P3): a nonvanishing
mean function at a threshold `t_n`, pointwise concentration at `t_n`, and a
plug-in error of order `o_p(√n)`. The secondary statistic `‖Ŵ_n^#‖` is
conditionally tight, from the conditional supremum tail of the leading
secondary process (`lem:anchored-supremum`), the boundedness (P0) of the
fitted coefficient paths and (S1); this part does not use the null
hypothesis. Consequently the conditional `p`-value
`P_#{‖Ŵ_n‖ ≤ ‖Ŵ_n^#‖}` tends to zero in probability, and so does the Monte
Carlo `p`-value with any fixed number `B` of secondary draws.

The conditional tightness is stated in the `O_p` form: for all `η, η' > 0`
there is a radius `R` with `P{P_#{‖Ŵ^#‖ > R} > η} < η'` eventually. With
(P0) in its `O_p(1)` form this is the correct conclusion (compare entry 14
of `STATEMENT_CHANGES.md`), and it suffices for the `p`-value. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Finset
open scoped ENNReal NNReal BigOperators MatrixOrder

namespace ResidualProcesses
namespace Consistency

open BoundedProcesses PrimaryCorrection SecondaryProcesses StochasticBounds SecondaryIndicator

section Abstract

variable {Ω I : Type*} {Ξ : ℕ → Type*} [MeasurableSpace Ω] [∀ m, MeasurableSpace (Ξ m)]

/-- A coordinate is bounded by the supremum norm. -/
theorem abs_apply_le_norm (f : BoundedPath I) (i : I) : |f i| ≤ ‖f‖ := by
  have h := lp.norm_apply_le_norm ENNReal.top_ne_zero f i
  simpa only [Real.norm_eq_abs] using h

/-- The supremum norm exceeds `R` only if some coordinate does. -/
theorem exists_coord_of_norm_gt (f : BoundedPath I) {R : ℝ} (hR : 0 ≤ R) (h : R < ‖f‖) :
    ∃ i, R < |f i| := by
  have hd : R < dist f 0 := by rwa [dist_zero_right]
  obtain ⟨i, hi⟩ := (path_dist_gt_iff f 0 hR).1 hd
  exact ⟨i, by simpa using hi⟩

theorem tendsto_zero_of_subset_union₃ (P : Measure Ω) (A B C D : ℕ → Set Ω)
    (hsub : ∀ m, A m ⊆ B m ∪ C m ∪ D m)
    (hB : Tendsto (fun m ↦ P (B m)) atTop (𝓝 0))
    (hC : Tendsto (fun m ↦ P (C m)) atTop (𝓝 0))
    (hD : Tendsto (fun m ↦ P (D m)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ P (A m)) atTop (𝓝 0) :=
  transfer_off_bad P A (fun m ↦ B m ∪ C m) D hsub (transfer_off_bad P _ B C (fun _ ↦ le_rfl) hB hC) hD

/-- **The primary statistic diverges** under (P1)–(P3): on the complement of
three vanishing events, `‖Ŵ‖ ≥ |Ŵ(t_n)| ≥ (c/2)√n`. -/
theorem primary_statistic_diverges (P : Measure Ω) (N : ℕ → ℕ)
    (What Wstar : ℕ → Ω → BoundedPath I) (mfun : ℕ → Ω → I → ℝ) (tn : ℕ → Ω → I)
    (c : ℝ) (hc : 0 < c)
    (hP1 : Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0))
    (hP2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0))
    (hP3 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0)) :
    Tendsto (fun m ↦ P {ω | ‖What m ω‖ < (c/2)*Real.sqrt (N m)}) atTop (𝓝 0) := by
  apply tendsto_zero_of_subset_union₃ P _ (fun m ↦ {ω | |mfun m ω (tn m ω)| < c})
    (fun m ↦ {ω | c/4 < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|})
    (fun m ↦ {ω | c/4 < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) _ hP1
    (hP2 (c/4) (by positivity)) (hP3 (c/4) (by positivity))
  intro m ω hω
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon
  obtain ⟨⟨hm, hs⟩, hd⟩ := hcon
  change ‖What m ω‖ < (c/2)*Real.sqrt (N m) at hω
  set r := Real.sqrt (N m) with hr
  set a := Wstar m ω (tn m ω)
  set b := What m ω (tn m ω)
  set mm := mfun m ω (tn m ω)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  rcases hr0.lt_or_eq with hrpos | hrzero
  · -- `|a| ≥ (3c/4) r`
    have h1 : |a/r| ≥ |mm|-c/4 := by
      have := abs_sub_abs_le_abs_sub mm (a/r)
      rw [abs_sub_comm] at this
      linarith
    have h2 : |a| = r*|a/r| := by
      rw [abs_div, abs_of_pos hrpos]
      field_simp
    have h3 : (3*c/4)*r ≤ |a| := by
      rw [h2]
      nlinarith
    -- `|b − a| ≤ ‖What − Wstar‖ ≤ (c/4) r`
    have h4 : |b-a| ≤ ‖What m ω-Wstar m ω‖ := by
      have := abs_apply_le_norm (What m ω-Wstar m ω) (tn m ω)
      simpa using this
    have h5 : ‖What m ω-Wstar m ω‖ ≤ (c/4)*r := by
      rwa [div_le_iff₀ hrpos] at hd
    have h6 : (c/2)*r ≤ |b| := by
      have := abs_sub_abs_le_abs_sub a b
      rw [abs_sub_comm] at this
      linarith
    have h7 : |b| ≤ ‖What m ω‖ := abs_apply_le_norm _ _
    linarith
  · -- `r = 0`: the concentration bound forces `|mm| ≤ c/4 < c`
    rw [← hrzero, div_zero, zero_sub, abs_neg] at hs
    linarith

/-- **The secondary statistic is conditionally tight**, in the `O_p` form,
from the conditional supremum tail of the leading process, (P0) and (S1).
No null hypothesis is used. -/
theorem secondary_statistic_tight (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : (m : ℕ) → Measure (Ξ m)) [∀ m, IsProbabilityMeasure (ν m)]
    {q : Type*} [Fintype q]
    (Wlead : (m : ℕ) → Ω → Ξ m → BoundedPath I) (Ahat : ℕ → Ω → q → BoundedPath I)
    (Ssharp Tsharp : (m : ℕ) → Ω → Ξ m → q → ℝ) (Bad : ℕ → Set Ω)
    (hBad : Tendsto (fun m ↦ P (Bad m)) atTop (𝓝 0))
    (hsup : ∀ m ω, ω ∉ Bad m → ∀ K : ℕ,
      ν m {ξ | ∃ s, 96*(K:ℝ)+160 < |Wlead m ω ξ s|} ≤ ENNReal.ofReal (60/(2:ℝ)^K))
    (hA : Bounded (fun _ ↦ P) Ahat)
    (hS1t : ∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0))
    (hS1l : ∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0)) :
    ∀ η η' : ℝ, 0 < η → 0 < η' → ∃ R : ℝ, ∀ᶠ m in atTop, P {ω | ENNReal.ofReal η <
      ν m {ξ | R < ‖Wlead m ω ξ-correction (Ahat m ω) (Ssharp m ω ξ)‖}} <
      ENNReal.ofReal η' := by
  intro η η' hη hη'
  -- the chaining level
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (180/η) (by norm_num : (1:ℝ) < 2)
  have hK' : 60/(2:ℝ)^K < η/3 := by
    rw [div_lt_iff₀ (by positivity)]
    have : 180/η < (2:ℝ)^K := hK
    rw [div_lt_iff₀ hη] at this
    linarith
  set R₁ : ℝ := 96*(K:ℝ)+160 with hR₁
  have hR₁0 : 0 ≤ R₁ := by rw [hR₁]; positivity
  -- the score level and the coefficient bound
  obtain ⟨M, hM⟩ := hS1t (η/3) (by positivity)
  set M' : ℝ := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  obtain ⟨B, hB0, hB⟩ := hA (η'/4) (by positivity)
  have hlin := hS1l 1 (η/3) one_pos (by positivity)
  set c : ℝ := (Fintype.card q : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  refine ⟨R₁+c*B*(M'+1), ?_⟩
  have hev1 := hBad.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < η'/4)))
  have hev2 := hM.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < η'/4)))
  have hev3 := hlin.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < η'/4)))
  filter_upwards [hev1, hev2, hev3, hB] with m h1 h2 h3 h4
  -- the bad event is contained in four events of small probability
  have hsub : {ω | ENNReal.ofReal η <
      ν m {ξ | R₁+c*B*(M'+1) < ‖Wlead m ω ξ-correction (Ahat m ω) (Ssharp m ω ξ)‖}} ⊆
      Bad m ∪ {ω | B < ‖Ahat m ω‖} ∪
      {ω | ENNReal.ofReal (η/3) < ν m {ξ | M < ‖Tsharp m ω ξ‖}} ∪
      {ω | ENNReal.ofReal (η/3) < ν m {ξ | 1 < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon
    obtain ⟨⟨⟨hbad, hAb⟩, hT⟩, hS⟩ := hcon
    change ENNReal.ofReal η < _ at hω
    have hpath : {ξ | R₁+c*B*(M'+1) < ‖Wlead m ω ξ-correction (Ahat m ω) (Ssharp m ω ξ)‖} ⊆
        {ξ | ∃ s, R₁ < |Wlead m ω ξ s|} ∪ {ξ | M < ‖Tsharp m ω ξ‖} ∪
        {ξ | 1 < ‖Ssharp m ω ξ-Tsharp m ω ξ‖} := by
      intro ξ hξ
      by_contra hξc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_exists] at hξc
      obtain ⟨⟨hlead, hTξ⟩, hSξ⟩ := hξc
      change R₁+c*B*(M'+1) < _ at hξ
      have hW : ‖Wlead m ω ξ‖ ≤ R₁ := by
        by_contra hgt
        obtain ⟨s, hs⟩ := exists_coord_of_norm_gt _ hR₁0 (not_le.mp hgt)
        exact absurd hs (not_lt.mpr (hlead s))
      have hSn : ‖Ssharp m ω ξ‖ ≤ M'+1 := by
        have := norm_le_norm_add_norm_sub' (Ssharp m ω ξ) (Tsharp m ω ξ)
        have hTM : ‖Tsharp m ω ξ‖ ≤ M' := hTξ.trans (le_max_left _ _)
        linarith
      have hcorr : ‖correction (Ahat m ω) (Ssharp m ω ξ)‖ ≤ c*B*(M'+1) := by
        calc
          _ ≤ c*‖Ahat m ω‖*‖Ssharp m ω ξ‖ := correction_norm_le _ _
          _ ≤ c*B*(M'+1) := by gcongr
      have := norm_sub_le (Wlead m ω ξ) (correction (Ahat m ω) (Ssharp m ω ξ))
      linarith
    have hbound : ν m {ξ | R₁+c*B*(M'+1) <
        ‖Wlead m ω ξ-correction (Ahat m ω) (Ssharp m ω ξ)‖} ≤ ENNReal.ofReal η := by
      calc
        _ ≤ ν m ({ξ | ∃ s, R₁ < |Wlead m ω ξ s|} ∪ {ξ | M < ‖Tsharp m ω ξ‖}) +
            ν m {ξ | 1 < ‖Ssharp m ω ξ-Tsharp m ω ξ‖} :=
          (measure_mono hpath).trans (measure_union_le _ _)
        _ ≤ (ν m {ξ | ∃ s, R₁ < |Wlead m ω ξ s|} + ν m {ξ | M < ‖Tsharp m ω ξ‖}) +
            ν m {ξ | 1 < ‖Ssharp m ω ξ-Tsharp m ω ξ‖} := by
          gcongr
          exact measure_union_le _ _
        _ ≤ (ENNReal.ofReal (η/3)+ENNReal.ofReal (η/3))+ENNReal.ofReal (η/3) :=
          add_le_add (add_le_add
            ((hsup m ω hbad K).trans (ENNReal.ofReal_le_ofReal hK'.le)) hT) hS
        _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
    exact absurd hω (not_lt.mpr hbound)
  calc
    _ ≤ P (Bad m ∪ {ω | B < ‖Ahat m ω‖} ∪
        {ω | ENNReal.ofReal (η/3) < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) +
        P {ω | ENNReal.ofReal (η/3) < ν m {ξ | 1 < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ (P (Bad m ∪ {ω | B < ‖Ahat m ω‖}) +
        P {ω | ENNReal.ofReal (η/3) < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) +
        P {ω | ENNReal.ofReal (η/3) < ν m {ξ | 1 < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}} := by
      gcongr
      exact measure_union_le _ _
    _ ≤ ((P (Bad m)+P {ω | B < ‖Ahat m ω‖}) +
        P {ω | ENNReal.ofReal (η/3) < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) +
        P {ω | ENNReal.ofReal (η/3) < ν m {ξ | 1 < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}} := by
      gcongr
      exact measure_union_le _ _
    _ < ((ENNReal.ofReal (η'/4)+ENNReal.ofReal (η'/4))+ENNReal.ofReal (η'/4))+
        ENNReal.ofReal (η'/4) :=
      ENNReal.add_lt_add (ENNReal.add_lt_add (ENNReal.add_lt_add h1 h4) h2) h3
    _ = ENNReal.ofReal η' := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- **The conditional `p`-value tends to zero in probability** when the
primary statistic diverges and the secondary statistic is conditionally
tight. -/
theorem pvalue_tendsto_zero (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : (m : ℕ) → Measure (Ξ m)) [∀ m, IsProbabilityMeasure (ν m)] (N : ℕ → ℕ)
    (What : ℕ → Ω → BoundedPath I) (Wsec : (m : ℕ) → Ω → Ξ m → BoundedPath I)
    (c : ℝ) (hc : 0 < c)
    (hN : Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop)
    (hprim : Tendsto (fun m ↦ P {ω | ‖What m ω‖ < (c/2)*Real.sqrt (N m)}) atTop (𝓝 0))
    (htight : ∀ η η' : ℝ, 0 < η → 0 < η' → ∃ R : ℝ, ∀ᶠ m in atTop,
      P {ω | ENNReal.ofReal η < ν m {ξ | R < ‖Wsec m ω ξ‖}} < ENNReal.ofReal η') :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal ε < ν m {ξ | ‖What m ω‖ ≤ ‖Wsec m ω ξ‖}}) atTop (𝓝 0) := by
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  obtain ⟨η', hη', hle⟩ : ∃ η' : ℝ, 0 < η' ∧ ENNReal.ofReal η' ≤ δ := by
    by_cases htop : δ = ∞
    · exact ⟨1, one_pos, by simp [htop]⟩
    · exact ⟨δ.toReal, ENNReal.toReal_pos hδ.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
  obtain ⟨R, hR⟩ := htight ε (η'/2) hε (by positivity)
  have hbig : ∀ᶠ m in atTop, R+1 ≤ (c/2)*Real.sqrt (N m) :=
    (hN.const_mul_atTop (by positivity : 0 < c/2)).eventually_ge_atTop (R+1)
  have hprim' := hprim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < η'/2)))
  filter_upwards [hR, hbig, hprim'] with m h1 h2 h3
  have hsub : {ω | ENNReal.ofReal ε < ν m {ξ | ‖What m ω‖ ≤ ‖Wsec m ω ξ‖}} ⊆
      {ω | ‖What m ω‖ < (c/2)*Real.sqrt (N m)} ∪
      {ω | ENNReal.ofReal ε < ν m {ξ | R < ‖Wsec m ω ξ‖}} := by
    intro ω hω
    by_cases hsmall : ‖What m ω‖ < (c/2)*Real.sqrt (N m)
    · exact Or.inl hsmall
    · right
      have hsmall := not_lt.mp hsmall
      change ENNReal.ofReal ε < _ at hω
      refine lt_of_lt_of_le hω (measure_mono ?_)
      intro ξ hξ
      change ‖What m ω‖ ≤ ‖Wsec m ω ξ‖ at hξ
      change R < ‖Wsec m ω ξ‖
      linarith
  calc
    _ ≤ P {ω | ‖What m ω‖ < (c/2)*Real.sqrt (N m)} +
        P {ω | ENNReal.ofReal ε < ν m {ξ | R < ‖Wsec m ω ξ‖}} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (η'/2)+ENNReal.ofReal (η'/2) := add_le_add h3.le h1.le
    _ = ENNReal.ofReal η' := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    _ ≤ δ := hle

/-- The Monte Carlo `p`-value with `B` independent secondary draws. -/
noncomputable def mcPValue {Ξ : Type*} (B : ℕ) (T : ℝ) (S : Ξ → ℝ) (ξs : Fin B → Ξ) : ℝ := by
  classical
  exact (1+((univ : Finset (Fin B)).filter (fun b ↦ T ≤ S (ξs b))).card)/((B:ℝ)+1)

/-- If no secondary draw reaches the primary statistic, the Monte Carlo
`p`-value is `1/(B+1)`. -/
theorem mcPValue_le_of_none {Ξ : Type*} (B : ℕ) (T : ℝ) (S : Ξ → ℝ) (ξs : Fin B → Ξ)
    (α : ℝ) (hα : 1 ≤ α*((B:ℝ)+1)) (h : ∀ b, S (ξs b) < T) : mcPValue B T S ξs ≤ α := by
  classical
  unfold mcPValue
  have hcard : ((univ : Finset (Fin B)).filter (fun b ↦ T ≤ S (ξs b))).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro b _
    exact not_le.mpr (h b)
  rw [div_le_iff₀ (by positivity)]
  simp only [hcard, Nat.cast_zero, add_zero]
  linarith

/-- **The Monte Carlo `p`-value rejects with probability tending to one**
at any level `α` with `α(B+1) ≥ 1`: the conditional probability that some
of the `B` draws reaches the primary statistic is at most `B` times the
conditional `p`-value. -/
theorem mc_pvalue_rejects (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : (m : ℕ) → Measure (Ξ m)) [∀ m, IsProbabilityMeasure (ν m)]
    (What : ℕ → Ω → BoundedPath I) (Wsec : (m : ℕ) → Ω → Ξ m → BoundedPath I)
    (hp : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal ε < ν m {ξ | ‖What m ω‖ ≤ ‖Wsec m ω ξ‖}}) atTop (𝓝 0))
    (B : ℕ) (α : ℝ) (hα : 1 ≤ α*((B:ℝ)+1)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      Measure.pi (fun _ : Fin B ↦ ν m) {ξs | α < mcPValue B ‖What m ω‖
        (fun ξ ↦ ‖Wsec m ω ξ‖) ξs}}) atTop (𝓝 0) := by
  intro ε hε
  by_cases hB : B = 0
  · subst hB
    have hempty (m : ℕ) (ω : Ω) : {ξs : Fin 0 → Ξ m | α < mcPValue 0 ‖What m ω‖
        (fun ξ ↦ ‖Wsec m ω ξ‖) ξs} = ∅ := by
      ext ξs
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact mcPValue_le_of_none 0 _ _ ξs α hα (fun b ↦ b.elim0)
    simp only [hempty, measure_empty, not_lt_zero', Set.ofPred_false, measure_empty]
    exact tendsto_const_nhds
  have hBpos : (0:ℝ) < B := by exact_mod_cast Nat.pos_of_ne_zero hB
  have h := hp (ε/B) (by positivity)
  apply (tendsto_order.2 ⟨fun _ h ↦ absurd h (not_lt.mpr zero_le), fun δ hδ ↦ ?_⟩)
  have hev := h.eventually (gt_mem_nhds hδ)
  filter_upwards [hev] with m hm
  apply lt_of_le_of_lt (measure_mono ?_) hm
  intro ω hω
  change ENNReal.ofReal ε < _ at hω
  change ENNReal.ofReal (ε/B) < _
  -- the union bound over the `B` draws
  have hsub : {ξs : Fin B → Ξ m | α < mcPValue B ‖What m ω‖ (fun ξ ↦ ‖Wsec m ω ξ‖) ξs} ⊆
      ⋃ b : Fin B, (fun ξs : Fin B → Ξ m ↦ ξs b) ⁻¹' {ξ | ‖What m ω‖ ≤ ‖Wsec m ω ξ‖} := by
    intro ξs hξs
    by_contra hcon
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_le] at hcon
    exact absurd (mcPValue_le_of_none B _ _ ξs α hα hcon) (not_le.mpr hξs)
  have hunion : Measure.pi (fun _ : Fin B ↦ ν m) {ξs | α < mcPValue B ‖What m ω‖
      (fun ξ ↦ ‖Wsec m ω ξ‖) ξs} ≤ (B:ℝ≥0∞)*ν m {ξ | ‖What m ω‖ ≤ ‖Wsec m ω ξ‖} := by
    calc
      _ ≤ ∑ b : Fin B, Measure.pi (fun _ : Fin B ↦ ν m)
          ((fun ξs : Fin B → Ξ m ↦ ξs b) ⁻¹' {ξ | ‖What m ω‖ ≤ ‖Wsec m ω ξ‖}) :=
        (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
      _ ≤ ∑ _b : Fin B, ν m {ξ | ‖What m ω‖ ≤ ‖Wsec m ω ξ‖} := by
        apply sum_le_sum
        intro b _
        have hmp := measurePreserving_eval (fun _ : Fin B ↦ ν m) b
        calc
          _ ≤ (Measure.pi (fun _ : Fin B ↦ ν m)).map (Function.eval b)
              {ξ | ‖What m ω‖ ≤ ‖Wsec m ω ξ‖} :=
            Measure.le_map_apply hmp.measurable.aemeasurable _
          _ = _ := by rw [hmp.map_eq]
      _ = _ := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  by_contra hle
  have hle := not_lt.mp hle
  have : ENNReal.ofReal ε < (B:ℝ≥0∞)*ν m {ξ | ‖What m ω‖ ≤ ‖Wsec m ω ξ‖} := hω.trans_le hunion
  have hεB : ENNReal.ofReal ε = (B:ℝ≥0∞)*ENNReal.ofReal (ε/B) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [hεB] at this
  have hBne : (B:ℝ≥0∞) ≠ 0 := by exact_mod_cast hB
  have hBtop : (B:ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top B
  exact absurd ((ENNReal.mul_le_mul_iff_right hBne hBtop).mpr hle) (not_le.mpr this)

/-- Conditional tightness transfers to a process that agrees with the
given one outside a vanishing exceptional event. -/
theorem tight_transfer_off_bad (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : (m : ℕ) → Measure (Ξ m)) (X Y : (m : ℕ) → Ω → Ξ m → BoundedPath I)
    (Bad : ℕ → Set Ω) (hBad : Tendsto (fun m ↦ P (Bad m)) atTop (𝓝 0))
    (heq : ∀ m ω, ω ∉ Bad m → ∀ ξ, X m ω ξ = Y m ω ξ)
    (hY : ∀ η η' : ℝ, 0 < η → 0 < η' → ∃ R : ℝ, ∀ᶠ m in atTop,
      P {ω | ENNReal.ofReal η < ν m {ξ | R < ‖Y m ω ξ‖}} < ENNReal.ofReal η') :
    ∀ η η' : ℝ, 0 < η → 0 < η' → ∃ R : ℝ, ∀ᶠ m in atTop,
      P {ω | ENNReal.ofReal η < ν m {ξ | R < ‖X m ω ξ‖}} < ENNReal.ofReal η' := by
  intro η η' hη hη'
  obtain ⟨R, hR⟩ := hY η (η'/2) hη (by positivity)
  refine ⟨R, ?_⟩
  have hev := hBad.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < η'/2)))
  filter_upwards [hR, hev] with m h1 h2
  have hsub : {ω | ENNReal.ofReal η < ν m {ξ | R < ‖X m ω ξ‖}} ⊆
      Bad m ∪ {ω | ENNReal.ofReal η < ν m {ξ | R < ‖Y m ω ξ‖}} := by
    intro ω hω
    by_cases hb : ω ∈ Bad m
    · exact Or.inl hb
    · right
      have hfun : (fun ξ ↦ X m ω ξ) = fun ξ ↦ Y m ω ξ := funext (heq m ω hb)
      change ENNReal.ofReal η < ν m {ξ | R < ‖X m ω ξ‖} at hω
      change ENNReal.ofReal η < ν m {ξ | R < ‖Y m ω ξ‖}
      simpa only [hfun] using hω
  calc
    _ ≤ P (Bad m)+P {ω | ENNReal.ofReal η < ν m {ξ | R < ‖Y m ω ξ‖}} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ < ENNReal.ofReal (η'/2)+ENNReal.ofReal (η'/2) := ENNReal.add_lt_add h2 h1
    _ = ENNReal.ofReal η' := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end Abstract

section Concrete

open LMMOracle GeneralProjection LMMWhitening LMMGlobalOracle RandomLMMKernels SmoothWeights

variable {Ω I q : Type*} {E : ℕ → Type*} [MeasurableSpace Ω] [Fintype q] [DecidableEq q]

/-- The hypotheses shared by the four concrete versions: (S0), (P0), (S1),
(P1)–(P3) and `√n → ∞`; the conclusion is the vanishing of the conditional
`p`-value of the Kolmogorov–Smirnov test. -/
theorem consistency_of_secondary (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ)
    (Wlead Wsec : (m : ℕ) → Ω → (Fin (N m) → ℝ) → BoundedPath I)
    (Ahat : ℕ → Ω → q → BoundedPath I)
    (Ssharp Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ) (Bad : ℕ → Set Ω)
    (What Wstar : ℕ → Ω → BoundedPath I) (mfun : ℕ → Ω → I → ℝ) (tn : ℕ → Ω → I)
    (c : ℝ) (hc : 0 < c)
    (hBad : Tendsto (fun m ↦ P (Bad m)) atTop (𝓝 0))
    (hsup : ∀ m ω, ω ∉ Bad m → ∀ K : ℕ, standardNormalLaw (Fin (N m))
      {ξ | ∃ s, 96*(K:ℝ)+160 < |Wlead m ω ξ s|} ≤ ENNReal.ofReal (60/(2:ℝ)^K))
    (hid : ∀ m ω, ω ∉ Bad m → ∀ ξ, Wsec m ω ξ = Wlead m ω ξ-correction (Ahat m ω) (Ssharp m ω ξ))
    (hA : Bounded (fun _ ↦ P) Ahat)
    (hS1t : ∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < standardNormalLaw (Fin (N m)) {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0))
    (hS1l : ∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < standardNormalLaw (Fin (N m))
        {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0))
    (hN : Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop)
    (hP1 : Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0))
    (hP2 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0))
    (hP3 : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      standardNormalLaw (Fin (N m)) {ξ | ‖What m ω‖ ≤ ‖Wsec m ω ξ‖}}) atTop (𝓝 0) := by
  apply pvalue_tendsto_zero P (fun m ↦ standardNormalLaw (Fin (N m))) N What Wsec c hc hN
    (primary_statistic_diverges P N What Wstar mfun tn c hc hP1 hP2 hP3)
  exact tight_transfer_off_bad P _ Wsec
    (fun m ω ξ ↦ Wlead m ω ξ-correction (Ahat m ω) (Ssharp m ω ξ)) Bad hBad hid
    (secondary_statistic_tight P _ Wlead Ahat Ssharp Tsharp Bad hBad hsup hA hS1t hS1l)

/-- **Theorem `thm:power` for the `O_S` indicator process.** The secondary
process is the paper's construction from the Gaussian pseudo-outcome, GLS
re-estimation and the primary fitted ordering; the null hypothesis is not
assumed. -/
theorem consistency_projected_indicator (t : I → ℝ) (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ)
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (What Wstar : ℕ → Ω → BoundedPath I) (mfun : ℕ → Ω → I → ℝ) (tn : ℕ → Ω → I)
    (c : ℝ) (hc : 0 < c) :
    let Qm := fun m ω ↦ residualMatrix (G m (D m ω))
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wsec := fun m ω ξ ↦ oraclePath t (uhat m ω)
      (secondaryMarks (Qm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ oraclePath t (uhat m ω)
      (coefficientMarks (Qm m ω) (Xd m (D m ω)) (σhat m ω) j)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    -- (S0)
    Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0) →
    -- (P0)
    Bounded (fun _ ↦ P) Ahat →
    -- (S1)
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    (∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    -- growing sample and (P1)–(P3)
    Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop →
    Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0)) →
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      ν m {ξ | ‖What m ω‖ ≤ ‖Wsec m ω ξ‖}}) atTop (𝓝 0) := by
  intro Qm Vhat Wsec Ssharp Ahat ν hfit hA hS1t hS1l hN hP1 hP2 hP3
  let Bad : ℕ → Set Ω := fun m ↦ {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}
  have hgood (m : ℕ) (ω : Ω) (hω : ω ∉ Bad m) : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
    by_contra h
    exact hω h
  exact consistency_of_secondary P N
    (fun m ω ξ ↦ oraclePath t (uhat m ω) (leadingMarks (Qm m ω) (Vhat m ω) ξ))
    Wsec Ahat Ssharp Tsharp Bad What Wstar mfun tn c hc hfit
    (fun m ω hω K ↦ AnchoredSupremum.leading_projected_sup_tail t (G m (D m ω)) (Λhat m ω)
      (hgood m ω hω).2 (uhat m ω) K)
    (fun m ω hω ξ ↦ path_identity (oracleLinear t (uhat m ω)) _ _ _ _ _ (hgood m ω hω).1.ne' ξ)
    hA hS1t hS1l hN hP1 hP2 hP3

/-- **Theorem `thm:power` for the `F` indicator process.** -/
theorem consistency_whitened_indicator (t : I → ℝ) (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ)
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (What Wstar : ℕ → Ω → BoundedPath I) (mfun : ℕ → Ω → I → ℝ) (tn : ℕ → Ω → I)
    (c : ℝ) (hc : 0 < c) :
    let Bm := fun m ω ↦ whitening (G m (D m ω)) (Λhat m ω)
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wsec := fun m ω ξ ↦ oraclePath t (uhat m ω)
      (secondaryMarks (Bm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ oraclePath t (uhat m ω)
      (coefficientMarks (Bm m ω) (Xd m (D m ω)) (σhat m ω) j)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0) →
    Bounded (fun _ ↦ P) Ahat →
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    (∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop →
    Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0)) →
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      ν m {ξ | ‖What m ω‖ ≤ ‖Wsec m ω ξ‖}}) atTop (𝓝 0) := by
  intro Bm Vhat Wsec Ssharp Ahat ν hfit hA hS1t hS1l hN hP1 hP2 hP3
  let Bad : ℕ → Set Ω := fun m ↦ {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}
  have hgood (m : ℕ) (ω : Ω) (hω : ω ∉ Bad m) : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
    by_contra h
    exact hω h
  exact consistency_of_secondary P N
    (fun m ω ξ ↦ oraclePath t (uhat m ω) (leadingMarks (Bm m ω) (Vhat m ω) ξ))
    Wsec Ahat Ssharp Tsharp Bad What Wstar mfun tn c hc hfit
    (fun m ω hω K ↦ AnchoredSupremum.leading_whitened_sup_tail t (G m (D m ω)) (Λhat m ω)
      (hgood m ω hω).2 (uhat m ω) K)
    (fun m ω hω ξ ↦ path_identity (oracleLinear t (uhat m ω)) _ _ _ _ _ (hgood m ω hω).1.ne' ξ)
    hA hS1t hS1l hN hP1 hP2 hP3

/-- **Theorem `thm:power` for the `O_S` smooth-weight process** (finite `λ`). -/
theorem consistency_projected_smooth (w : Weight) (t : I → ℝ) (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ)
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (What Wstar : ℕ → Ω → BoundedPath I) (mfun : ℕ → Ω → I → ℝ) (tn : ℕ → Ω → I)
    (c : ℝ) (hc : 0 < c) :
    let Qm := fun m ω ↦ residualMatrix (G m (D m ω))
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wsec := fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω)
      (secondaryMarks (Qm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ SmoothMatrices.path w t (uhat m ω)
      (coefficientMarks (Qm m ω) (Xd m (D m ω)) (σhat m ω) j)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0) →
    Bounded (fun _ ↦ P) Ahat →
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    (∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop →
    Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0)) →
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      ν m {ξ | ‖What m ω‖ ≤ ‖Wsec m ω ξ‖}}) atTop (𝓝 0) := by
  intro Qm Vhat Wsec Ssharp Ahat ν hfit hA hS1t hS1l hN hP1 hP2 hP3
  let Bad : ℕ → Set Ω := fun m ↦ {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}
  have hgood (m : ℕ) (ω : Ω) (hω : ω ∉ Bad m) : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
    by_contra h
    exact hω h
  exact consistency_of_secondary P N
    (fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω) (leadingMarks (Qm m ω) (Vhat m ω) ξ))
    Wsec Ahat Ssharp Tsharp Bad What Wstar mfun tn c hc hfit
    (fun m ω hω K ↦ AnchoredSupremum.leading_smooth_projected_sup_tail w t (G m (D m ω))
      (Λhat m ω) (hgood m ω hω).2 (uhat m ω) K)
    (fun m ω hω ξ ↦ path_identity (SecondarySmooth.smoothLinear w t (uhat m ω)) _ _ _ _ _
      (hgood m ω hω).1.ne' ξ)
    hA hS1t hS1l hN hP1 hP2 hP3

/-- **Theorem `thm:power` for the `F` smooth-weight process** (finite `λ`). -/
theorem consistency_whitened_smooth (w : Weight) (t : I → ℝ) (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ)
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (What Wstar : ℕ → Ω → BoundedPath I) (mfun : ℕ → Ω → I → ℝ) (tn : ℕ → Ω → I)
    (c : ℝ) (hc : 0 < c) :
    let Bm := fun m ω ↦ whitening (G m (D m ω)) (Λhat m ω)
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wsec := fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω)
      (secondaryMarks (Bm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ SmoothMatrices.path w t (uhat m ω)
      (coefficientMarks (Bm m ω) (Xd m (D m ω)) (σhat m ω) j)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0) →
    Bounded (fun _ ↦ P) Ahat →
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    (∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop →
    Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0)) →
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      ν m {ξ | ‖What m ω‖ ≤ ‖Wsec m ω ξ‖}}) atTop (𝓝 0) := by
  intro Bm Vhat Wsec Ssharp Ahat ν hfit hA hS1t hS1l hN hP1 hP2 hP3
  let Bad : ℕ → Set Ω := fun m ↦ {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}
  have hgood (m : ℕ) (ω : Ω) (hω : ω ∉ Bad m) : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
    by_contra h
    exact hω h
  exact consistency_of_secondary P N
    (fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω) (leadingMarks (Bm m ω) (Vhat m ω) ξ))
    Wsec Ahat Ssharp Tsharp Bad What Wstar mfun tn c hc hfit
    (fun m ω hω K ↦ AnchoredSupremum.leading_smooth_whitened_sup_tail w t (G m (D m ω))
      (Λhat m ω) (hgood m ω hω).2 (uhat m ω) K)
    (fun m ω hω ξ ↦ path_identity (SecondarySmooth.smoothLinear w t (uhat m ω)) _ _ _ _ _
      (hgood m ω hω).1.ne' ξ)
    hA hS1t hS1l hN hP1 hP2 hP3

end Concrete

end Consistency
end ResidualProcesses
