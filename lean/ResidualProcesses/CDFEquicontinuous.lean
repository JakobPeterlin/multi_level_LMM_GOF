import ResidualProcesses.PValues

/-! Equicontinuous test functions against the empirical measure (Proposition
`prop:pvalues`, part (ii), the Cramér--von Mises statistic).

The limit law `ρ` on the line has a continuous distribution function `Φ`.
The line is cut into finitely many cells on which `Φ` varies by at most `δ²`,
each cell being the difference of two open upper sets `{Φ > u}`; a test
function `g` that is uniformly continuous for the cdf semimetric
`(x, x') ↦ √|Φ x − Φ x'|` is then within `ε` of a step function constant on
the cells, and the step function integrates against two probability measures
with `η`-close distribution functions to `η`-close values.  Applied to the
empirical measure of the fitted values this gives the deterministic bound
`equicontinuous_average_close` and its stochastic form
`equicontinuous_convergence_of_cdf`. -/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace ResidualProcesses
namespace CDFEquicontinuous

open PValues

/-! ### Closed lower sets on the line -/

/-- A closed lower set of the line is empty, the whole line, or a closed half-line. -/
theorem closed_lowerSet_cases (S : Set ℝ) (hS : IsClosed S)
    (hL : ∀ x ∈ S, ∀ y, y ≤ x → y ∈ S) :
    S = ∅ ∨ S = Set.univ ∨ ∃ q, S = Set.Iic q := by
  by_cases hne : S = ∅
  · exact Or.inl hne
  have hne' : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  by_cases hbdd : BddAbove S
  · refine Or.inr (Or.inr ⟨sSup S, ?_⟩)
    ext x
    constructor
    · intro hx
      exact le_csSup hbdd hx
    · intro hx
      rcases lt_or_eq_of_le (Set.mem_Iic.mp hx) with hlt | heq
      · obtain ⟨a, ha, hxa⟩ := exists_lt_of_lt_csSup hne' hlt
        exact hL a ha x hxa.le
      · rw [heq]
        exact hS.csSup_mem hne' hbdd
  · refine Or.inr (Or.inl ?_)
    ext x
    refine ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ ?_⟩
    obtain ⟨a, ha, hxa⟩ := not_bddAbove_iff.mp hbdd x
    exact hL a ha x hxa.le

/-- Two probability measures with `η`-close distribution functions give `η`-close
masses to every closed lower set. -/
theorem abs_measureReal_sub_le_of_lowerSet (μ ρ : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ρ] {η : ℝ}
    (hclose : ∀ x, |μ.real (Set.Iic x) - ρ.real (Set.Iic x)| ≤ η)
    (S : Set ℝ) (hS : IsClosed S) (hL : ∀ x ∈ S, ∀ y, y ≤ x → y ∈ S) :
    |μ.real S - ρ.real S| ≤ η := by
  have hη : 0 ≤ η := (abs_nonneg _).trans (hclose 0)
  rcases closed_lowerSet_cases S hS hL with h | h | ⟨q, h⟩
  · simp [h, hη]
  · simp [h, hη]
  · rw [h]
    exact hclose q

/-- The complement version: masses of open upper sets are `η`-close. -/
theorem abs_measureReal_compl_sub_le (μ ρ : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ρ] {η : ℝ}
    (hclose : ∀ x, |μ.real (Set.Iic x) - ρ.real (Set.Iic x)| ≤ η)
    (S : Set ℝ) (hS : IsClosed S) (hL : ∀ x ∈ S, ∀ y, y ≤ x → y ∈ S) :
    |μ.real Sᶜ - ρ.real Sᶜ| ≤ η := by
  have h := abs_measureReal_sub_le_of_lowerSet μ ρ hclose S hS hL
  have hu1 : μ.real Set.univ = 1 := by simp
  have hu2 : ρ.real Set.univ = 1 := by simp
  rw [measureReal_compl hS.measurableSet, measureReal_compl hS.measurableSet, hu1, hu2,
    show (1 - μ.real S) - (1 - ρ.real S) = -(μ.real S - ρ.real S) by ring, abs_neg]
  exact h

/-! ### The quantile grid -/

/-- Two nonnegative reals with the same ceiling are within one of each other. -/
theorem abs_sub_le_one_of_ceil_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ⌈a⌉₊ = ⌈b⌉₊) :
    |a - b| ≤ 1 := by
  have h1 := Nat.le_ceil a
  have h2 := Nat.ceil_lt_add_one ha
  have h3 := Nat.le_ceil b
  have h4 := Nat.ceil_lt_add_one hb
  rw [h] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- **Proposition `prop:pvalues`**, part (ii), the empirical-measure step: the quantile
grid.  For `δ > 0` the line is cut into the cells `{κ = k}`, `k ≤ J`, of the cell index
`κ x = ⌈Φ x / δ²⌉₊`; two points of a cell are at cdf-semimetric distance at most `δ`, and
each upper set `{k ≤ κ}` is the complement of a closed lower set (so it is `∅`, the line,
or an open half-line). -/
theorem exists_quantile_grid (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hc : Continuous (cdfReal ρ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (J : ℕ) (κ : ℝ → ℕ), (∀ x, κ x ≤ J) ∧
      (∀ x x', κ x = κ x' → Real.sqrt |cdfReal ρ x - cdfReal ρ x'| ≤ δ) ∧
      ∀ k : ℕ, ∃ S : Set ℝ, IsClosed S ∧ (∀ x ∈ S, ∀ y, y ≤ x → y ∈ S) ∧
        {x | k ≤ κ x} = Sᶜ := by
  have hδ2 : 0 < δ ^ 2 := by positivity
  set Ψ : ℝ → ℝ := fun x ↦ cdfReal ρ x / δ ^ 2 with hΨ
  have hΨ0 : ∀ x, 0 ≤ Ψ x := fun x ↦ div_nonneg (cdfReal_nonneg ρ x) hδ2.le
  refine ⟨⌈1 / δ ^ 2⌉₊, fun x ↦ ⌈Ψ x⌉₊, fun x ↦ ?_, fun x x' h ↦ ?_, fun k ↦ ?_⟩
  · apply Nat.ceil_mono
    simp only [hΨ]
    exact div_le_div_of_nonneg_right (cdfReal_le_one ρ x) hδ2.le
  · have h1 := abs_sub_le_one_of_ceil_eq (hΨ0 x) (hΨ0 x') h
    have heq : cdfReal ρ x - cdfReal ρ x' = δ ^ 2 * (Ψ x - Ψ x') := by
      simp only [hΨ]
      field_simp
    rw [Real.sqrt_le_iff]
    refine ⟨hδ.le, ?_⟩
    rw [heq, abs_mul, abs_of_pos hδ2]
    calc δ ^ 2 * |Ψ x - Ψ x'| ≤ δ ^ 2 * 1 := by gcongr
      _ = δ ^ 2 := mul_one _
  · refine ⟨{x | Ψ x ≤ (k : ℝ) - 1}, isClosed_le (hc.div_const _) continuous_const, ?_, ?_⟩
    · intro x hx y hyx
      simp only [Set.mem_ofPred_eq, hΨ] at hx ⊢
      exact (div_le_div_of_nonneg_right (cdfReal_mono ρ hyx) hδ2.le).trans hx
    · ext x
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
      cases k with
      | zero =>
        have := hΨ0 x
        simp only [Nat.zero_le, true_iff, Nat.cast_zero]
        linarith
      | succ m =>
        rw [Nat.add_one_le_iff, Nat.lt_ceil]
        push_cast
        rw [add_sub_cancel_right]

/-! ### Integrals of equicontinuous functions against close measures -/

/-- The core estimate: with a quantile grid of `J + 1` cells, two probability measures
whose distribution functions are `η`-close, `2 (J + 1) η ≤ ε`, integrate a test function
that is `ε`-equicontinuous for the cdf semimetric to values within `3 ε`. -/
theorem integral_close_of_grid (ρ μ : Measure ℝ) [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure μ] (J : ℕ) (κ : ℝ → ℕ) (hJ : ∀ x, κ x ≤ J) {ε δ η : ℝ}
    (hosc : ∀ x x', κ x = κ x' → Real.sqrt |cdfReal ρ x - cdfReal ρ x'| ≤ δ)
    (hgrid : ∀ k : ℕ, ∃ S : Set ℝ, IsClosed S ∧ (∀ x ∈ S, ∀ y, y ≤ x → y ∈ S) ∧
      {x | k ≤ κ x} = Sᶜ)
    (hη : 2 * ((J : ℝ) + 1) * η ≤ ε)
    (hclose : ∀ x, |μ.real (Set.Iic x) - ρ.real (Set.Iic x)| ≤ η)
    (g : ℝ → ℝ) (hg : Measurable g) (hb : ∀ x, |g x| ≤ 1)
    (hmod : ∀ x x', Real.sqrt |cdfReal ρ x - cdfReal ρ x'| ≤ δ → |g x - g x'| ≤ ε) :
    |∫ x, g x ∂μ - ∫ x, g x ∂ρ| ≤ 3 * ε := by
  classical
  choose S hSc hSl hS using hgrid
  -- the upper sets `{k ≤ κ}`
  have hG : ∀ k, |μ.real {x | k ≤ κ x} - ρ.real {x | k ≤ κ x}| ≤ η := fun k ↦ by
    rw [hS k]
    exact abs_measureReal_compl_sub_le μ ρ hclose (S k) (hSc k) (hSl k)
  have hGm : ∀ k, MeasurableSet {x | k ≤ κ x} := fun k ↦ by
    rw [hS k]
    exact (hSc k).measurableSet.compl
  have hsub : ∀ k, {x | k + 1 ≤ κ x} ⊆ {x | k ≤ κ x} := fun k x hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    omega
  -- the cells `{κ = k}`
  set F : ℕ → Set ℝ := fun k ↦ {x | k ≤ κ x} \ {x | k + 1 ≤ κ x} with hF
  have hFm : ∀ k, MeasurableSet (F k) := fun k ↦ (hGm k).diff (hGm (k + 1))
  have hFmem : ∀ x k, x ∈ F k ↔ κ x = k := by
    intro x k
    simp only [hF, Set.mem_sdiff, Set.mem_ofPred_eq]
    omega
  have hFclose : ∀ k, |μ.real (F k) - ρ.real (F k)| ≤ 2 * η := by
    intro k
    simp only [hF]
    rw [measureReal_sdiff (hsub k) (hGm (k + 1)), measureReal_sdiff (hsub k) (hGm (k + 1))]
    have h1 := hG k
    have h2 := hG (k + 1)
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  -- representative values of `g` on the cells
  set c : ℕ → ℝ := fun k ↦ if h : ∃ x, κ x = k then g (Classical.choose h) else 0 with hc_def
  have hcb : ∀ k, |c k| ≤ 1 := by
    intro k
    simp only [hc_def]
    split_ifs
    · exact hb _
    · simp
  have hgc : ∀ x, |g x - c (κ x)| ≤ ε := by
    intro x
    have hex : ∃ x', κ x' = κ x := ⟨x, rfl⟩
    simp only [hc_def, dite_eq_left hex]
    exact hmod x _ (hosc x _ (Classical.choose_spec hex).symm)
  -- the step function
  set s : ℝ → ℝ := fun x ↦ ∑ k ∈ Finset.range (J + 1), (F k).indicator (fun _ ↦ c k) x
    with hs_def
  have hs : ∀ x, s x = c (κ x) := by
    intro x
    simp only [hs_def, Set.indicator_apply, hFmem]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le (hJ x)))]
  have hsInt : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], Integrable s ν := fun ν _ ↦
    integrable_finsetSum _ (fun k _ ↦ (integrable_const (c k)).indicator (hFm k))
  have hsint : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      ∫ x, s x ∂ν = ∑ k ∈ Finset.range (J + 1), c k * ν.real (F k) := by
    intro ν _
    simp only [hs_def]
    rw [integral_finsetSum _ (fun k _ ↦ (integrable_const (c k)).indicator (hFm k))]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    rw [integral_indicator_const _ (hFm k), smul_eq_mul, mul_comm]
  have hgInt : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], Integrable g ν := fun ν _ ↦
    Integrable.of_bound hg.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun x ↦ by
      rw [Real.norm_eq_abs]
      exact hb x))
  have hdiff : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν],
      |∫ x, g x ∂ν - ∫ x, s x ∂ν| ≤ ε := by
    intro ν _
    rw [← integral_sub (hgInt ν) (hsInt ν)]
    have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun x ↦ g x - s x) (C := ε)
      (Filter.Eventually.of_forall (fun x ↦ by
        rw [Real.norm_eq_abs, hs x]
        exact hgc x))
    rw [Real.norm_eq_abs] at this
    simpa using this
  have hsum : |∫ x, s x ∂μ - ∫ x, s x ∂ρ| ≤ ε := by
    rw [hsint μ, hsint ρ, ← Finset.sum_sub_distrib]
    calc |∑ k ∈ Finset.range (J + 1), (c k * μ.real (F k) - c k * ρ.real (F k))|
        ≤ ∑ k ∈ Finset.range (J + 1), |c k * μ.real (F k) - c k * ρ.real (F k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (J + 1), 2 * η := by
          refine Finset.sum_le_sum (fun k _ ↦ ?_)
          rw [← mul_sub, abs_mul]
          calc |c k| * |μ.real (F k) - ρ.real (F k)| ≤ 1 * (2 * η) :=
                mul_le_mul (hcb k) (hFclose k) (abs_nonneg _) zero_le_one
            _ = 2 * η := one_mul _
      _ = 2 * ((J : ℝ) + 1) * η := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ ε := hη
  have h1 := hdiff μ
  have h2 := hdiff ρ
  rw [abs_le] at h1 h2 hsum ⊢
  constructor <;> linarith

/-- The quantile-grid estimate for any probability measure, including a
smoothed ordering measure. The modulus tolerance is one third of the
integration tolerance, exactly as required by the CvM good event. -/
theorem integral_close_of_cdf (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hc : Continuous (cdfReal ρ)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (μ : Measure ℝ), IsProbabilityMeasure μ →
      (∀ x, |μ.real (Set.Iic x)-ρ.real (Set.Iic x)| ≤ η) →
      ∀ g : ℝ → ℝ, Measurable g → (∀ x, |g x| ≤ 1) →
        (∀ x x', Real.sqrt |cdfReal ρ x-cdfReal ρ x'| ≤ δ → |g x-g x'| ≤ ε/3) →
        |(∫ x, g x ∂μ)-(∫ x, g x ∂ρ)| ≤ ε := by
  obtain ⟨J, κ, hJ, hosc, hgrid⟩ := exists_quantile_grid ρ hc hδ
  refine ⟨(ε/3)/(2*((J:ℝ)+1)), by positivity, ?_⟩
  intro μ hμ hclose g hg hb hmod
  let := hμ
  have h := integral_close_of_grid ρ μ J κ hJ hosc hgrid
    (le_of_eq (mul_div_cancel₀ _ (by positivity))) hclose g hg hb hmod
  simpa only [show (3:ℝ)*(ε/3) = ε by ring] using h

/-- Uniform cdf convergence supplies the exact good-event premise of the
CvM theorem for a sequence of arbitrary probability measures. -/
theorem integral_convergence_of_cdf {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hc : Continuous (cdfReal ρ)) (μ : ℕ → Ω → ProbabilityMeasure ℝ)
    (hF : ∀ η : ℝ, 0 < η → Tendsto (fun m ↦ P {ω | ∃ x,
      η < |(μ m ω : Measure ℝ).real (Set.Iic x)-cdfReal ρ x|}) atTop (𝓝 0))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    Tendsto (fun m ↦ P {ω | ∃ g : ℝ → ℝ, Measurable g ∧ (∀ x, |g x| ≤ 1) ∧
      (∀ x x', Real.sqrt |cdfReal ρ x-cdfReal ρ x'| ≤ δ → |g x-g x'| ≤ ε/3) ∧
      ε < |(∫ x, g x ∂(μ m ω : Measure ℝ))-(∫ x, g x ∂ρ)|}) atTop (𝓝 0) := by
  obtain ⟨η, hη, hdet⟩ := integral_close_of_cdf ρ hc hε hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hF η hη)
    (fun _ ↦ zero_le) (fun m ↦ measure_mono ?_)
  rintro ω ⟨g, hg, hb, hmod, hgap⟩
  by_contra hcon
  simp only [Set.mem_ofPred_eq, not_exists, not_lt] at hcon
  exact not_lt_of_ge (hdet (μ m ω) inferInstance hcon g hg hb hmod) hgap

/-! ### The empirical measure -/

/-- The empirical measure `n⁻¹ ∑ᵢ δ_{y i}` of the fitted values. -/
noncomputable def empMeasure {n : ℕ} (y : Fin n → ℝ) : Measure ℝ :=
  ((n : ℝ≥0∞)⁻¹) • ∑ i, Measure.dirac (y i)

theorem empMeasure_apply {n : ℕ} (y : Fin n → ℝ) (S : Set ℝ) :
    empMeasure y S = (n : ℝ≥0∞)⁻¹ * ∑ i, S.indicator 1 (y i) := by
  simp only [empMeasure, Measure.smul_apply, Measure.finsetSum_apply, Measure.dirac_apply,
    smul_eq_mul]

open Classical in
theorem empMeasure_real {n : ℕ} (y : Fin n → ℝ) (S : Set ℝ) :
    (empMeasure y).real S = ((Finset.univ.filter (fun i ↦ y i ∈ S)).card : ℝ) / n := by
  rw [measureReal_def, empMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum (fun i _ ↦ ?_)]
  · rw [div_eq_inv_mul, Finset.natCast_card_filter]
    congr 1
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    by_cases h : y i ∈ S <;> simp [h]
  · by_cases h : y i ∈ S <;> simp [h]

theorem empMeasure_real_Iic {n : ℕ} (y : Fin n → ℝ) (x : ℝ) :
    (empMeasure y).real (Set.Iic x) = ((Finset.univ.filter (fun i ↦ y i ≤ x)).card : ℝ) / n := by
  rw [empMeasure_real]
  simp only [Set.mem_Iic]

theorem empMeasure_isProbabilityMeasure {n : ℕ} (hn : 1 ≤ n) (y : Fin n → ℝ) :
    IsProbabilityMeasure (empMeasure y) := by
  constructor
  rw [empMeasure_apply]
  simp only [Set.indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top n)

theorem integral_empMeasure {n : ℕ} (y : Fin n → ℝ) (g : ℝ → ℝ) :
    ∫ x, g x ∂(empMeasure y) = (∑ i, g (y i)) / n := by
  rw [empMeasure, integral_smul_measure, integral_finsetSum_measure (fun i _ ↦ ?_)]
  · simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
      div_eq_inv_mul]
  · exact integrable_dirac (by simp)

/-! ### The empirical-measure step -/

/-- **Proposition `prop:pvalues`**, part (ii), the empirical-measure step, deterministic
form.  If the empirical distribution function of `y : Fin n → ℝ` is uniformly within `η`
of the continuous distribution function `Φ` of `ρ`, then every measurable `g` bounded by
one with `|g x − g x'| ≤ ε` whenever `√|Φ x − Φ x'| ≤ δ` has empirical average within
`3 ε` of `∫ g dρ`; here `η` depends only on `ε`, `δ` and `ρ`. -/
theorem equicontinuous_average_close (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hc : Continuous (cdfReal ρ)) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (n : ℕ), 1 ≤ n → ∀ y : Fin n → ℝ,
      (∀ x, |((Finset.univ.filter (fun i ↦ y i ≤ x)).card : ℝ) / n - cdfReal ρ x| ≤ η) →
      ∀ g : ℝ → ℝ, Measurable g → (∀ x, |g x| ≤ 1) →
        (∀ x x', Real.sqrt |cdfReal ρ x - cdfReal ρ x'| ≤ δ → |g x - g x'| ≤ ε) →
        |(∑ i, g (y i)) / n - ∫ x, g x ∂ρ| ≤ 3 * ε := by
  obtain ⟨J, κ, hJ, hosc, hgrid⟩ := exists_quantile_grid ρ hc hδ
  have hJ1 : (2 * ((J : ℝ) + 1)) ≠ 0 := by positivity
  refine ⟨ε / (2 * ((J : ℝ) + 1)), by positivity, fun n hn y hy g hg hb hmod ↦ ?_⟩
  have := empMeasure_isProbabilityMeasure hn y
  have hclose : ∀ x, |(empMeasure y).real (Set.Iic x) - ρ.real (Set.Iic x)| ≤
      ε / (2 * ((J : ℝ) + 1)) := by
    intro x
    rw [empMeasure_real_Iic]
    exact hy x
  rw [← integral_empMeasure y g]
  refine integral_close_of_grid ρ (empMeasure y) J κ hJ hosc hgrid ?_ hclose g hg hb hmod
  rw [mul_div_cancel₀ _ hJ1]

/-- **Proposition `prop:pvalues`**, part (ii), the empirical-measure step, stochastic
form.  If the empirical distribution function of the fitted values converges uniformly
in probability to the continuous distribution function `Φ` of `ρ`, then, for every
`ε, δ > 0`, the probability that some measurable `g` bounded by one and
`(ε, δ)`-equicontinuous for the cdf semimetric has empirical average further than `3 ε`
from `∫ g dρ` tends to zero. -/
theorem equicontinuous_convergence_of_cdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hc : Continuous (cdfReal ρ))
    (N : ℕ → ℕ) (hN : ∀ m, 1 ≤ N m) (yhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (hF : ∀ η : ℝ, 0 < η → Tendsto (fun m ↦ P {ω | ∃ x, η <
      |((Finset.univ.filter (fun i ↦ yhat m ω i ≤ x)).card : ℝ) / N m - cdfReal ρ x|})
      atTop (𝓝 0))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    Tendsto (fun m ↦ P {ω | ∃ g : ℝ → ℝ, Measurable g ∧ (∀ x, |g x| ≤ 1) ∧
      (∀ x x', Real.sqrt |cdfReal ρ x - cdfReal ρ x'| ≤ δ → |g x - g x'| ≤ ε) ∧
      3 * ε < |(∑ i, g (yhat m ω i)) / N m - ∫ x, g x ∂ρ|}) atTop (𝓝 0) := by
  obtain ⟨η, hη, hdet⟩ := equicontinuous_average_close ρ hc hε hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hF η hη)
    (fun _ ↦ zero_le) (fun m ↦ measure_mono ?_)
  intro ω hω
  obtain ⟨g, hg, hb, hmod, hgap⟩ := hω
  by_contra hcon
  simp only [Set.mem_ofPred_eq, not_exists, not_lt] at hcon
  have := hdet (N m) (hN m) (yhat m ω) hcon g hg hb hmod
  linarith

/-- The same with the modulus taken at `ε / 3`, so that the exceptional gap is `ε`. -/
theorem equicontinuous_convergence_of_cdf' {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hc : Continuous (cdfReal ρ))
    (N : ℕ → ℕ) (hN : ∀ m, 1 ≤ N m) (yhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (hF : ∀ η : ℝ, 0 < η → Tendsto (fun m ↦ P {ω | ∃ x, η <
      |((Finset.univ.filter (fun i ↦ yhat m ω i ≤ x)).card : ℝ) / N m - cdfReal ρ x|})
      atTop (𝓝 0))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    Tendsto (fun m ↦ P {ω | ∃ g : ℝ → ℝ, Measurable g ∧ (∀ x, |g x| ≤ 1) ∧
      (∀ x x', Real.sqrt |cdfReal ρ x - cdfReal ρ x'| ≤ δ → |g x - g x'| ≤ ε / 3) ∧
      ε < |(∑ i, g (yhat m ω i)) / N m - ∫ x, g x ∂ρ|}) atTop (𝓝 0) := by
  have h := equicontinuous_convergence_of_cdf P ρ hc N hN yhat hF (by positivity : 0 < ε / 3) hδ
  rwa [show (3 : ℝ) * (ε / 3) = ε by ring] at h

end CDFEquicontinuous
end ResidualProcesses
