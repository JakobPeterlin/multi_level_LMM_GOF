import ResidualProcesses.SingleRankReplacement

/-! Rounding and endpoint facts for the implemented plus-one test.
The discrete uniform reference probability approaches alpha for any B→∞. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace ResidualProcesses
namespace RankRounding

/-- The plus-one test cannot reject at integer cutoff zero. -/
theorem zero_rejection (B : ℕ) : SingleRankReplacement.rejection B 0=∅ := by
  ext z
  simp [SingleRankReplacement.rejection]

/-- The finite integer cutoff implements the advertised p-value exactly. -/
theorem pvalue_rejection (B : ℕ) (α : ℝ) (hα : 0 ≤ α) (x : ℝ) (v : Fin B → ℝ) :
    ((1+(univ.filter (fun i ↦ x ≤ v i)).card : ℕ) : ℝ)/(B+1 : ℕ) ≤ α ↔
      (x,v) ∈ SingleRankReplacement.rejection B ⌊α*(B+1 : ℕ)⌋₊ := by
  classical
  rw [div_le_iff₀ (by positivity : (0 : ℝ)<(B+1 : ℕ))]
  exact (Nat.le_floor_iff (mul_nonneg hα (by positivity))).symm

/-- Uniform error bound for the actual natural floor convention. -/
theorem rounding_error (B : ℕ) (α : ℝ) (hα : 0 ≤ α) :
    |(⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ)-α| ≤ 1/(B+1 : ℕ) := by
  have hN : (0 : ℝ)<(B+1 : ℕ) := by positivity
  have h0 : 0 ≤ α*(B+1 : ℕ) := mul_nonneg hα hN.le
  have hlo := Nat.floor_le h0
  have hhi := Nat.lt_floor_add_one (α*(B+1 : ℕ))
  have hle : (⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ) ≤ α := (div_le_iff₀ hN).mpr hlo
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  apply (le_div_iff₀ hN).mpr
  have he : (-(↑⌊α*(B+1 : ℕ)⌋₊/(B+1 : ℕ)-α))*((B+1 : ℕ) : ℝ)=
      α*(B+1 : ℕ)-↑⌊α*(B+1 : ℕ)⌋₊ := by field_simp; ring
  rw [he]
  linarith

/-- No relative growth condition is needed for B: its divergence alone
makes the finite uniform rank probability approach the test level. -/
theorem rounding_limit (B : ℕ → ℕ) (hB : Tendsto B atTop atTop)
    (α : ℝ) (hα : 0 ≤ α) :
    Tendsto (fun n ↦ (⌊α*(B n+1 : ℕ)⌋₊ : ℝ)/(B n+1 : ℕ)) atTop (𝓝 α) := by
  have hN : Tendsto (fun n ↦ ((B n+1 : ℕ) : ℝ)) atTop atTop := by
    exact tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hB)
  have hz : Tendsto (fun n ↦ (1 : ℝ)/(B n+1 : ℕ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hN
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [hz.eventually (gt_mem_nhds he)] with n hn
  rw [Real.dist_eq]
  exact (rounding_error (B n) α hα).trans_lt hn

/-- For levels strictly between zero and one, the cutoff is eventually
interior. This discharges the finite-rank theorem's endpoint restrictions. -/
theorem eventually_interior (B : ℕ → ℕ) (hB : Tendsto B atTop atTop)
    (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∀ᶠ n in atTop, 0 < ⌊α*(B n+1 : ℕ)⌋₊ ∧ ⌊α*(B n+1 : ℕ)⌋₊ ≤ B n := by
  have hN : Tendsto (fun n ↦ ((B n+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hB)
  have hm : Tendsto (fun n ↦ α*(B n+1 : ℕ)) atTop atTop := hN.const_mul_atTop hα
  filter_upwards [hm.eventually (eventually_ge_atTop (1 : ℝ))] with n hn
  constructor
  · have hle : 1 ≤ ⌊α*(B n+1 : ℕ)⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by simpa using hn)
    omega
  · have hl : α*((B n+1 : ℕ) : ℝ)<(B n+1 : ℕ) := by nlinarith
    have hf : ⌊α*(B n+1 : ℕ)⌋₊ < B n+1 := (Nat.floor_lt (by positivity)).mpr hl
    omega

/-- Fixed-B conditional calibration of the implemented p-value, including
levels whose plus-one cutoff is zero. -/
theorem fixed_rank_calibration {E : Type*} [MeasurableSpace E]
    (P : ℕ → Measure E) [∀ n, IsProbabilityMeasure (P n)]
    (μ ρ : ℕ → E → Measure ℝ) [∀ n e, IsProbabilityMeasure (μ n e)] [∀ n e, IsProbabilityMeasure (ρ n e)]
    (B : ℕ) (α : ℝ) (hα : 0 ≤ α) (hα1 : α < 1)
    (hatom : Tendsto (fun n ↦ P n {e | ¬NullSingletonClass (ρ n e)}) atTop (𝓝 0))
    (hcdf : ∀ a : ℝ, 0 < a → Tendsto (fun n ↦ P n {e | ∃ x : ℝ,
      a < |(μ n e).real {y | y ≤ x}-(ρ n e).real {y | y ≤ x}|}) atTop (𝓝 0)) :
    ∀ a : ℝ, 0 < a → Tendsto (fun n ↦ P n {e |
      a < |((μ n e).prod (Measure.pi (fun _ : Fin B ↦ ρ n e))).real
        (SingleRankReplacement.rejection B ⌊α*(B+1 : ℕ)⌋₊)-(⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ)|}) atTop (𝓝 0) := by
  by_cases hk : ⌊α*(B+1 : ℕ)⌋₊=0
  · intro a ha
    simp only [hk,zero_rejection,measureReal_empty,Nat.cast_zero,zero_div,sub_zero,abs_zero,
      not_lt_of_ge ha.le,Set.setOf_false,measure_empty]
    exact tendsto_const_nhds
  · have hpos : 0 < ⌊α*(B+1 : ℕ)⌋₊ := Nat.pos_of_ne_zero hk
    have hupper : ⌊α*(B+1 : ℕ)⌋₊ ≤ B := by
      have hl : α*((B+1 : ℕ) : ℝ)<(B+1 : ℕ) := by
        have hN : (0 : ℝ)<(B+1 : ℕ) := by positivity
        nlinarith
      have hf : ⌊α*(B+1 : ℕ)⌋₊ < B+1 := (Nat.floor_lt (by positivity)).mpr hl
      omega
    exact SingleRankReplacement.conditional_rank_approximation P μ ρ (fun _ ↦ B)
      (fun _ ↦ ⌊α*(B+1 : ℕ)⌋₊) (fun _ ↦ hpos) (fun _ ↦ hupper) hatom hcdf

/-- Conditional uniformity for arbitrarily growing bootstrap size and
changing reference laws, with the implemented floor and plus-one count.
No relation between B and the primary cdf approximation rate is assumed. -/
theorem growing_rank_calibration {E : Type*} [MeasurableSpace E]
    (P : ℕ → Measure E) [∀ n, IsProbabilityMeasure (P n)]
    (μ ρ : ℕ → E → Measure ℝ) [∀ n e, IsProbabilityMeasure (μ n e)] [∀ n e, IsProbabilityMeasure (ρ n e)]
    (B : ℕ → ℕ) (hB : Tendsto B atTop atTop) (α : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (hatom : Tendsto (fun n ↦ P n {e | ¬NullSingletonClass (ρ n e)}) atTop (𝓝 0))
    (hcdf : ∀ a : ℝ, 0 < a → Tendsto (fun n ↦ P n {e | ∃ x : ℝ,
      a < |(μ n e).real {y | y ≤ x}-(ρ n e).real {y | y ≤ x}|}) atTop (𝓝 0)) :
    ∀ a : ℝ, 0 < a → Tendsto (fun n ↦ P n {e |
      a < |((μ n e).prod (Measure.pi (fun _ : Fin (B n) ↦ ρ n e))).real
        (SingleRankReplacement.rejection (B n) ⌊α*(B n+1 : ℕ)⌋₊)-α|}) atTop (𝓝 0) := by
  intro a ha
  have hlim := (hcdf (a/2) (by positivity)).add hatom
  simp only [add_zero] at hlim
  have hs := (Metric.tendsto_nhds.mp (rounding_limit B hB α hα.le)) (a/2) (by positivity)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun _ ↦ zero_le))
  filter_upwards [eventually_interior B hB α hα hα1,hs] with n hn hs
  apply le_trans (measure_mono (μ := P n) ?_) (measure_union_le _ _)
  intro e he
  by_contra hh
  have hi : NullSingletonClass (ρ n e) := by
    by_contra hi
    exact hh (Or.inr hi)
  letI := hi
  have hb x : |(μ n e).real {y | y ≤ x}-(ρ n e).real {y | y ≤ x}| ≤ a/2 :=
    le_of_not_gt (fun hx ↦ hh (Or.inl ⟨x,hx⟩))
  have hbound := SingleRankReplacement.rank_replacement_bound (μ n e) (ρ n e) (B n)
    ⌊α*(B n+1 : ℕ)⌋₊ hn.1 hn.2 (a/2) hb
  have htri := abs_sub_le (((μ n e).prod (Measure.pi (fun _ : Fin (B n) ↦ ρ n e))).real
    (SingleRankReplacement.rejection (B n) ⌊α*(B n+1 : ℕ)⌋₊))
    ((⌊α*(B n+1 : ℕ)⌋₊ : ℝ)/(B n+1 : ℕ)) α
  rw [Real.dist_eq] at hs
  change a < |((μ n e).prod (Measure.pi (fun _ : Fin (B n) ↦ ρ n e))).real
    (SingleRankReplacement.rejection (B n) ⌊α*(B n+1 : ℕ)⌋₊)-α| at he
  linarith

end RankRounding
end ResidualProcesses
