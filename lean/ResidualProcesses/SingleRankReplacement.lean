import ResidualProcesses.RankThreshold
import ResidualProcesses.ThresholdIntegration

/-! Actual plus-one rank calibration under a changing scalar reference law.
A uniform cdf error controls rejection at every interior integer threshold,
with a bound independent of B. This supports fixed and growing B alike. -/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace SingleRankReplacement

open DataDrivenRanks FiniteRankCalibration RankThreshold

noncomputable def rejection (B k : ℕ) : Set (ℝ × (Fin B → ℝ)) :=
  {z | 1+(univ.filter (fun i ↦ z.1 ≤ z.2 i)).card ≤ k}

/-- Exact cutoff description, including the implemented plus-one adjustment. -/
theorem rejection_eq_cutoff (B k : ℕ) (hk : 0 < k) (hkB : k ≤ B) :
    rejection B k={z | z.2 (Tuple.sort z.2 ⟨B-k,by omega⟩)<z.1} := by
  ext z
  exact count_cutoff z.2 z.1 k hk hkB

theorem rejection_measurable (B k : ℕ) (hk : 0 < k) (hkB : k ≤ B) :
    MeasurableSet (rejection B k) := by
  rw [rejection_eq_cutoff B k hk hkB]
  exact measurableSet_lt ((QuantileMeasurability.sorted_value_measurable _).comp measurable_snd) measurable_fst

/-- A separately generated primary/reference product is exactly the iid
rank experiment when both laws agree. Continuity is expressed as atomlessness. -/
theorem reference_exact (ρ : Measure ℝ) [IsProbabilityMeasure ρ] [NullSingletonClass ρ]
    (B k : ℕ) (hk : 0 < k) (hkB : k ≤ B) :
    (ρ.prod (Measure.pi (fun _ : Fin B ↦ ρ))).real (rejection B k)=(k : ℝ)/(B+1 : ℕ) := by
  haveI : NullSingletonClass (ρ.map (id : ℝ → ℝ)) := by simpa only [Measure.map_id] using (inferInstance : NullSingletonClass ρ)
  have hex := iid_single_rank_exact (r := Fin (B+1)) ρ id measurable_id 0 k (by simpa using Nat.le_succ_of_le hkB)
  have hsplit := (measurePreserving_piFinSuccAbove (fun _ : Fin (B+1) ↦ ρ) 0).hasLaw
  have heq := hsplit.measure_eq (p := fun z : ℝ × (Fin B → ℝ) ↦ z ∈ rejection B k)
    (rejection_measurable B k hk hkB)
  have hpre : {z : Fin (B+1) → ℝ | (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (B+1) ↦ ℝ) 0 z) ∈ rejection B k}=
      {z | rank (fun b ↦ -id (z b)) 0 ≤ k} := by
    ext z
    simp only [rejection,Set.mem_setOf_eq,plus_one_count]
    rfl
  rw [hpre] at heq
  rw [heq] at hex
  have hreal := congrArg ENNReal.toReal hex
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,Fintype.card_fin] at hreal
  change ((B+1 : ℕ) : ℝ)*(ρ.prod (Measure.pi (fun _ : Fin B ↦ ρ))).real (rejection B k)=(k : ℝ) at hreal
  apply (eq_div_iff (by positivity : ((B+1 : ℕ) : ℝ) ≠ 0)).mpr
  nlinarith

set_option maxHeartbeats 800000 in
/-- The finite-B calibration error is at most the primary/reference cdf
error, with no factor involving B. This bound allows any primary atoms. -/
theorem rank_replacement_bound (μ ρ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [NullSingletonClass ρ]
    (B k : ℕ) (hk : 0 < k) (hkB : k ≤ B) (d : ℝ)
    (hbound : ∀ x, |μ.real {y | y ≤ x}-ρ.real {y | y ≤ x}| ≤ d) :
    |(μ.prod (Measure.pi (fun _ : Fin B ↦ ρ))).real (rejection B k)-(k : ℝ)/(B+1 : ℕ)| ≤ d := by
  rw [← reference_exact ρ B k hk hkB]
  rw [rejection_eq_cutoff B k hk hkB]
  exact ThresholdIntegration.threshold_replacement_bound μ ρ (Measure.pi (fun _ : Fin B ↦ ρ))
    (fun v : Fin B → ℝ ↦ v (Tuple.sort v ⟨B-k,by omega⟩))
    (QuantileMeasurability.sorted_value_measurable ⟨B-k,by omega⟩) d hbound

/-- Conditional calibration with arbitrary changing B and reference laws.
The only exceptional reference laws are those with atoms; their probability
is explicit. There is no rate condition linking B to cdf approximation. -/
theorem conditional_rank_approximation {E : Type*} [MeasurableSpace E]
    (P : ℕ → Measure E) [∀ n, IsProbabilityMeasure (P n)]
    (μ ρ : ℕ → E → Measure ℝ) [∀ n e, IsProbabilityMeasure (μ n e)] [∀ n e, IsProbabilityMeasure (ρ n e)]
    (B k : ℕ → ℕ) (hk : ∀ n, 0 < k n) (hkB : ∀ n, k n ≤ B n)
    (hatom : Tendsto (fun n ↦ P n {e | ¬NullSingletonClass (ρ n e)}) atTop (𝓝 0))
    (hcdf : ∀ a : ℝ, 0 < a → Tendsto (fun n ↦ P n {e | ∃ x : ℝ,
      a < |(μ n e).real {y | y ≤ x}-(ρ n e).real {y | y ≤ x}|}) atTop (𝓝 0)) :
    ∀ a : ℝ, 0 < a → Tendsto (fun n ↦ P n {e |
      a < |((μ n e).prod (Measure.pi (fun _ : Fin (B n) ↦ ρ n e))).real
        (rejection (B n) (k n))-(k n : ℝ)/(B n+1 : ℕ)|}) atTop (𝓝 0) := by
  intro a ha
  have hlim := (hcdf a ha).add hatom
  simp only [add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall (fun _ ↦ zero_le))
  apply Filter.Eventually.of_forall
  intro n
  apply le_trans (measure_mono (μ := P n) ?_) (measure_union_le _ _)
  intro e he
  by_contra hh
  have hi : NullSingletonClass (ρ n e) := by
    by_contra hi
    exact hh (Or.inr hi)
  letI := hi
  have hb x : |(μ n e).real {y | y ≤ x}-(ρ n e).real {y | y ≤ x}| ≤ a :=
    le_of_not_gt (fun hx ↦ hh (Or.inl ⟨x,hx⟩))
  exact not_lt_of_ge (rank_replacement_bound (μ n e) (ρ n e) (B n) (k n) (hk n) (hkB n) a hb) he

/-- Convergence of the conditional rejection probability to any limit of
the discrete uniform reference-rank probability. This covers fixed B and
arbitrarily growing B once its elementary rounding limit is inserted. -/
theorem conditional_rank_limit {E : Type*} [MeasurableSpace E]
    (P : ℕ → Measure E) [∀ n, IsProbabilityMeasure (P n)]
    (μ ρ : ℕ → E → Measure ℝ) [∀ n e, IsProbabilityMeasure (μ n e)] [∀ n e, IsProbabilityMeasure (ρ n e)]
    (B k : ℕ → ℕ) (hk : ∀ n, 0 < k n) (hkB : ∀ n, k n ≤ B n)
    (hatom : Tendsto (fun n ↦ P n {e | ¬NullSingletonClass (ρ n e)}) atTop (𝓝 0))
    (hcdf : ∀ a : ℝ, 0 < a → Tendsto (fun n ↦ P n {e | ∃ x : ℝ,
      a < |(μ n e).real {y | y ≤ x}-(ρ n e).real {y | y ≤ x}|}) atTop (𝓝 0))
    (α : ℝ) (hα : Tendsto (fun n ↦ (k n : ℝ)/(B n+1 : ℕ)) atTop (𝓝 α)) :
    ∀ a : ℝ, 0 < a → Tendsto (fun n ↦ P n {e |
      a < |((μ n e).prod (Measure.pi (fun _ : Fin (B n) ↦ ρ n e))).real
        (rejection (B n) (k n))-α|}) atTop (𝓝 0) := by
  intro a ha
  have hc := conditional_rank_approximation P μ ρ B k hk hkB hatom hcdf (a/2) (by positivity)
  have hsmall := (Metric.tendsto_nhds.mp hα) (a/2) (by positivity)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Filter.Eventually.of_forall (fun _ ↦ zero_le))
  filter_upwards [hsmall] with n hn
  apply measure_mono
  intro e he
  change a/2 < |((μ n e).prod (Measure.pi (fun _ : Fin (B n) ↦ ρ n e))).real
        (rejection (B n) (k n))-(k n : ℝ)/(B n+1 : ℕ)|
  have htri := abs_sub_le (((μ n e).prod (Measure.pi (fun _ : Fin (B n) ↦ ρ n e))).real
    (rejection (B n) (k n))) ((k n : ℝ)/(B n+1 : ℕ)) α
  rw [Real.dist_eq] at hn
  change a < |((μ n e).prod (Measure.pi (fun _ : Fin (B n) ↦ ρ n e))).real
    (rejection (B n) (k n))-α| at he
  linarith

end SingleRankReplacement
end ResidualProcesses
