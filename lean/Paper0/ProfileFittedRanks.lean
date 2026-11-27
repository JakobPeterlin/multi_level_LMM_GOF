import Paper0.ProfileRanks
import Paper0.ProfileGrid
import Paper0.MinimumRankConsistency

/-! For Theorem 4 a zero residual length or a nonpositive fitted slope can
affect all rows at once. Their combined probability controls the change in
the rejection probability even when the number of draws grows. -/
open MeasureTheory ProbabilityTheory Matrix Topology Filter Set
open scoped ENNReal
namespace P0.ProfileFittedRanks
open ResidualProcesses WeakRankContinuity ProfileRanks
variable {Ω D S : Type*} [MeasurableSpace Ω] [Fintype D] [DecidableEq D] [Fintype S] [Nonempty S]
variable (P : Measure Ω) [IsProbabilityMeasure P]

omit [DecidableEq D] in
theorem zero_radius (w : ℕ → Ω → D → ℝ) (mw : ∀ n, Measurable (w n)) (Q : Measure (D → ℝ))
    [IsProbabilityMeasure Q] (limit : LawConverges (fun _ ↦ P) w Q)
    (T : (D → ℝ) → ℝ) (mt : Measurable T) (atom : NullSingletonClass (Q.map T))
    (r : ℕ → Ω → ℝ) (zero : ∀ n x, r n x=0 → w n x=0) :
    Tendsto (fun n ↦ P.real {x | r n x=0}) atTop (𝓝 0) := by
  have null : Q ({0} : Set (D → ℝ))=0 := by
    apply measure_mono_null (t:=T ⁻¹' {T 0}) (fun _ hx ↦ by simpa using congrArg T (mem_singleton_iff.mp hx))
    rw [← Measure.map_apply mt (measurableSet_singleton _)]
    exact measure_singleton _
  have cv := primary_of_law (fun _ ↦ P) w mw Q limit {0} (measurableSet_singleton _) (measure_mono_null
    (frontier_subset_closure.trans_eq isClosed_singleton.closure_eq) null)
  rw [Measure.real,null,ENNReal.toReal_zero] at cv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds cv (fun _ ↦ measureReal_nonneg) (fun n ↦
    measureReal_mono (fun x hx ↦ zero n x hx))

/-- Every fitted-grid rejection probability inherits its ideal-grid limit.
The joint law on all draws may depend on the observed profiles. -/
theorem transfer {A : ℕ → Type*} [∀ n, MeasurableSpace (A n)]
    (M : ∀ n, Measure (Ω × A n)) [∀ n, IsProbabilityMeasure (M n)]
    (marg : ∀ n, (M n).map Prod.fst=P) (r slope : ℕ → Ω → ℝ)
    (hz : Tendsto (fun n ↦ P.real {x | r n x=0}) atTop (𝓝 0))
    (hs : Tendsto (fun n ↦ P.real {x | slope n x ≤ 0}) atTop (𝓝 0))
    (fit ideal : (n : ℕ) → Set (Ω × A n))
    (agree : ∀ n z, r n z.1 ≠ 0 → 0<slope n z.1 → (z ∈ fit n ↔ z ∈ ideal n))
    {p : ℝ} (lim : Tendsto (fun n ↦ (M n).real (ideal n)) atTop (𝓝 p)) :
    Tendsto (fun n ↦ (M n).real (fit n)) atTop (𝓝 p) := by
  let bad n := {x | r n x=0} ∪ {x | slope n x≤0}
  have bound n := ProfileGrid.rank_error P (M n) (marg n) (bad n) (fit n) (ideal n)
    (fun z h ↦ agree n z (fun eq ↦ h (Or.inl eq)) (lt_of_not_ge (fun le ↦ h (Or.inr le))))
  have small := hz.add hs
  rw [add_zero] at small
  have h : Tendsto (fun n ↦ (M n).real (fit n)-(M n).real (ideal n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ small
    exact Eventually.of_forall fun n ↦ (bound n).trans (measureReal_union_le _ _)
  simpa using h.add lim
end P0.ProfileFittedRanks
