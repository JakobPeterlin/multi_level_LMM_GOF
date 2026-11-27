import ResidualProcesses.ContinuousVersion
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Path regularity of a countable finite-dimensional limit follows
from asymptotic equicontinuity of the original processes. This applies
to mixed-Gaussian limits without an unconditional sub-Gaussian premise. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace ResidualProcesses
namespace LimitRegularity

variable {T Ω' : Type*} {Ω : ℕ → Type*}
variable [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']

theorem finite_modulus_open {I : Type*} [Fintype I]
    (d : I → I → ℝ) (δ ε : ℝ) :
    IsOpen {z : I → ℝ | ∃ s t, d s t ≤ δ ∧ ε < |z s-z t|} := by
  simp only [Set.ofPred_exists]
  apply isOpen_iUnion
  intro s
  apply isOpen_iUnion
  intro t
  by_cases h : d s t ≤ δ
  · simp only [h,true_and]
    exact isOpen_lt continuous_const (((continuous_apply s).sub (continuous_apply t)).abs)
  · simp only [h,false_and,Set.ofPred_false,isOpen_empty]

/-- Portmanteau transfers any eventual finite modulus bound to the
limit. The original full-index event can be nonmeasurable. -/
theorem finite_modulus_bound
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ω') [IsProbabilityMeasure ν]
    (X : (n : ℕ) → Ω n → T → ℝ) (Y : Ω' → T → ℝ)
    (d : T → T → ℝ) (δ ε : ℝ) (b : ℝ≥0∞) (I : Finset T)
    (hfinite : TendstoInDistribution (fun n ω (i : I) ↦ X n ω i.val)
      atTop (fun ω (i : I) ↦ Y ω i.val) μ ν)
    (hb : ∀ᶠ n in atTop,
      μ n {ω | ∃ s t, d s t ≤ δ ∧ ε < |X n ω s-X n ω t|} ≤ b) :
    ν {ω | ∃ s ∈ I, ∃ t ∈ I, d s t ≤ δ ∧ ε < |Y ω s-Y ω t|} ≤ b := by
  let B := {z : I → ℝ | ∃ s t : I, d s.val t.val ≤ δ ∧ ε < |z s-z t|}
  have hB : IsOpen B := finite_modulus_open _ δ ε
  have h := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hfinite.tendsto hB
  simp only [ProbabilityMeasure.coe_mk] at h
  rw [Measure.map_apply_of_aemeasurable hfinite.aemeasurable_limit hB.measurableSet] at h
  have heq : (fun ω (i : I) ↦ Y ω i.val) ⁻¹' B =
      {ω | ∃ s ∈ I, ∃ t ∈ I, d s t ≤ δ ∧ ε < |Y ω s-Y ω t|} := by
    ext ω
    constructor
    · rintro ⟨s,t,hst⟩
      exact ⟨s.val,s.property,t.val,t.property,hst⟩
    · rintro ⟨s,hs,t,ht,hst⟩
      exact ⟨⟨s,hs⟩,⟨t,ht⟩,hst⟩
  rw [heq] at h
  apply h.trans
  apply liminf_le_of_frequently_le'
  apply Filter.Eventually.frequently
  filter_upwards [hb] with n hn
  rw [Measure.map_apply_of_aemeasurable (hfinite.forall_aemeasurable n) hB.measurableSet]
  apply (measure_mono ?_).trans hn
  rintro ω ⟨s,t,hst⟩
  exact ⟨s.val,t.val,hst⟩

/-- A countable union of the directed finite-coordinate events gives
the complete modulus bound for the candidate. -/
theorem countable_modulus_bound [Countable T]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ω') [IsProbabilityMeasure ν]
    (X : (n : ℕ) → Ω n → T → ℝ) (Y : Ω' → T → ℝ)
    (d : T → T → ℝ) (δ ε : ℝ) (b : ℝ≥0∞)
    (hfinite : ∀ I : Finset T, TendstoInDistribution (fun n ω (i : I) ↦ X n ω i.val)
      atTop (fun ω (i : I) ↦ Y ω i.val) μ ν)
    (hb : ∀ᶠ n in atTop,
      μ n {ω | ∃ s t, d s t ≤ δ ∧ ε < |X n ω s-X n ω t|} ≤ b) :
    ν {ω | ∃ s t, d s t ≤ δ ∧ ε < |Y ω s-Y ω t|} ≤ b := by
  classical
  let A (I : Finset T) := {ω | ∃ s ∈ I, ∃ t ∈ I, d s t ≤ δ ∧ ε < |Y ω s-Y ω t|}
  have hd : Directed (· ⊆ ·) A := by
    intro I J
    refine ⟨I ∪ J,?_,?_⟩
    · rintro ω ⟨s,hs,t,ht,h⟩
      exact ⟨s,mem_union_left _ hs,t,mem_union_left _ ht,h⟩
    · rintro ω ⟨s,hs,t,ht,h⟩
      exact ⟨s,mem_union_right _ hs,t,mem_union_right _ ht,h⟩
  have heq : {ω | ∃ s t, d s t ≤ δ ∧ ε < |Y ω s-Y ω t|} = ⋃ I, A I := by
    ext ω
    constructor
    · rintro ⟨s,t,h⟩
      exact Set.mem_iUnion.mpr ⟨{s,t},s,by simp,t,by simp,h⟩
    · rintro ⟨_,⟨I,rfl⟩,s,_,t,_,h⟩
      exact ⟨s,t,h⟩
  rw [heq,hd.measure_iUnion]
  exact iSup_le (fun I ↦ finite_modulus_bound μ ν X Y d δ ε b I (hfinite I) hb)

/-- Uniform continuity of the candidate is a conclusion of finite laws
and asymptotic equicontinuity, without Gaussian tail assumptions on its
unconditional law. -/
theorem limit_ae_uniformContinuous [PseudoMetricSpace T] [Countable T]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ω') [IsProbabilityMeasure ν]
    (X : (n : ℕ) → Ω n → T → ℝ) (Y : Ω' → T → ℝ)
    (hfinite : ∀ I : Finset T, TendstoInDistribution (fun n ω (i : I) ↦ X n ω i.val)
      atTop (fun ω (i : I) ↦ Y ω i.val) μ ν)
    (hmod : ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, μ n {ω | ∃ s t, dist s t ≤ δ ∧ ε < |X n ω s-X n ω t|} <
        ENNReal.ofReal η) :
    ∀ᵐ ω ∂ν, UniformContinuous (Y ω) := by
  have hr (k : ℕ) : 0 < (1/2:ℝ)^k := pow_pos (by norm_num) k
  choose δ hδ hb using fun k ↦ hmod ((1/2:ℝ)^k) ((1/2:ℝ)^k) (hr k) (hr k)
  let A (k : ℕ) := {ω | ∃ s t, dist s t ≤ δ k ∧ (1/2:ℝ)^k < |Y ω s-Y ω t|}
  have hsum : (∑' k, ν (A k)) ≠ ∞ := by
    apply ne_top_of_le_ne_top
      (summable_geometric_of_abs_lt_one (by norm_num : |(1/2:ℝ)| < 1)).tsum_ofReal_ne_top
    exact ENNReal.tsum_le_tsum (fun k ↦ countable_modulus_bound μ ν X Y dist
      (δ k) ((1/2:ℝ)^k) (ENNReal.ofReal ((1/2:ℝ)^k)) hfinite
      ((hb k).mono (fun _ hn ↦ hn.le)))
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  have he := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    (by norm_num : |(1/2:ℝ)| < 1)).eventually (gt_mem_nhds hε)
  obtain ⟨k,hk,hke⟩ := (hω.and he).exists
  refine ⟨δ k,hδ k,?_⟩
  intro s t hst
  have hh : |Y ω s-Y ω t| ≤ (1/2:ℝ)^k :=
    le_of_not_gt (fun h ↦ hk ⟨s,t,hst.le,h⟩)
  simpa only [Real.dist_eq] using hh.trans_lt hke

end LimitRegularity
end ResidualProcesses
