import ResidualProcesses.GaussianChaining
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-! Construction of path regularity from the checked Gaussian tail bound.
The countable-index step uses continuity from below of outer measure;
Borel--Cantelli then gives uniform continuity, rather than assuming it.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped BigOperators ENNReal

namespace ResidualProcesses
namespace GaussianRegularity

open GaussianChaining

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Finite-dimensional Gaussian modulus bounds pass to a countable index
set. Neither measurability of the supremum nor sample-path continuity is
needed: the finite-subset events form a countable directed union. -/
theorem countable_gaussian_modulus [IsProbabilityMeasure P]
    {T : Type*} [Countable T]
    (F : T → ℝ) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1)
    (ρ : T → T → ℝ)
    (hρ0 : ∀ s t, 0 ≤ ρ s t) (hρsym : ∀ s t, ρ s t = ρ t s)
    (hρtri : ∀ s t u, ρ s u ≤ ρ s t+ρ t u)
    (hdom : ∀ s t, (ρ s t)^2 ≤ |F s-F t|)
    (X : T → Ω → ℝ)
    (hX : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω-X t ω)
      (Real.toNNReal ((ρ s t)^2)) P) (K : ℕ) :
    P {ω | ∃ s t, ρ s t ≤ dyadicRadius K ∧
      2*chainBudget K+2*dyadicBudget K < |X s ω-X t ω|} ≤
        chainFailure K+ENNReal.ofReal (20*(1/2:ℝ)^K) := by
  classical
  let A (I : Finset T) := {ω | ∃ s ∈ I, ∃ t ∈ I, ρ s t ≤ dyadicRadius K ∧
    2*chainBudget K+2*dyadicBudget K < |X s ω-X t ω|}
  have hd : Directed (· ⊆ ·) A := by
    intro I J
    refine ⟨I ∪ J,?_,?_⟩
    · rintro ω ⟨s,hs,t,ht,h⟩
      exact ⟨s,mem_union_left _ hs,t,mem_union_left _ ht,h⟩
    · rintro ω ⟨s,hs,t,ht,h⟩
      exact ⟨s,mem_union_right _ hs,t,mem_union_right _ ht,h⟩
  have heq : {ω | ∃ s t, ρ s t ≤ dyadicRadius K ∧
      2*chainBudget K+2*dyadicBudget K < |X s ω-X t ω|} = ⋃ I, A I := by
    ext ω
    constructor
    · rintro ⟨s,t,h⟩
      exact Set.mem_iUnion.mpr ⟨{s,t},s,by simp,t,by simp,h⟩
    · rintro ⟨_,⟨I,rfl⟩,s,_,t,_,h⟩
      exact ⟨s,t,h⟩
  rw [heq,hd.measure_iUnion]
  apply iSup_le
  intro I
  rcases I.eq_empty_or_nonempty with rfl | hI
  · simp [A]
  · let : Nonempty I := hI.to_subtype
    have heqI : A I = {ω | ∃ s t : I, ρ s.val t.val ≤ dyadicRadius K ∧
        2*chainBudget K+2*dyadicBudget K < |X s.val ω-X t.val ω|} := by
      ext ω
      constructor
      · rintro ⟨s,hs,t,ht,h⟩
        exact ⟨⟨s,hs⟩,⟨t,ht⟩,h⟩
      · rintro ⟨s,t,h⟩
        exact ⟨s.val,s.property,t.val,t.property,h⟩
    rw [heqI]
    exact finite_gaussian_modulus (fun t : I ↦ F t.val)
      (fun t ↦ h0 t.val) (fun t ↦ h1 t.val) (fun s t : I ↦ ρ s.val t.val)
      (fun s t ↦ hρ0 _ _) (fun s t ↦ hρsym _ _) (fun s t u ↦ hρtri _ _ _)
      (fun s t ↦ hdom _ _) (fun t : I ↦ X t.val) (fun s t ↦ hX _ _) K

/-- The explicit modulus failure probabilities are summable. -/
theorem modulus_failure_summable :
    (∑' K, (chainFailure K+ENNReal.ofReal (20*(1/2:ℝ)^K))) ≠ ∞ := by
  simp_rw [modulus_failure_eq]
  have hs : Summable (fun K : ℕ ↦ 60/(2:ℝ)^K) := by
    simpa [div_eq_mul_inv,inv_pow] using
      (summable_geometric_of_abs_lt_one (by norm_num : |(1/2:ℝ)| < 1)).mul_left 60
  exact hs.tsum_ofReal_ne_top

/-- Almost every path on a countable index set is uniformly continuous
in its covariance semimetric. This is a conclusion of increment tails
and cdf domination, not a regularity hypothesis. -/
theorem ae_uniform_modulus [IsProbabilityMeasure P]
    {T : Type*} [Countable T]
    (F : T → ℝ) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1)
    (ρ : T → T → ℝ)
    (hρ0 : ∀ s t, 0 ≤ ρ s t) (hρsym : ∀ s t, ρ s t = ρ t s)
    (hρtri : ∀ s t u, ρ s u ≤ ρ s t+ρ t u)
    (hdom : ∀ s t, (ρ s t)^2 ≤ |F s-F t|)
    (X : T → Ω → ℝ)
    (hX : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω-X t ω)
      (Real.toNNReal ((ρ s t)^2)) P) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ s t, ρ s t ≤ δ → |X s ω-X t ω| < ε := by
  let A (K : ℕ) := {ω | ∃ s t, ρ s t ≤ dyadicRadius K ∧
    2*chainBudget K+2*dyadicBudget K < |X s ω-X t ω|}
  have hsum : (∑' K, P (A K)) ≠ ∞ := ne_top_of_le_ne_top modulus_failure_summable
    (ENNReal.tsum_le_tsum (fun K ↦
      countable_gaussian_modulus F h0 h1 ρ hρ0 hρsym hρtri hdom X hX K))
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  intro ε hε
  have hb := modulus_budgets_tendsto_zero.1.eventually (gt_mem_nhds hε)
  obtain ⟨K,hK,hbK⟩ := (hω.and hb).exists
  refine ⟨dyadicRadius K,dyadic_radius_pos K,?_⟩
  intro s t hst
  exact (le_of_not_gt (fun h ↦ hK ⟨s,t,hst,h⟩)).trans_lt hbK

/-- In a metric realization of the covariance geometry, the preceding
epsilon-delta conclusion is genuine uniform continuity. -/
theorem ae_uniformContinuous [IsProbabilityMeasure P]
    {T : Type*} [PseudoMetricSpace T] [Countable T]
    (F : T → ℝ) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1)
    (hdom : ∀ s t, (dist s t)^2 ≤ |F s-F t|)
    (X : T → Ω → ℝ)
    (hX : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω-X t ω)
      (Real.toNNReal ((dist s t)^2)) P) :
    ∀ᵐ ω ∂P, UniformContinuous (fun t ↦ X t ω) := by
  filter_upwards [ae_uniform_modulus F h0 h1 dist (fun _ _ ↦ dist_nonneg)
    dist_comm dist_triangle hdom X hX] with ω hω
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := hω ε hε
  exact ⟨δ,hδ,fun s t hst ↦ by simpa only [Real.dist_eq] using h s t hst.le⟩

end GaussianRegularity
end ResidualProcesses
