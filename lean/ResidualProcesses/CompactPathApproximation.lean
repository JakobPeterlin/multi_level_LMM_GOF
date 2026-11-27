import ResidualProcesses.BoundedProcesses
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Tight bounded-path laws have deterministic finite-coordinate
approximations. This is derived from compactness in the supremum norm,
without assuming continuity in a preassigned index semimetric. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace ResidualProcesses
namespace CompactPathApproximation

open BoundedProcesses

theorem finite_family_net {I J : Type*} [Fintype J]
    (f : J → BoundedPath I) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset I) (π : I → I), (∀ t, π t ∈ S) ∧
      ∀ j t, |f j t-f j (π t)| ≤ ε := by
  classical
  let v : I → J → ℝ := fun t j ↦ f j t
  have hv (t : I) : ‖v t‖ ≤ ‖f‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr
    intro j
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (f j) t).trans (norm_le_pi_norm f j)
  have ht : TotallyBounded (Set.range v) :=
    (isCompact_closedBall (0 : J → ℝ) ‖f‖).totallyBounded.subset (by
      rintro _ ⟨t,rfl⟩
      simpa only [Metric.mem_closedBall,dist_zero_right] using hv t)
  obtain ⟨s,hs,hfin,hcover⟩ := Metric.finite_approx_of_totallyBounded ht ε hε
  let : Fintype s := hfin.fintype
  let rep : s → I := fun x ↦ Classical.choose (hs x.property)
  have hrep (x : s) : v (rep x) = x.val := Classical.choose_spec (hs x.property)
  have hc (t : I) : ∃ x : s, dist (v t) x.val < ε := by
    have h := hcover (Set.mem_range_self t)
    simp only [Set.mem_iUnion,Metric.mem_ball] at h
    obtain ⟨x,hx,hxt⟩ := h
    exact ⟨⟨x,hx⟩,hxt⟩
  choose select hselect using hc
  refine ⟨Finset.univ.image rep,(fun t ↦ rep (select t)),fun t ↦ by simp,?_⟩
  intro j t
  have hdist : dist (v t) (v (rep (select t))) ≤ ε := by
    rw [hrep]
    exact (hselect t).le
  have h := (dist_le_pi_dist (v t) (v (rep (select t))) j).trans hdist
  simpa only [v,Real.dist_eq] using h

/-- Every compact set of bounded paths has one finite-coordinate
approximation working uniformly over that entire compact set. -/
theorem compact_uniform_finite_approximation {I : Type*}
    (C : Set (BoundedPath I)) (hC : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset I) (π : I → I), (∀ t, π t ∈ S) ∧
      ∀ f ∈ C, dist f (precompose π f) ≤ ε := by
  classical
  obtain ⟨F,hF,hcover⟩ := Metric.totallyBounded_iff.mp hC.totallyBounded (ε/3) (by positivity)
  let : Fintype F := hF.fintype
  obtain ⟨S,π,hπ,hnet⟩ := finite_family_net (fun g : F ↦ g.val) (by positivity : 0 < ε/3)
  refine ⟨S,π,hπ,?_⟩
  intro f hf
  have hfcover := hcover hf
  simp only [Set.mem_iUnion,Metric.mem_ball] at hfcover
  obtain ⟨g,hg,hfg⟩ := hfcover
  apply (path_dist_le_iff _ _ hε.le).mpr
  intro t
  have h1 := (path_dist_le_iff f g dist_nonneg).mp le_rfl t
  have h3 := (path_dist_le_iff f g dist_nonneg).mp le_rfl (π t)
  have h2 := hnet ⟨g,hg⟩ t
  have hab := abs_sub_le (f t) (g t) (f (π t))
  have hbc := abs_sub_le (g t) (g (π t)) (f (π t))
  rw [abs_sub_comm (g (π t)) (f (π t))] at hbc
  change |f t-f (π t)| ≤ ε
  dsimp only at h2
  linarith

/-- Tightness supplies finite approximation in probability; this is an
output, not an additional regularity assumption on the coefficient path. -/
theorem tight_finite_approximation {I Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → BoundedPath I) (hY : Measurable Y)
    (htight : IsTightMeasureSet {P.map Y}) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ (S : Finset I) (π : I → I), (∀ t, π t ∈ S) ∧
      P {ω | ε < dist (Y ω) (precompose π (Y ω))} < ENNReal.ofReal η := by
  obtain ⟨C,hC,hprob⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight
    (ENNReal.ofReal (η/2)) (ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨S,π,hπ,happrox⟩ := compact_uniform_finite_approximation C hC hε
  refine ⟨S,π,hπ,?_⟩
  have hp := hprob (P.map Y) (Set.mem_singleton _)
  rw [Measure.map_apply hY hC.isClosed.measurableSet.compl] at hp
  have hsub : {ω | ε < dist (Y ω) (precompose π (Y ω))} ⊆ Y ⁻¹' Cᶜ := by
    intro ω hω
    exact fun hy ↦ not_lt_of_ge (happrox (Y ω) hy) hω
  exact ((measure_mono hsub).trans hp).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (by linarith))

/-- A finite family of finite partitions has a common finite
refinement with representatives chosen among the original indices. -/
theorem common_finite_refinement {I J : Type*} [Nonempty I] [Fintype J]
    {F : J → Type*} [∀ j, Fintype (F j)] (labels : ∀ j, I → F j) :
    ∃ (S : Finset I) (π : I → I), (∀ t, π t ∈ S) ∧
      ∀ j t, labels j (π t) = labels j t := by
  classical
  let label : I → (j : J) → F j := fun t j ↦ labels j t
  let rep := Function.invFun label
  refine ⟨Finset.univ.image rep,(fun t ↦ rep (label t)),fun t ↦ by simp,?_⟩
  intro j t
  have h : label (rep (label t)) = label t := Function.invFun_eq (Set.mem_range_self t)
  exact congrFun h j

theorem refinement_error {I : Type*} (f : BoundedPath I) (π ρ : I → I)
    (hrefine : ∀ t, ρ (π t) = ρ t) {ε : ℝ} (hε : 0 ≤ ε)
    (happrox : dist f (precompose ρ f) ≤ ε) :
    dist f (precompose π f) ≤ 2*ε := by
  have hb := (path_dist_le_iff _ _ hε).mp happrox
  apply (path_dist_le_iff _ _ (by positivity)).mpr
  intro t
  have h1 := hb t
  have h2 := hb (π t)
  change |f t-f (ρ t)| ≤ ε at h1
  change |f (π t)-f (ρ (π t))| ≤ ε at h2
  rw [hrefine t] at h2
  have h := abs_sub_le (f t) (f (ρ t)) (f (π t))
  rw [abs_sub_comm (f (ρ t)) (f (π t))] at h
  change |f t-f (π t)| ≤ 2*ε
  linarith

theorem common_two_net_maps {I : Type*} [Nonempty I]
    (S T : Finset I) (π ρ : I → I) (hπ : ∀ t, π t ∈ S) (hρ : ∀ t, ρ t ∈ T) :
    ∃ (U : Finset I) (σ : I → I), (∀ t, σ t ∈ U) ∧
      (∀ t, π (σ t) = π t) ∧ (∀ t, ρ (σ t) = ρ t) := by
  classical
  let label : I → S × T := fun t ↦ (⟨π t,hπ t⟩,⟨ρ t,hρ t⟩)
  let rep := Function.invFun label
  have heq (t : I) : label (rep (label t)) = label t :=
    Function.invFun_eq (Set.mem_range_self t)
  refine ⟨Finset.univ.image rep,(fun t ↦ rep (label t)),fun t ↦ by simp,?_,?_⟩
  · intro t
    exact congrArg (fun z : S × T ↦ z.1.val) (heq t)
  · intro t
    exact congrArg (fun z : S × T ↦ z.2.val) (heq t)

theorem tight_vector_finite_approximation {I Ω p : Type*} [MeasurableSpace Ω] [Fintype p]
    [MeasurableSpace (p → BoundedPath I)] [BorelSpace (p → BoundedPath I)]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → p → BoundedPath I) (hY : Measurable Y)
    (htight : IsTightMeasureSet {P.map Y}) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ (S : Finset I) (π : I → I), (∀ t, π t ∈ S) ∧
      P {ω | ε < ‖Y ω-(fun j ↦ precompose π (Y ω j))‖} < ENNReal.ofReal η := by
  classical
  obtain ⟨C,hC,hprob⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight
    (ENNReal.ofReal (η/2)) (ENNReal.ofReal_pos.mpr (by positivity))
  let D : Set (BoundedPath I) := ⋃ j : p, (fun a : p → BoundedPath I ↦ a j) '' C
  have hD : IsCompact D := isCompact_iUnion (fun j ↦ hC.image (continuous_apply j))
  obtain ⟨S,π,hπ,happrox⟩ := compact_uniform_finite_approximation D hD hε
  refine ⟨S,π,hπ,?_⟩
  have hp := hprob (P.map Y) (Set.mem_singleton _)
  rw [Measure.map_apply hY hC.isClosed.measurableSet.compl] at hp
  have hsub : {ω | ε < ‖Y ω-(fun j ↦ precompose π (Y ω j))‖} ⊆ Y ⁻¹' Cᶜ := by
    intro ω hω hy
    change ε < ‖Y ω-(fun j ↦ precompose π (Y ω j))‖ at hω
    apply not_lt_of_ge _ hω
    apply (pi_norm_le_iff_of_nonneg hε.le).mpr
    intro j
    change ‖Y ω j-precompose π (Y ω j)‖ ≤ ε
    rw [← dist_eq_norm]
    exact happrox _ (Set.mem_iUnion.mpr ⟨j,⟨Y ω,hy,rfl⟩⟩)
  exact ((measure_mono hsub).trans hp).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (by linarith))

end CompactPathApproximation
end ResidualProcesses
