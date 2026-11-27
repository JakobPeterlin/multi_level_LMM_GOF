import ResidualProcesses.CompactPathApproximation
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Real.Sqrt

/-! Every compact family of bounded paths induces a totally bounded
square-root increment semimetric on its index set. This does not require
an assumed density envelope or an assumed index-space modulus. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace CompactFamilyGeometry

open BoundedProcesses

noncomputable def evaluation {I : Type*} (C : Set (BoundedPath I)) (t : I) : C(C,ℝ) :=
  ⟨fun f ↦ f.val t,(lp.evalCLM ℝ (fun _ : I ↦ ℝ) ∞ t).continuous.comp continuous_subtype_val⟩

noncomputable def distance {I : Type*} (C : Set (BoundedPath I)) (hC : IsCompact C)
    (s t : I) : ℝ :=
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  Real.sqrt (dist (evaluation C s) (evaluation C t))

theorem distance_triangle {I : Type*} (C : Set (BoundedPath I)) (hC : IsCompact C)
    (s t u : I) : distance C hC s u ≤ distance C hC s t+distance C hC t u := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  dsimp only [distance]
  have h := dist_triangle (evaluation C s) (evaluation C t) (evaluation C u)
  have h1 := Real.sq_sqrt (dist_nonneg (x := evaluation C s) (y := evaluation C u))
  have h2 := Real.sq_sqrt (dist_nonneg (x := evaluation C s) (y := evaluation C t))
  have h3 := Real.sq_sqrt (dist_nonneg (x := evaluation C t) (y := evaluation C u))
  have hp := mul_nonneg (Real.sqrt_nonneg (dist (evaluation C s) (evaluation C t)))
    (Real.sqrt_nonneg (dist (evaluation C t) (evaluation C u)))
  nlinarith [Real.sqrt_nonneg (dist (evaluation C s) (evaluation C u)),
    Real.sqrt_nonneg (dist (evaluation C s) (evaluation C t)),
    Real.sqrt_nonneg (dist (evaluation C t) (evaluation C u))]

@[instance_reducible]
noncomputable def geometry {I : Type*} (C : Set (BoundedPath I)) (hC : IsCompact C) :
    PseudoMetricSpace I where
  dist := distance C hC
  dist_self t := by
    let : CompactSpace C := isCompact_iff_compactSpace.mp hC
    simp [distance]
  dist_comm s t := by
    let : CompactSpace C := isCompact_iff_compactSpace.mp hC
    simp only [distance,dist_comm]
  dist_triangle := distance_triangle C hC

theorem increment_le_distance_sq {I : Type*} (C : Set (BoundedPath I)) (hC : IsCompact C)
    (f : BoundedPath I) (hf : f ∈ C) (s t : I) :
    |f s-f t| ≤ (distance C hC s t)^2 := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  rw [distance,Real.sq_sqrt dist_nonneg]
  exact ContinuousMap.dist_apply_le_dist (f := evaluation C s) (g := evaluation C t) ⟨f,hf⟩

theorem geometry_totally_bounded {I : Type*} (C : Set (BoundedPath I)) (hC : IsCompact C) :
    letI := geometry C hC
    TotallyBounded (Set.univ : Set I) := by
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let := geometry C hC
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨S,π,hπ,hnet⟩ := CompactPathApproximation.compact_uniform_finite_approximation
    C hC (show 0 < (ε/2)^2 by positivity)
  refine ⟨S,S.finite_toSet,?_⟩
  intro t _
  apply Set.mem_iUnion.mpr
  refine ⟨π t,Set.mem_iUnion.mpr ⟨hπ t,?_⟩⟩
  change distance C hC t (π t) < ε
  have he : dist (evaluation C t) (evaluation C (π t)) ≤ (ε/2)^2 := by
    apply (ContinuousMap.dist_le (sq_nonneg _)).mpr
    intro f
    exact (path_dist_le_iff _ _ (sq_nonneg _)).mp (hnet f.val f.property) t
  have hs := Real.sqrt_le_sqrt he
  rw [Real.sqrt_sq (by positivity : 0 ≤ ε/2)] at hs
  dsimp only [distance]
  linarith

end CompactFamilyGeometry
end ResidualProcesses
