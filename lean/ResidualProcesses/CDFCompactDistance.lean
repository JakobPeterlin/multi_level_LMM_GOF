import ResidualProcesses.ContinuousCDFLaw
import ResidualProcesses.CompactFamilyGeometry
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Distance from an empirical cdf to a compact family is measurable
from cdf coordinates alone. Borel measurability in the nonseparable
bounded-function space is neither used nor assumed. -/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace CDFCompactDistance

open BoundedProcesses

noncomputable def asPath (F : ℝ → ℝ) (hF : ∀ t, 0 ≤ F t ∧ F t ≤ 1) : BoundedPath ℝ :=
  ⟨F,memℓp_infty ⟨1,by
    rintro _ ⟨t,rfl⟩
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hF t).1] using (hF t).2⟩⟩

theorem as_path_distance_eq_error (F G : ℝ → ℝ)
    (hF : ∀ t, 0 ≤ F t ∧ F t ≤ 1) (hG : ∀ t, 0 ≤ G t ∧ G t ≤ 1) :
    dist (asPath F hF) (asPath G hG) = UniformCDFError.error F G := by
  apply le_antisymm
  · exact (path_dist_le_iff _ _ (UniformCDFError.error_bounds F G hF hG).1).mpr
      (UniformCDFError.error_bounds F G hF hG).2
  · apply ciSup_le
    exact (path_dist_le_iff (asPath F hF) (asPath G hG) dist_nonneg).mp le_rfl

theorem distance_measurable {Ω : Type*} [MeasurableSpace Ω]
    (F : Ω → StieltjesFunction ℝ) (hF : ∀ ω t, 0 ≤ F ω t ∧ F ω t ≤ 1)
    (hmF : ∀ t, Measurable (fun ω ↦ F ω t))
    (g : BoundedPath ℝ) (hg : Continuous (fun t ↦ g t)) :
    Measurable (fun ω ↦ dist (asPath (F ω) (hF ω)) g) := by
  apply measurable_of_Ioi
  intro ε
  change MeasurableSet {ω | ε < dist (asPath (F ω) (hF ω)) g}
  by_cases hε : 0 ≤ ε
  · simp_rw [path_dist_gt_iff _ _ hε]
    apply UniformCDFError.right_limit_event_measurable
      (fun ω t ↦ |F ω t-g t|)
      (fun t ↦ continuous_abs.measurable.comp ((hmF t).sub_const (g t)))
    intro ω t r hr hrt
    exact ((RightContinuousSuprema.stieltjes_right_limit (F ω) t r hr hrt).sub
      (hg.continuousAt.tendsto.comp hr)).abs
  · have heq : {ω | ε < dist (asPath (F ω) (hF ω)) g} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq,Set.mem_univ,iff_true]
      exact (lt_of_not_ge hε).trans_le dist_nonneg
    rw [heq]
    exact MeasurableSet.univ

theorem compact_distance_measurable {Ω : Type*} [MeasurableSpace Ω]
    (F : Ω → StieltjesFunction ℝ) (hF : ∀ ω t, 0 ≤ F ω t ∧ F ω t ≤ 1)
    (hmF : ∀ t, Measurable (fun ω ↦ F ω t))
    (C : Set (BoundedPath ℝ)) (hC : IsCompact C)
    (hc : ∀ g ∈ C, Continuous (fun t ↦ g t)) :
    Measurable (fun ω ↦ Metric.infDist (asPath (F ω) (hF ω)) C) := by
  obtain ⟨D,hDC,hcount,hdense⟩ := hC.isSeparable.exists_countable_dense_subset
  have hcl : closure D = C :=
    Set.Subset.antisymm (closure_minimal hDC hC.isClosed) hdense
  have heq (ω : Ω) : Metric.infDist (asPath (F ω) (hF ω)) C =
      ⨅ g : D, dist (asPath (F ω) (hF ω)) g.val := by
    rw [← hcl,Metric.infDist_closure,Metric.infDist_eq_iInf]
  simp_rw [heq]
  let : Countable D := hcount.to_subtype
  exact Measurable.iInf (fun g ↦ distance_measurable F hF hmF g.val (hc g.val (hDC g.property)))

theorem compact_increment_bound (F : ℝ → ℝ) (hF : ∀ t, 0 ≤ F t ∧ F t ≤ 1)
    (C : Set (BoundedPath ℝ)) (hC : IsCompact C) (hne : C.Nonempty)
    (a : ℝ) (ha : Metric.infDist (asPath F hF) C ≤ a) (s t : ℝ) :
    |F s-F t| ≤ (CompactFamilyGeometry.distance C hC s t)^2+2*a := by
  obtain ⟨g,hg,heq⟩ := hC.exists_infDist_eq_dist hne (asPath F hF)
  have hdist : dist (asPath F hF) g ≤ a := heq ▸ ha
  have ha0 : 0 ≤ a := dist_nonneg.trans hdist
  have hb := (path_dist_le_iff _ _ ha0).mp hdist
  have hs : |F s-g s| ≤ a := hb s
  have ht : |F t-g t| ≤ a := hb t
  have hinc := CompactFamilyGeometry.increment_le_distance_sq C hC g hg s t
  have h1 := abs_sub_le (F s) (g s) (F t)
  have h2 := abs_sub_le (g s) (g t) (F t)
  rw [abs_sub_comm (g t) (F t)] at h2
  linarith

end CDFCompactDistance
end ResidualProcesses
