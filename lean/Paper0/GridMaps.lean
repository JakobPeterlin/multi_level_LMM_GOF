import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! The two reported statistics as joint continuous functions of a limit
path and its grid. The grid carries the weak topology for root CvM and the
Hausdorff topology of nonempty compact subsets for KS. -/
open Filter Topology TopologicalSpace MeasureTheory Set
open scoped BoundedContinuousFunction
namespace P0.GridMaps

private theorem continuous_maximum :
    Continuous (fun K : NonemptyCompacts ℝ ↦ sSup (K : Set ℝ)) := by
  apply continuous_iff_continuousAt.mpr
  intro K
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have near := (NonemptyCompacts.isOpen_inter_nonempty_of_isOpen (isOpen_Ioi (a:=a))).mem_nhds
      (x:=K) ⟨_,K.isCompact.sSup_mem K.nonempty,ha⟩
    filter_upwards [near] with L hL
    obtain ⟨x,hx,hax⟩ := hL
    exact lt_of_lt_of_le hax (le_csSup L.isCompact.bddAbove hx)
  · intro a ha
    have hin : (K : Set ℝ) ⊆ Iio a := fun x hx ↦ (le_csSup K.isCompact.bddAbove hx).trans_lt ha
    have near := (NonemptyCompacts.isOpen_subsets_of_isOpen (isOpen_Iio (a:=a))).mem_nhds
      (x:=K) hin
    filter_upwards [near] with L hL
    exact hL (L.isCompact.sSup_mem L.nonempty)

theorem ks {T : Type*} [MetricSpace T] :
    Continuous (fun p : (T →ᵇ ℝ) × NonemptyCompacts T ↦ sSup ((fun x ↦ |p.1 x|) '' (p.2 : Set T))) := by
  let g := fun (p : (T →ᵇ ℝ) × NonemptyCompacts T) (t : T) ↦ |p.1 t|
  have hg : Continuous g.uncurry := by dsimp [g,Function.uncurry]; fun_prop
  exact continuous_maximum.comp (continuous_snd.nonemptyCompacts_map' hg)

private theorem integral_joint {T : Type*} [MetricSpace T] [MeasurableSpace T] [BorelSpace T] :
    Continuous (fun p : (T →ᵇ ℝ) × ProbabilityMeasure T ↦ ∫ x, p.1 x ∂p.2) := by
  apply continuous_prod_of_continuous_lipschitzWith _ 1
  · exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction
  · intro μ
    apply LipschitzWith.mk_one
    intro f g
    rw [Real.dist_eq, ← integral_sub (f.integrable _) (g.integrable _)]
    have hh := norm_integral_le_of_norm_le_const (μ := (μ : Measure T))
      (f := fun x ↦ f x - g x) (C := dist f g) (Eventually.of_forall (fun x ↦
        (by simpa only [← dist_eq_norm] using (BoundedContinuousFunction.dist_coe_le_dist (f:=f) (g:=g) x))))
    simpa [Real.norm_eq_abs] using hh

theorem rootCvm {T : Type*} [MetricSpace T] [MeasurableSpace T] [BorelSpace T] :
    Continuous (fun p : (T →ᵇ ℝ) × ProbabilityMeasure T ↦ Real.sqrt (∫ x, (p.1 x)^2 ∂p.2)) := by
  have h := @integral_joint T _ _ _
  have hp : Continuous (fun p : (T →ᵇ ℝ) × ProbabilityMeasure T ↦ (p.1^2,p.2)) := by fun_prop
  exact Real.continuous_sqrt.comp (h.comp hp)
/-- If a conditional path law and its data-dependent grid converge weakly and
in the grid topology on a realised subsequence, the statistic law converges.
The same map applies with a vector of statistic columns. -/
theorem statistic_law {E A S : Type*} [MetricSpace E] [MetricSpace A] [MetricSpace S]
    [SecondCountableTopology E] [SecondCountableTopology A]
    [MeasurableSpace E] [MeasurableSpace A] [MeasurableSpace S]
    [BorelSpace E] [BorelSpace A] [BorelSpace S]
    (stat : E × A → S) (hs : Continuous stat) :
    Continuous (fun p : ProbabilityMeasure E × A ↦ p.1.map (fun x ↦ stat (x,p.2))) := by
  have hprod : Continuous (fun p : ProbabilityMeasure E × A ↦ p.1.prod (diracProba p.2)) :=
    ProbabilityMeasure.continuous_prod.comp
      (continuous_fst.prodMk (continuous_diracProba.comp continuous_snd))
  have he (p : ProbabilityMeasure E × A) :
      (p.1.prod (diracProba p.2)).map stat = p.1.map (fun x ↦ stat (x,p.2)) := by
    apply Subtype.ext
    change ((p.1 : Measure E).prod (Measure.dirac p.2)).map stat =
      (p.1 : Measure E).map (fun x ↦ stat (x,p.2))
    rw [Measure.prod_dirac, Measure.map_map hs.measurable measurable_prodMk_right]; rfl
  exact ((ProbabilityMeasure.continuous_map hs).comp hprod).congr he

end P0.GridMaps
