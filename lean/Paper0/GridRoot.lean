import Paper0.IntegratedSignal
import ResidualProcesses.MeasureCramerVonMises

/-! A 1-Lipschitz version of root CvM on the full bounded-path space.
It agrees with ordinary integration for every measurable path, including
indicator-weight paths. The same extension is used on all scale columns. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal
namespace P0.GridRoot
open ResidualProcesses BoundedProcesses CramerVonMises MeasureCramerVonMises
variable {I : Type*} [MeasurableSpace I]

private theorem exists_root (Q : ProbabilityMeasure I) :
    ∃ F : BoundedPath I → ℝ, LipschitzWith 1 F ∧ ∀ w : BoundedPath I, Measurable (fun i ↦ w i) →
      F w=IntegratedSignal.root Q (fun i ↦ w i) := by
  let f := fun w : BoundedPath I ↦ IntegratedSignal.root Q (fun i ↦ w i)
  let S := {w : BoundedPath I | Measurable (fun i ↦ w i)}
  have mem (w : BoundedPath I) (mw : w ∈ S) : MemLp (fun i ↦ w i) 2 (Q:Measure I) :=
    MemLp.of_bound mw.aestronglyMeasurable ‖w‖ (ae_of_all _ (fun i ↦ abs_apply_le_norm w i))
  have h : LipschitzOnWith 1 f S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro w hw v hv
    simp only [Real.dist_eq,NNReal.coe_one,one_mul]
    exact IntegratedSignal.perturbation Q _ _ (mem _ hw) (mem _ hv) (a:=dist w v) dist_nonneg (fun i ↦
      by simpa [dist_eq_norm,lp.coeFn_sub] using abs_apply_le_norm (w-v) i)
  obtain ⟨F,hF,eq⟩ := h.extend_real
  exact ⟨F,hF,fun w hw ↦ (eq hw).symm⟩

noncomputable def stat (Q : ProbabilityMeasure I) := Classical.choose (exists_root Q)
theorem lipschitz (Q : ProbabilityMeasure I) : LipschitzWith 1 (stat Q) := (Classical.choose_spec (exists_root Q)).1
theorem evaluates (Q : ProbabilityMeasure I) (w : BoundedPath I) (mw : Measurable fun i ↦ w i) :
    stat Q w=IntegratedSignal.root Q (fun i ↦ w i) := (Classical.choose_spec (exists_root Q)).2 w mw

private theorem square_gap {a b d : ℝ} (ha : 0≤a) (hb : 0≤b) (hd : 0≤d)
    (h : |a^2-b^2| ≤ d^2) : |a-b|≤d := by
  apply (sq_le_sq₀ (abs_nonneg _) hd).mp
  rw [sq_abs]
  obtain ⟨lo,hi⟩ := abs_le.mp h
  by_cases le : a≤b
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr le)]
  · nlinarith [mul_nonneg hb (sub_nonneg.mpr (le_of_not_ge le))]

variable [PseudoMetricSpace I] [OpensMeasurableSpace I]
/-- Uniform comparison in a neighbourhood of a compact set of uniformly
continuous paths. The finite-sample paths themselves may have jumps. -/
theorem compact (Q : ProbabilityMeasure I) (K : Set (BoundedPath I)) (hk : IsCompact K) (ne : K.Nonempty)
    (cont : ∀ w ∈ K, UniformContinuous (fun i ↦ w i)) {ε : ℝ} (he : 0<ε) :
    ∃ δ η ρ : ℝ, 0<δ ∧ 0<η ∧ 0<ρ ∧ ∀ Q' : ProbabilityMeasure I, goodEvent Q η ρ Q' →
      ∀ w : BoundedPath I, Metric.infDist w K < δ → |stat Q' w-stat Q w|≤ε := by
  obtain ⟨M,hM⟩ := hk.isBounded.exists_norm_le
  obtain ⟨η,ρ,hη,hρ,h⟩ := MeasureCramerVonMises.cvm_close_on_compact (Q:Measure I) K hk cont (le_max_right M 1)
    (fun w hw ↦ (hM w hw).trans (le_max_left _ _)) (sq_pos_of_pos (half_pos he))
  refine ⟨ε/4,η,ρ,by positivity,hη,hρ,?_⟩
  intro Q' good w near
  obtain ⟨v,hv,hv'⟩ := (Metric.infDist_lt_iff ne).mp near
  have mv := (cont v hv).continuous.measurable
  have close := h Q' good v hv
  rw [measureCvm_eq_integral _ v mv] at close
  have a := Real.sqrt_nonneg (∫ i,(v i)^2 ∂(Q':Measure I))
  have b := Real.sqrt_nonneg (∫ i,(v i)^2 ∂(Q:Measure I))
  have atv : |stat Q' v-stat Q v|≤ε/2 := by
    rw [evaluates _ _ mv,evaluates _ _ mv]
    unfold IntegratedSignal.root
    have aa := Real.sq_sqrt (integral_nonneg (μ:=(Q':Measure I)) (fun i ↦ sq_nonneg (v i)))
    have bb := Real.sq_sqrt (integral_nonneg (μ:=(Q:Measure I)) (fun i ↦ sq_nonneg (v i)))
    change |(∫ i,(v i)^2 ∂(Q':Measure I))-(∫ i,(v i)^2 ∂(Q:Measure I))|≤_ at close
    exact square_gap a b (half_pos he).le (by rw [aa,bb]; exact close)
  have left := (lipschitz Q').dist_le_mul w v
  have right := (lipschitz Q).dist_le_mul v w
  simp only [NNReal.coe_one,one_mul,Real.dist_eq] at left right
  rw [dist_comm v w] at right
  linarith [abs_sub_le (stat Q' w) (stat Q' v) (stat Q v),abs_sub_le (stat Q' w) (stat Q v) (stat Q w)]

end P0.GridRoot
