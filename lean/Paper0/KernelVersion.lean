import ResidualProcesses.RadialGeneralFdd
import ResidualProcesses.BoundedProcesses

/-! Why the random limiting kernel in Theorem 6 must be its continuous
modification. Pointwise convergence in probability by itself cannot
distinguish a diagonal spike at a continuously distributed random location. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace P0.KernelVersion
open ResidualProcesses BoundedProcesses RadialGeneral

variable {T : Type*} [DecidableEq T]
def value (u s t : T) : ℝ := if s=u ∧ t=u then 1 else 0

theorem fixed_pair [MeasurableSpace T] (P : Measure T) [NullSingletonClass P] (s t : T) :
    (fun u ↦ value u s t) =ᵐ[P] fun _ ↦ 0 := by
  filter_upwards [P.ae_ne s] with u h; simp [value,Ne.symm h]

/-- The spike is a genuine covariance matrix on every finite list, generated
by a single standard Gaussian times the indicator of the spike location. -/
theorem gram {I : Type*} [Fintype I] (u : T) (t : I → T) :
    let a : Matrix I Unit ℝ := fun i _ ↦ if t i=u then 1 else 0
    a*a.transpose = (fun i j ↦ value u (t i) (t j) : Matrix I I ℝ) := by
  intro a; ext i j; rw [Matrix.mul_apply,Fintype.sum_unique]; change (if t i=u then (1:ℝ) else 0)*(if t j=u then 1 else 0)=_
  by_cases h : t i=u <;> by_cases k : t j=u <;> simp [value,h,k]

noncomputable def bump (u : T) : ℝ →L[ℝ] BoundedPath T :=
  lp.singleContinuousLinearMap ℝ (fun _ : T ↦ ℝ) ∞ u

noncomputable def gap := ∫ z, min |z| 1 ∂(gaussianReal 0 1)

theorem gap_pos : 0 < gap := by
  let μ := gaussianReal 0 1
  have hi : Integrable (fun z : ℝ ↦ min |z| 1) μ := Integrable.of_bound (by fun_prop) 1
    (ae_of_all _ (fun z ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (le_min (abs_nonneg _) zero_le_one)]; exact min_le_right _ _))
  apply (integral_pos_iff_support_of_nonneg (μ:=μ) (fun z ↦ le_min (abs_nonneg z) zero_le_one) hi).mpr
  have eq : Function.support (fun z : ℝ ↦ min |z| 1) = ({0} : Set ℝ)ᶜ := by
    ext z; change min |z| 1 ≠ 0 ↔ z ≠ 0
    by_cases hz : z=0
    · simp [hz]
    · exact ⟨fun _ ↦ hz, fun _ ↦ (lt_min (abs_pos.mpr hz) zero_lt_one).ne'⟩
  let : NullSingletonClass μ := nullSingletonClass_gaussianReal (by norm_num)
  rw [eq,prob_compl_eq_one_sub (measurableSet_singleton _),measure_singleton]; norm_num

theorem separated (u : T) [MeasurableSpace ↥(BoundedPath T)] [BorelSpace ↥(BoundedPath T)] :
    gap ≤ blDistance (Measure.dirac (0 : BoundedPath T)) ((gaussianReal 0 1).map (bump u)) := by
  let f : BLClass ↥(BoundedPath T) := ⟨fun x ↦ min ‖x‖ 1,lipschitzWith_one_norm.min_const 1,
    fun x ↦ by rw [abs_of_nonneg (le_min (norm_nonneg _) zero_le_one)]; exact min_le_right _ _⟩
  have h := le_blDistance (Measure.dirac (0 : BoundedPath T)) ((gaussianReal 0 1).map (bump u)) f
  rw [integral_dirac' _ _ f.2.1.continuous.measurable.stronglyMeasurable,
    integral_map (bump u).continuous.measurable.aemeasurable f.2.1.continuous.measurable.aestronglyMeasurable] at h
  have norm_bump z : ‖bump u z‖ = |z| := lp.norm_single (by simp : (0:ℝ≥0∞)<∞) _ _
  change |min ‖(0 : BoundedPath T)‖ 1-(∫ z, min ‖bump u z‖ 1 ∂gaussianReal 0 1)| ≤ _ at h
  simp only [norm_zero,min_eq_left zero_le_one,zero_sub,abs_neg,norm_bump] at h
  exact (le_abs_self gap).trans h

end P0.KernelVersion
