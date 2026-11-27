import Paper0.OrderedGaussianBound
import Paper0.MultiplierConsistency
import Paper0.MinimumRankConsistency

/-! Theorem 10 for the projected secondary processes. The bound is uniform
in all fitted orderings and scales at each sample size. The Monte Carlo
conclusion integrates over the primary data and all the secondary draws. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped ENNReal
namespace P0.ProjectedConsistency
set_option maxHeartbeats 1000000
open ResidualProcesses BoundedProcesses TildeCalibration TildeRepresentation ProjectedLikelihood
  RandomLMMKernels GaussianSubspaces OrderedGaussianBound
variable {Ω T : Type*} [MeasurableSpace Ω] {N k : ℕ}

noncomputable def marks (rotation : Bool) (W : Matrix (Fin N) (Fin k) ℝ) (z : Fin N → ℝ) :=
  if rotation then Real.sqrt (noiseDimension W (noFixed N):ℝ) • direction W z else noiseProjection W (noFixed N) *ᵥ z

theorem tail {J : Type*} [Fintype J] (w : J × T → Fin N → ℝ) (hw : ∀ t i, 0≤w t i ∧ w t i≤1)
    (W : Matrix (Fin N) (Fin k) ℝ) (hr : 0<noiseDimension W (noFixed N))
    (order : J → Fin N ≃ Fin N) (sorted : ∀ j t, Antitone (w (j,t) ∘ order j))
    (rotation : Bool) {a : ℝ} (ha : 0<a) :
    (standardNormalLaw (Fin N)).real {z | a ≤ ‖paths w hw (marks rotation W z)‖} ≤ 2*Fintype.card J/a^2 := by
  let G := standardNormalLaw (Fin N)
  let H := fun z ↦ ‖paths w hw (marks rotation W z)‖
  have mem : MemLp H 2 G := by
    cases rotation with
    | false =>
      have v : MemLp (fun z : Fin N → ℝ ↦ z) 2 G := (memLp_pi_iff).mpr fun i ↦ (standard_normal_coordinate_law i).hasGaussianLaw.memLp_two
      exact (((paths w hw).comp (noiseProjection W (noFixed N)).mulVecLin.toContinuousLinearMap).lipschitzWith.comp_memLp (by simp) v).norm
    | true =>
      let s := Real.sqrt (noiseDimension W (noFixed N):ℝ)
      have m : Measurable H := ((paths w hw).continuous.comp (continuous_const_smul s)).norm.measurable.comp (direction_measurable W)
      apply MemLp.of_bound m.aestronglyMeasurable (‖paths w hw‖*s)
      apply ae_of_all; intro z; change |‖paths w hw (s • direction W z)‖| ≤ _
      rw [abs_of_nonneg (norm_nonneg _)]
      apply ((paths w hw).le_opNorm _).trans
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.sqrt_nonneg _) (TildeBL.direction_norm_le W z)) (norm_nonneg _)
  have bound : (∫ z, (H z)^2 ∂G) ≤ 2*Fintype.card J := by
    cases rotation with
    | false => exact vector_moment w hw W order sorted
    | true => exact (transfer W hr (paths w hw)).le.trans (vector_moment w hw W order sorted)
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all G (fun z ↦ sq_nonneg (H z))) mem.integrable_sq (a^2)
  rw [le_div_iff₀ (sq_pos_of_pos ha),mul_comm]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono (fun z hz ↦ (sq_le_sq₀ ha.le (norm_nonneg _)).mpr hz)) (sq_nonneg a)).trans (h.trans bound)

theorem measurable_mc {D A : Type*} [MeasurableSpace D] [MeasurableSpace A]
    (B : ℕ) (t : D → ℝ) (s : D × A → ℝ) (mt : Measurable t) (ms : Measurable s) :
    Measurable fun z : D × (Fin B → A) ↦ Consistency.mcPValue B (t z.1) (fun a ↦ s (z.1,a)) z.2 := by
  classical
  let v (b : Fin B) (z : D × (Fin B → A)) : ℝ := if t z.1 ≤ s (z.1,z.2 b) then 1 else 0
  have m b : Measurable (v b) := Measurable.ite
    (measurableSet_le (mt.comp measurable_fst) (ms.comp (measurable_fst.prodMk ((measurable_pi_apply b).comp measurable_snd))))
    measurable_const measurable_const
  have eq (z : D × (Fin B → A)) : Consistency.mcPValue B (t z.1) (fun a ↦ s (z.1,a)) z.2 =
      (1+∑ b, v b z)/((B:ℝ)+1) := by
    simp [Consistency.mcPValue,v,Finset.sum_boole]
  simp_rw [eq]
  exact (measurable_const.add (Finset.measurable_sum _ (fun b _ ↦ m b))).div_const _

theorem power {A : ℕ → Type*} [∀ n, MeasurableSpace (A n)]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : ∀ n, Measure (A n)) [∀ n, IsProbabilityMeasure (Q n)]
    (obs : ℕ → Ω → BoundedPath T) (sec : (n : ℕ) → Ω → A n → BoundedPath T)
    (mo : ∀ n, Measurable fun z ↦ ‖obs n z‖) (ms : ∀ n, Measurable fun z : Ω × A n ↦ ‖sec n z.1 z.2‖)
    (signal : ℕ → ℝ) (rate : ℕ → Ω → ℝ)
    (hs : Tendsto (fun n ↦ P {z | ‖obs n z‖ < signal n}) atTop (𝓝 0))
    (hr : ∀ ε>0, Tendsto (fun n ↦ P {z | ε < rate n z}) atTop (𝓝 0))
    (bound : ∀ᶠ n in atTop, ∀ z, (Q n).real {a | signal n ≤ ‖sec n z a‖} ≤ rate n z)
    (B : ℕ) (α : ℝ) (hα : 1 ≤ α*((B:ℝ)+1)) :
    (∀ ε>0, Tendsto (fun n ↦ P {z | ENNReal.ofReal ε < Q n {a | ‖obs n z‖ ≤ ‖sec n z a‖}}) atTop (𝓝 0)) ∧
    Tendsto (fun n ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ Q n)))
      {z | α < Consistency.mcPValue B ‖obs n z.1‖ (fun a ↦ ‖sec n z.1 a‖) z.2}) atTop (𝓝 0) := by
  obtain ⟨hp,mc⟩ := MultiplierConsistency.rejection P Q obs sec signal rate hs hr bound B α hα
  refine ⟨hp,?_⟩
  let E (n : ℕ) := {z : Ω × (Fin B → A n) | α < Consistency.mcPValue B ‖obs n z.1‖ (fun a ↦ ‖sec n z.1 a‖) z.2}
  have event (n : ℕ) : MeasurableSet (E n) := by
    have measurable := measurable_mc (D:=Ω) (A:=A n) B (fun x ↦ ‖obs n x‖)
      (fun z ↦ ‖sec n z.1 z.2‖) (mo n) (ms n)
    exact measurableSet_lt measurable_const measurable
  apply MinimumRankConsistency.unconditional P (fun n ↦ Measure.pi fun _ : Fin B ↦ Q n) E event
  exact mc

end P0.ProjectedConsistency
