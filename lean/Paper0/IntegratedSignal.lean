import Paper0.MinimumRankConsistency
import ResidualProcesses.MeasureCramerVonMises
import Mathlib.MeasureTheory.Function.L2Space

/-! The integrated signal in S9, with a different fitted probability
measure for every sample. The result applies to the empirical grid and to
any other fitted probability measure in the statement. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace P0.IntegratedSignal
open ResidualProcesses BoundedProcesses
variable {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
noncomputable def root (Q : Measure T) (f : T → ℝ) := Real.sqrt (∫ t, (f t)^2 ∂Q)

theorem l2 (Q : Measure T) (f : T → ℝ) (hf : MemLp f 2 Q) :
    root Q f = ‖hf.toLp f‖ := by
  have eq : ‖hf.toLp f‖^2 = ∫ t, (f t)^2 ∂Q := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with t ht
    rw [ht,Real.inner_apply,sq]
  rw [root,← eq,Real.sqrt_sq (norm_nonneg _)]

theorem bound (Q : Measure T) [IsProbabilityMeasure Q] (f : T → ℝ) (hf : MemLp f 2 Q)
    {a : ℝ} (ha : 0≤a) (le : ∀ t, |f t|≤a) : root Q f ≤ a := by
  apply (Real.sqrt_le_iff).mpr; refine ⟨ha,?_⟩
  calc _ ≤ ∫ _ : T, a^2 ∂Q := integral_mono hf.integrable_sq (integrable_const _) (fun t ↦ (sq_le_sq).mpr (by simpa [abs_of_nonneg ha] using le t))
       _ = _ := by simp

theorem perturbation (Q : Measure T) [IsProbabilityMeasure Q] (f g : T → ℝ)
    (hf : MemLp f 2 Q) (hg : MemLp g 2 Q) {a : ℝ} (ha : 0≤a) (le : ∀ t, |f t-g t|≤a) :
    |root Q f-root Q g|≤a := by
  rw [l2 Q f hf,l2 Q g hg]
  apply (abs_norm_sub_norm_le _ _).trans
  rw [← MemLp.toLp_sub,← l2]
  exact bound Q _ (hf.sub hg) ha le

theorem scaled (Q : Measure T) (f : T → ℝ) {a : ℝ} (ha : 0≤a) :
    root Q (fun t ↦ a*f t)=a*root Q f := by
  simp only [root,mul_pow,integral_const_mul,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha]

/-- A nonvanishing integrated squared drift, uniform concentration of the
oracle process and uniform replacement by the primary process imply the
stated lower bound. No independence of the measure from the data is used. -/
theorem primary (P : Measure Ω) [IsProbabilityMeasure P] (Q : ℕ → Ω → Measure T)
    [∀ n x, IsProbabilityMeasure (Q n x)] (f oracle drift : ℕ → Ω → T → ℝ)
    (scale : ℕ → ℝ) (hs : ∀ n, 0 ≤ scale n)
    (hf : ∀ n x, MemLp (f n x) 2 (Q n x)) (hd : ∀ n x, MemLp (drift n x) 2 (Q n x))
    {c : ℝ} (hc : 0<c)
    (signal : Tendsto (fun n ↦ P {x | (∫ t, (drift n x t)^2 ∂Q n x)<c}) atTop (𝓝 0))
    (concentration : ∀ ε>0, Tendsto (fun n ↦ P {x | ∃ t, ε < |oracle n x t-drift n x t|}) atTop (𝓝 0))
    (replacement : ∀ ε>0, Tendsto (fun n ↦ P {x | ∃ t, ε < |scale n*f n x t-oracle n x t|}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ P {x | scale n*root (Q n x) (f n x)<Real.sqrt c/2}) atTop (𝓝 0) := by
  let e := Real.sqrt c/4
  have ep : 0<e := div_pos (Real.sqrt_pos.mpr hc) (by norm_num)
  have lim := signal.add ((concentration e ep).add (replacement e ep))
  simp only [add_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ ↦ zero_le)
  intro n
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _))
  intro x hx
  by_contra bad
  simp only [Set.mem_union,Set.mem_setOf_eq,not_or,not_exists,not_lt] at bad
  have le t : |scale n*f n x t-drift n x t|≤2*e := by
    simpa only [two_mul] using (abs_sub_le _ (oracle n x t) _).trans (add_le_add (bad.2.2 t) (bad.2.1 t))
  have h := perturbation (Q n x) _ _ ((hf n x).const_mul (scale n)) (hd n x)
    (by positivity : 0≤2*e) le
  rw [scaled _ _ (hs n)] at h
  have lo : Real.sqrt c ≤ root (Q n x) (drift n x) := Real.sqrt_le_sqrt bad.1
  have a := (abs_le.mp h).1
  change scale n*root (Q n x) (f n x)<Real.sqrt c/2 at hx
  dsimp [e] at a; linarith
end P0.IntegratedSignal
