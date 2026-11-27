import ResidualProcesses.CDFGeometry
import ResidualProcesses.RightContinuousSuprema
import ResidualProcesses.StochasticBounds

/-! The ordering-distribution route to O3. The error is constructed
from the observed cdf and a deterministic envelope; its convergence is
derived from O1 and domination of the limit, including almost-sure
domination. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Real ENNReal

namespace ResidualProcesses
namespace OrderingDomination

open RightContinuousSuprema CDFGeometry

noncomputable def excess (F F0 : ℝ → ℝ) (C α : ℝ) : ℝ :=
  pairSup (fun s t ↦ max (F t-F s-C*|F0 t-F0 s|^α) 0)

theorem excess_bounded (F F0 : ℝ → ℝ) (C α : ℝ) (hC : 0 ≤ C)
    (hF : ∀ t, 0 ≤ F t ∧ F t ≤ 1) :
    BddAbove (Set.range (fun q : OrderedPair ℝ ↦ max (F q.val.2-F q.val.1-
      C*|F0 q.val.2-F0 q.val.1|^α) 0)) := by
  refine ⟨1,?_⟩
  rintro _ ⟨q,rfl⟩
  apply max_le
  · have hr := mul_nonneg hC (Real.rpow_nonneg (abs_nonneg (F0 q.val.2-F0 q.val.1)) α)
    linarith [(hF q.val.2).2,(hF q.val.1).1]
  · norm_num

theorem excess_nonneg (F F0 : ℝ → ℝ) (C α : ℝ) (hC : 0 ≤ C)
    (hF : ∀ t, 0 ≤ F t ∧ F t ≤ 1) : 0 ≤ excess F F0 C α :=
  (le_max_right _ _).trans (le_ciSup (excess_bounded F F0 C α hC hF) ⟨(0,0),le_rfl⟩)

theorem excess_dominates (F : StieltjesFunction ℝ) (F0 : ℝ → ℝ) (C α : ℝ) (hC : 0 ≤ C)
    (hF : ∀ t, 0 ≤ F t ∧ F t ≤ 1) (s t : ℝ) :
    |F s-F t| ≤ C*|F0 s-F0 t|^α+excess F F0 C α := by
  have hinc (u v : ℝ) (huv : u ≤ v) : F v-F u-C*|F0 v-F0 u|^α ≤ excess F F0 C α :=
    (le_max_left _ _).trans (le_ciSup (excess_bounded F F0 C α hC hF) ⟨(u,v),huv⟩)
  rcases le_total s t with hst|hts
  · rw [abs_of_nonpos (sub_nonpos.mpr (F.mono hst))]
    have hh := hinc s t hst
    rw [abs_sub_comm (F0 t) (F0 s)] at hh
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (F.mono hts))]
    linarith [hinc t s hts]

theorem excess_le_uniform_error (F G F0 : ℝ → ℝ) (C α : ℝ)
    (hF : ∀ t, 0 ≤ F t ∧ F t ≤ 1) (hG : ∀ t, 0 ≤ G t ∧ G t ≤ 1)
    (hdom : ∀ s t, s ≤ t → G t-G s ≤ C*|F0 t-F0 s|^α) :
    excess F F0 C α ≤ 2*UniformCDFError.error F G := by
  have hb := UniformCDFError.error_bounds F G hF hG
  apply ciSup_le
  intro q
  apply max_le
  · have hh := cdf_increment_error F G _ hb.2 q.val.1 q.val.2
    linarith [hdom q.val.1 q.val.2 q.property]
  · exact mul_nonneg (by norm_num) hb.1

/-- Measurability uses only the current cdf, not the limiting random
cdf. Both thresholds in the supremum can be restricted to rationals. -/
theorem excess_measurable {Ω : Type*} [MeasurableSpace Ω]
    (F : Ω → StieltjesFunction ℝ) (F0 : StieltjesFunction ℝ) (C α : ℝ)
    (hC : 0 ≤ C) (hα : 0 < α)
    (hF : ∀ ω t, 0 ≤ F ω t ∧ F ω t ≤ 1)
    (hmF : ∀ t, Measurable (fun ω ↦ F ω t)) :
    Measurable (fun ω ↦ excess (F ω) F0 C α) := by
  apply pair_sup_measurable
  · intro s t
    exact (((hmF t).sub (hmF s)).sub_const _).max measurable_const
  · intro ω
    exact excess_bounded (F ω) F0 C α hC (hF ω)
  · intro ω s t a b ha hb hsa htb
    have hFn := (stieltjes_right_limit (F ω) t b hb htb).sub
      (stieltjes_right_limit (F ω) s a ha hsa)
    have hF0 := ((stieltjes_right_limit F0 t b hb htb).sub
      (stieltjes_right_limit F0 s a ha hsa)).abs
    exact (hFn.sub ((hF0.rpow_const (.inr hα.le)).const_mul C)).max tendsto_const_nhds

theorem small_of_ae_norm_le {Ω E H : Type*} [MeasurableSpace Ω] [Norm E] [Norm H]
    (P : ℕ → Measure Ω) (X : ℕ → Ω → E) (Y : ℕ → Ω → H)
    (hY : StochasticBounds.Small P Y)
    (hbound : ∀ n, ∀ᵐ ω ∂P n, ‖X n ω‖ ≤ ‖Y n ω‖) : StochasticBounds.Small P X := by
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hY ε hε) (fun _ ↦ zero_le)
  intro n
  apply measure_mono_ae
  filter_upwards [hbound n] with ω hω
  exact fun h ↦ h.trans_le hω

theorem excess_vanishes {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (F : ℕ → Ω → StieltjesFunction ℝ)
    (G : Ω → StieltjesFunction ℝ) (F0 : StieltjesFunction ℝ) (C α : ℝ) (hC : 0 ≤ C)
    (hF : ∀ n ω t, 0 ≤ F n ω t ∧ F n ω t ≤ 1)
    (hG : ∀ ω t, 0 ≤ G ω t ∧ G ω t ≤ 1)
    (hlim : StochasticBounds.Small P (fun n ω ↦ UniformCDFError.error (F n ω) (G ω)))
    (hdom : ∀ n, ∀ᵐ ω ∂P n, ∀ s t, s ≤ t → G ω t-G ω s ≤ C*|F0 t-F0 s|^α) :
    StochasticBounds.Small P (fun n ω ↦ excess (F n ω) F0 C α) := by
  apply small_of_ae_norm_le P _ _ (StochasticBounds.small_const_mul P _ hlim 2)
  intro n
  filter_upwards [hdom n] with ω hω
  rw [Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (excess_nonneg _ _ _ _ hC (hF n ω)),
    abs_of_nonneg (mul_nonneg (by norm_num) (UniformCDFError.error_bounds _ _ (hF n ω) (hG ω)).1)]
  exact excess_le_uniform_error _ _ _ _ _ (hF n ω) (hG ω) hω

def GlobalDomination {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (ρ : ℕ → Ω → ℝ → ℝ → ℝ) : Prop :=
  ∃ d : PseudoMetricSpace ℝ, letI := d
    TotallyBounded (Set.univ : Set ℝ) ∧ ∃ ζ : ℕ → Ω → ℝ,
      (∀ n ω, 0 ≤ ζ n ω) ∧ (∀ n, Measurable (ζ n)) ∧ StochasticBounds.Small P ζ ∧
      ∀ n ω s t, (ρ n ω s t)^2 ≤ (dist s t)^2+ζ n ω

/-- The ordering-distribution condition of `prop:O3-sufficient`(a) implies (O3), with the error and totally bounded geometry
explicitly constructed. -/
theorem ordering_condition_implies_global {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (F : ℕ → Ω → StieltjesFunction ℝ)
    (F0 : StieltjesFunction ℝ) (C α : ℝ) (hC : 0 < C) (hα : 0 < α) (hα2 : α ≤ 2)
    (hF : ∀ n ω t, 0 ≤ F n ω t ∧ F n ω t ≤ 1) (hF0 : ∀ t, 0 ≤ F0 t ∧ F0 t ≤ 1)
    (hmF : ∀ n t, Measurable (fun ω ↦ F n ω t))
    (hlim : StochasticBounds.Small P (fun n ω ↦ excess (F n ω) F0 C α))
    (ρ : ℕ → Ω → ℝ → ℝ → ℝ)
    (hρ : ∀ n ω s t, (ρ n ω s t)^2 ≤ |F n ω s-F n ω t|) : GlobalDomination P ρ := by
  refine ⟨cdfPseudoMetric F0 C α hα hα2,
    cdf_geometry_totally_bounded F0 hF0 C α hC hα hα2,
    fun n ω ↦ excess (F n ω) F0 C α,
    fun n ω ↦ excess_nonneg _ _ _ _ hC.le (hF n ω),
    fun n ↦ excess_measurable (F n) F0 C α hC.le hα (hF n) (hmF n),hlim,?_⟩
  intro n ω s t
  change (ρ n ω s t)^2 ≤ (cdfDistance F0 C α s t)^2+_
  rw [cdf_distance_sq F0 C α hC.le]
  exact (hρ n ω s t).trans (excess_dominates _ _ _ _ hC.le (hF n ω) s t)

/-- The dominated random-limit proposition: only the cdf convergence
and the fixed envelope for the limit are assumed, never O3 itself. -/
theorem dominated_random_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (F : ℕ → Ω → StieltjesFunction ℝ)
    (G : Ω → StieltjesFunction ℝ) (F0 : StieltjesFunction ℝ)
    (C α : ℝ) (hC : 0 < C) (hα : 0 < α) (hα2 : α ≤ 2)
    (hF : ∀ n ω t, 0 ≤ F n ω t ∧ F n ω t ≤ 1)
    (hG : ∀ ω t, 0 ≤ G ω t ∧ G ω t ≤ 1) (hF0 : ∀ t, 0 ≤ F0 t ∧ F0 t ≤ 1)
    (hmF : ∀ n t, Measurable (fun ω ↦ F n ω t))
    (hlim : StochasticBounds.Small P (fun n ω ↦ UniformCDFError.error (F n ω) (G ω)))
    (hdom : ∀ n, ∀ᵐ ω ∂P n, ∀ s t, s ≤ t → G ω t-G ω s ≤ C*|F0 t-F0 s|^α)
    (ρ : ℕ → Ω → ℝ → ℝ → ℝ)
    (hρ : ∀ n ω s t, (ρ n ω s t)^2 ≤ |F n ω s-F n ω t|) :
    GlobalDomination P ρ :=
  ordering_condition_implies_global P F F0 C α hC hα hα2 hF hF0 hmF
    (excess_vanishes P F G F0 C α hC.le hF hG hlim hdom) ρ hρ

theorem empirical_domination (F : StieltjesFunction ℝ) (G F0 : ℝ → ℝ) (C α : ℝ)
    (hC : 0 ≤ C) (hF : ∀ t, 0 ≤ F t ∧ F t ≤ 1) (hG : ∀ t, 0 ≤ G t ∧ G t ≤ 1)
    (hdom : ∀ s t, s ≤ t → G t-G s ≤ C*|F0 t-F0 s|^α) (s t : ℝ) :
    |F s-F t| ≤ C*|F0 s-F0 t|^α+2*UniformCDFError.error F G :=
  (excess_dominates F F0 C α hC hF s t).trans
    (add_le_add (le_refl _) (excess_le_uniform_error F G F0 C α hF hG hdom))

/-- With a deterministic cdf limit, no further domination assumption
is required. Atoms in the limit remain admissible. -/
theorem deterministic_ordering_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (F : ℕ → Ω → StieltjesFunction ℝ) (G : StieltjesFunction ℝ)
    (hF : ∀ n ω t, 0 ≤ F n ω t ∧ F n ω t ≤ 1) (hG : ∀ t, 0 ≤ G t ∧ G t ≤ 1)
    (hmF : ∀ n t, Measurable (fun ω ↦ F n ω t))
    (hlim : StochasticBounds.Small P (fun n ω ↦ UniformCDFError.error (F n ω) G))
    (ρ : ℕ → Ω → ℝ → ℝ → ℝ)
    (hρ : ∀ n ω s t, (ρ n ω s t)^2 ≤ |F n ω s-F n ω t|) : GlobalDomination P ρ := by
  apply dominated_random_limit P F (fun _ ↦ G) G 1 1 (by norm_num) (by norm_num)
    (by norm_num) hF (fun _ ↦ hG) hG hmF hlim ?_ ρ hρ
  intro n
  exact Eventually.of_forall (fun _ s t _ ↦ by simpa only [Real.rpow_one,one_mul] using le_abs_self (G t-G s))

end OrderingDomination
end ResidualProcesses
