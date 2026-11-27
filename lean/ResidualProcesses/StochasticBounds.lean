import ResidualProcesses.PairedScale
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Norm bounds in outer probability, with arbitrary dependence and no
moment assumptions. Weak convergence supplies stochastic boundedness;
vanishing errors and products are handled by explicit event bounds. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace StochasticBounds

def Small {Ω E : Type*} [MeasurableSpace Ω] [Norm E]
    (P : ℕ → Measure Ω) (X : ℕ → Ω → E) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω | ε < ‖X n ω‖}) atTop (𝓝 0)

def Bounded {Ω E : Type*} [MeasurableSpace Ω] [Norm E]
    (P : ℕ → Measure Ω) (X : ℕ → Ω → E) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop,
    P n {ω | B < ‖X n ω‖} < ENNReal.ofReal η

theorem norm_tail_vanishes {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (P : Measure E) [IsFiniteMeasure P] :
    Tendsto (fun n : ℕ ↦ P {x | (n:ℝ) < ‖x‖}) atTop (𝓝 0) := by
  apply CDFProbability.measure_events_tendsto_zero P _
    (fun _ ↦ measurableSet_lt measurable_const continuous_norm.measurable)
  apply Eventually.of_forall
  intro x
  have h : ∀ᶠ n : ℕ in atTop, ‖x‖ ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)
  exact h.mono (fun n hn ↦ not_lt_of_ge hn)

theorem stationary_bounded {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E) (hX : AEMeasurable X P) :
    Bounded (fun _ ↦ P) (fun _ ↦ X) := by
  intro η hη
  obtain ⟨n,hn⟩ := ((norm_tail_vanishes (P.map X)).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))).exists
  refine ⟨(n:ℝ)+1,by positivity,Eventually.of_forall (fun _ ↦ ?_)⟩
  rw [Measure.map_apply_of_aemeasurable hX
    (measurableSet_lt measurable_const continuous_norm.measurable)] at hn
  apply lt_of_le_of_lt (measure_mono ?_) hn
  intro ω hω
  change (n:ℝ) < ‖X ω‖
  change (n:ℝ)+1 < ‖X ω‖ at hω
  linarith

/-- Weak convergence alone gives the norm bound, without moments,
independence, or a compact-support assumption. -/
theorem bounded_of_distribution_limit
    {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure Ω') [IsProbabilityMeasure Q]
    (X : ℕ → Ω → E) (Y : Ω' → E)
    (hlim : TendstoInDistribution X atTop Y P Q) : Bounded P X := by
  intro η hη
  obtain ⟨k,hk⟩ := ((norm_tail_vanishes (Q.map Y)).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))).exists
  let R : ℝ := (k:ℝ)+1
  let C : Set E := {x | R ≤ ‖x‖}
  have hc : IsClosed C := isClosed_le continuous_const continuous_norm
  have hprob : Q.map Y C < ENNReal.ofReal η := by
    apply lt_of_le_of_lt (measure_mono ?_) hk
    intro x hx
    change (k:ℝ) < ‖x‖
    change (k:ℝ)+1 ≤ ‖x‖ at hx
    linarith
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hlim.tendsto hc
  simp only [ProbabilityMeasure.coe_mk] at hport
  have hev := eventually_lt_of_limsup_lt (hport.trans_lt hprob)
  refine ⟨R,by dsimp [R]; positivity,hev.mono (fun n hn ↦ ?_)⟩
  rw [Measure.map_apply_of_aemeasurable (hlim.forall_aemeasurable n) hc.measurableSet] at hn
  apply lt_of_le_of_lt (measure_mono ?_) hn
  intro ω hω
  change R < ‖X n ω‖ at hω
  change R ≤ ‖X n ω‖
  exact hω.le

theorem small_of_norm_le {Ω E F : Type*} [MeasurableSpace Ω] [Norm E] [Norm F]
    (P : ℕ → Measure Ω) (X : ℕ → Ω → E) (Y : ℕ → Ω → F)
    (hY : Small P Y) (h : ∀ n ω, ‖X n ω‖ ≤ ‖Y n ω‖) : Small P X := by
  intro ε hε
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hY ε hε)
    (fun _ ↦ zero_le) (fun n ↦ measure_mono (fun ω hω ↦ hω.trans_le (h n ω)))

theorem small_add {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : ℕ → Measure Ω) (X Y : ℕ → Ω → E) (hX : Small P X) (hY : Small P Y) :
    Small P (fun n ω ↦ X n ω+Y n ω) := by
  intro ε hε
  have hx := hX (ε/2) (by positivity)
  have hy := hY (ε/2) (by positivity)
  have ht := hx.add hy
  simp only [zero_add] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le)
  intro n
  apply (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  by_contra hh
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_lt] at hh
  have hn := norm_add_le (X n ω) (Y n ω)
  change ε < ‖X n ω+Y n ω‖ at hω
  linarith [hh.1,hh.2]

theorem small_const_mul {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (X : ℕ → Ω → ℝ) (hX : Small P X) (c : ℝ) :
    Small P (fun n ω ↦ c*X n ω) := by
  intro ε hε
  by_cases hc : c = 0
  · simp [hc,not_lt_of_ge hε.le]
  have hcpos : 0 < |c| := abs_pos.mpr hc
  have ht := hX (ε/|c|) (div_pos hε hcpos)
  convert ht using 1
  funext n
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq,Real.norm_eq_abs,abs_mul]
  rw [div_lt_iff₀ hcpos,mul_comm |c|]

theorem small_mul_bounded {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (X Y : ℕ → Ω → ℝ) (hX : Small P X) (hY : Bounded P Y) :
    Small P (fun n ω ↦ X n ω*Y n ω) := by
  intro ε hε
  have h := PairedScale.vanishing_scalar_times_bounded_path P X
    (fun n ω (_ : Unit) ↦ Y n ω) hX
    (by simpa only [Bounded,Real.norm_eq_abs,exists_const] using hY) hε
  simpa only [Real.norm_eq_abs,exists_const] using h

theorem small_bilinear {Ω E F G : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    (P : ℕ → Measure Ω) (X : ℕ → Ω → E) (Y : ℕ → Ω → F)
    (B : E → F → G) (c : ℝ) (hc : 0 ≤ c)
    (hB : ∀ x y, ‖B x y‖ ≤ c*‖x‖*‖y‖) (hX : Small P X) (hY : Bounded P Y) :
    Small P (fun n ω ↦ B (X n ω) (Y n ω)) := by
  have hx : Small P (fun n ω ↦ ‖X n ω‖) := by
    simpa only [Small,Real.norm_eq_abs,abs_norm] using hX
  have hy : Bounded P (fun n ω ↦ ‖Y n ω‖) := by
    simpa only [Bounded,Real.norm_eq_abs,abs_norm] using hY
  have hp := small_const_mul P _ (small_mul_bounded P _ _ hx hy) c
  apply small_of_norm_le P _ _ hp
  intro n ω
  simpa only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hc
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))),mul_assoc] using hB (X n ω) (Y n ω)

theorem small_bounded {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : ℕ → Measure Ω) (X : ℕ → Ω → E) (hX : Small P X) : Bounded P X := by
  intro η hη
  exact ⟨1,by norm_num,(hX 1 (by norm_num)).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))⟩

theorem bounded_add {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (P : ℕ → Measure Ω) (X Y : ℕ → Ω → E) (hX : Bounded P X) (hY : Bounded P Y) :
    Bounded P (fun n ω ↦ X n ω+Y n ω) := by
  intro η hη
  obtain ⟨B,hB,hb⟩ := hX (η/2) (by positivity)
  obtain ⟨C,hC,hc⟩ := hY (η/2) (by positivity)
  refine ⟨B+C,by positivity,?_⟩
  filter_upwards [hb,hc] with n hn hnc
  have hsub : {ω | B+C < ‖X n ω+Y n ω‖} ⊆
      {ω | B < ‖X n ω‖} ∪ {ω | C < ‖Y n ω‖} := by
    intro ω hω
    by_contra hh
    simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_lt] at hh
    have ht := norm_add_le (X n ω) (Y n ω)
    change B+C < ‖X n ω+Y n ω‖ at hω
    linarith [hh.1,hh.2]
  calc
    _ ≤ P n {ω | B < ‖X n ω‖}+P n {ω | C < ‖Y n ω‖} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ < ENNReal.ofReal (η/2)+ENNReal.ofReal (η/2) := ENNReal.add_lt_add hn hnc
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end StochasticBounds
end ResidualProcesses
