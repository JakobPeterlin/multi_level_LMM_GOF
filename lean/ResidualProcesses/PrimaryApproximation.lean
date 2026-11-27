import ResidualProcesses.PrimaryExpansion
import ResidualProcesses.TightFiniteLimits

/-! Finite approximation is preserved by the fitted fixed-effect
correction. Tight coefficients and weakly convergent scores supply the
required bounds; dependence on the same observations is unrestricted. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace PrimaryApproximation

open BoundedProcesses PrimaryCorrection StochasticBounds CompactPathApproximation TightFiniteLimits

theorem precompose_dist_le {I : Type*} (π : I → I) (f g : BoundedPath I) :
    dist (precompose π f) (precompose π g) ≤ dist f g := by
  apply (path_dist_le_iff _ _ dist_nonneg).mpr
  intro t
  exact (path_dist_le_iff f g dist_nonneg).mp le_rfl (π t)

theorem approximation_stability_bound {I : Type*} (π : I → I) (f g : BoundedPath I) :
    dist f (precompose π f) ≤ 2*dist f g+dist g (precompose π g) := by
  have h1 := dist_triangle f g (precompose π f)
  have h2 := dist_triangle g (precompose π g) (precompose π f)
  have h3 := precompose_dist_le π g f
  rw [dist_comm g f] at h3
  linarith

theorem approximation_of_uniform_replacement
    {I Ω : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω)
    (X Y : ℕ → Ω → BoundedPath I) (hY : FiniteApproximation P Y)
    (hXY : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P n {ω | δ < dist (X n ω) (Y n ω)})
      atTop (𝓝 0)) : FiniteApproximation P X := by
  intro ε η hε hη
  obtain ⟨S,π,hπ,hy⟩ := hY (ε/2) (η/2) (by positivity) (by positivity)
  refine ⟨S,π,hπ,?_⟩
  have he := (hXY (ε/4) (by positivity)).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < η/2)))
  filter_upwards [hy,he] with n hn hne
  have hsub : {ω | ε < dist (X n ω) (precompose π (X n ω))} ⊆
      {ω | ε/4 < dist (X n ω) (Y n ω)} ∪
      {ω | ε/2 < dist (Y n ω) (precompose π (Y n ω))} := by
    intro ω hω
    by_contra hh
    simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_lt] at hh
    change ε < dist (X n ω) (precompose π (X n ω)) at hω
    have hb := approximation_stability_bound π (X n ω) (Y n ω)
    linarith [hh.1,hh.2]
  calc
    _ ≤ P n {ω | ε/4 < dist (X n ω) (Y n ω)}+
        P n {ω | ε/2 < dist (Y n ω) (precompose π (Y n ω))} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ < ENNReal.ofReal (η/2)+ENNReal.ofReal (η/2) := ENNReal.add_lt_add hne hn
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

theorem approximation_sub {I Ω : Type*} [Nonempty I] [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (X Y : ℕ → Ω → BoundedPath I)
    (hX : FiniteApproximation P X) (hY : FiniteApproximation P Y) :
    FiniteApproximation P (fun n ω ↦ X n ω-Y n ω) := by
  intro ε η hε hη
  obtain ⟨S,π,hπ,hx⟩ := hX (ε/4) (η/2) (by positivity) (by positivity)
  obtain ⟨T,ρ,hρ,hy⟩ := hY (ε/4) (η/2) (by positivity) (by positivity)
  obtain ⟨U,σ,hσ,hsπ,hsρ⟩ := common_two_net_maps S T π ρ hπ hρ
  refine ⟨U,σ,hσ,?_⟩
  filter_upwards [hx,hy] with n hn hny
  have hsub : {ω | ε < dist (X n ω-Y n ω) (precompose σ (X n ω-Y n ω))} ⊆
      {ω | ε/4 < dist (X n ω) (precompose π (X n ω))} ∪
      {ω | ε/4 < dist (Y n ω) (precompose ρ (Y n ω))} := by
    intro ω hω
    by_contra hh
    simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_lt] at hh
    have hx' := refinement_error (X n ω) σ π hsπ (by positivity) hh.1
    have hy' := refinement_error (Y n ω) σ ρ hsρ (by positivity) hh.2
    have heq : precompose σ (X n ω-Y n ω) = precompose σ (X n ω)-precompose σ (Y n ω) := by
      ext t; rfl
    have hb := dist_sub_sub_le (X n ω) (Y n ω) (precompose σ (X n ω)) (precompose σ (Y n ω))
    change ε < dist (X n ω-Y n ω) (precompose σ (X n ω-Y n ω)) at hω
    rw [heq] at hω
    linarith
  calc
    _ ≤ P n {ω | ε/4 < dist (X n ω) (precompose π (X n ω))}+
        P n {ω | ε/4 < dist (Y n ω) (precompose ρ (Y n ω))} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ < ENNReal.ofReal (η/2)+ENNReal.ofReal (η/2) := ENNReal.add_lt_add hn hny
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

theorem precompose_correction {I p : Type*} [Fintype p]
    (π : I → I) (A : p → BoundedPath I) (T : p → ℝ) :
    precompose π (correction A T) = correction (fun j ↦ precompose π (A j)) T := by
  ext t
  simp only [correction_apply]
  change correction A T (π t) = _
  rw [correction_apply]
  rfl

theorem correction_finite_approximation {I Ω p : Type*} [MeasurableSpace Ω] [Fintype p]
    [MeasurableSpace (p → BoundedPath I)] [BorelSpace (p → BoundedPath I)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Ω → p → BoundedPath I) (hA : Measurable A) (htight : IsTightMeasureSet {P.map A})
    (T : ℕ → Ω → p → ℝ) (hT : Bounded (fun _ ↦ P) T) :
    FiniteApproximation (fun _ ↦ P) (fun n ω ↦ correction (A ω) (T n ω)) := by
  intro ε η hε hη
  obtain ⟨B,hB,hb⟩ := hT (η/2) (by positivity)
  let c : ℝ := Fintype.card p
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let δ := ε/(c*B+1)
  have hden : 0 < c*B+1 := by positivity
  have hδ : 0 < δ := div_pos hε hden
  obtain ⟨S,π,hπ,ha⟩ := tight_vector_finite_approximation P A hA htight hδ
    (by positivity : 0 < η/2)
  refine ⟨S,π,hπ,?_⟩
  filter_upwards [hb] with n hn
  have hsub : {ω | ε < dist (correction (A ω) (T n ω))
      (precompose π (correction (A ω) (T n ω)))} ⊆
      {ω | δ < ‖A ω-(fun j ↦ precompose π (A ω j))‖} ∪ {ω | B < ‖T n ω‖} := by
    intro ω hω
    by_contra hh
    simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_lt] at hh
    have hbnd := correction_norm_le (A ω-(fun j ↦ precompose π (A ω j))) (T n ω)
    rw [correction_sub_left] at hbnd
    have hprod : c*‖A ω-(fun j ↦ precompose π (A ω j))‖*‖T n ω‖ ≤ c*δ*B :=
      mul_le_mul (mul_le_mul_of_nonneg_left hh.1 hc) hh.2 (norm_nonneg _) (by positivity)
    have hδε : c*δ*B ≤ ε := by
      have heq : δ*(c*B+1) = ε := div_mul_cancel₀ ε hden.ne'
      nlinarith [hδ.le]
    change ε < dist (correction (A ω) (T n ω)) (precompose π (correction (A ω) (T n ω))) at hω
    rw [precompose_correction,dist_eq_norm] at hω
    exact not_lt_of_ge (hbnd.trans (hprod.trans hδε)) hω
  calc
    _ ≤ P {ω | δ < ‖A ω-(fun j ↦ precompose π (A ω j))‖}+P {ω | B < ‖T n ω‖} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    _ < ENNReal.ofReal (η/2)+ENNReal.ofReal (η/2) := ENNReal.add_lt_add ha hn
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end PrimaryApproximation
end ResidualProcesses
