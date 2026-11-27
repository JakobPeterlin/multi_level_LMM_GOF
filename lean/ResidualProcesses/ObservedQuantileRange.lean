import ResidualProcesses.QuantileEnergy

/-! The implemented ceiling-quantile range, including its full-range
fallback, for the actual repeated-cell ordering. -/

open Finset Matrix
open scoped BigOperators

namespace ResidualProcesses
namespace ObservedQuantileRange

open ThreeProfileDesign EmpiricalOrderQuantile QuantileEnergy PredictionMatrices

variable {C : Type*} [Fintype C] [DecidableEq C]

theorem observation_count_pos (s : C → ℕ) (hn : 0 < size s) : 0 < Fintype.card (Obs s) := by
  rw [size_eq_card] at hn
  exact_mod_cast hn

noncomputable def values (s : C → ℕ) (A B : C → ℝ) : Fin (Fintype.card (Obs s)) → ℝ :=
  fun i ↦ cellSignal s A B ((Fintype.equivFin (Obs s)).symm i)

theorem values_interval_mass (s : C → ℕ) (A B : C → ℝ) (l u : ℝ) :
    EmpiricalOrderQuantile.intervalMass (values s A B) l u=CellIntervalMass.intervalMass s A B l u := by
  unfold EmpiricalOrderQuantile.intervalMass CellIntervalMass.intervalMass
  rw [size_eq_card]
  congr 1
  exact Equiv.sum_comp (Fintype.equivFin (Obs s)).symm
    (fun i ↦ if l ≤ cellSignal s A B i ∧ cellSignal s A B i ≤ u then (1 : ℝ) else 0)

theorem values_energy (s : C → ℕ) (A B : C → ℝ) :
    (∑ i, (values s A B i)^2)/(Fintype.card (Obs s) : ℝ)=
      sqNorm (cellSignal s A B)/size s := by
  rw [size_eq_card]
  congr 1
  exact Equiv.sum_comp (Fintype.equivFin (Obs s)).symm (fun i ↦ (cellSignal s A B i)^2)

noncomputable def observedInterval (s : C → ℕ) (hn : 0 < size s) (A B : C → ℝ) : ℝ :=
  orderingInterval (observation_count_pos s hn) (values s A B)

/-- Both required range bounds, from actual active-cell weight. The
implementation's fallback is inactive on this event, as proved here. -/
theorem observed_range_bounds (s : C → ℕ) (hn : 0 < size s) (A B : C → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (cells : Finset C) (hB : ∀ c ∈ cells, δ ≤ |B c|)
    (hmass : 1/4 ≤ ∑ c ∈ cells, weight s c) :
    δ ≤ observedInterval s hn A B ∧
    (observedInterval s hn A B)^2 ≤ 80*(sqNorm (cellSignal s A B)/size s) := by
  let v := values s A B
  let hn' := observation_count_pos s hn
  have hmass90 := central_mass hn' v
  rw [values_interval_mass] at hmass90
  have hlo := CellIntervalMass.central_interval_positive s hn A B δ
    (lower hn' v) (upper hn' v) cells hB hmass (by linarith)
  have hpos : 0 < upper hn' v-lower hn' v := hδ.trans_le hlo
  have he : observedInterval s hn A B=upper hn' v-lower hn' v :=
    ordering_interval_of_positive hn' v hpos
  rw [he]
  refine ⟨hlo,?_⟩
  have h := central_range_energy hn' v
  rwa [values_energy] at h

/-- Relative scales have a deterministic positive lower bound on the
same good-cell and bounded-energy event. No limiting ordering law or
separate quantile-consistency assumption is used. -/
theorem relative_scale_lower (s : C → ℕ) (hn : 0 < size s) (A B : C → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (cells : Finset C) (hB : ∀ c ∈ cells, δ ≤ |B c|)
    (hmass : 1/4 ≤ ∑ c ∈ cells, weight s c) (K c : ℝ) (hK : 0 ≤ K) (hc : 0 < c)
    (henergy : sqNorm (cellSignal s A B)/size s ≤ K) :
    0 < observedInterval s hn A B ∧ c/(80*K+1) ≤ c/observedInterval s hn A B := by
  obtain ⟨hlo,hup⟩ := observed_range_bounds s hn A B δ hδ cells hB hmass
  have hpos := hδ.trans_le hlo
  have hbound : observedInterval s hn A B ≤ 80*K+1 := by
    nlinarith [sq_nonneg (observedInterval s hn A B-1)]
  exact ⟨hpos,div_le_div_of_nonneg_left hc.le hpos hbound⟩

end ObservedQuantileRange
end ResidualProcesses
