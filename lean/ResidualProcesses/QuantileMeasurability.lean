import ResidualProcesses.ObservedQuantileRange

/-! Measurability of the implemented ceiling order statistic, its central
range, and the full-range fallback. Ties require no exclusion. -/

open MeasureTheory

namespace ResidualProcesses
namespace QuantileMeasurability

/-- The k-th sorted value is measurable even when the sorting permutation
itself changes at ties. Its sublevel event is a finite union over orderings. -/
theorem sorted_value_measurable {n : ℕ} (k : Fin n) :
    Measurable (fun v : Fin n → ℝ ↦ v (Tuple.sort v k)) := by
  classical
  apply measurable_of_Iic
  intro x
  have he : {v : Fin n → ℝ | v (Tuple.sort v k) ≤ x}=
      ⋃ p : Equiv.Perm (Fin n), {v | Monotone (v ∘ p)} ∩ {v | v (p k) ≤ x} := by
    ext v
    simp only [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq]
    constructor
    · intro h
      exact ⟨Tuple.sort v,Tuple.monotone_sort v,h⟩
    · rintro ⟨p,hp,hx⟩
      have hh := congrFun (Tuple.comp_sort_eq_comp_iff_monotone.mpr hp) k
      change v (p k)=v (Tuple.sort v k) at hh
      rwa [← hh]
  change MeasurableSet {v : Fin n → ℝ | v (Tuple.sort v k) ≤ x}
  rw [he]
  apply MeasurableSet.iUnion
  intro p
  apply MeasurableSet.inter _ (measurableSet_le (measurable_pi_apply (p k)) measurable_const)
  change MeasurableSet {v : Fin n → ℝ | ∀ i j, i ≤ j → v (p i) ≤ v (p j)}
  simp only [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  apply MeasurableSet.iInter
  intro hij
  exact measurableSet_le (measurable_pi_apply (p i)) (measurable_pi_apply (p j))

theorem quantile_measurable {n : ℕ} (hn : 0 < n) (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    Measurable (fun v : Fin n → ℝ ↦ EmpiricalOrderQuantile.quantile hn v p hp hp1) :=
  sorted_value_measurable (EmpiricalOrderQuantile.index n hn p hp hp1)

/-- The complete central-range/full-range choice is measurable. -/
theorem ordering_interval_measurable {n : ℕ} (hn : 0 < n) :
    Measurable (QuantileEnergy.orderingInterval hn) := by
  have hlo : Measurable (EmpiricalOrderQuantile.lower hn) :=
    quantile_measurable hn (1/20) (by norm_num) (by norm_num)
  have hhi : Measurable (EmpiricalOrderQuantile.upper hn) :=
    quantile_measurable hn (19/20) (by norm_num) (by norm_num)
  exact Measurable.ite (measurableSet_lt measurable_const (hhi.sub hlo)) (hhi.sub hlo)
    ((sorted_value_measurable ⟨n-1,by omega⟩).sub (sorted_value_measurable ⟨0,hn⟩))

theorem observed_interval_measurable {E C : Type*} [MeasurableSpace E] [Fintype C] [DecidableEq C]
    (s : C → ℕ) (hn : 0 < ThreeProfileDesign.size s)
    (A B : E → C → ℝ) (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun e ↦ ObservedQuantileRange.observedInterval s hn (A e) (B e)) := by
  apply (ordering_interval_measurable (ObservedQuantileRange.observation_count_pos s hn)).comp
  apply Measurable.of_eval
  intro i
  exact ((measurable_pi_apply _).comp hA).add (((measurable_pi_apply _).comp hB).mul_const _)

end QuantileMeasurability
end ResidualProcesses
