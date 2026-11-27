import ResidualProcesses.ConditionalStatisticReplacement

/-! Finite-column conditional error control, used only to assemble smoothing
scales within a single retained statistic. The number of columns is fixed. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace ResidualProcesses
namespace ConditionalFiniteUnion

/-- A fixed finite collection of vanishing conditional error probabilities
has a vanishing conditional union probability. All dimensions may change. -/
theorem conditional_union {E J : Type*} [MeasurableSpace E] [Fintype J] [Nonempty J]
    (P : ℕ → Measure E) [∀ n, IsProbabilityMeasure (P n)]
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
    (Q : (n : ℕ) → E → Measure (Ω n)) [∀ n e, IsProbabilityMeasure (Q n e)]
    (A : (n : ℕ) → E → J → Set (Ω n))
    (hA : ∀ j γ, 0 < γ → Tendsto (fun n ↦ P n {e | γ < (Q n e).real (A n e j)}) atTop (𝓝 0)) :
    ∀ γ : ℝ, 0 < γ → Tendsto (fun n ↦ P n {e | γ < (Q n e).real (⋃ j, A n e j)}) atTop (𝓝 0) := by
  intro γ hγ
  have hJ : (0 : ℝ)<Fintype.card J := by exact_mod_cast Fintype.card_pos
  let a := γ/(Fintype.card J : ℝ)
  have ha : 0 < a := div_pos hγ hJ
  have hs := tendsto_finset_sum Finset.univ (fun j _ ↦ hA j a ha)
  simp only [Finset.sum_const_zero] at hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall (fun _ ↦ zero_le))
  apply Eventually.of_forall
  intro n
  apply le_trans (measure_mono (μ := P n) ?_) (measure_iUnion_fintype_le (P n) _)
  intro e he
  by_contra hh
  have hb j : (Q n e).real (A n e j) ≤ a := le_of_not_gt (fun hj ↦ hh (Set.mem_iUnion.mpr ⟨j,hj⟩))
  have hle : (Q n e).real (⋃ j, A n e j) ≤ γ := by
    calc
      _ ≤ ∑ j, (Q n e).real (A n e j) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _ : J, a := Finset.sum_le_sum (fun j _ ↦ hb j)
      _ = γ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,a]; field_simp
  exact not_lt_of_ge hle he

/-- The same argument controls sums of finitely many conditional error
probabilities without introducing a common convergence rate. -/
theorem finite_sum {E J : Type*} [MeasurableSpace E] [Fintype J] [Nonempty J]
    (P : ℕ → Measure E) [∀ n, IsProbabilityMeasure (P n)] (f : ℕ → E → J → ℝ)
    (hf : ∀ j γ, 0 < γ → Tendsto (fun n ↦ P n {e | γ < f n e j}) atTop (𝓝 0)) :
    ∀ γ : ℝ, 0 < γ → Tendsto (fun n ↦ P n {e | γ < ∑ j, f n e j}) atTop (𝓝 0) := by
  intro γ hγ
  have hJ : (0 : ℝ)<Fintype.card J := by exact_mod_cast Fintype.card_pos
  let a := γ/(Fintype.card J : ℝ)
  have ha : 0 < a := div_pos hγ hJ
  have hs := tendsto_finset_sum Finset.univ (fun j _ ↦ hf j a ha)
  simp only [Finset.sum_const_zero] at hs
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall (fun _ ↦ zero_le))
  apply Eventually.of_forall
  intro n
  apply le_trans (measure_mono (μ := P n) ?_) (measure_iUnion_fintype_le (P n) _)
  intro e he
  by_contra hh
  have hb j : f n e j ≤ a := le_of_not_gt (fun hj ↦ hh (Set.mem_iUnion.mpr ⟨j,hj⟩))
  have hle : (∑ j, f n e j) ≤ γ := by
    calc
      _ ≤ ∑ _ : J, a := Finset.sum_le_sum (fun j _ ↦ hb j)
      _ = γ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,a]; field_simp
  exact not_lt_of_ge hle he

/-- Finitely many marginal interval bounds admit a single positive width
and a controlled outer exceptional probability. -/
theorem common_band {E J : Type*} [MeasurableSpace E] [Fintype J] [Nonempty J]
    (P : ℕ → Measure E) [∀ n, IsProbabilityMeasure (P n)]
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
    (Q : (n : ℕ) → E → Measure (Ω n)) [∀ n e, IsProbabilityMeasure (Q n e)]
    (T : (n : ℕ) → E → Ω n → J → ℝ)
    (hband : ∀ j η γ, 0 < η → 0 < γ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
      P n {e | ∃ x : ℝ, η ≤ (Q n e).real {z | |T n e z j-x| ≤ r}}<ENNReal.ofReal γ) :
    ∀ η γ : ℝ, 0 < η → 0 < γ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
      P n {e | ∃ j x, η ≤ (Q n e).real {z | |T n e z j-x| ≤ r}}<ENNReal.ofReal γ := by
  classical
  intro η γ hη hγ
  have hJ : (0 : ℝ)<Fintype.card J := by exact_mod_cast Fintype.card_pos
  let a := γ/(2*(Fintype.card J : ℝ))
  have ha : 0 < a := div_pos hγ (mul_pos (by norm_num) hJ)
  choose r hr hgood using (fun j ↦ hband j η a hη ha)
  let d := Finset.univ.inf' Finset.univ_nonempty r
  have hd : 0 < d := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun j _ ↦ hr j)
  have hdr j : d ≤ r j := Finset.inf'_le r (Finset.mem_univ j)
  refine ⟨d,hd,?_⟩
  filter_upwards [Filter.eventually_all.mpr hgood] with n hn
  have hsub : {e | ∃ j x, η ≤ (Q n e).real {z | |T n e z j-x| ≤ d}} ⊆
      ⋃ j, {e | ∃ x : ℝ, η ≤ (Q n e).real {z | |T n e z j-x| ≤ r j}} := by
    rintro e ⟨j,x,hx⟩
    apply Set.mem_iUnion.mpr
    refine ⟨j,x,hx.trans ?_⟩
    apply measureReal_mono (μ := Q n e) _ (measure_ne_top _ _)
    exact fun z hz ↦ hz.trans (hdr j)
  have hh := (measure_mono (μ := P n) hsub).trans (measure_iUnion_fintype_le (P n) _)
  have hsum : (∑ _ : J, ENNReal.ofReal a)=ENNReal.ofReal (γ/2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ha.le)]
    congr 1
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,a]
    field_simp
  have hle := hh.trans (Finset.sum_le_sum (fun j _ ↦ (hn j).le))
  rw [hsum] at hle
  exact hle.trans_lt (ENNReal.ofReal_lt_ofReal_iff hγ |>.mpr (by linarith))

end ConditionalFiniteUnion
end ResidualProcesses
