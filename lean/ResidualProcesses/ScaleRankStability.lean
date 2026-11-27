import ResidualProcesses.FiniteRankCalibration
import ResidualProcesses.StatisticReplacement

/-! Stability of symmetric scale selection within a single statistic.
No choice across diagnostics or multiple-testing procedure is introduced. -/

open MeasureTheory ProbabilityTheory Finset

namespace ResidualProcesses
namespace ScaleRankStability

open DataDrivenRanks FiniteRankCalibration

variable {J R : Type*} [Fintype J] [Nonempty J] [Fintype R]

/-- Preserving every weak comparison preserves every marginal rank and
therefore the entire symmetric minimum-rank score vector, including ties. -/
theorem score_eq_of_comparisons (A B : R → J → ℝ)
    (h : ∀ i j c, A i c ≤ A j c ↔ B i c ≤ B j c) : scaleScore A=scaleScore B := by
  have hr i c : rank (fun b ↦ -A b c) i=rank (fun b ↦ -B b c) i := by
    unfold rank
    congr 1
    ext j
    simp only [mem_filter,mem_univ,true_and,neg_le_neg_iff]
    exact h i j c
  funext i
  simp only [scaleScore,hr]

noncomputable def array (B : ℕ) (x : J → ℝ) (v : Fin B → J → ℝ) : Fin (B+1) → J → ℝ :=
  Fin.cons x v

theorem array_measurable {E : Type*} [MeasurableSpace E] (B : ℕ)
    (X : E → J → ℝ) (V : E → Fin B → J → ℝ) (hX : Measurable X) (hV : Measurable V) :
    Measurable (fun e ↦ array B (X e) (V e)) := by
  apply Measurable.of_eval
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact hX
  · exact (measurable_pi_apply j).comp hV

/-- If replacing row zero changes any weak comparison, some primary
coordinate either moved far or lies near a reference coordinate. -/
theorem comparison_error_subset (B : ℕ) {Ω : Type*}
    (X Y : Ω → J → ℝ) (V : Ω → Fin B → J → ℝ) (r : ℝ) :
    {ω | ∃ i j c, ¬(array B (X ω) (V ω) i c ≤ array B (X ω) (V ω) j c ↔
      array B (Y ω) (V ω) i c ≤ array B (Y ω) (V ω) j c)} ⊆
    {ω | ∃ c, r < |X ω c-Y ω c|} ∪ {ω | ∃ b c, |Y ω c-V ω b c| ≤ r} := by
  rintro ω ⟨i,j,c,hc⟩
  by_contra hh
  have herr : |X ω c-Y ω c| ≤ r := le_of_not_gt (fun h ↦ hh (Or.inl ⟨c,h⟩))
  have hfar b : r < |Y ω c-V ω b c| := lt_of_not_ge (fun h ↦ hh (Or.inr ⟨b,c,h⟩))
  apply hc
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp [array]
    · simp only [array,Fin.cons_zero,Fin.cons_succ]
      have h := StatisticReplacement.changed_comparison_subset (fun _ : Unit ↦ X ω c)
        (fun _ ↦ Y ω c) (fun _ ↦ V ω j c) r
      by_contra he
      have hne : (X ω c ≤ V ω j c) ≠ (Y ω c ≤ V ω j c) := by
        intro heq
        exact he (heq ▸ Iff.rfl)
      obtain hbad | hnear := h (a := ()) hne
      · exact not_lt_of_ge herr hbad
      · exact not_le_of_gt (hfar j) hnear
  · refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp only [array,Fin.cons_zero,Fin.cons_succ]
      have h := StatisticReplacement.changed_comparison_subset (fun _ : Unit ↦ -X ω c)
        (fun _ ↦ -Y ω c) (fun _ ↦ -V ω i c) r
      have hherr : |-X ω c-(-Y ω c)| ≤ r := by simpa only [neg_sub_neg,abs_sub_comm] using herr
      have hhfar : r < |-Y ω c-(-V ω i c)| := by simpa only [neg_sub_neg,abs_sub_comm] using hfar i
      by_contra he
      have hne : (-X ω c ≤ -V ω i c) ≠ (-Y ω c ≤ -V ω i c) := by
        simp only [neg_le_neg_iff]
        intro heq
        exact he (heq ▸ Iff.rfl)
      obtain hbad | hnear := h (a := ()) hne
      · exact not_lt_of_ge hherr hbad
      · exact not_le_of_gt hhfar hnear
    · simp [array]

/-- Any change in the final within-test calibrated rank is confined to
the same coordinate-error or near-reference events. -/
theorem rejection_error_subset (B k : ℕ) {Ω : Type*}
    (X Y : Ω → J → ℝ) (V : Ω → Fin B → J → ℝ) (r : ℝ) :
    {ω | (rank (scaleScore (array B (X ω) (V ω))) 0 ≤ k) ≠
      (rank (scaleScore (array B (Y ω) (V ω))) 0 ≤ k)} ⊆
    {ω | ∃ c, r < |X ω c-Y ω c|} ∪ {ω | ∃ b c, |Y ω c-V ω b c| ≤ r} := by
  intro ω hω
  apply comparison_error_subset B X Y V r
  by_contra hh
  have hc : ∀ i j c, array B (X ω) (V ω) i c ≤ array B (X ω) (V ω) j c ↔
      array B (Y ω) (V ω) i c ≤ array B (Y ω) (V ω) j c := by
    intro i j c
    by_contra he
    exact hh ⟨i,j,c,he⟩
  apply hω
  rw [score_eq_of_comparisons _ _ hc]

/-- Replacing the primary row changes the within-test rejection only on
coupling errors or near-reference events. Columns may be dependent and all
reference rows may be represented on a common probability space. -/
theorem rejection_difference_probability {E D : Type*} [MeasurableSpace E] [MeasurableSpace D]
    (ν : Measure E) (P : Measure D) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (B k : ℕ) (X Y : E → J → ℝ) (V : D → Fin B → J → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (hV : Measurable V) (r η : ℝ)
    (hband : ∀ b c x, P.real {z | |V z b c-x| ≤ r} ≤ η) :
    (ν.prod P).real {z | (rank (scaleScore (array B (X z.1) (V z.2))) 0 ≤ k) ≠
      (rank (scaleScore (array B (Y z.1) (V z.2))) 0 ≤ k)} ≤
      (∑ c, ν.real {e | r < |X e c-Y e c|})+(B : ℝ)*(Fintype.card J : ℝ)*η := by
  have hsub := rejection_error_subset B k (fun z : E × D ↦ X z.1)
    (fun z ↦ Y z.1) (fun z ↦ V z.2) r
  have hh := (measureReal_mono (μ := ν.prod P) hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have hfirst : (ν.prod P).real {z : E × D | ∃ c, r < |X z.1 c-Y z.1 c|} ≤
      ∑ c, ν.real {e | r < |X e c-Y e c|} := by
    have hU : {z : E × D | ∃ c, r < |X z.1 c-Y z.1 c|}=⋃ c, {z | r < |X z.1 c-Y z.1 c|} := by ext z; simp
    rw [hU]
    apply (measureReal_iUnion_fintype_le _).trans
    apply Finset.sum_le_sum
    intro c hc
    have hL : HasLaw (Prod.fst : E × D → E) ν (ν.prod P) := measurePreserving_fst.hasLaw
    exact (hL.measureReal_eq (p := fun e ↦ r < |X e c-Y e c|) (by measurability)).le
  have hsecond : (ν.prod P).real {z : E × D | ∃ b c, |Y z.1 c-V z.2 b c| ≤ r} ≤
      (B : ℝ)*(Fintype.card J : ℝ)*η := by
    have hU : {z : E × D | ∃ b c, |Y z.1 c-V z.2 b c| ≤ r}=
        ⋃ i : Fin B × J, {z | |Y z.1 i.2-V z.2 i.1 i.2| ≤ r} := by ext z; simp
    rw [hU]
    apply (measureReal_iUnion_fintype_le _).trans
    calc
      _ ≤ ∑ _ : Fin B × J, η := by
        apply Finset.sum_le_sum
        intro i hi
        exact StatisticReplacement.independent_band_bound ν P (fun e ↦ Y e i.2)
          (fun z ↦ V z i.1 i.2) ((measurable_pi_apply i.2).comp hY)
          ((measurable_pi_apply i.2).comp ((measurable_pi_apply i.1).comp hV)) r η (hband i.1 i.2)
      _ = _ := by simp [mul_assoc]
  exact hh.trans (add_le_add hfirst hsecond)

/-- Coupled event probabilities differ by at most their disagreement
probability, with outer-probability validity for arbitrary events. -/
theorem event_difference_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A B : Set Ω) :
    |P.real A-P.real B| ≤ P.real {ω | (ω ∈ A) ≠ (ω ∈ B)} := by
  let D := {ω | (ω ∈ A) ≠ (ω ∈ B)}
  have hab : A ⊆ B ∪ D := by intro ω hω; by_cases hh : ω ∈ B; exact Or.inl hh; exact Or.inr (fun he ↦ hh (Eq.mp he hω))
  have hba : B ⊆ A ∪ D := by intro ω hω; by_cases hh : ω ∈ A; exact Or.inl hh; exact Or.inr (fun he ↦ hh (Eq.mpr he hω))
  have h1 := (measureReal_mono (μ := P) hab (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have h2 := (measureReal_mono (μ := P) hba (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end ScaleRankStability
end ResidualProcesses
