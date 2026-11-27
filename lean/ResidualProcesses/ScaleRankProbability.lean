import ResidualProcesses.ScaleRankDistance

/-! Reference-count-uniform probability control for replacement of the
primary row of a within-test scale-selection rank. -/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace ScaleRankProbability

open DataDrivenRanks FiniteRankCalibration ScaleRankStability ScaleRankDistance

variable {J : Type*} [Fintype J] [Nonempty J]

noncomputable def indicatorCount {E I : Type*} [Fintype I] (S : I → Set E) (e : E) : ℝ := by
  classical
  exact ((univ.filter (fun i ↦ e ∈ S i)).card : ℝ)

/-- Finite indicator counts are integrable, with their exact mean. -/
theorem indicator_count_integral {E I : Type*} [MeasurableSpace E] [Fintype I]
    (P : Measure E) [IsProbabilityMeasure P] (S : I → Set E) (hS : ∀ i, MeasurableSet (S i)) :
    let f := indicatorCount S
    Integrable f P ∧ (∫ e, f e ∂P)=∑ i, P.real (S i) := by
  classical
  intro f
  have he : f=fun e ↦ ∑ i, (S i).indicator (fun _ ↦ (1 : ℝ)) e := by
    funext e
    simp only [f,indicatorCount,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Set.indicator_apply]
  have hi i : Integrable ((S i).indicator (fun _ ↦ (1 : ℝ))) P := (integrable_const 1).indicator (hS i)
  rw [he]
  refine ⟨integrable_finset_sum _ (fun i hi' ↦ hi i),?_⟩
  rw [integral_finset_sum _ (fun i hi' ↦ hi i)]
  exact Finset.sum_congr rfl (fun i hi' ↦ integral_indicator_one (hS i))

/-- Almost surely distinct marginal values for an additional primary and
independent reference rows, on their explicitly separated product space. -/
theorem product_rows_injective {D : Type*} [MeasurableSpace D]
    (ν : Measure D) [IsProbabilityMeasure ν] (T : D → J → ℝ) (hT : Measurable T)
    (hatom : ∀ j, NullSingletonClass (ν.map (fun z ↦ T z j))) (B : ℕ) :
    ∀ᵐ z ∂ν.prod (Measure.pi (fun _ : Fin B ↦ ν)),
      ∀ j, Function.Injective (fun b ↦ array B (T z.1) (fun b ↦ T (z.2 b)) b j) := by
  have hi : ∀ᵐ z ∂Measure.pi (fun _ : Fin (B+1) ↦ ν),
      ∀ j, Function.Injective (fun b ↦ T (z b) j) := by
    apply ae_all_iff.mpr
    intro j
    letI := hatom j
    exact iid_statistic_injective ν (fun z ↦ T z j) ((measurable_pi_apply j).comp hT)
  have hl := (measurePreserving_piFinSuccAbove (fun _ : Fin (B+1) ↦ ν) 0).hasLaw
  have hm : MeasurableSet {z : D × (Fin B → D) |
      ∀ j, Function.Injective (fun b ↦ array B (T z.1) (fun b ↦ T (z.2 b)) b j)} := by
    simp only [Function.Injective]
    have harr : Measurable (fun z : D × (Fin B → D) ↦ array B (T z.1) (fun b ↦ T (z.2 b))) :=
      array_measurable B _ _ (hT.comp measurable_fst) (Measurable.of_eval (fun b ↦ hT.comp ((measurable_pi_apply b).comp measurable_snd)))
    measurability
  rw [← hl.map_eq]
  apply (ae_map_iff hl.aemeasurable hm).mpr
  filter_upwards [hi] with z hz
  have harr : array B (T (z 0)) (fun b ↦ T (z b.succ))=(fun b ↦ T (z b)) := by
    funext b
    refine Fin.cases ?_ (fun j ↦ ?_) b <;> rfl
  change ∀ j, Function.Injective (fun b ↦ array B (T (z 0)) (fun b ↦ T (z b.succ)) b j)
  rw [harr]
  exact hz

/-- Unlike a union bound over changed comparisons, this controls the
normalised rank error without a B multiplier on the anti-concentration
term. Scale columns can be arbitrarily dependent. -/
theorem rank_probability_bound {E D : Type*} [MeasurableSpace E] [MeasurableSpace D]
    (ν : Measure E) (P : Measure D) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (B : ℕ) (X Y : E → J → ℝ) (V : D → Fin B → J → ℝ)
    (hX : Measurable X) (hY : Measurable Y) (hV : Measurable V)
    (hinj : ∀ᵐ z ∂ν.prod P, ∀ j, Function.Injective (fun b ↦ array B (Y z.1) (V z.2) b j))
    (r η a : ℝ) (hη : 0 ≤ η) (ha : 0 < a)
    (hband : ∀ b j x, P.real {z | |V z b j-x| ≤ r} ≤ η) :
    (ν.prod P).real {z | a < |(rank (scaleScore (array B (X z.1) (V z.2))) 0 : ℝ)/
      (B+1 : ℕ)-(rank (scaleScore (array B (Y z.1) (V z.2))) 0 : ℝ)/(B+1 : ℕ)|} ≤
      (∑ j, ν.real {z | r < |X z j-Y z j|})+
        ((2*(Fintype.card J : ℝ)^2*η+3*(Fintype.card J : ℝ)/(B+1 : ℕ))/a) := by
  classical
  let S := fun (i : Fin B × J) ↦ {z : E × D | |Y z.1 i.2-V z.2 i.1 i.2| ≤ r}
  have hS i : MeasurableSet (S i) := by dsimp [S]; measurability
  let d := fun z : E × D ↦ ((univ.filter (fun i : Fin B × J ↦ z ∈ S i)).card : ℝ)
  obtain ⟨hdi,hde⟩ := indicator_count_integral (ν.prod P) S hS
  change Integrable d (ν.prod P) at hdi
  change (∫ z, d z ∂ν.prod P)=_ at hde
  have hdmean : (∫ z, d z ∂ν.prod P) ≤ (B : ℝ)*(Fintype.card J : ℝ)*η := by
    rw [hde]
    calc
      _ ≤ ∑ _ : Fin B × J, η := by
        apply Finset.sum_le_sum
        intro i hi
        exact StatisticReplacement.independent_band_bound ν P (fun z ↦ Y z i.2)
          (fun z ↦ V z i.1 i.2) ((measurable_pi_apply i.2).comp hY)
          ((measurable_pi_apply i.2).comp ((measurable_pi_apply i.1).comp hV)) r η (hband i.1 i.2)
      _ = _ := by simp [mul_assoc]
  have hdnon z : 0 ≤ d z := Nat.cast_nonneg _
  let f := fun z ↦ (Fintype.card J : ℝ)*(2*d z+3)/(B+1 : ℕ)
  have hfi : Integrable f (ν.prod P) := ((hdi.const_mul 2).add (integrable_const 3)).const_mul _ |>.div_const _
  have hN : (0 : ℝ)<(B+1 : ℕ) := by positivity
  have hfn z : 0 ≤ f z := by dsimp [f]; positivity
  have hfmean : (∫ z, f z ∂ν.prod P) ≤ 2*(Fintype.card J : ℝ)^2*η+3*(Fintype.card J : ℝ)/(B+1 : ℕ) := by
    dsimp only [f]
    rw [integral_div,integral_const_mul,integral_add (hdi.const_mul 2) (integrable_const 3),integral_const_mul]
    simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    have hc : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
    have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left hdmean (by norm_num : (0 : ℝ)≤2)) 3) hc) hN.le
    simp only [add_comm (3 : ℝ)] at hh
    apply hh.trans
    apply (div_le_iff₀ hN).mpr
    field_simp
    push_cast
    nlinarith [sq_nonneg (Fintype.card J : ℝ)]
  have htail : (ν.prod P).real {z | a ≤ f z} ≤
      (2*(Fintype.card J : ℝ)^2*η+3*(Fintype.card J : ℝ)/(B+1 : ℕ))/a := by
    apply (le_div_iff₀ ha).mpr
    rw [mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hfn) hfi a).trans hfmean
  let Err := {z : E × D | ∃ j, r < |X z.1 j-Y z.1 j|}
  have herr : (ν.prod P).real Err ≤ ∑ j, ν.real {z | r < |X z j-Y z j|} := by
    have he : Err=⋃ j, {z : E × D | r < |X z.1 j-Y z.1 j|} := by ext z; simp [Err]
    rw [he]
    apply (measureReal_iUnion_fintype_le _).trans
    apply Finset.sum_le_sum
    intro j hj
    exact (measurePreserving_fst.hasLaw.measureReal_eq
      (p := fun z : E ↦ r < |X z j-Y z j|) (by measurability)).le
  have hsub : ∀ᵐ z ∂ν.prod P, (a < |(rank (scaleScore (array B (X z.1) (V z.2))) 0 : ℝ)/
      (B+1 : ℕ)-(rank (scaleScore (array B (Y z.1) (V z.2))) 0 : ℝ)/(B+1 : ℕ)|) →
      z ∈ Err ∪ {z | a ≤ f z} := by
    filter_upwards [hinj] with z hz ha'
    by_cases he : z ∈ Err
    · exact Or.inl he
    apply Or.inr
    have hsmall j : |X z.1 j-Y z.1 j| ≤ r := le_of_not_gt (fun h ↦ he ⟨j,h⟩)
    have hb := scale_rank_distance B (X z.1) (Y z.1) (V z.2) hz r hsmall
    have hcount : (∑ j, (univ.filter (fun b ↦ |Y z.1 j-V z.2 b j| ≤ r)).card : ℝ)=d z := by
      simp only [d,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Fintype.sum_prod_type,S]
      exact Finset.sum_comm
    have hb' : |(rank (scaleScore (array B (X z.1) (V z.2))) 0 : ℝ)-
        (rank (scaleScore (array B (Y z.1) (V z.2))) 0 : ℝ)| ≤ (Fintype.card J : ℝ)*(2*d z+3) := by
      simpa only [Nat.cast_sum,hcount] using hb
    have hbd := div_le_div_of_nonneg_right hb' hN.le
    rw [← sub_div,abs_div,abs_of_pos hN] at ha'
    exact (ha'.trans_le hbd).le
  have hh := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)
  exact hh.trans ((measureReal_union_le _ _).trans (add_le_add herr htail))

end ScaleRankProbability
end ResidualProcesses
