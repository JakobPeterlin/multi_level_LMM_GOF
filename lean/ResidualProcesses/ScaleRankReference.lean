import ResidualProcesses.ScaleRankStability

/-! Exact reference bounds for the within-test scale rank on an explicitly
separated primary/reference product experiment, and finite coupling transfer. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ResidualProcesses
namespace ScaleRankReference

open DataDrivenRanks FiniteRankCalibration ScaleRankStability

variable {J D : Type*} [Fintype J] [Nonempty J] [MeasurableSpace D]

/-- The actual product experiment with an additional iid primary row has
the finite-reference scale-selection interval, including score ties. -/
theorem product_reference_bounds (ν : Measure D) [IsProbabilityMeasure ν]
    (T : D → J → ℝ) (hT : Measurable T)
    (hatom : ∀ j, NullSingletonClass (ν.map (fun d ↦ T d j)))
    (B k : ℕ) (hk : k ≤ B+1) :
    let prob := (ν.prod (Measure.pi (fun _ : Fin B ↦ ν))).real
      {z | rank (scaleScore (array B (T z.1) (fun b ↦ T (z.2 b)))) 0 ≤ k}
    (k : ℝ)+1 ≤ (B+1 : ℕ)*prob+Fintype.card J ∧ (B+1 : ℕ)*prob ≤ k := by
  intro prob
  have harray : Measurable (fun z : D × (Fin B → D) ↦ array B (T z.1) (fun b ↦ T (z.2 b))) :=
    array_measurable B _ _ (hT.comp measurable_fst)
      (Measurable.of_eval (fun b ↦ hT.comp ((measurable_pi_apply b).comp measurable_snd)))
  have hset : MeasurableSet {z : D × (Fin B → D) |
      rank (scaleScore (array B (T z.1) (fun b ↦ T (z.2 b)))) 0 ≤ k} :=
    measurableSet_le ((measurable_rank 0).comp (scale_score_measurable.comp harray)) measurable_const
  have hh := iid_scale_rank_bounds (r := Fin (B+1)) ν T hT hatom 0 k (by simpa using hk)
  have hs := (measurePreserving_piFinSuccAbove (fun _ : Fin (B+1) ↦ ν) 0).hasLaw
  have he := hs.measure_eq (p := fun z : D × (Fin B → D) ↦
      rank (scaleScore (array B (T z.1) (fun b ↦ T (z.2 b)))) 0 ≤ k) hset
  have harr (z : Fin (B+1) → D) : array B (T (z 0)) (fun b ↦ T (z b.succ))=(fun b ↦ T (z b)) := by
    funext b
    refine Fin.cases ?_ (fun j ↦ ?_) b <;> rfl
  change (Measure.pi (fun _ : Fin (B+1) ↦ ν))
    {z | rank (scaleScore (array B (T (z 0)) (fun b ↦ T (z b.succ)))) 0 ≤ k}=_ at he
  simp only [harr] at he
  simp only [Fintype.card_fin] at hh
  rw [he] at hh
  have h1 := ENNReal.toReal_mono (by finiteness) hh.1
  have h2 := ENNReal.toReal_mono (by finiteness) hh.2
  rw [ENNReal.toReal_add,ENNReal.toReal_add] at h1 <;> try finiteness
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_one,prob,Measure.real] using And.intro h1 h2

/-- The interval transfers to a coupled primary row with an explicit
error. Only smoothing columns of the same statistic are represented by J. -/
theorem coupled_reference_bounds (ν : Measure D) [IsProbabilityMeasure ν]
    (X T : D → J → ℝ) (hX : Measurable X) (hT : Measurable T)
    (hatom : ∀ j, NullSingletonClass (ν.map (fun d ↦ T d j)))
    (B k : ℕ) (hk : k ≤ B+1) (r η : ℝ)
    (hband : ∀ c x, ν.real {z | |T z c-x| ≤ r} ≤ η) :
    let error := (∑ c, ν.real {z | r < |X z c-T z c|})+(B : ℝ)*(Fintype.card J : ℝ)*η
    let prob := (ν.prod (Measure.pi (fun _ : Fin B ↦ ν))).real
      {z | rank (scaleScore (array B (X z.1) (fun b ↦ T (z.2 b)))) 0 ≤ k}
    (k : ℝ)+1 ≤ (B+1 : ℕ)*prob+Fintype.card J+(B+1 : ℕ)*error ∧
      (B+1 : ℕ)*prob ≤ k+(B+1 : ℕ)*error := by
  intro error prob
  let P := Measure.pi (fun _ : Fin B ↦ ν)
  let V := fun z : Fin B → D ↦ fun b ↦ T (z b)
  have hV : Measurable V := Measurable.of_eval (fun b ↦ hT.comp (measurable_pi_apply b))
  have hb b c x : P.real {z | |V z b c-x| ≤ r} ≤ η := by
    have hl := (measurePreserving_eval (fun _ : Fin B ↦ ν) b).hasLaw
    rw [hl.measureReal_eq (p := fun z ↦ |T z c-x| ≤ r) (by measurability)]
    exact hband c x
  have hd := rejection_difference_probability ν P B k X T V hX hT hV r η hb
  have he := event_difference_bound (ν.prod P)
    {z | rank (scaleScore (array B (X z.1) (V z.2))) 0 ≤ k}
    {z | rank (scaleScore (array B (T z.1) (V z.2))) 0 ≤ k}
  have hdiff := he.trans hd
  have href := product_reference_bounds ν T hT hatom B k hk
  change |prob-(ν.prod P).real {z | rank (scaleScore (array B (T z.1) (V z.2))) 0 ≤ k}| ≤ error at hdiff
  have hN : (0 : ℝ) ≤ (B+1 : ℕ) := by positivity
  have hlo := mul_le_mul_of_nonneg_left (abs_le.mp hdiff).1 hN
  have hhi := mul_le_mul_of_nonneg_left (abs_le.mp hdiff).2 hN
  constructor <;> dsimp [P,V] at * <;> nlinarith [href.1,href.2]

end ScaleRankReference
end ResidualProcesses
