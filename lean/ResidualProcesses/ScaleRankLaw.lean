import ResidualProcesses.ScaleRankGrowing
import ResidualProcesses.ConditionalScaleReplacement

/-! Exact transport of the underlying coupled draw to the actual
primary/reference statistic laws used by the within-test rank rule. -/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace ScaleRankLaw

open DataDrivenRanks FiniteRankCalibration ScaleRankStability

variable {J : Type*} [Fintype J] [Nonempty J]

noncomputable def rejection (B k : ℕ) : Set ((J → ℝ) × (Fin B → J → ℝ)) :=
  {z | rank (scaleScore (array B z.1 z.2)) 0 ≤ k}

noncomputable def pvalue (B : ℕ) (z : (J → ℝ) × (Fin B → J → ℝ)) : ℝ :=
  (rank (scaleScore (array B z.1 z.2)) 0 : ℝ)/(B+1 : ℕ)

theorem rejection_measurable (B k : ℕ) : MeasurableSet (rejection (J := J) B k) := by
  exact measurableSet_le ((measurable_rank 0).comp
    (scale_score_measurable.comp (array_measurable B _ _ measurable_fst measurable_snd))) measurable_const

theorem pvalue_measurable (B : ℕ) : Measurable (pvalue (J := J) B) := by
  apply Measurable.div_const
  apply (measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp
  exact (measurable_rank 0).comp (scale_score_measurable.comp
    (array_measurable B _ _ measurable_fst measurable_snd))

/-- A product of statistic laws is the pushforward of the exact separate
primary and iid reference experiment. The columns within a row are shared. -/
theorem product_draw_law {D : Type*} [MeasurableSpace D]
    (ν : Measure D) [IsProbabilityMeasure ν] (X T : D → J → ℝ)
    (hX : Measurable X) (hT : Measurable T) (B : ℕ) :
    HasLaw (fun z : D × (Fin B → D) ↦ (X z.1,fun b ↦ T (z.2 b)))
      ((ν.map X).prod (Measure.pi (fun _ : Fin B ↦ ν.map T)))
      (ν.prod (Measure.pi (fun _ : Fin B ↦ ν))) := by
  have hm : Measurable (fun z : Fin B → D ↦ fun b ↦ T (z b)) :=
    Measurable.of_eval (fun b ↦ hT.comp (measurable_pi_apply b))
  refine ⟨(hX.prodMap hm).aemeasurable,?_⟩
  rw [← Measure.pi_map_pi (fun _ : Fin B ↦ hT.aemeasurable),Measure.map_prod_map ν _ hX hm]
  rfl

/-- Conditional calibration of the actual vector statistic laws. Fixed B
has a finite tie interval; growing B has an exact asymptotic level. -/
def RankValid {E : Type*} [MeasurableSpace E] (P : ℕ → Measure E)
    (μ ρ : ℕ → E → Measure (J → ℝ)) : Prop :=
  (∀ B k : ℕ, k ≤ B+1 → ∀ γ : ℝ, 0 < γ → Tendsto (fun n ↦ P n {e |
    let prob := ((μ n e).prod (Measure.pi (fun _ : Fin B ↦ ρ n e))).real (rejection B k)
    (B+1 : ℕ)*prob+Fintype.card J+γ < (k : ℝ)+1 ∨ (k : ℝ)+γ < (B+1 : ℕ)*prob}) atTop (𝓝 0)) ∧
  (∀ B : ℕ → ℕ, Tendsto B atTop atTop → ∀ α : ℝ, 0 < α → α < 1 → ∀ γ : ℝ, 0 < γ →
    Tendsto (fun n ↦ P n {e | γ < |((μ n e).prod (Measure.pi (fun _ : Fin (B n) ↦ ρ n e))).real
      {z | pvalue (B n) z ≤ α}-α|}) atTop (𝓝 0))

/-- Both generic conditional results hold for the actual pushed-forward
primary and reference laws, not merely for a latent coupling construction. -/
theorem draw_calibration {E : Type*} [MeasurableSpace E]
    (P : ℕ → Measure E) [∀ n, IsProbabilityMeasure (P n)]
    (D : ℕ → Type*) [∀ n, MeasurableSpace (D n)]
    (ν : (n : ℕ) → E → Measure (D n)) [∀ n e, IsProbabilityMeasure (ν n e)]
    (X T : (n : ℕ) → E → D n → J → ℝ)
    (hX : ∀ n e, Measurable (X n e)) (hT : ∀ n e, Measurable (T n e))
    (herr : ∀ j r γ, 0 < r → 0 < γ → Tendsto (fun n ↦ P n {e |
      γ < (ν n e).real {z | r < |X n e z j-T n e z j|}}) atTop (𝓝 0))
    (hband : ∀ j η γ, 0 < η → 0 < γ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
      P n {e | ∃ x : ℝ, η ≤ (ν n e).real {z | |T n e z j-x| ≤ r}}<ENNReal.ofReal γ)
    (hatom : Tendsto (fun n ↦ P n {e | ∃ j,
      ¬NullSingletonClass ((ν n e).map (fun z ↦ T n e z j))}) atTop (𝓝 0)) :
    RankValid P (fun n e ↦ (ν n e).map (X n e)) (fun n e ↦ (ν n e).map (T n e)) := by
  constructor
  · intro B k hk γ hγ
    have hh := ConditionalScaleReplacement.conditional_fixed_rank_bounds P D ν X T hX hT herr hband hatom B k hk γ hγ
    have he n e : ((ν n e).prod (Measure.pi (fun _ : Fin B ↦ ν n e))).real
        {z | rank (scaleScore (array B (X n e z.1) (fun b ↦ T n e (z.2 b)))) 0 ≤ k}=
        (((ν n e).map (X n e)).prod (Measure.pi (fun _ : Fin B ↦ (ν n e).map (T n e)))).real (rejection B k) :=
      (product_draw_law (ν n e) (X n e) (T n e) (hX n e) (hT n e) B).measureReal_eq
        (p := fun z ↦ z ∈ rejection B k) (rejection_measurable B k)
    simpa only [he] using hh
  · intro B hB α hα hα1 γ hγ
    have hh := ScaleRankGrowing.conditional_growing_calibration P D ν X T hX hT herr hband hatom B hB α hα hα1 γ hγ
    have he n e := (product_draw_law (ν n e) (X n e) (T n e) (hX n e) (hT n e) (B n)).measureReal_eq
      (p := fun z ↦ pvalue (B n) z ≤ α) (measurableSet_le (pvalue_measurable (B n)) measurable_const)
    dsimp only [pvalue] at he ⊢
    simpa only [← he] using hh

end ScaleRankLaw
end ResidualProcesses
