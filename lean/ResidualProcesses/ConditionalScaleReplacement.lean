import ResidualProcesses.ScaleRankReference
import ResidualProcesses.ConditionalFiniteUnion

/-! Fixed-bootstrap conditional replacement for smoothing-scale selection
within a single statistic, allowing changing reference laws and grids. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

namespace ResidualProcesses
namespace ConditionalScaleReplacement

open ScaleRankStability ScaleRankReference DataDrivenRanks FiniteRankCalibration

/-- For fixed B, replacing the primary row changes the final calibrated
scale rank with vanishing conditional probability. The common width and
finite-column error control are derived from marginal inputs. -/
theorem conditional_rejection_replacement {E J : Type*} [MeasurableSpace E] [Fintype J] [Nonempty J]
    (P : ℕ → Measure E) [∀ n, IsProbabilityMeasure (P n)]
    (D : ℕ → Type*) [∀ n, MeasurableSpace (D n)]
    (ν : (n : ℕ) → E → Measure (D n)) [∀ n e, IsProbabilityMeasure (ν n e)]
    (X T : (n : ℕ) → E → D n → J → ℝ)
    (hX : ∀ n e, Measurable (X n e)) (hT : ∀ n e, Measurable (T n e))
    (herr : ∀ j r γ, 0 < r → 0 < γ → Tendsto (fun n ↦ P n {e |
      γ < (ν n e).real {z | r < |X n e z j-T n e z j|}}) atTop (𝓝 0))
    (hband : ∀ j η γ, 0 < η → 0 < γ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
      P n {e | ∃ x : ℝ, η ≤ (ν n e).real {z | |T n e z j-x| ≤ r}}<ENNReal.ofReal γ)
    (B k : ℕ) :
    ∀ γ : ℝ, 0 < γ → Tendsto (fun n ↦ P n {e |
      γ < ((ν n e).prod (Measure.pi (fun _ : Fin B ↦ ν n e))).real {z |
        (rank (scaleScore (array B (X n e z.1) (fun b ↦ T n e (z.2 b)))) 0 ≤ k) ≠
        (rank (scaleScore (array B (T n e z.1) (fun b ↦ T n e (z.2 b)))) 0 ≤ k)}}) atTop (𝓝 0) := by
  intro γ hγ
  apply ENNReal.tendsto_nhds_zero.mpr
  intro b hb
  by_cases htop : b=∞
  · simp [htop]
  have hbR : 0 < b.toReal := ENNReal.toReal_pos hb.ne' htop
  let η := γ/(4*(1+(B : ℝ)*(Fintype.card J : ℝ)))
  have hd : 0 < 4*(1+(B : ℝ)*(Fintype.card J : ℝ)) := by positivity
  have hη : 0 < η := div_pos hγ hd
  have hscale : (B : ℝ)*(Fintype.card J : ℝ)*η ≤ γ/4 := by
    dsimp only [η]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hd).mpr
    nlinarith
  obtain ⟨r,hr,hgood⟩ := ConditionalFiniteUnion.common_band P D ν T hband η (b.toReal/2) hη (by positivity)
  have hsum := ConditionalFiniteUnion.finite_sum P
    (fun n e j ↦ (ν n e).real {z | r < |X n e z j-T n e z j|})
    (fun j a ha ↦ herr j r a hr ha) (γ/2) (by positivity)
  have hs := hsum.eventually (gt_mem_nhds (by positivity : (0 : ℝ≥0∞)<ENNReal.ofReal (b.toReal/2)))
  filter_upwards [hgood,hs] with n hn hs
  have hsub : {e | γ < ((ν n e).prod (Measure.pi (fun _ : Fin B ↦ ν n e))).real {z |
        (rank (scaleScore (array B (X n e z.1) (fun b ↦ T n e (z.2 b)))) 0 ≤ k) ≠
        (rank (scaleScore (array B (T n e z.1) (fun b ↦ T n e (z.2 b)))) 0 ≤ k)}} ⊆
      {e | γ/2 < ∑ j, (ν n e).real {z | r < |X n e z j-T n e z j|}} ∪
      {e | ∃ j x, η ≤ (ν n e).real {z | |T n e z j-x| ≤ r}} := by
    intro e he
    by_contra hh
    have herr' : (∑ j, (ν n e).real {z | r < |X n e z j-T n e z j|}) ≤ γ/2 :=
      le_of_not_gt (fun h ↦ hh (Or.inl h))
    have hband' j x : (ν n e).real {z | |T n e z j-x| ≤ r} ≤ η :=
      (lt_of_not_ge (fun h ↦ hh (Or.inr ⟨j,x,h⟩))).le
    let V := fun z : Fin B → D n ↦ fun b ↦ T n e (z b)
    have hmV : Measurable V := Measurable.of_eval (fun b ↦ (hT n e).comp (measurable_pi_apply b))
    have hb b j x : (Measure.pi (fun _ : Fin B ↦ ν n e)).real {z | |V z b j-x| ≤ r} ≤ η := by
      have hl := (measurePreserving_eval (fun _ : Fin B ↦ ν n e) b).hasLaw
      rw [hl.measureReal_eq (p := fun z ↦ |T n e z j-x| ≤ r) (by measurability)]
      exact hband' j x
    have hbound := rejection_difference_probability (ν n e) (Measure.pi (fun _ : Fin B ↦ ν n e))
      B k (X n e) (T n e) V (hX n e) (hT n e) hmV r η hb
    change γ < ((ν n e).prod (Measure.pi (fun _ : Fin B ↦ ν n e))).real {z |
        (rank (scaleScore (array B (X n e z.1) (V z.2))) 0 ≤ k) ≠
        (rank (scaleScore (array B (T n e z.1) (V z.2))) 0 ≤ k)} at he
    linarith
  have hle := (measure_mono (μ := P n) hsub).trans (measure_union_le _ _)
  have hsumB : ENNReal.ofReal (b.toReal/2)+ENNReal.ofReal (b.toReal/2)=b := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    simpa only [add_halves] using ENNReal.ofReal_toReal htop
  exact hle.trans ((add_le_add hs.le hn.le).trans hsumB.le)

/-- Fixed-B conditional calibration interval for the symmetric within-test
scale rule. Marginal atomlessness is needed only outside a vanishing
exceptional event; the reference law may otherwise vary freely with n. -/
theorem conditional_fixed_rank_bounds {E J : Type*} [MeasurableSpace E] [Fintype J] [Nonempty J]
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
      ¬NullSingletonClass ((ν n e).map (fun z ↦ T n e z j))}) atTop (𝓝 0))
    (B k : ℕ) (hk : k ≤ B+1) :
    ∀ γ : ℝ, 0 < γ → Tendsto (fun n ↦ P n {e |
      let prob := ((ν n e).prod (Measure.pi (fun _ : Fin B ↦ ν n e))).real {z |
        rank (scaleScore (array B (X n e z.1) (fun b ↦ T n e (z.2 b)))) 0 ≤ k}
      (B+1 : ℕ)*prob+Fintype.card J+γ < (k : ℝ)+1 ∨
        (k : ℝ)+γ < (B+1 : ℕ)*prob}) atTop (𝓝 0) := by
  intro γ hγ
  have hN : (0 : ℝ)<(B+1 : ℕ) := by positivity
  let d := γ/(B+1 : ℕ)
  have hd : 0 < d := div_pos hγ hN
  have herrank := conditional_rejection_replacement P D ν X T hX hT herr hband B k d hd
  have hlim := herrank.add hatom
  simp only [add_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun _ ↦ zero_le))
  apply Eventually.of_forall
  intro n
  apply le_trans (measure_mono (μ := P n) ?_) (measure_union_le _ _)
  intro e he
  by_contra hh
  have ha j : NullSingletonClass ((ν n e).map (fun z ↦ T n e z j)) := by
    by_contra ha
    exact hh (Or.inr ⟨j,ha⟩)
  have hevent : ((ν n e).prod (Measure.pi (fun _ : Fin B ↦ ν n e))).real {z |
        (rank (scaleScore (array B (X n e z.1) (fun b ↦ T n e (z.2 b)))) 0 ≤ k) ≠
        (rank (scaleScore (array B (T n e z.1) (fun b ↦ T n e (z.2 b)))) 0 ≤ k)} ≤ d :=
    le_of_not_gt (fun h ↦ hh (Or.inl h))
  have hdif := (event_difference_bound ((ν n e).prod (Measure.pi (fun _ : Fin B ↦ ν n e)))
    {z | rank (scaleScore (array B (X n e z.1) (fun b ↦ T n e (z.2 b)))) 0 ≤ k}
    {z | rank (scaleScore (array B (T n e z.1) (fun b ↦ T n e (z.2 b)))) 0 ≤ k}).trans hevent
  have href := product_reference_bounds (ν n e) (T n e) (hT n e) ha B k hk
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hdif).1 hN.le
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hdif).2 hN.le
  have heq : ((B+1 : ℕ) : ℝ)*d=γ := by dsimp only [d]; field_simp
  dsimp only at he href
  rcases he with he | he <;> nlinarith [href.1,href.2]

end ConditionalScaleReplacement
end ResidualProcesses
