import ResidualProcesses.ScaleRankProbability
import ResidualProcesses.ConditionalFiniteUnion
import ResidualProcesses.RankRounding

/-! Growing-bootstrap calibration for smoothing-scale choice in one test.
The reference laws, data laws and dimensions may all vary with n. -/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace ScaleRankGrowing

open DataDrivenRanks FiniteRankCalibration ScaleRankStability ScaleRankProbability

variable {J : Type*} [Fintype J] [Nonempty J]

/-- Conditional p-value replacement for arbitrary B tending to infinity.
The error is obtained from marginal coupling and anti-concentration, not
from an assumed empirical-cdf approximation. -/
theorem conditional_rank_replacement {E : Type*} [MeasurableSpace E]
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
    (B : ℕ → ℕ) (hB : Tendsto B atTop atTop) :
    ∀ a γ : ℝ, 0 < a → 0 < γ → Tendsto (fun n ↦ P n {e |
      γ < ((ν n e).prod (Measure.pi (fun _ : Fin (B n) ↦ ν n e))).real {z |
        a < |(rank (scaleScore (array (B n) (X n e z.1) (fun b ↦ T n e (z.2 b)))) 0 : ℝ)/(B n+1 : ℕ)-
          (rank (scaleScore (array (B n) (T n e z.1) (fun b ↦ T n e (z.2 b)))) 0 : ℝ)/(B n+1 : ℕ)|}}) atTop (𝓝 0) := by
  intro a γ ha hγ
  apply ENNReal.tendsto_nhds_zero.mpr
  intro b hb
  by_cases htop : b=∞
  · simp [htop]
  have hbR : 0 < b.toReal := ENNReal.toReal_pos hb.ne' htop
  have hJ : (0 : ℝ)<Fintype.card J := by exact_mod_cast Fintype.card_pos
  let η := γ*a/(8*(Fintype.card J : ℝ)^2)
  have hη : 0 < η := by dsimp [η]; positivity
  have hηeq : 2*(Fintype.card J : ℝ)^2*η=γ*a/4 := by dsimp [η]; field_simp; ring
  obtain ⟨r,hr,hgood⟩ := ConditionalFiniteUnion.common_band P D ν T hband η (b.toReal/3) hη (by positivity)
  have hsum := ConditionalFiniteUnion.finite_sum P
    (fun n e j ↦ (ν n e).real {z | r < |X n e z j-T n e z j|})
    (fun j c hc ↦ herr j r c hr hc) (γ/2) (by positivity)
  have hs := hsum.eventually (gt_mem_nhds (by positivity : (0 : ℝ≥0∞)<ENNReal.ofReal (b.toReal/3)))
  have hat := hatom.eventually (gt_mem_nhds (by positivity : (0 : ℝ≥0∞)<ENNReal.ofReal (b.toReal/3)))
  have hN : Tendsto (fun n ↦ ((B n+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hB)
  have hrem : Tendsto (fun n ↦ (3*(Fintype.card J : ℝ))/(B n+1 : ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have hrem' := hrem.eventually (gt_mem_nhds (by positivity : (0 : ℝ)<γ*a/4))
  filter_upwards [hgood,hs,hat,hrem'] with n hn hs hat hrem'
  have hsub : {e | γ < ((ν n e).prod (Measure.pi (fun _ : Fin (B n) ↦ ν n e))).real {z |
        a < |(rank (scaleScore (array (B n) (X n e z.1) (fun b ↦ T n e (z.2 b)))) 0 : ℝ)/(B n+1 : ℕ)-
          (rank (scaleScore (array (B n) (T n e z.1) (fun b ↦ T n e (z.2 b)))) 0 : ℝ)/(B n+1 : ℕ)|}} ⊆
      {e | γ/2 < ∑ j, (ν n e).real {z | r < |X n e z j-T n e z j|}} ∪
      ({e | ∃ j x, η ≤ (ν n e).real {z | |T n e z j-x| ≤ r}} ∪
       {e | ∃ j, ¬NullSingletonClass ((ν n e).map (fun z ↦ T n e z j))}) := by
    intro e he
    by_contra hh
    have her : (∑ j, (ν n e).real {z | r < |X n e z j-T n e z j|}) ≤ γ/2 :=
      le_of_not_gt (fun h ↦ hh (Or.inl h))
    have hba j x : (ν n e).real {z | |T n e z j-x| ≤ r} ≤ η :=
      (lt_of_not_ge (fun h ↦ hh (Or.inr (Or.inl ⟨j,x,h⟩)))).le
    have hato j : NullSingletonClass ((ν n e).map (fun z ↦ T n e z j)) := by
      by_contra h
      exact hh (Or.inr (Or.inr ⟨j,h⟩))
    let V := fun z : Fin (B n) → D n ↦ fun b ↦ T n e (z b)
    have hmV : Measurable V := Measurable.of_eval (fun b ↦ (hT n e).comp (measurable_pi_apply b))
    have hb b j x : (Measure.pi (fun _ : Fin (B n) ↦ ν n e)).real {z | |V z b j-x| ≤ r} ≤ η := by
      have hl := (measurePreserving_eval (fun _ : Fin (B n) ↦ ν n e) b).hasLaw
      rw [hl.measureReal_eq (p := fun z ↦ |T n e z j-x| ≤ r) (by measurability)]
      exact hba j x
    have hi := product_rows_injective (ν n e) (T n e) (hT n e) hato (B n)
    have hbound := rank_probability_bound (ν n e) (Measure.pi (fun _ : Fin (B n) ↦ ν n e))
      (B n) (X n e) (T n e) V (hX n e) (hT n e) hmV hi r η a hη.le ha hb
    have htail : (2*(Fintype.card J : ℝ)^2*η+3*(Fintype.card J : ℝ)/(B n+1 : ℕ))/a ≤ γ/2 := by
      apply (div_le_iff₀ ha).mpr
      rw [hηeq]
      linarith
    have hbγ := hbound.trans (add_le_add her htail)
    change γ < ((ν n e).prod (Measure.pi (fun _ : Fin (B n) ↦ ν n e))).real {z |
        a < |(rank (scaleScore (array (B n) (X n e z.1) (V z.2))) 0 : ℝ)/(B n+1 : ℕ)-
          (rank (scaleScore (array (B n) (T n e z.1) (V z.2))) 0 : ℝ)/(B n+1 : ℕ)|} at he
    linarith
  have hle := (measure_mono (μ := P n) hsub).trans (measure_union_le _ _)
  have hle' := hle.trans (add_le_add hs.le ((measure_union_le _ _).trans (add_le_add hn.le hat.le)))
  have heq : ENNReal.ofReal (b.toReal/3)+(ENNReal.ofReal (b.toReal/3)+ENNReal.ofReal (b.toReal/3))=b := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hr : b.toReal/3+(b.toReal/3+b.toReal/3)=b.toReal := by ring
    rw [hr,ENNReal.ofReal_toReal htop]
  exact hle'.trans_eq heq

/-- Exact iid scale-rank probabilities approximate the uniform cdf with
error at most the number of scale columns divided by the row count. -/
theorem reference_cdf_bound {D : Type*} [MeasurableSpace D]
    (ν : Measure D) [IsProbabilityMeasure ν] (T : D → J → ℝ) (hT : Measurable T)
    (hatom : ∀ j, NullSingletonClass (ν.map (fun z ↦ T z j)))
    (B : ℕ) (α : ℝ) (hα : 0 ≤ α) (hα1 : α < 1) :
    |(ν.prod (Measure.pi (fun _ : Fin B ↦ ν))).real {z |
      (rank (scaleScore (array B (T z.1) (fun b ↦ T (z.2 b)))) 0 : ℝ)/(B+1 : ℕ) ≤ α}-α| ≤
        (Fintype.card J : ℝ)/(B+1 : ℕ) := by
  have hN : (0 : ℝ)<(B+1 : ℕ) := by positivity
  let k := ⌊α*(B+1 : ℕ)⌋₊
  have hk : k ≤ B+1 := by
    apply Nat.le_of_lt
    apply Nat.floor_lt (by positivity) |>.mpr
    nlinarith
  have he : {z : D × (Fin B → D) |
      (rank (scaleScore (array B (T z.1) (fun b ↦ T (z.2 b)))) 0 : ℝ)/(B+1 : ℕ) ≤ α}=
      {z | rank (scaleScore (array B (T z.1) (fun b ↦ T (z.2 b)))) 0 ≤ k} := by
    ext z
    exact (div_le_iff₀ hN).trans (Nat.le_floor_iff (by positivity)).symm
  rw [he]
  have hb := ScaleRankReference.product_reference_bounds ν T hT hatom B k hk
  have hfl : (k : ℝ) ≤ α*(B+1 : ℕ) := Nat.floor_le (by positivity)
  have hfu : α*(B+1 : ℕ)<(k : ℝ)+1 := Nat.lt_floor_add_one _
  have hJ : (0 : ℝ) ≤ Fintype.card J := Nat.cast_nonneg _
  apply abs_le.mpr
  constructor
  · apply (neg_le_iff_add_nonneg).mpr
    apply (nonneg_of_mul_nonneg_left ?_ hN)
    have hcancel : ((B+1 : ℕ) : ℝ)*((Fintype.card J : ℝ)/(B+1 : ℕ))=Fintype.card J := by field_simp
    nlinarith [hb.1]
  · apply (le_div_iff₀ hN).mpr
    nlinarith [hb.2]

/-- A deterministic cdf sandwich transfers a local uniform reference
bound; no continuity or independence is imposed on the coupled primary. -/
theorem cdf_sandwich_bound {D : Type*} [MeasurableSpace D]
    (ν : Measure D) [IsProbabilityMeasure ν] (X Y : D → ℝ) (α r d : ℝ)
    (hlo : |ν.real {z | Y z ≤ α-r}-(α-r)| ≤ d)
    (hhi : |ν.real {z | Y z ≤ α+r}-(α+r)| ≤ d) :
    |ν.real {z | X z ≤ α}-α| ≤ ν.real {z | r < |X z-Y z|}+r+d := by
  have hsub1 : {z | X z ≤ α} ⊆ {z | Y z ≤ α+r} ∪ {z | r < |X z-Y z|} := by
    intro z hz
    simp only [Set.mem_setOf_eq] at hz
    by_contra hh
    have hy : α+r < Y z := lt_of_not_ge (fun h ↦ hh (Or.inl h))
    have hd : |X z-Y z| ≤ r := le_of_not_gt (fun h ↦ hh (Or.inr h))
    have hab := (abs_le.mp hd).1
    linarith
  have hsub2 : {z | Y z ≤ α-r} ⊆ {z | X z ≤ α} ∪ {z | r < |X z-Y z|} := by
    intro z hz
    simp only [Set.mem_setOf_eq] at hz
    by_contra hh
    have hx : α < X z := lt_of_not_ge (fun h ↦ hh (Or.inl h))
    have hd : |X z-Y z| ≤ r := le_of_not_gt (fun h ↦ hh (Or.inr h))
    have hab := (abs_le.mp hd).2
    linarith
  have h1 := (measureReal_mono (μ := ν) hsub1 (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have h2 := (measureReal_mono (μ := ν) hsub2 (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hlo).1],by linarith [(abs_le.mp hhi).2]⟩

/-- Complete generic conditional growing-B scale-rank calibration, from
marginal coupling/anti-concentration and atomlessness outside a vanishing
exception. No relation between sample size and reference count is required. -/
theorem conditional_growing_calibration {E : Type*} [MeasurableSpace E]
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
    (B : ℕ → ℕ) (hB : Tendsto B atTop atTop) (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    ∀ γ : ℝ, 0 < γ → Tendsto (fun n ↦ P n {e |
      γ < |((ν n e).prod (Measure.pi (fun _ : Fin (B n) ↦ ν n e))).real {z |
        (rank (scaleScore (array (B n) (X n e z.1) (fun b ↦ T n e (z.2 b)))) 0 : ℝ)/(B n+1 : ℕ) ≤ α}-α|}) atTop (𝓝 0) := by
  intro γ hγ
  let r := min (γ/4) (min α (1-α)/2)
  have hr : 0 < r := lt_min (by positivity) (div_pos (lt_min hα (by linarith)) (by norm_num))
  have hrγ : r ≤ γ/4 := min_le_left _ _
  have hrα : r ≤ α/2 := (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hr1 : r ≤ (1-α)/2 := (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  have hlo : 0 ≤ α-r := by linarith
  have hlo1 : α-r < 1 := by linarith
  have hhi : 0 ≤ α+r := by linarith
  have hhi1 : α+r < 1 := by linarith
  have htail := conditional_rank_replacement P D ν X T hX hT herr hband hatom B hB r (γ/4) hr (by positivity)
  have hlim := htail.add hatom
  simp only [add_zero] at hlim
  have hN : Tendsto (fun n ↦ ((B n+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hB)
  have hrem : Tendsto (fun n ↦ (Fintype.card J : ℝ)/(B n+1 : ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall (fun _ ↦ zero_le))
  filter_upwards [hrem.eventually (gt_mem_nhds (by positivity : (0 : ℝ)<γ/4))] with n hn
  apply le_trans (measure_mono (μ := P n) ?_) (measure_union_le _ _)
  intro e he
  by_contra hh
  have hato j : NullSingletonClass ((ν n e).map (fun z ↦ T n e z j)) := by
    by_contra h
    exact hh (Or.inr ⟨j,h⟩)
  have herr' : ((ν n e).prod (Measure.pi (fun _ : Fin (B n) ↦ ν n e))).real {z |
        r < |(rank (scaleScore (array (B n) (X n e z.1) (fun b ↦ T n e (z.2 b)))) 0 : ℝ)/(B n+1 : ℕ)-
          (rank (scaleScore (array (B n) (T n e z.1) (fun b ↦ T n e (z.2 b)))) 0 : ℝ)/(B n+1 : ℕ)|} ≤ γ/4 :=
    le_of_not_gt (fun h ↦ hh (Or.inl h))
  have hleft := reference_cdf_bound (ν n e) (T n e) (hT n e) hato (B n) (α-r) hlo hlo1
  have hright := reference_cdf_bound (ν n e) (T n e) (hT n e) hato (B n) (α+r) hhi hhi1
  have hs := cdf_sandwich_bound ((ν n e).prod (Measure.pi (fun _ : Fin (B n) ↦ ν n e)))
    (fun z ↦ (rank (scaleScore (array (B n) (X n e z.1) (fun b ↦ T n e (z.2 b)))) 0 : ℝ)/(B n+1 : ℕ))
    (fun z ↦ (rank (scaleScore (array (B n) (T n e z.1) (fun b ↦ T n e (z.2 b)))) 0 : ℝ)/(B n+1 : ℕ))
    α r ((Fintype.card J : ℝ)/(B n+1 : ℕ)) hleft hright
  simp only [Set.mem_setOf_eq] at he
  linarith

end ScaleRankGrowing
end ResidualProcesses
