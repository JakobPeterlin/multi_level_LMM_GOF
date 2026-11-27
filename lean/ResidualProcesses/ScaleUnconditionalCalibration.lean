import ResidualProcesses.VectorReferenceKernel
import ResidualProcesses.ConditionalIntervalIntegration

/-! Unconditional fixed/growing-reference scale calibration for the actual
joint experiment, with the finite-reference tie interval retained. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace ScaleUnconditionalCalibration

open VectorReferenceKernel

variable {J : Type*} [Fintype J] [Nonempty J]

/-- Unconditional assertions for smoothing-scale selection in one test.
For fixed B the tie interval is kept rather than claiming exact level. -/
def RankValid {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (H : ℕ → Type*) [∀ n, MeasurableSpace (H n)]
    (Q : (n : ℕ) → Ω → H n) (K L : (n : ℕ) → Kernel (H n) (J → ℝ)) : Prop :=
  (∀ B k : ℕ, k ≤ B+1 → ∀ γ : ℝ, 0 < γ → ∀ᶠ n in atTop,
    let prob := ((P n).map (Q n) ⊗ₘ experiment (K n) (L n) B).real
      {z | z.2 ∈ ScaleRankLaw.rejection B k}
    (k : ℝ)+1 ≤ (B+1 : ℕ)*prob+Fintype.card J+γ ∧ (B+1 : ℕ)*prob ≤ (k : ℝ)+γ) ∧
  (∀ B : ℕ → ℕ, Tendsto B atTop atTop → ∀ α : ℝ, 0 < α → α < 1 →
    Tendsto (fun n ↦ ((P n).map (Q n) ⊗ₘ experiment (K n) (L n) (B n)).real
      {z | ScaleRankLaw.pvalue (B n) z.2 ≤ α}) atTop (𝓝 α))

/-- Complete conditional-to-unconditional assembly for the vector rank
law. Fixed-reference ties are integrated as intervals; growing-B has the
exact asymptotic target. -/
theorem rank_valid_unconditional {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (H : ℕ → Type*) [∀ n, MeasurableSpace (H n)]
    (Q : (n : ℕ) → Ω → H n) (hQ : ∀ n, Measurable (Q n))
    (K L : (n : ℕ) → Kernel (H n) (J → ℝ)) [∀ n, IsMarkovKernel (K n)] [∀ n, IsMarkovKernel (L n)]
    (hc : ScaleRankLaw.RankValid P (fun n ω ↦ K n (Q n ω)) (fun n ω ↦ L n (Q n ω))) :
    RankValid P H Q K L := by
  haveI (n : ℕ) : IsProbabilityMeasure ((P n).map (Q n)) :=
    ⟨by rw [Measure.map_apply (hQ n) MeasurableSet.univ]; simp⟩
  constructor
  · intro B k hk γ hγ
    let N := ((B+1 : ℕ) : ℝ)
    have hN : 0 < N := by dsimp [N]; positivity
    let l := ((k : ℝ)+1-Fintype.card J)/N
    let u := (k : ℝ)/N
    let f := fun n e ↦ ((K n e).prod (Measure.pi (fun _ : Fin B ↦ L n e))).real (ScaleRankLaw.rejection B k)
    have hf n : Measurable (f n) := event_probability_measurable (K n) (L n) B _ (ScaleRankLaw.rejection_measurable B k)
    have hl : l ≤ 1 := by
      apply (div_le_iff₀ hN).mpr
      have hk' : (k : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hk
      have hJ : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast Fintype.card_pos (α := J)
      linarith
    have hu : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) hN.le
    have hcond : ∀ r : ℝ, 0 < r → Tendsto (fun n ↦ P n {ω |
        f n (Q n ω) < l-r ∨ u+r < f n (Q n ω)}) atTop (𝓝 0) := by
      intro r hr
      have hh := hc.1 B k hk (r*N) (mul_pos hr hN)
      have he n : {ω | f n (Q n ω) < l-r ∨ u+r < f n (Q n ω)}=
          {ω | (B+1 : ℕ)*f n (Q n ω)+Fintype.card J+r*N < (k : ℝ)+1 ∨
            (k : ℝ)+r*N < (B+1 : ℕ)*f n (Q n ω)} := by
        ext ω
        have hle : N*l=(k : ℝ)+1-Fintype.card J := by dsimp [l]; field_simp
        have hue : N*u=(k : ℝ) := by dsimp [u]; field_simp
        change (_ ∨ _) ↔ (_ ∨ _)
        apply or_congr
        · constructor <;> intro h
          · have hh := mul_lt_mul_of_pos_left h hN
            dsimp only [N] at *
            nlinarith
          · apply (mul_lt_mul_iff_right₀ hN).mp
            nlinarith
        · constructor <;> intro h
          · have hh := mul_lt_mul_of_pos_left h hN
            dsimp only [N] at *
            nlinarith
          · apply (mul_lt_mul_iff_right₀ hN).mp
            nlinarith
      simpa only [he] using hh
    have hmean := ConditionalIntervalIntegration.conditional_interval P (fun n ω ↦ f n (Q n ω))
      (fun n ↦ (hf n).comp (hQ n)) (fun _ _ ↦ ⟨measureReal_nonneg,measureReal_le_one⟩)
      l u hl hu hcond (γ/N) (div_pos hγ hN)
    have he n : ((P n).map (Q n) ⊗ₘ experiment (K n) (L n) B).real
        {z | z.2 ∈ ScaleRankLaw.rejection B k}=∫ ω, f n (Q n ω) ∂P n := by
      rw [unconditional_event _ _ _ _ _ (ScaleRankLaw.rejection_measurable B k)]
      exact integral_map (hQ n).aemeasurable (hf n).aestronglyMeasurable
    filter_upwards [hmean] with n hn
    dsimp only
    rw [he]
    have h1 := mul_le_mul_of_nonneg_left hn.1 hN.le
    have h2 := mul_le_mul_of_nonneg_left hn.2 hN.le
    have hle : N*l=(k : ℝ)+1-Fintype.card J := by dsimp [l]; field_simp
    have hue : N*u=(k : ℝ) := by dsimp [u]; field_simp
    have hγeq : N*(γ/N)=γ := by field_simp
    dsimp only [N] at *
    constructor <;> nlinarith
  · intro B hB α hα hα1
    have hh := VectorReferenceKernel.conditional_to_unconditional P H Q hQ K L B
      (fun n ↦ {z | ScaleRankLaw.pvalue (B n) z ≤ α})
      (fun n ↦ measurableSet_le (ScaleRankLaw.pvalue_measurable (B n)) measurable_const)
      (fun _ ↦ α) (fun _ ↦ ⟨hα.le,hα1.le⟩) (hc.2 B hB α hα hα1)
    simpa only [sub_add_cancel,zero_add,Set.mem_setOf_eq] using hh.add_const α

end ScaleUnconditionalCalibration
end ResidualProcesses
