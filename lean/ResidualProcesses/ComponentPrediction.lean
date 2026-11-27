import ResidualProcesses.LikelihoodPrediction
import ResidualProcesses.GLSProjections

/-! Exact GLS centering and recovery of subset predictions under the paper's
explicit stable-additive-design assumption. No covariance-estimator consistency
is assumed. The design bound is a hypothesis, as in (DS); graph sufficient
conditions and diagnostic anti-concentration are separate arguments.
-/

open Matrix Finset MeasureTheory Filter Topology
open scoped BigOperators

namespace ResidualProcesses
namespace ComponentPrediction

/-- The GLS residual satisfies the actual weighted normal equation. -/
theorem gls_score_zero {ι p : Type*} [Fintype ι] [Fintype p]
    [DecidableEq ι] [DecidableEq p]
    (X : Matrix ι p ℝ) (C : Matrix ι ι ℝ)
    (hX : Function.Injective X.mulVec) (hC : C.PosDef) (y : ι → ℝ) :
    (X.transpose*C⁻¹) *ᵥ (y-X *ᵥ (GLSProjections.estimator X C *ᵥ y)) = 0 := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp
    (GLSProjections.information_posDef X C hX hC).isUnit
  have hscore : (X.transpose*C⁻¹*X)*GLSProjections.estimator X C = X.transpose*C⁻¹ := by
    change GLSProjections.information X C *
      ((GLSProjections.information X C)⁻¹*X.transpose*C⁻¹) = _
    rw [Matrix.mul_assoc _ X.transpose C⁻¹, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hscore, sub_self]

/-- Summing the group BLUPs gives zero, even for a singular fitted group
covariance. Group incidence matrices must sum to the common fixed design. -/
theorem blup_group_sum_zero {ι p g : Type*} [Fintype ι] [Fintype p] [Fintype g]
    [DecidableEq ι] [DecidableEq p]
    (X : Matrix ι p ℝ) (C : Matrix ι ι ℝ) (G : Matrix p p ℝ)
    (H : g → Matrix ι p ℝ) (hH : ∑ j, H j = X)
    (hX : Function.Injective X.mulVec) (hC : C.PosDef) (y : ι → ℝ) :
    ∑ j, G *ᵥ ((H j).transpose *ᵥ
      (C⁻¹ *ᵥ (y-X *ᵥ (GLSProjections.estimator X C *ᵥ y)))) = 0 := by
  rw [← Matrix.mulVec_sum, ← Matrix.sum_mulVec, ← Matrix.transpose_sum, hH,
    Matrix.mulVec_mulVec (y-X *ᵥ (GLSProjections.estimator X C *ᵥ y)) X.transpose C⁻¹,
    gls_score_zero X C hX hC y, Matrix.mulVec_zero]

/-- Algebraic form of the corrected partial target. Omitted factors' sample
means remain in the fixed fit. This identity holds at each observed profile. -/
theorem centered_subset_target {L : Type*} [Fintype L] [DecidableEq L]
    (S : Finset L) (β : ℝ) (b average : L → ℝ) :
    (β+∑ l, average l)+∑ l ∈ S, (b l-average l) =
      β+∑ l ∈ S, b l+∑ l ∈ univ \ S, average l := by
  have h := Finset.sum_sdiff (f := average) (Finset.subset_univ S)
  rw [Finset.sum_sub_distrib]
  linarith

/-- Weighted mean squared prediction magnitude on observed cells. -/
noncomputable def energy {C : Type*} [Fintype C] (p : C → ℝ) (f : C → ℝ) : ℝ :=
  ∑ c, p c*(f c)^2

theorem energy_nonneg {C : Type*} [Fintype C] (p f : C → ℝ) (hp : ∀ c, 0 ≤ p c) :
    0 ≤ energy p f := sum_nonneg (fun c _ ↦ mul_nonneg (hp c) (sq_nonneg _))

/-- Cauchy--Schwarz for a finite sum, including empty index types. -/
theorem square_sum_le {I : Type*} [Fintype I] (v : I → ℝ) :
    (∑ i, v i)^2 ≤ (Fintype.card I : ℝ)*∑ i, (v i)^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset I) (fun _ ↦ (1 : ℝ)) v

theorem subset_point_bound {L : Type*} [Fintype L] [DecidableEq L]
    (S : Finset L) (a : ℝ) (v : L → ℝ) :
    (a+∑ l ∈ S, v l)^2 ≤ ((Fintype.card L : ℝ)+1)*(a^2+∑ l, (v l)^2) := by
  let z : Option L → ℝ := fun l ↦ match l with
    | none => a
    | some j => if j ∈ S then v j else 0
  have h := square_sum_le z
  have hz : (∑ l, z l) = a+∑ l ∈ S, v l := by simp [z, Fintype.sum_option]
  have hsq : (∑ l, (z l)^2) ≤ a^2+∑ l, (v l)^2 := by
    simp only [Fintype.sum_option, z]
    apply add_le_add_right
    apply sum_le_sum
    intro l _
    split_ifs <;> simp [sq_nonneg]
  rw [hz] at h
  have hc : (Fintype.card (Option L) : ℝ) = (Fintype.card L : ℝ)+1 := by simp
  rw [hc] at h
  exact h.trans (mul_le_mul_of_nonneg_left hsq (by positivity))

theorem subset_energy_bound {L C : Type*} [Fintype L] [Fintype C] [DecidableEq L]
    (p : C → ℝ) (hp : ∀ c, 0 ≤ p c) (hmass : ∑ c, p c = 1)
    (S : Finset L) (a : ℝ) (v : L → C → ℝ) :
    energy p (fun c ↦ a+∑ l ∈ S, v l c) ≤
      ((Fintype.card L : ℝ)+1)*(a^2+∑ l, energy p (v l)) := by
  calc
    _ ≤ ∑ c, p c*(((Fintype.card L : ℝ)+1)*(a^2+∑ l, (v l c)^2)) :=
      sum_le_sum (fun c _ ↦ mul_le_mul_of_nonneg_left (subset_point_bound S a (fun l ↦ v l c)) (hp c))
    _ = ((Fintype.card L : ℝ)+1)*(∑ c, p c*(a^2+∑ l, (v l c)^2)) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro c _
      ring
    _ = _ := by
      congr 1
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, hmass, one_mul]
      congr 1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      rfl

/-- The deterministic recovery step of Lemma S27. The full design bound is
explicit; no bound on the summands of a norm is silently inferred. -/
theorem stable_subset_bound {L C : Type*} [Fintype L] [Fintype C] [DecidableEq L]
    (p : C → ℝ) (hp : ∀ c, 0 ≤ p c) (hmass : ∑ c, p c = 1)
    (S : Finset L) (a : ℝ) (v : L → C → ℝ) (κ : ℝ) (hκ : 0 < κ)
    (hstable : κ*(a^2+∑ l, energy p (v l)) ≤ energy p (fun c ↦ a+∑ l, v l c)) :
    energy p (fun c ↦ a+∑ l ∈ S, v l c) ≤
      (((Fintype.card L : ℝ)+1)/κ)*energy p (fun c ↦ a+∑ l, v l c) := by
  have h := subset_energy_bound p hp hmass S a v
  have hscale := mul_le_mul_of_nonneg_left hstable
    (show 0 ≤ ((Fintype.card L : ℝ)+1)/κ by positivity)
  have he : (((Fintype.card L : ℝ)+1)/κ)*(κ*(a^2+∑ l, energy p (v l))) =
      ((Fintype.card L : ℝ)+1)*(a^2+∑ l, energy p (v l)) := by field_simp
  rw [he] at hscale
  exact h.trans hscale

/-- Equal frequencies of the three profiles separate the two coefficient
coordinates exactly, including unequal weights between observed cells. -/
theorem three_profile_energy {C : Type*} [Fintype C] (p A B : C → ℝ) :
    (∑ c, p c*((A c-B c)^2+(A c)^2+(A c+B c)^2)/3) =
      energy p A+(2/3)*energy p B := by
  simp only [energy, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro c _
  ring

/-- In-probability transfer for triangular designs and any selected subset:
an actual deterministic MSE bound plus full consistency implies partial
consistency. No distribution of the random coefficients is assumed here. -/
theorem subset_consistency {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (full subMSE : ℕ → Ω → ℝ) (K : ℝ) (_hK : 0 ≤ K)
    (hfull : StochasticBounds.Small P full)
    (hbound : ∀ n, ∀ᵐ ω ∂P n, 0 ≤ subMSE n ω ∧ subMSE n ω ≤ K*full n ω) :
    StochasticBounds.Small P subMSE := by
  apply LikelihoodPrediction.small_of_norm_le_ae P subMSE _
    (StochasticBounds.small_const_mul P full hfull K)
  intro n
  filter_upwards [hbound n] with ω hω
  rw [abs_of_nonneg hω.1]
  exact hω.2.trans (le_abs_self _)

end ComponentPrediction
end ResidualProcesses
