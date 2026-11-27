import ResidualProcesses.GaussianMaxSections

/-! The Gaussian maximum bound applies to the absolute-coordinate maximum
used by finite observed-grid KS statistics, including singular covariance. -/

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace ResidualProcesses
namespace GaussianAbsoluteMaximum

open GaussianMaxSections

variable {T : Type*} [Fintype T]

abbrev SignedIndex (T : Type*) [Fintype T] := Fin (Fintype.card (T × Bool))

noncomputable def signedValues (x : T → ℝ) (i : SignedIndex T) : ℝ :=
  let j := (Fintype.equivFin (T × Bool)).symm i
  if j.2 then x j.1 else -x j.1

theorem signed_eval (x : T → ℝ) (t : T) (b : Bool) :
    signedValues x ((Fintype.equivFin (T × Bool)) (t,b))=if b then x t else -x t := by
  unfold signedValues
  rw [Equiv.symm_apply_apply]

theorem signed_maximum_eq_norm [Nonempty T] (x : T → ℝ) :
    maximum Fintype.card_pos (signedValues x)=‖x‖ := by
  have hcoord t : |x t| ≤ maximum Fintype.card_pos (signedValues x) := by
    have hp := coordinate_le_maximum Fintype.card_pos (signedValues x)
      ((Fintype.equivFin (T × Bool)) (t,true))
    have hm := coordinate_le_maximum Fintype.card_pos (signedValues x)
      ((Fintype.equivFin (T × Bool)) (t,false))
    rw [signed_eval] at hp hm
    simp only [Bool.false_eq_true,↓reduceIte] at hp hm
    exact abs_le.mpr ⟨by linarith, hp⟩
  have hnonneg : 0 ≤ maximum Fintype.card_pos (signedValues x) :=
    (abs_nonneg (x (Classical.choice inferInstance))).trans (hcoord _)
  apply le_antisymm
  · apply maximum_le
    intro i
    dsimp only [signedValues]
    split_ifs
    · exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x _)
    · exact (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x _)
  · exact (pi_norm_le_iff_of_nonneg hnonneg).mpr (fun t ↦ by simpa only [Real.norm_eq_abs] using hcoord t)

noncomputable def signedMap : (T → ℝ) →L[ℝ] (SignedIndex T → ℝ) :=
  ContinuousLinearMap.pi (fun i ↦
    let j := (Fintype.equivFin (T × Bool)).symm i
    if j.2 then ContinuousLinearMap.proj j.1 else -ContinuousLinearMap.proj j.1)

theorem signed_map_apply (x : T → ℝ) : signedMap x=signedValues x := by
  funext i
  dsimp [signedMap,signedValues]
  split_ifs <;> rfl

variable {Ω : Type*} [MeasurableSpace Ω]

set_option maxHeartbeats 1000000 in
/-- Dimension-independent compact-threshold anti-concentration for the
actual absolute maximum when every retained variance is bounded below. -/
theorem positive_variance_absolute_bound [Nonempty T]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → T → ℝ) (hX : Measurable X) (hG : HasGaussianLaw X P)
    (hm : ∀ j, (∫ ω, X ω j ∂P)=0) (σ : T → ℝ)
    (hv : ∀ j, Var[fun ω ↦ X ω j;P]=(σ j)^2)
    (a : ℝ) (ha : 0 < a) (hσ : ∀ i, a ≤ σ i)
    (R t ε : ℝ) (ht : |t| ≤ R) (hε : 0 ≤ ε) (hεa : ε ≤ a) :
    P.real {ω | |‖X ω‖-t| ≤ ε} ≤
      2*(ε/a)*upperDensity/lowerDensity (R/a) := by
  let Y := fun ω ↦ signedValues (X ω)
  let τ := fun i : SignedIndex T ↦ σ ((Fintype.equivFin (T × Bool)).symm i).1
  have hYm : Measurable Y := by
    have he : Y=fun ω ↦ signedMap (X ω) := by funext ω; exact (signed_map_apply _).symm
    rw [he]
    exact signedMap.continuous.measurable.comp hX
  have hYG : HasGaussianLaw Y P := by
    have he : Y=fun ω ↦ signedMap (X ω) := by funext ω; exact (signed_map_apply _).symm
    rw [he]
    exact hG.map signedMap
  have hmean i : (∫ ω, Y ω i ∂P)=0 := by
    dsimp only [Y,signedValues]
    split_ifs
    · exact hm _
    · rw [integral_neg,hm,neg_zero]
  have hvar i : Var[fun ω ↦ Y ω i;P]=(τ i)^2 := by
    dsimp only [Y,signedValues,τ]
    split_ifs
    · exact hv _
    · simpa only [variance_fun_neg] using hv ((Fintype.equivFin (T × Bool)).symm i).1
  have hb := positive_variance_band_bound P Fintype.card_pos Y hYm hYG hmean τ hvar
    a ha (fun i ↦ hσ _) R t ε ht hε hεa
  simpa only [Y,signed_maximum_eq_norm] using hb

end GaussianAbsoluteMaximum
end ResidualProcesses
