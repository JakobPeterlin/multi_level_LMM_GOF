import ResidualProcesses.Covering
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! The general quantile covering bound and the deterministic
distribution-function semimetric of `prop:O3-sufficient`(a) and its localized version.
The construction permits atoms and unattained range endpoints. -/

open Finset
open scoped Real

namespace ResidualProcesses
namespace CDFGeometry

theorem finite_cdf_mesh {I : Type*} [Nonempty I]
    (F : I → ℝ) (hF : ∀ t, 0 ≤ F t ∧ F t ≤ 1) (δ : ℝ) (hδ : 0 < δ) :
    ∃ S : Finset I, (S.card:ℝ) ≤ 1+1/δ ∧
      ∀ t, ∃ s ∈ S, |F t-F s| ≤ δ := by
  classical
  let b (t : I) := ⌊F t/δ⌋₊
  let N := ⌊1/δ⌋₊
  have hb (t : I) : b t ≤ N := Nat.floor_le_floor
    (div_le_div_of_nonneg_right (hF t).2 hδ.le)
  let rep (k : ℕ) : I := if hk : ∃ t, b t = k then Classical.choose hk
    else Classical.choice ‹Nonempty I›
  let S := (range (N+1)).image rep
  refine ⟨S,?_,?_⟩
  · have hc : S.card ≤ N+1 := (card_image_le).trans (by simp)
    have hN : (N:ℝ) ≤ 1/δ := Nat.floor_le (by positivity)
    have hc' : (S.card:ℝ) ≤ (N:ℝ)+1 := by exact_mod_cast hc
    linarith
  · intro t
    let k := b t
    have hex : ∃ u, b u = k := ⟨t,rfl⟩
    have hr : b (rep k) = k := by simp [rep,hex,Classical.choose_spec hex]
    refine ⟨rep k,mem_image.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le (hb t)),rfl⟩,?_⟩
    have ht0 : (k:ℝ) ≤ F t/δ := Nat.floor_le (div_nonneg (hF t).1 hδ.le)
    have ht1 : F t/δ < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have hs0 : (k:ℝ) ≤ F (rep k)/δ := by
      calc
        (k:ℝ) = (b (rep k):ℝ) := by rw [hr]
        _ ≤ F (rep k)/δ := Nat.floor_le (div_nonneg (hF (rep k)).1 hδ.le)
    have hs1 : F (rep k)/δ < (k:ℝ)+1 := by
      calc
        F (rep k)/δ < (b (rep k):ℝ)+1 := Nat.lt_floor_add_one _
        _ = (k:ℝ)+1 := by rw [hr]
    have ht0' := (le_div_iff₀ hδ).mp ht0
    have hs0' := (le_div_iff₀ hδ).mp hs0
    have ht1' := (div_lt_iff₀ hδ).mp ht1
    have hs1' := (div_lt_iff₀ hδ).mp hs1
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

/-- The exact cardinal bound in the paper, for arbitrary positive
exponents. No continuity or monotonicity is needed for the grid itself. -/
theorem quantile_covering_bound {I : Type*} [Nonempty I]
    (F : I → ℝ) (hF : ∀ t, 0 ≤ F t ∧ F t ≤ 1)
    (ρ : I → I → ℝ) (C α ε : ℝ) (hC : 0 < C) (hα : 0 < α) (hε : 0 < ε)
    (hρ : ∀ s t, (ρ s t)^2 ≤ C*|F s-F t|^α) :
    ∃ S : Finset I, (S.card:ℝ) ≤ 1+(C/ε^2)^(1/α) ∧
      ∀ t, ∃ s ∈ S, ρ t s ≤ ε := by
  let δ := (ε^2/C)^(1/α)
  have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos (sq_pos_of_pos hε) hC) _
  have hpow : C*δ^α = ε^2 := by
    dsimp [δ]
    rw [one_div,Real.rpow_inv_rpow (by positivity) hα.ne',mul_div_cancel₀ _ hC.ne']
  have hinv : 1/δ = (C/ε^2)^(1/α) := by
    dsimp only [δ]
    rw [one_div]
    rw [← Real.inv_rpow (by positivity),inv_div]
  obtain ⟨S,hcard,hnet⟩ := finite_cdf_mesh F hF δ hδ
  refine ⟨S,by simpa only [hinv] using hcard,?_⟩
  intro t
  obtain ⟨s,hs,hst⟩ := hnet t
  refine ⟨s,hs,?_⟩
  have hbound := (hρ t s).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hst hα.le) hC.le)
  rw [hpow] at hbound
  nlinarith

noncomputable def cdfDistance {I : Type*} (F : I → ℝ) (C α : ℝ) (s t : I) : ℝ :=
  Real.sqrt C*|F s-F t|^(α/2)

theorem cdf_distance_sq {I : Type*} (F : I → ℝ) (C α : ℝ) (hC : 0 ≤ C) (s t : I) :
    (cdfDistance F C α s t)^2 = C*|F s-F t|^α := by
  rw [cdfDistance,mul_pow,Real.sq_sqrt hC,← Real.rpow_natCast,
    ← Real.rpow_mul (abs_nonneg _)]
  norm_num

theorem cdf_distance_triangle {I : Type*} (F : I → ℝ) (C α : ℝ)
    (hα : 0 < α) (hα2 : α ≤ 2) (s t u : I) :
    cdfDistance F C α s u ≤ cdfDistance F C α s t+cdfDistance F C α t u := by
  have hh := Real.rpow_le_rpow (abs_nonneg (F s-F u))
    (abs_sub_le (F s) (F t) (F u)) (show 0 ≤ α/2 by linarith)
  have hr := Real.rpow_add_le_add_rpow (abs_nonneg (F s-F t)) (abs_nonneg (F t-F u))
    (show 0 ≤ α/2 by linarith) (show α/2 ≤ 1 by linarith)
  simpa only [cdfDistance,mul_add] using
    mul_le_mul_of_nonneg_left (hh.trans hr) (Real.sqrt_nonneg C)

@[instance_reducible]
noncomputable def cdfPseudoMetric {I : Type*} (F : I → ℝ) (C α : ℝ)
    (hα : 0 < α) (hα2 : α ≤ 2) : PseudoMetricSpace I where
  dist := cdfDistance F C α
  dist_self s := by simp [cdfDistance,Real.zero_rpow (show α/2 ≠ 0 by positivity)]
  dist_comm s t := by simp only [cdfDistance,abs_sub_comm]
  dist_triangle := cdf_distance_triangle F C α hα hα2

theorem cdf_geometry_totally_bounded {I : Type*} [Nonempty I]
    (F : I → ℝ) (hF : ∀ t, 0 ≤ F t ∧ F t ≤ 1)
    (C α : ℝ) (hC : 0 < C) (hα : 0 < α) (hα2 : α ≤ 2) :
    letI := cdfPseudoMetric F C α hα hα2
    TotallyBounded (Set.univ : Set I) := by
  let := cdfPseudoMetric F C α hα hα2
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨S,_,hnet⟩ := quantile_covering_bound F hF (cdfDistance F C α)
    C α (ε/2) hC hα (by positivity) (fun s t ↦ (cdf_distance_sq F C α hC.le s t).le)
  refine ⟨S,S.finite_toSet,?_⟩
  intro t _
  obtain ⟨s,hs,hst⟩ := hnet t
  apply Set.mem_iUnion.mpr
  refine ⟨s,Set.mem_iUnion.mpr ⟨hs,?_⟩⟩
  change cdfDistance F C α t s < ε
  linarith

end CDFGeometry
end ResidualProcesses
