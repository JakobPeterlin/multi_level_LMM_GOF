import Paper0.ProfileGrid
import Paper0.ProfilePercentiles

/-! **Theorem `thm:whole-profile`: the percentile link for relative scales.**

The fitted grid (`P0.ProfileGrid.fitted_score`) takes the central range from
two `P0.EmpiricalPercentile.Rule`s, whereas `P0.ProfilePercentiles.stable`
computes the type 7 percentile `P0.ProfilePercentiles.quantile` of the
repeated observation vector.  Here the type 7 percentile at level `l/20` is
written as a `Rule` (`quantile_eq`), and the central 90% range of the
observation vector of a complete profile layout, listed in any order, equals
the deterministic profile range once there are at least twenty profiles
(`range_stable`).  Positive slopes rescale this range (`range_affine`). -/
open Finset
namespace P0.AssembledProfilePercentile
open ProfilePercentiles

/-- The type 7 percentile at level `l/20`, as an empirical percentile rule. -/
noncomputable def type7 (l N : ℕ) (h : l*(N-1)/20+1 < N) : EmpiricalPercentile.Rule N where
  left := ⟨l*(N-1)/20, by omega⟩
  right := ⟨l*(N-1)/20+1, h⟩
  fraction := ⟨((l*(N-1)%20 : ℕ) : ℝ)/20, by positivity, by
    rw [div_le_one (by norm_num)]; exact_mod_cast (Nat.mod_lt _ (by norm_num)).le⟩

/-- The two percentile definitions agree whenever both interpolation indices exist. -/
theorem quantile_eq (l N : ℕ) (h : l*(N-1)/20+1 < N) (y : Fin N → ℝ) :
    quantile l y = EmpiricalPercentile.value (type7 l N h) y := by
  have h' : l*(N-1)/20 < N := by omega
  simp only [quantile, EmpiricalPercentile.value, type7, nth, dite_eq_left h, dite_eq_left h']

/-- Central 90% range of a vector (type 7 percentiles). -/
noncomputable def centralRange {N : ℕ} (y : Fin N → ℝ) : ℝ := quantile 19 y - quantile 1 y

/-- Central 90% range of one profile, repeated `m ≥ 20` times. -/
noncomputable def profileRange {d : ℕ} (x : Fin d → ℝ) : ℝ := profileValue 19 x - profileValue 1 x

/-- Reindexing of an arbitrary listing of the observations `Fin m × Fin d`. -/
def listing {d m : ℕ} (obs : Fin (d*m) ≃ Fin m × Fin d) : Equiv.Perm (Fin (d*m)) :=
  obs.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)

theorem observed_repeat {d m : ℕ} (φ : Fin d → ℝ) (obs : Fin (d*m) ≃ Fin m × Fin d) :
    (fun i ↦ φ (obs i).2) = repeated φ m ∘ listing obs := by
  funext i; simp [repeated, listing]

theorem lower_index {d m : ℕ} (hd : 0 < d) (hm : 20 ≤ m) : 1*(d*m-1)/20+1 < d*m :=
  (indices (l := 1) (by norm_num) (by norm_num) hd hm).1

theorem upper_index {d m : ℕ} (hd : 0 < d) (hm : 20 ≤ m) : 19*(d*m-1)/20+1 < d*m :=
  (indices (l := 19) (by norm_num) (by norm_num) hd hm).1

/-- The central range as the span of two empirical percentile rules. -/
theorem range_span {d m : ℕ} (hd : 0 < d) (hm : 20 ≤ m) (y : Fin (d*m) → ℝ) :
    centralRange y = ProfileGrid.span (type7 1 _ (lower_index hd hm))
      (type7 19 _ (upper_index hd hm)) y := by
  rw [centralRange, ProfileGrid.span, quantile_eq 19 _ (upper_index hd hm),
    quantile_eq 1 _ (lower_index hd hm)]

/-- **Percentile link.** With at least twenty complete profiles, listed in any
order, the central range of all observations is the profile range. -/
theorem range_stable {d m : ℕ} (x : Fin d → ℝ) (obs : Fin (d*m) ≃ Fin m × Fin d)
    (hd : 0 < d) (hm : 20 ≤ m) :
    centralRange (fun i ↦ x (obs i).2) = profileRange x := by
  rw [observed_repeat, centralRange, profileRange,
    stable x _ (by norm_num) (by norm_num) hd hm, stable x _ (by norm_num) (by norm_num) hd hm]

/-- A positive affine change of the ordering values rescales the central range. -/
theorem range_affine {d m : ℕ} (hd : 0 < d) (hm : 20 ≤ m) (y : Fin (d*m) → ℝ) (a b : ℝ)
    (hb : 0 ≤ b) : centralRange (fun i ↦ a+b*y i) = b*centralRange y := by
  rw [range_span hd hm, range_span hd hm]
  exact EmpiricalPercentile.span_affine _ _ y a b hb

/-- The fitted relative scales of a fixed-prediction ordering `b₀ + b₁ x` with
`b₁ > 0` use `b₁` times the profile range. -/
theorem fitted_range {d m : ℕ} (x : Fin d → ℝ) (obs : Fin (d*m) ≃ Fin m × Fin d)
    (hd : 0 < d) (hm : 20 ≤ m) (b₀ b₁ : ℝ) (hb : 0 ≤ b₁) :
    centralRange (fun i ↦ b₀+b₁*x (obs i).2) = b₁*profileRange x := by
  rw [range_affine hd hm (fun i ↦ x (obs i).2) b₀ b₁ hb, range_stable x obs hd hm]

end P0.AssembledProfilePercentile
