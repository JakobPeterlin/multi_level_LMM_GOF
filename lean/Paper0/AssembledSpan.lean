import Paper0.SpectralAction
import ResidualProcesses.RootStabilityBasic

/-! **Lemma `lem:residual-space`, part (i)** (sections/si-exact.tex): the
clauses that had no formal statement.

Printed part (i): for a feasible covariance `C = t I + Z G Zᵀ` (`t > 0`,
`G ⪰ 0`) and every function `f` on `(0, ∞)` applied through the spectral
decomposition, `f(C) R = R f(C) = f(t) R`; in particular `C R = t R`,
`C⁻¹ R = t⁻¹ R` and `C^{±1/2} R = t^{±1/2} R`; consequently `C`, `C⁻¹` and
`C^{±1/2}` commute with `Π = I − R` and map `col[X, Z]` onto itself.

Formal before this module: the scalar action of every spectral function
(`P0.SpectralAction.feasible`), `R C = t R`, `C⁻¹ R = R C⁻¹ = t⁻¹ R` and the
commutation of `C` with `Π` (`ResidualProcesses.ProjectedLikelihood`), and
`V^{1/2} R = R` at `t = 1` only
(`ResidualProcesses.DiagnosticDecomposition.sqrt_fixes_combined`).

Proved here, from those:
* `spectral_commutes`: every spectral function `f(C)` commutes with `Π`;
* `spectral_maps_into`, `spectral_maps_onto`: `f(C)` maps `col[X, Z]` into
  itself, and onto itself when `f` does not vanish on `(0, ∞)`;
* `spectral_id`, `spectral_inv`, `spectral_sqrt`, `spectral_inv_sqrt`: the
  spectral functions `x`, `x⁻¹`, `√x`, `1/√x` of `C` are the matrices `C`,
  `C⁻¹`, the symmetric root `C^{1/2}` (`CFC.sqrt`) and its inverse;
* `covariance_noise`, `sqrt_noise`, `inv_sqrt_noise`: `C R = t R` and
  `C^{±1/2} R = R C^{±1/2} = t^{±1/2} R` for every `t > 0`;
* `commute_meanProjection`, `maps_onto`: the printed "consequently" clause for
  `C`, `C⁻¹`, `C^{1/2}` and `C^{-1/2}`.

As in `P0.SpectralAction.feasible`, no rank condition on the design is used. -/

open Matrix Unitary
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace P0.AssembledSpan

open ResidualProcesses ResidualProcesses.ProjectedLikelihood ResidualProcesses.ProjectionGeometry
  ResidualProcesses.GeneralProjection P0.SpectralAction

variable {I K H : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  [Fintype H] [DecidableEq H]

/-! ### The column space `col[X, Z]` -/

/-- The column space `col[X, Z]`: all vectors `Z a + X b`. -/
def colSpan (Z : Matrix I K ℝ) (X : Matrix I H ℝ) : Set (I → ℝ) :=
  {v | ∃ (a : K → ℝ) (b : H → ℝ), v = Z *ᵥ a + X *ᵥ b}

/-- `col[X, Z]` is the set of vectors fixed by `Π = I − R`
(from `ProjectedLikelihood.mean_projection_fixes_design` and
`ProjectionGeometry.augmented_decomposition`). -/
theorem mem_colSpan_iff (Z : Matrix I K ℝ) (X : Matrix I H ℝ) (v : I → ℝ) :
    v ∈ colSpan Z X ↔ meanProjection Z X *ᵥ v = v := by
  constructor
  · rintro ⟨a, b, rfl⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      (mean_projection_fixes_design Z X).1, (mean_projection_fixes_design Z X).2]
  · intro h
    obtain ⟨a, b, hab⟩ := augmented_decomposition Z X v
    have he : meanProjection Z X *ᵥ v = Z *ᵥ a + X *ᵥ b := by
      simpa only [meanProjection, noiseProjection, Matrix.sub_mulVec, Matrix.one_mulVec]
        using hab.symm
    exact ⟨a, b, h.symm.trans he⟩

/-! ### Algebra of the spectral functions -/

/-- The spectral function of `P0.SpectralAction` is Mathlib's continuous
functional calculus. -/
theorem spectral_eq_cfc (C : Matrix I I ℝ) (hC : C.IsHermitian) (f : ℝ → ℝ) :
    spectral C hC f = cfc f C := by
  rw [hC.cfc_eq f]
  simp only [spectral, IsHermitian.cfc, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq]

theorem spectral_mul (C : Matrix I I ℝ) (hC : C.IsHermitian) (f g : ℝ → ℝ) :
    spectral C hC f * spectral C hC g = spectral C hC (fun x ↦ f x * g x) := by
  simp only [spectral, ← map_mul, Matrix.diagonal_mul_diagonal]

theorem spectral_congr (C : Matrix I I ℝ) (hC : C.IsHermitian) (f g : ℝ → ℝ)
    (h : ∀ i, f (hC.eigenvalues i) = g (hC.eigenvalues i)) :
    spectral C hC f = spectral C hC g := by
  simp only [spectral, h]

theorem spectral_one (C : Matrix I I ℝ) (hC : C.IsHermitian) :
    spectral C hC (fun _ ↦ 1) = 1 := by
  simp only [spectral, Matrix.diagonal_one, map_one]

/-- If `f` does not vanish on `(0, ∞)` and `C` is positive definite, `f(C)` is
invertible with inverse `(1/f)(C)`. -/
theorem spectral_mul_inv (C : Matrix I I ℝ) (hC : C.PosDef) (f : ℝ → ℝ)
    (hf : ∀ x, 0 < x → f x ≠ 0) :
    spectral C hC.isHermitian f * spectral C hC.isHermitian (fun x ↦ (f x)⁻¹) = 1 := by
  rw [spectral_mul]
  exact (spectral_congr C hC.isHermitian _ (fun _ ↦ 1)
    (fun i ↦ mul_inv_cancel₀ (hf _ (hC.eigenvalues_pos i)))).trans
    (spectral_one C hC.isHermitian)

/-- The spectral function `x` of `C` is `C`. -/
theorem spectral_id (C : Matrix I I ℝ) (hC : C.IsHermitian) :
    spectral C hC (fun x ↦ x) = C := by
  rw [spectral_eq_cfc]
  exact cfc_id' ℝ C hC.isSelfAdjoint

/-- The spectral function `x⁻¹` of a positive definite `C` is `C⁻¹`. -/
theorem spectral_inv (C : Matrix I I ℝ) (hC : C.PosDef) :
    spectral C hC.isHermitian (fun x ↦ x⁻¹) = C⁻¹ := by
  rw [spectral_eq_cfc]
  exact (RootStability.inv_eq_cfc hC.isHermitian (fun i ↦ (hC.eigenvalues_pos i).ne')).symm

/-- The spectral function `√x` of a positive definite `C` is its symmetric
(nonnegative definite) square root. -/
theorem spectral_sqrt (C : Matrix I I ℝ) (hC : C.PosDef) :
    spectral C hC.isHermitian Real.sqrt = CFC.sqrt C := by
  rw [spectral_eq_cfc]
  exact (RootStability.sqrt_eq_cfc hC.posSemidef).symm

/-- The spectral function `1/√x` of a positive definite `C` is the inverse of
its symmetric square root. -/
theorem spectral_inv_sqrt (C : Matrix I I ℝ) (hC : C.PosDef) :
    spectral C hC.isHermitian (fun x ↦ (Real.sqrt x)⁻¹) = (CFC.sqrt C)⁻¹ := by
  rw [spectral_eq_cfc]
  exact (RootStability.inv_sqrt_eq_cfc hC).symm

/-! ### Part (i) for a feasible covariance -/

section Feasible

variable (Z : Matrix I K ℝ) (X : Matrix I H ℝ) (G : Matrix K K ℝ) (t : ℝ)
  (hG : G.PosSemidef) (ht : 0 < t)

include hG ht

/-- `P0.SpectralAction.feasible` with its local definitions unfolded. -/
theorem spectral_noise (f : ℝ → ℝ) :
    spectral (covariance Z G t) (covariance_posDef Z G t hG ht).isHermitian f *
        noiseProjection Z X = f t • noiseProjection Z X ∧
      noiseProjection Z X *
        spectral (covariance Z G t) (covariance_posDef Z G t hG ht).isHermitian f =
          f t • noiseProjection Z X :=
  feasible Z X G t hG ht f

/-- **Lemma `lem:residual-space`(i), commutation with `Π`, for every spectral
function.**  For a feasible covariance `C` and every `f`,
`f(C) Π = Π f(C)` with `Π = I − R`.

Follows from `P0.SpectralAction.feasible` (`f(C) R = R f(C) = f(t) R`). -/
theorem spectral_commutes (f : ℝ → ℝ) :
    spectral (covariance Z G t) (covariance_posDef Z G t hG ht).isHermitian f *
        meanProjection Z X =
      meanProjection Z X *
        spectral (covariance Z G t) (covariance_posDef Z G t hG ht).isHermitian f := by
  obtain ⟨h1, h2⟩ := spectral_noise Z X G t hG ht f
  simp only [meanProjection, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    h1, h2]

/-- **Lemma `lem:residual-space`(i): every spectral function of a feasible
covariance maps `col[X, Z]` into itself.**

Combines `spectral_commutes` (hence `P0.SpectralAction.feasible`) with
`mem_colSpan_iff`. -/
theorem spectral_maps_into (f : ℝ → ℝ) (v : I → ℝ) (hv : v ∈ colSpan Z X) :
    spectral (covariance Z G t) (covariance_posDef Z G t hG ht).isHermitian f *ᵥ v ∈
      colSpan Z X := by
  rw [mem_colSpan_iff] at hv ⊢
  rw [Matrix.mulVec_mulVec, ← spectral_commutes Z X G t hG ht f, ← Matrix.mulVec_mulVec, hv]

/-- **Lemma `lem:residual-space`(i): a spectral function `f(C)` of a feasible
covariance with `f ≠ 0` on `(0, ∞)` maps `col[X, Z]` onto itself.**

Combines `spectral_maps_into` for `f` and for `1/f` with `spectral_mul_inv`
(`f(C) (1/f)(C) = I`, because the eigenvalues of `C` are positive). -/
theorem spectral_maps_onto (f : ℝ → ℝ) (hf : ∀ x, 0 < x → f x ≠ 0) :
    (fun v ↦ spectral (covariance Z G t) (covariance_posDef Z G t hG ht).isHermitian f *ᵥ v) ''
      colSpan Z X = colSpan Z X := by
  apply Set.Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    exact spectral_maps_into Z X G t hG ht f v hv
  · intro w hw
    refine ⟨spectral (covariance Z G t) (covariance_posDef Z G t hG ht).isHermitian
      (fun x ↦ (f x)⁻¹) *ᵥ w, spectral_maps_into Z X G t hG ht _ w hw, ?_⟩
    change spectral (covariance Z G t) (covariance_posDef Z G t hG ht).isHermitian f *ᵥ
      (spectral (covariance Z G t) (covariance_posDef Z G t hG ht).isHermitian
        (fun x ↦ (f x)⁻¹) *ᵥ w) = w
    rw [Matrix.mulVec_mulVec, spectral_mul_inv _ (covariance_posDef Z G t hG ht) f hf,
      Matrix.one_mulVec]

/-- **Lemma `lem:residual-space`(i): `C R = R C = t R`.**  (The second identity
is `ProjectedLikelihood.noise_covariance`; the first is the case `f(x) = x` of
`P0.SpectralAction.feasible`.) -/
theorem covariance_noise :
    covariance Z G t * noiseProjection Z X = t • noiseProjection Z X ∧
      noiseProjection Z X * covariance Z G t = t • noiseProjection Z X := by
  have h := spectral_noise Z X G t hG ht (fun x ↦ x)
  rwa [spectral_id] at h

/-- **Lemma `lem:residual-space`(i): `C^{1/2} R = R C^{1/2} = t^{1/2} R`** for
the symmetric root of a feasible covariance, at every `t > 0`.

Combines `P0.SpectralAction.feasible` with `spectral_sqrt`. -/
theorem sqrt_noise :
    CFC.sqrt (covariance Z G t) * noiseProjection Z X = Real.sqrt t • noiseProjection Z X ∧
      noiseProjection Z X * CFC.sqrt (covariance Z G t) =
        Real.sqrt t • noiseProjection Z X := by
  have h := spectral_noise Z X G t hG ht Real.sqrt
  rwa [spectral_sqrt _ (covariance_posDef Z G t hG ht)] at h

/-- **Lemma `lem:residual-space`(i): `C^{-1/2} R = R C^{-1/2} = t^{-1/2} R`**
for the symmetric root of a feasible covariance, at every `t > 0`.

Combines `P0.SpectralAction.feasible` with `spectral_inv_sqrt`. -/
theorem inv_sqrt_noise :
    (CFC.sqrt (covariance Z G t))⁻¹ * noiseProjection Z X =
        (Real.sqrt t)⁻¹ • noiseProjection Z X ∧
      noiseProjection Z X * (CFC.sqrt (covariance Z G t))⁻¹ =
        (Real.sqrt t)⁻¹ • noiseProjection Z X := by
  have h := spectral_noise Z X G t hG ht (fun x ↦ (Real.sqrt x)⁻¹)
  rwa [spectral_inv_sqrt _ (covariance_posDef Z G t hG ht)] at h

/-- **Lemma `lem:residual-space`(i), "consequently `C`, `C⁻¹` and `C^{±1/2}`
commute with `Π`".**

Combines `spectral_commutes` with the identifications `spectral_id`,
`spectral_inv`, `spectral_sqrt` and `spectral_inv_sqrt`. -/
theorem commute_meanProjection :
    covariance Z G t * meanProjection Z X = meanProjection Z X * covariance Z G t ∧
    (covariance Z G t)⁻¹ * meanProjection Z X = meanProjection Z X * (covariance Z G t)⁻¹ ∧
    CFC.sqrt (covariance Z G t) * meanProjection Z X =
      meanProjection Z X * CFC.sqrt (covariance Z G t) ∧
    (CFC.sqrt (covariance Z G t))⁻¹ * meanProjection Z X =
      meanProjection Z X * (CFC.sqrt (covariance Z G t))⁻¹ := by
  have h1 := spectral_commutes Z X G t hG ht (fun x ↦ x)
  have h2 := spectral_commutes Z X G t hG ht (fun x ↦ x⁻¹)
  have h3 := spectral_commutes Z X G t hG ht Real.sqrt
  have h4 := spectral_commutes Z X G t hG ht (fun x ↦ (Real.sqrt x)⁻¹)
  rw [spectral_id] at h1
  rw [spectral_inv _ (covariance_posDef Z G t hG ht)] at h2
  rw [spectral_sqrt _ (covariance_posDef Z G t hG ht)] at h3
  rw [spectral_inv_sqrt _ (covariance_posDef Z G t hG ht)] at h4
  exact ⟨h1, h2, h3, h4⟩

/-- **Lemma `lem:residual-space`(i), "`C`, `C⁻¹` and `C^{±1/2}` map
`col[X, Z]` onto itself".**  For a feasible covariance `C = t I + Z G Zᵀ`, the
image of `col[X, Z]` under each of `C`, `C⁻¹`, the symmetric root `C^{1/2}` and
its inverse `C^{-1/2}` is `col[X, Z]`.

Combines `spectral_maps_onto` (hence `P0.SpectralAction.feasible`) for
`f(x) = x, x⁻¹, √x, 1/√x`, none of which vanishes on `(0, ∞)`, with the
identifications `spectral_id`, `spectral_inv`, `spectral_sqrt` and
`spectral_inv_sqrt`. -/
theorem maps_onto :
    (fun v ↦ covariance Z G t *ᵥ v) '' colSpan Z X = colSpan Z X ∧
    (fun v ↦ (covariance Z G t)⁻¹ *ᵥ v) '' colSpan Z X = colSpan Z X ∧
    (fun v ↦ CFC.sqrt (covariance Z G t) *ᵥ v) '' colSpan Z X = colSpan Z X ∧
    (fun v ↦ (CFC.sqrt (covariance Z G t))⁻¹ *ᵥ v) '' colSpan Z X = colSpan Z X := by
  have h1 := spectral_maps_onto Z X G t hG ht (fun x ↦ x) (fun x hx ↦ hx.ne')
  have h2 := spectral_maps_onto Z X G t hG ht (fun x ↦ x⁻¹) (fun x hx ↦ inv_ne_zero hx.ne')
  have h3 := spectral_maps_onto Z X G t hG ht Real.sqrt
    (fun x hx ↦ (Real.sqrt_pos.mpr hx).ne')
  have h4 := spectral_maps_onto Z X G t hG ht (fun x ↦ (Real.sqrt x)⁻¹)
    (fun x hx ↦ inv_ne_zero (Real.sqrt_pos.mpr hx).ne')
  rw [spectral_id] at h1
  rw [spectral_inv _ (covariance_posDef Z G t hG ht)] at h2
  rw [spectral_sqrt _ (covariance_posDef Z G t hG ht)] at h3
  rw [spectral_inv_sqrt _ (covariance_posDef Z G t hG ht)] at h4
  exact ⟨h1, h2, h3, h4⟩

end Feasible

end P0.AssembledSpan
