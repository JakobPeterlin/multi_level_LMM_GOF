import ResidualProcesses.LMMOracle
import ResidualProcesses.ProjectedLikelihood
import ResidualProcesses.SecondaryProcesses

/-! **The `R` marks as an instance of the general formal statements (paper 0, 16 November 2026).**

The formal limit theorems are stated for an arbitrary random-effect design `G` with
`n × J` entries (columns indexed by `Fin J`), relative covariance `Λ`, selected covariance `ΛS`,
marks `residualMatrix G` and ordering `μ + predictor G Λ ΛS r`.  Paper 0 uses the marks
`R = I − [X, Z][X, Z]⁺`, the projection onto the orthogonal complement of `col[X, Z]`, with the
orderings of the model with random-effect design `Z`.  The manuscripts of the companion papers
describe the `R` version as the instance `G = [Z, X]`, `Λ' = diag(Λ, 0)`, `ΛS' = diag(ΛS, 0)`;
this module proves the identities behind that instance, including the reindexing of the columns
`κ ⊕ p` by `Fin J` that the formal statements need:

* `residualMatrix_reindex`, `contribution_reindex`: reindexing the columns changes neither the
  projection nor the covariance contribution;
* `contribution_fromCols`, `relativeCovariance_fromCols`, `predictor_fromCols`: with the
  zero-variance block for the fixed-effect columns, the covariance `I + G Λ' Gᵀ` and the
  predictors are those of the design `Z`;
* `posSemidef_fromBlocks`, `transpose_fromBlocks_zero`: the hypotheses `Λ' ⪰ 0` and `ΛS'ᵀ = ΛS'`
  of the model hypothesis follow from those of `Λ` and `ΛS`;
* `residual_mul_X`, `coefficientMarks_R`: the projection annihilates the fixed-effect design, so
  the fixed-effect correction `A_nᵀ T_n` of the projected processes vanishes (the sentence "for a
  projected process the correction vanishes" of the main-text theorem `thm:estimated-main`);
* `rInstance`: all of these at once for the reindexed design `[Z, X]`, whose marks are
  `noiseProjection Z X = residualMatrix [Z, X]`, the matrix `R` of the exact companion results. -/

open Matrix

namespace P0
namespace RMarks

open ResidualProcesses GeneralProjection LMMOracle ProjectedLikelihood

set_option linter.unusedSectionVars false

variable {ι κ p κ' : Type*} [Fintype ι] [Fintype κ] [Fintype p] [Fintype κ']
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p] [DecidableEq κ']

theorem range_reindex (G : Matrix ι κ ℝ) (e : κ' ≃ κ) :
    LinearMap.range (Matrix.toEuclideanLin (G.submatrix id e)) =
      LinearMap.range (Matrix.toEuclideanLin G) := by
  have hmv : ∀ x : κ → ℝ, G.submatrix id e *ᵥ (x ∘ e) = G *ᵥ x := fun x ↦ by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
    exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    refine ⟨WithLp.toLp 2 ((WithLp.ofLp x) ∘ e.symm), ?_⟩
    apply (WithLp.equiv 2 _).injective
    simp only [Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, WithLp.equiv_apply, Matrix.toLin'_apply]
    rw [← hmv]
    congr 1
    ext k; simp
  · rintro y ⟨x, rfl⟩
    refine ⟨WithLp.toLp 2 ((WithLp.ofLp x) ∘ e), ?_⟩
    apply (WithLp.equiv 2 _).injective
    simp only [Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, WithLp.equiv_apply, Matrix.toLin'_apply]
    exact hmv _

theorem residualMatrix_reindex (G : Matrix ι κ ℝ) (e : κ' ≃ κ) :
    residualMatrix (G.submatrix id e) = residualMatrix G := by
  unfold residualMatrix residualProjection
  simp only [range_reindex]

theorem contribution_reindex (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ) (e : κ' ≃ κ) :
    contribution (G.submatrix id e) (Λ.submatrix e e) = contribution G Λ := by
  unfold contribution
  rw [Matrix.transpose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ e.bijective,
    ← Matrix.submatrix_mul _ _ _ _ _ e.bijective]
  simp

theorem contribution_fromCols (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (Λ : Matrix κ κ ℝ) :
    contribution (Matrix.fromCols Z X) (Matrix.fromBlocks Λ 0 0 0) = contribution Z Λ := by
  unfold contribution
  rw [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]
  simp

theorem relativeCovariance_fromCols (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (Λ : Matrix κ κ ℝ) :
    relativeCovariance (Matrix.fromCols Z X) (Matrix.fromBlocks Λ 0 0 0) = relativeCovariance Z Λ := by
  unfold relativeCovariance; rw [contribution_fromCols]

theorem predictor_fromCols (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (Λ ΛS : Matrix κ κ ℝ) :
    predictor (Matrix.fromCols Z X) (Matrix.fromBlocks Λ 0 0 0) (Matrix.fromBlocks ΛS 0 0 0) =
      predictor Z Λ ΛS := by
  unfold predictor; rw [contribution_fromCols, relativeCovariance_fromCols]

theorem posSemidef_fromBlocks {Λ : Matrix κ κ ℝ} (hΛ : Λ.PosSemidef) :
    (Matrix.fromBlocks Λ 0 0 (0 : Matrix p p ℝ)).PosSemidef := by
  have h : Matrix.fromBlocks Λ 0 0 (0 : Matrix p p ℝ) =
      (Matrix.fromCols (1 : Matrix κ κ ℝ) (0 : Matrix κ p ℝ))ᴴ * Λ *
        Matrix.fromCols (1 : Matrix κ κ ℝ) (0 : Matrix κ p ℝ) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_fromCols,
      Matrix.fromRows_mul, Matrix.mul_fromCols]
    ext (i | i) (j | j) <;> simp
  rw [h]
  exact hΛ.conjTranspose_mul_mul_same _

theorem transpose_fromBlocks_zero {ΛS : Matrix κ κ ℝ} (h : ΛSᵀ = ΛS) :
    (Matrix.fromBlocks ΛS 0 0 (0 : Matrix p p ℝ))ᵀ = Matrix.fromBlocks ΛS 0 0 0 := by
  rw [Matrix.fromBlocks_transpose, h]; simp

/-- **The `R`-mark instance.** For any reindexing `e : Fin J ≃ κ ⊕ p` of the columns of
`[Z, X]`, the design `G = [Z, X]` with the zero-variance block for `X` has marks `R`
(`noiseProjection Z X`), the covariance and the predictors of the design `Z`, and satisfies the
nonnegativity and symmetry parts of the model hypothesis whenever `Λ` and `ΛS` do. -/
theorem rInstance {J : ℕ} (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (Λ ΛS : Matrix κ κ ℝ)
    (e : Fin J ≃ κ ⊕ p) (hΛ : Λ.PosSemidef) (hΛS : ΛSᵀ = ΛS) :
    let G := (Matrix.fromCols Z X).submatrix id e
    let Λ' := (Matrix.fromBlocks Λ 0 0 (0 : Matrix p p ℝ)).submatrix e e
    let ΛS' := (Matrix.fromBlocks ΛS 0 0 (0 : Matrix p p ℝ)).submatrix e e
    residualMatrix G = noiseProjection Z X ∧
      relativeCovariance G Λ' = relativeCovariance Z Λ ∧
      predictor G Λ' ΛS' = predictor Z Λ ΛS ∧ Λ'.PosSemidef ∧ ΛS'ᵀ = ΛS' := by
  intro G Λ' ΛS'
  have hc : ∀ L : Matrix κ κ ℝ,
      contribution G ((Matrix.fromBlocks L 0 0 (0 : Matrix p p ℝ)).submatrix e e) =
        contribution Z L := fun L ↦ by
    rw [contribution_reindex, contribution_fromCols]
  refine ⟨residualMatrix_reindex _ e, ?_, ?_, (posSemidef_fromBlocks hΛ).submatrix e, ?_⟩
  · unfold relativeCovariance; rw [hc]
  · unfold predictor relativeCovariance; rw [hc, hc]
  · rw [Matrix.transpose_submatrix, transpose_fromBlocks_zero hΛS]

/-- The projection onto `col[Z, X]^⊥` annihilates `X`. -/
theorem residual_mul_X (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (e : κ' ≃ κ ⊕ p) :
    residualMatrix ((Matrix.fromCols Z X).submatrix id e) * X = 0 := by
  rw [residualMatrix_reindex]
  have h := residual_matrix_annihilates (Matrix.fromCols Z X)
  rw [Matrix.mul_fromCols, ← Matrix.fromCols_zero] at h
  exact ((Matrix.fromCols_ext_iff _ _ _ _).mp h).2

/-- **The fixed-effect correction of a projected process vanishes**: the coefficient marks
`(σ√n)⁻¹ (R X)_{·j}` of the formal primary and secondary theorems are zero for the marks `R`. -/
theorem coefficientMarks_R {n : ℕ} {κ' κ'' p' : Type*} [Fintype κ''] [DecidableEq κ'']
    [Fintype p'] [DecidableEq p'] (Z : Matrix (Fin n) κ'' ℝ) (X : Matrix (Fin n) p' ℝ)
    (e : κ' ≃ κ'' ⊕ p') [Fintype κ'] [DecidableEq κ'] (σ : ℝ) (j : p') :
    SecondaryProcesses.coefficientMarks (residualMatrix ((Matrix.fromCols Z X).submatrix id e))
      X σ j = 0 := by
  unfold SecondaryProcesses.coefficientMarks
  rw [residual_mul_X]
  ext i
  simp

end RMarks
end P0
