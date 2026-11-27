import ResidualProcesses.GeneralProjection
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Column-space identities for orthogonal residual projections.
All projections are constructed; no rank or projection identities are
assumed. -/

open Matrix
open scoped Real

namespace ResidualProcesses
namespace ProjectionGeometry

open GeneralProjection

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

theorem residual_decomposition (G : Matrix ι κ ℝ) (x : ι → ℝ) :
    ∃ a : κ → ℝ, G *ᵥ a = x-residualMatrix G *ᵥ x := by
  have h := Submodule.sub_starProjection_mem_orthogonal
    (K := (LinearMap.range (Matrix.toEuclideanLin G))ᗮ) (WithLp.toLp 2 x)
  rw [Submodule.orthogonal_orthogonal] at h
  rcases h with ⟨a,ha⟩
  refine ⟨WithLp.ofLp a,?_⟩
  change WithLp.toLp 2 (G *ᵥ WithLp.ofLp a) =
    WithLp.toLp 2 x-residualProjection G (WithLp.toLp 2 x) at ha
  rw [← residual_matrix_apply] at ha
  have hh := congrArg WithLp.ofLp ha
  simpa only [WithLp.ofLp_sub,WithLp.ofLp_toLp] using hh

omit [Fintype τ] [DecidableEq τ] in
theorem annihilator_fixes_residual (G : Matrix ι κ ℝ) (B : Matrix τ ι ℝ)
    (hBG : B*G = 0) : B*residualMatrix G = B := by
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨a,ha⟩ := residual_decomposition G x
  have hh := congrArg (fun y ↦ B *ᵥ y) ha
  rw [Matrix.mulVec_mulVec,hBG,Matrix.zero_mulVec,Matrix.mulVec_sub] at hh
  rw [← Matrix.mulVec_mulVec]
  exact (sub_eq_zero.mp hh.symm).symm

theorem residual_fixed_on_orthogonal (G : Matrix ι κ ℝ) (x : ι → ℝ)
    (hx : G.transpose *ᵥ x = 0) : residualMatrix G *ᵥ x = x := by
  apply WithLp.toLp_injective 2
  rw [residual_matrix_apply]
  apply Submodule.starProjection_eq_self_iff.mpr
  apply (Submodule.mem_orthogonal _ _).mpr
  rintro _ ⟨a,rfl⟩
  change inner ℝ (WithLp.toLp 2 (G *ᵥ WithLp.ofLp a)) (WithLp.toLp 2 x) = 0
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  rw [← dotProduct_transpose_mulVec,hx,dotProduct_zero]

theorem residual_unique (G : Matrix ι κ ℝ) (B : Matrix ι ι ℝ)
    (hB : B.transpose = B) (hBG : B*G = 0)
    (hdecomp : ∀ x : ι → ℝ, ∃ a : κ → ℝ, G *ᵥ a = x-B *ᵥ x) :
    B = residualMatrix G := by
  have hright := annihilator_fixes_residual G B hBG
  have hleft : residualMatrix G*B = B := by
    simpa only [Matrix.transpose_mul,hB,residual_matrix_symmetric] using
      congrArg Matrix.transpose hright
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨a,ha⟩ := hdecomp x
  have hh := congrArg (fun y ↦ residualMatrix G *ᵥ y) ha
  rw [Matrix.mulVec_mulVec,residual_matrix_annihilates,Matrix.zero_mulVec,
    Matrix.mulVec_sub,Matrix.mulVec_mulVec,hleft] at hh
  exact (sub_eq_zero.mp hh.symm).symm

theorem augmented_annihilates (G : Matrix ι κ ℝ) (X : Matrix ι τ ℝ) :
    residualMatrix (Matrix.fromCols G X)*G = 0 ∧
    residualMatrix (Matrix.fromCols G X)*X = 0 := by
  have h := residual_matrix_annihilates (Matrix.fromCols G X)
  rw [Matrix.mul_fromCols] at h
  constructor
  · exact congrArg (fun A : Matrix ι (κ ⊕ τ) ℝ ↦ A.submatrix id Sum.inl) h
  · exact congrArg (fun A : Matrix ι (κ ⊕ τ) ℝ ↦ A.submatrix id Sum.inr) h

theorem augmented_decomposition (G : Matrix ι κ ℝ) (X : Matrix ι τ ℝ) (x : ι → ℝ) :
    ∃ a : κ → ℝ, ∃ b : τ → ℝ,
      G *ᵥ a+X *ᵥ b = x-residualMatrix (Matrix.fromCols G X) *ᵥ x := by
  obtain ⟨c,hc⟩ := residual_decomposition (Matrix.fromCols G X) x
  exact ⟨c ∘ Sum.inl,c ∘ Sum.inr,by simpa only [Matrix.fromCols_mulVec] using hc⟩

/-- Removing the projected fixed-effect columns after the random-effect
columns equals projection off their combined column space. -/
theorem sequential_projection (G : Matrix ι κ ℝ) (X : Matrix ι τ ℝ) :
    residualMatrix (Matrix.fromCols G X) =
      residualMatrix G+residualMatrix (residualMatrix G*X)-1 := by
  let Q := residualMatrix G
  let S := residualMatrix (Q*X)
  let P := residualMatrix (Matrix.fromCols G X)
  have hQt : Q.transpose = Q := residual_matrix_symmetric G
  have hSt : S.transpose = S := residual_matrix_symmetric (Q*X)
  have hPt : P.transpose = P := residual_matrix_symmetric _
  have hQ : Q*Q = Q := residual_matrix_idempotent G
  have hQS : (1-Q)*S = 1-Q := annihilator_fixes_residual (Q*X) (1-Q) (by
    rw [← Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul,hQ,sub_self,Matrix.zero_mul])
  have hSQ : S*(1-Q) = 1-Q := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_sub,Matrix.transpose_one,
      hQt,hSt] using congrArg Matrix.transpose hQS
  have hQS' : Q*S = Q+S-1 := by
    rw [Matrix.sub_mul,Matrix.one_mul] at hQS
    calc
      Q*S = S-(S-Q*S) := by abel
      _ = _ := by rw [hQS]; abel
  have hSQ' : S*Q = Q+S-1 := by
    rw [Matrix.mul_sub,Matrix.mul_one] at hSQ
    calc
      S*Q = S-(S-S*Q) := by abel
      _ = _ := by rw [hSQ]; abel
  obtain ⟨hPG,hPX⟩ := augmented_annihilates G X
  have hPQ : P*Q = P := annihilator_fixes_residual G P hPG
  have hPS : P*S = P := annihilator_fixes_residual (Q*X) P (by
    rw [← Matrix.mul_assoc,hPQ]; exact hPX)
  have hPB : P*(S*Q) = P := by rw [← Matrix.mul_assoc,hPS,hPQ]
  have hBP : S*Q*P = P := by
    have hh := congrArg Matrix.transpose hPB
    simpa only [Matrix.transpose_mul,hQt,hSt,hPt,← Matrix.mul_assoc,
      hQS',← hSQ'] using hh
  have hBC : (S*Q)*Matrix.fromCols G X = 0 := by
    rw [Matrix.mul_fromCols,Matrix.mul_assoc]
    have hQG : Q*G = 0 := residual_matrix_annihilates G
    have hSX : S*(Q*X) = 0 := residual_matrix_annihilates (Q*X)
    rw [hQG,Matrix.mul_zero,Matrix.mul_assoc,hSX,Matrix.fromCols_zero]
  have hfix := annihilator_fixes_residual (Matrix.fromCols G X) (S*Q) hBC
  calc
    P = S*Q := hBP.symm.trans hfix
    _ = _ := hSQ'

/-- A fitted residual operator preserving the combined orthogonal
complement has identical residuals under the two alternative projections. -/
theorem fitted_projection_identity (G : Matrix ι κ ℝ) (X : Matrix ι τ ℝ)
    (D : Matrix τ ι ℝ) (hDX : D*X = 1)
    (hDP : D*residualMatrix (Matrix.fromCols G X) = 0) :
    residualMatrix (Matrix.fromCols G X)*(1-X*D) =
      residualMatrix (Matrix.fromCols G X) ∧
    residualMatrix ((1-X*D)*G)*(1-X*D) =
      residualMatrix (Matrix.fromCols G X) := by
  let P := residualMatrix (Matrix.fromCols G X)
  let R := 1-X*D
  let S := residualMatrix (R*G)
  have hSt : S.transpose = S := residual_matrix_symmetric (R*G)
  have hPt : P.transpose = P := residual_matrix_symmetric _
  obtain ⟨hPG,hPX⟩ := augmented_annihilates G X
  have hPR : P*R = P := by
    dsimp [R]
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hPX,Matrix.zero_mul,sub_zero]
  have hRP : R*P = P := by
    dsimp [R]
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hDP,Matrix.mul_zero,sub_zero]
  have hRX : R*X = 0 := by
    dsimp [R]
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hDX,Matrix.mul_one,sub_self]
  have hPS : P*S = P := annihilator_fixes_residual (R*G) P (by
    rw [← Matrix.mul_assoc,hPR]; exact hPG)
  have hSP : S*P = P := by
    simpa only [Matrix.transpose_mul,hSt,hPt] using
      congrArg Matrix.transpose hPS
  have hzero : (S*R)*Matrix.fromCols G X = 0 := by
    rw [Matrix.mul_fromCols,Matrix.mul_assoc,residual_matrix_annihilates,
      Matrix.mul_assoc,hRX,Matrix.mul_zero,Matrix.fromCols_zero]
  have hfix := annihilator_fixes_residual (Matrix.fromCols G X) (S*R) hzero
  refine ⟨hPR,?_⟩
  calc
    S*R = S*R*P := hfix.symm
    _ = P := by rw [Matrix.mul_assoc,hRP,hSP]

end ProjectionGeometry
end ResidualProcesses
