import ResidualProcesses.ThreeProfileDesign
import ResidualProcesses.DiagnosticCovariance

/-! Actual repeated-cell contrasts and their projected-grid variance bound.
The contrast geometry is derived from the affine design columns and raw
observation indices; it is not supplied as a projection identity. -/

open Matrix Finset
open scoped BigOperators

namespace ResidualProcesses
namespace GridContrasts

open ThreeProfileDesign PredictionMatrices GeneralProjection ProjectionGeometry

variable {C τ : Type*} [Fintype C] [Fintype τ] [DecidableEq C] [DecidableEq τ]

def contrastProfile (j : Fin 3) : ℝ := if j=1 then -2 else 1

noncomputable def contrast (s : C → ℕ) (c : C) (i : Obs s) : ℝ :=
  if i.1=c then contrastProfile i.2.2 else 0

noncomputable def contrastScore (s : C → ℕ) (z : Obs s → ℝ) (c : C) : ℝ :=
  ∑ k : Fin (s c), ∑ j : Fin 3, contrastProfile j*z ⟨c,k,j⟩

theorem contrast_dot (s : C → ℕ) (c : C) (z : Obs s → ℝ) :
    contrast s c ⬝ᵥ z=contrastScore s z c := by
  classical
  simp only [dotProduct,Fintype.sum_sigma,Fintype.sum_prod_type,contrast]
  simp only [ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq']
  simp [contrastScore]

theorem contrast_affine_zero (s : C → ℕ) (c : C) (A B : C → ℝ) :
    contrast s c ⬝ᵥ cellSignal s A B=0 := by
  rw [contrast_dot]
  simp [contrastScore,cellSignal,contrastProfile,profile,Fin.sum_univ_succ]
  ring

theorem contrast_norm (s : C → ℕ) (c : C) : sqNorm (contrast s c)=6*(s c : ℝ) := by
  classical
  rw [sqNorm_eq_dot,contrast_dot]
  simp [contrastScore,contrast,contrastProfile,Fin.sum_univ_succ]
  ring

/-- Every actual affine-in-profile design column is annihilated by each
within-cell contrast. Missing cells and unequal replications are allowed. -/
theorem contrast_design_orthogonal (s : C → ℕ) (D : Matrix (Obs s) τ ℝ)
    (A B : τ → C → ℝ)
    (hD : ∀ i j, D i j=cellSignal s (A j) (B j) i) (c : C) :
    D.transpose *ᵥ contrast s c=0 := by
  funext j
  change (fun i ↦ D i j) ⬝ᵥ contrast s c=0
  rw [dotProduct_comm]
  have he : (fun i ↦ D i j)=cellSignal s (A j) (B j) := funext (fun i ↦ hD i j)
  rw [he,contrast_affine_zero]

theorem projection_fixes_contrast (s : C → ℕ) (D : Matrix (Obs s) τ ℝ)
    (A B : τ → C → ℝ)
    (hD : ∀ i j, D i j=cellSignal s (A j) (B j) i) (c : C) :
    residualMatrix D *ᵥ contrast s c=contrast s c :=
  residual_fixed_on_orthogonal D _ (contrast_design_orthogonal s D A B hD c)

theorem contrast_score_projection (s : C → ℕ) (D : Matrix (Obs s) τ ℝ)
    (A B : τ → C → ℝ)
    (hD : ∀ i j, D i j=cellSignal s (A j) (B j) i)
    (z : Obs s → ℝ) (c : C) :
    contrastScore s (residualMatrix D *ᵥ z) c=contrastScore s z c := by
  rw [← contrast_dot,← contrast_dot,← dotProduct_transpose_mulVec,
    residual_matrix_symmetric,projection_fixes_contrast s D A B hD c]
  exact dotProduct_comm _ _

/-- Cellwise Cauchy--Schwarz gives the disjoint-contrast lower bound without
constructing or assuming a normalized orthonormal contrast family. -/
theorem contrast_energy_bound (s : C → ℕ) (hs : ∀ c, 0 < s c) (z : Obs s → ℝ) :
    ∑ c, (contrastScore s z c)^2/(6*(s c : ℝ)) ≤ sqNorm z := by
  have hc (c : C) : (contrastScore s z c)^2 ≤
      (6*(s c : ℝ))*(∑ k : Fin (s c), ∑ j : Fin 3, (z ⟨c,k,j⟩)^2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ
      (fun i : Fin (s c) × Fin 3 ↦ contrastProfile i.2)
      (fun i : Fin (s c) × Fin 3 ↦ z ⟨c,i⟩)
    have he : (∑ i : Fin (s c) × Fin 3, (contrastProfile i.2)^2)=6*(s c : ℝ) := by
      simp [Fintype.sum_prod_type,contrastProfile,Fin.sum_univ_succ]
      ring
    rw [he] at h
    simpa only [Fintype.sum_prod_type,contrastScore] using h
  simp only [sqNorm,Fintype.sum_sigma,Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro c hc'
  apply (div_le_iff₀ (show 0 < 6*(s c : ℝ) by exact mul_pos (by norm_num) (by exact_mod_cast hs c))).mpr
  simpa only [mul_comm] using hc c

/-- Main deterministic geometric bound for the actual projected process. -/
theorem projected_grid_variance_bound (s : C → ℕ) (hs : ∀ c, 0 < s c)
    (D : Matrix (Obs s) τ ℝ) (A B : τ → C → ℝ)
    (hD : ∀ i j, D i j=cellSignal s (A j) (B j) i) (z : Obs s → ℝ) :
    ∑ c, (contrastScore s z c)^2/(6*(s c : ℝ)) ≤ z ⬝ᵥ (residualMatrix D *ᵥ z) := by
  have h := contrast_energy_bound s hs (residualMatrix D *ᵥ z)
  simp_rw [contrast_score_projection s D A B hD z] at h
  rw [sqNorm_eq_dot,← dotProduct_transpose_mulVec,residual_matrix_symmetric,
    Matrix.mulVec_mulVec,residual_matrix_idempotent] at h
  exact h


/-- Explicit weighted variance lower bound from any collection of active
cell contrasts. This is the geometric inequality used for both KS and CvM. -/
theorem selected_cell_variance_bound (s : C → ℕ) (hs : ∀ c, 0 < s c) (hn : 0 < size s)
    (D : Matrix (Obs s) τ ℝ) (A B : τ → C → ℝ)
    (hD : ∀ i j, D i j=cellSignal s (A j) (B j) i)
    (z : Obs s → ℝ) (cells : Finset C) (d : ℝ) (hd : 0 ≤ d)
    (hgap : ∀ c ∈ cells, contrastScore s z c ≤ -(s c : ℝ)*d) :
    d^2/18*(∑ c ∈ cells, weight s c) ≤
      (z ⬝ᵥ (residualMatrix D *ᵥ z))/size s := by
  have hlow : (∑ c ∈ cells, (s c : ℝ)*d^2/6) ≤
      ∑ c, (contrastScore s z c)^2/(6*(s c : ℝ)) := by
    apply le_trans (Finset.sum_le_sum (s := cells) (f := fun c ↦ (s c : ℝ)*d^2/6)
      (g := fun c ↦ (contrastScore s z c)^2/(6*(s c : ℝ))) ?_) ?_
    · intro c hc
      have hsc : 0 < (s c : ℝ) := by exact_mod_cast hs c
      have hp : 0 ≤ (s c : ℝ)*d := mul_nonneg hsc.le hd
      have hb : (s c : ℝ)*d ≤ -contrastScore s z c := by linarith [hgap c hc]
      have hsq := mul_self_le_mul_self hp hb
      apply (le_div_iff₀ (show 0 < 6*(s c : ℝ) by positivity)).mpr
      nlinarith [hsq]
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ cells)
        (fun c _ _ ↦ by positivity)
  have h := div_le_div_of_nonneg_right
    (hlow.trans (projected_grid_variance_bound s hs D A B hD z)) hn.le
  have he : d^2/18*(∑ c ∈ cells, weight s c)=
      (∑ c ∈ cells, (s c : ℝ)*d^2/6)/size s := by
    simp only [weight,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro c hc
    ring
  rwa [he]

end GridContrasts
end ResidualProcesses
