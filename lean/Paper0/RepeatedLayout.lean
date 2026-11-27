import Paper0.ProfileDesign
import Paper0.ProfileFit
import Paper0.EmpiricalPercentile
import ResidualProcesses.GeneralPenrose

/-! Both repeated intercept layouts share a matrix form. Group indicators
are constant within each class or cell, with unrestricted membership across
profiles. Zero-padding a local contrast then commutes with residualisation. -/
open Finset Matrix
namespace P0.RepeatedLayout
open ResidualProcesses GeneralProjection GeneralPenrose
variable {G D L : Type*} [Fintype G] [DecidableEq G] [Fintype D] [DecidableEq D]
  [Fintype L] [DecidableEq L]

def localDesign (x : D → ℝ) : Matrix D Bool ℝ := fun i j ↦ if j then x i else 1

def design (x : D → ℝ) (load : G → L → ℝ) : Matrix (G × D) (Bool ⊕ L) ℝ :=
  fun p j ↦ Sum.elim (localDesign x p.2) (load p.1) j

private theorem affine (x : D → ℝ) (load : G → L → ℝ) (g : G) (l : Bool ⊕ L) :
    ∃ a b : ℝ, ∀ h, design x load (g,h) l = a+b*x h := by
  cases l with
  | inl j => cases j with
             | false => exact ⟨1,0,fun _ ↦ by simp [design,localDesign]⟩
             | true => exact ⟨0,1,fun _ ↦ by simp [design,localDesign]⟩
  | inr j => exact ⟨load g j,0,fun _ ↦ by simp [design]⟩

noncomputable def contrast (x f : D → ℝ) := residualMatrix (localDesign x) *ᵥ f

theorem orthogonal (x f : D → ℝ) :
    (∑ h, contrast x f h)=0 ∧ (∑ h, contrast x f h*x h)=0 := by
  let A := localDesign x
  have hr : A.transpose * residualMatrix A = 0 := by
    have h := congrArg Matrix.transpose (residual_matrix_annihilates A)
    simpa only [Matrix.transpose_mul,residual_matrix_symmetric,Matrix.transpose_zero] using h
  have h : A.transpose *ᵥ contrast x f = 0 := by
    unfold contrast; rw [Matrix.mulVec_mulVec,hr,Matrix.zero_mulVec]
  exact ⟨by simpa [A,localDesign,Matrix.mulVec,dotProduct] using congrFun h false,
    by simpa [A,localDesign,Matrix.mulVec,dotProduct,mul_comm] using congrFun h true⟩

/-- The complete layout residualises every repeated weight as the same
within-profile residual, for arbitrary overlapping intercept columns. -/
theorem repeated (x f : D → ℝ) (load : G → L → ℝ) :
    residualMatrix (design x load) *ᵥ (fun p ↦ f p.2) = fun p ↦ contrast x f p.2 := by
  let A := localDesign x
  let b := pseudoinverse A *ᵥ f
  let lift := Sum.elim b (fun _ : L ↦ (0:ℝ))
  obtain ⟨h0,h1⟩ := orthogonal x f
  apply ProfileDesign.repeated_weight _ x _ _ (affine x load) h0 h1 lift
  rintro ⟨g,h⟩
  have hfit : A *ᵥ b = f-contrast x f := by
    unfold contrast; rw [residual_pseudoinverse_formula,Matrix.sub_mulVec,Matrix.one_mulVec,sub_sub_cancel]
    exact Matrix.mulVec_mulVec ..
  simpa [design,lift,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,A] using congrFun hfit h

/-- The actual projected-weight times observed-residual score, prior to the
common scalar standardisation. The response includes arbitrary group effects. -/
theorem observed (x f : D → ℝ) (load : G → L → ℝ) (b : Bool ⊕ L → ℝ)
    (u : G × D → ℝ) (g : G) :
    let A := design x load
    (∑ h, (residualMatrix A *ᵥ (fun p ↦ f p.2)) (g,h) *
      (residualMatrix A *ᵥ (A *ᵥ b+u)) (g,h)) = ∑ h, contrast x f h*u (g,h) := by
  dsimp only; rw [repeated]
  exact ProfileScores.observed_score _ x _ (affine x load) (orthogonal x f).1 (orthogonal x f).2 g b u

/-- Centering the profile covariate annihilates every group intercept
simultaneously, in both complete crossings and nestings. -/
theorem centered (x : D → ℝ) (hx : ∑ h, x h = 0) (load : G → L → ℝ) :
    (Matrix.of (fun (p : G × D) (l : L) ↦ load p.1 l)).transpose *ᵥ
      (fun p ↦ x p.2) = 0 := by
  ext l
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,← mul_sum,hx]

theorem working_covariance (x : D → ℝ) (hx : ∑ h, x h = 0) (load : G → L → ℝ)
    (V : Matrix L L ℝ) (v : ℝ) :
    let Z : Matrix (G × D) L ℝ := fun p l ↦ load p.1 l
    (v • (1 : Matrix (G × D) (G × D) ℝ)+Z*V*Z.transpose) *ᵥ (fun p ↦ x p.2) =
      v • (fun p : G × D ↦ x p.2) :=
  ProfileFit.intercept_covariance _ V v _ (centered x hx load)

end P0.RepeatedLayout
