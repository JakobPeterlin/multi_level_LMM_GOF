import ResidualProcesses.GeneralPenrose
import ResidualProcesses.FiniteGaussianLaws
import Paper0.ProfileDesign
import Paper0.ReferenceMoments
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! The block correction for a possibly singular principal submatrix of the
residual projection. Its action is determined on the projected contrasts. -/
open Matrix MeasureTheory Finset
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace P0.BlockLeverage
open ResidualProcesses GeneralPenrose
variable {U I : Type*} [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]

private theorem inverse_nonneg (Y : Matrix I U ℝ) : 0 ≤ gramInverse Y := by
  have hB := Matrix.posSemidef_conjTranspose_mul_self Y
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hB
  apply Matrix.PosSemidef.nonneg
  unfold gramInverse symmetricInverse
  rw [Unitary.conjStarAlgAut_apply]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  exact Matrix.posSemidef_diagonal_iff.mpr (fun i ↦ inv_nonneg.mpr (hB.eigenvalues_nonneg i))

noncomputable def adjust (M : Matrix U I ℝ) : Matrix U U ℝ :=
  CFC.sqrt (gramInverse M.transpose)

theorem formula (M : Matrix U I ℝ) :
    adjust M = CFC.sqrt (pseudoinverse (M*M.transpose)) := by
  simp only [adjust,gram_inverse_is_pseudoinverse,Matrix.transpose_transpose]

theorem symmetric (M : Matrix U I ℝ) : (adjust M).transpose = adjust M := by
  simpa only [adjust,Matrix.conjTranspose_eq_transpose_of_trivial] using
    ((CFC.sqrt_nonneg (gramInverse M.transpose)).posSemidef.isHermitian.eq)

theorem reproduces (M : Matrix U I ℝ) : adjust M*(M*M.transpose)*adjust M*M = M := by
  let B := M*M.transpose
  let K := gramInverse M.transpose
  have hc : Commute K B := by
    simpa only [K,B,Commute,SemiconjBy,Matrix.transpose_transpose] using
      (gram_inverse_equations M.transpose).2.2.symm
  have comm : adjust M*B=B*adjust M := (hc.cfcₙ_nnreal NNReal.sqrt).eq
  have sq : adjust M*adjust M=K := CFC.sqrt_mul_sqrt_self _ (inverse_nonneg M.transpose)
  have right : B*K*M=M := by
    have h := congrArg Matrix.transpose (gram_factor_identity M.transpose)
    simpa only [B,K,Matrix.transpose_mul,Matrix.transpose_transpose,gram_inverse_symmetric,
      Matrix.mul_assoc] using h
  change adjust M*B*adjust M*M=M
  rw [comm,Matrix.mul_assoc B,sq,right]

/-- The corrected block contribution has expected product equal to the target
dot product for every pair of projected contrasts on the block. -/
theorem covariance_identity (M : Matrix U I ℝ) (a b : I → ℝ) :
    let c := M *ᵥ a
    let d := M *ᵥ b
    (M.transpose *ᵥ ((adjust M) *ᵥ c)) ⬝ᵥ (M.transpose *ᵥ ((adjust M) *ᵥ d)) = c ⬝ᵥ d := by
  dsimp only
  rw [dotProduct_mulVec,vecMul_transpose,dotProduct_mulVec,← mulVec_transpose,symmetric]
  simp only [Matrix.mulVec_mulVec]
  have eq : adjust M*(M*(M.transpose*(adjust M*M))) = M := by
    simpa only [Matrix.mul_assoc] using reproduces M
  rw [eq]

/-- The actual block of rows of a residual projector has Gram matrix equal
to the principal block, also for a selection containing dependent rows. -/
theorem row_gram (R : Matrix I I ℝ) (sym : R.transpose=R) (idem : R*R=R) (index : U → I) :
    let M := R.submatrix index id
    M*M.transpose = R.submatrix index index := by
  ext i j
  change (∑ k, R (index i) k*R (index j) k)=R (index i) (index j)
  have h (k : I) : R (index j) k=R k (index j) := congrFun (congrFun sym k) (index j)
  simp_rw [h]
  exact congrFun (congrFun idem (index i)) (index j)

/-- The unknown noise law enters through its second moments only. This also
applies to the length-normalised Gaussian direction on its residual space
via the matching projected second moments. -/
theorem expected_block {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : Matrix U I ℝ) (a b : I → ℝ) (e : Ω → I → ℝ)
    (lp : ∀ i, MemLp (fun ω ↦ e ω i) 2 P)
    (iso : ∀ i j, (∫ ω, e ω i*e ω j ∂P)=if i=j then 1 else 0) :
    let score (w : I → ℝ) (ω : Ω) := (M *ᵥ w) ⬝ᵥ (adjust M *ᵥ (M *ᵥ e ω))
    (∫ ω, score a ω*score b ω ∂P) = (M *ᵥ a) ⬝ᵥ (M *ᵥ b) := by
  let row (w : I → ℝ) := M.transpose *ᵥ (adjust M *ᵥ (M *ᵥ w))
  let C : Matrix Bool I ℝ := fun i ↦ if i then row a else row b
  have h (w : I → ℝ) ω : (M *ᵥ w) ⬝ᵥ (adjust M *ᵥ (M *ᵥ e ω)) = row w ⬝ᵥ e ω := by
    rw [dotProduct_mulVec,← mulVec_transpose,symmetric,dotProduct_mulVec,← mulVec_transpose]
  dsimp only
  simp_rw [h]
  have eq := ProfileDesign.cross_moment C e lp true false
  simp only [C,Bool.false_eq_true,ite_false,ite_true,iso,mul_ite,ite_mul,
    mul_one,mul_zero,zero_mul,sum_ite_eq',mem_univ] at eq
  exact eq.trans (covariance_identity M a b)

end P0.BlockLeverage
