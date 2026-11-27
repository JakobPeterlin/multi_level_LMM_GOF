import Paper0.BlockLeverage
import Paper0.ReferenceMoments
import ResidualProcesses.RandomInterceptVerification

/-! The expected variance from single-observation unit multipliers and
the leverage correction, including a row of zero residual leverage. -/
open MeasureTheory ProbabilityTheory Matrix Finset
namespace P0.ObservationUnits
open ResidualProcesses GeneralProjection RandomInterceptVerification
variable {I D Ω : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [MeasurableSpace Ω]
variable (G : Matrix I D ℝ)
local notation "R" => residualMatrix G

theorem diagonal (i : I) : (∑ j, (R i j)^2)=R i i := by
  have e := congrFun (congrFun (residual_matrix_idempotent G) i) i
  have sym j : R j i=R i j := congrFun (congrFun (residual_matrix_symmetric G) i) j
  simpa only [Matrix.mul_apply,sym,← sq] using e

theorem leverage (i : I) : 0≤R i i ∧ R i i≤1 := by
  rw [← diagonal G i]
  constructor
  · exact sum_nonneg (fun _ _ ↦ sq_nonneg _)
  · have h := residual_sum_sq_le G (Pi.single i (1:ℝ))
    have e (j : I) : (R *ᵥ Pi.single i 1) j=R i j := by
      rw [Matrix.mulVec_single_one]; exact congrFun (congrFun (residual_matrix_symmetric G) i) j
    simpa only [e,Pi.single_apply,ite_pow,one_pow,zero_pow (by decide : 2≠0),sum_ite_eq',mem_univ,ite_true] using h

theorem expected (P : Measure Ω) [IsProbabilityMeasure P] (e : Ω → I → ℝ)
    (lp : ∀ i, MemLp (fun z ↦ e z i) 2 P) (iso : ∀ i j, (∫ z,e z i*e z j ∂P)=if i=j then 1 else 0)
    (c : I → ℝ) :
    (∫ z, ∑ i, (c i*(R *ᵥ e z) i)^2 ∂P) = ∑ i, (c i)^2*R i i := by
  have h i : (∫ z, ((R *ᵥ e z) i)^2 ∂P)=R i i :=
    (ReferenceMoments.isotropic_contrast e lp iso (R i)).trans (diagonal G i)
  have mem i : MemLp (fun z ↦ (R *ᵥ e z) i) 2 P := memLp_finsetSum univ (fun j _ ↦ (lp j).const_mul (R i j))
  simp only [mul_pow]; rw [integral_finsetSum _ (fun i _ ↦ (mem i).integrable_sq.const_mul _)]
  simp_rw [integral_const_mul,h]

theorem corrected (P : Measure Ω) [IsProbabilityMeasure P] (e : Ω → I → ℝ)
    (lp : ∀ i, MemLp (fun z ↦ e z i) 2 P) (iso : ∀ i j, (∫ z,e z i*e z j ∂P)=if i=j then 1 else 0)
    (w : I → ℝ) :
    (∫ z, ∑ i, (((R *ᵥ w) i/Real.sqrt (R i i))*(R *ᵥ e z) i)^2 ∂P)=∑ i, ((R *ᵥ w) i)^2 := by
  rw [expected G P e lp iso]
  apply sum_congr rfl; intro i _
  by_cases z : R i i=0
  · have s := (diagonal G i).trans z
    have row j : R i j=0 := sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun t _ ↦ sq_nonneg (R i t))).mp s j (mem_univ j))
    simp [z,mulVec,dotProduct,row]
  · rw [div_pow,Real.sq_sqrt (leverage G i).1,div_mul_cancel₀ _ z]
end P0.ObservationUnits
