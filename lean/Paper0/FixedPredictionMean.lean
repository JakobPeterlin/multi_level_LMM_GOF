import Paper0.ProfileDesign
import Paper0.ProjectedScore

/-! The fixed-prediction mean path with finite first moments. A covariance
error outside the fitted span can change the covariance of the path even
when this mean is identically zero. We condition on the design, so the
ordering, the projection and the weights here are deterministic. -/
open MeasureTheory ProbabilityTheory Finset Matrix
namespace P0.FixedPredictionMean
open ResidualProcesses GeneralProjection
variable {I D Ω : Type*} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [MeasurableSpace Ω]

theorem mean (P : Measure Ω) (G : Matrix I D ℝ) (y : Ω → I → ℝ)
    (integrable : ∀ i, Integrable (fun z ↦ y z i) P) (w : I → ℝ) (a : ℝ) :
    (∫ z, a*(w ⬝ᵥ (residualMatrix G *ᵥ y z)) ∂P)=
      a*(w ⬝ᵥ (residualMatrix G *ᵥ (fun i ↦ ∫ z, y z i ∂P))) := by
  simp_rw [dotProduct_mulVec]
  simp only [dotProduct,integral_const_mul]
  congr 1
  rw [integral_finsetSum _ (fun i _ ↦ (integrable i).const_mul _)]
  simp only [integral_const_mul]

theorem zero_of_in_span (P : Measure Ω) (G : Matrix I D ℝ) (y : Ω → I → ℝ)
    (integrable : ∀ i, Integrable (fun z ↦ y z i) P) (b : D → ℝ)
    (fitted : (fun i ↦ ∫ z, y z i ∂P)=G *ᵥ b) (w : I → ℝ) (a : ℝ) :
    (∫ z, a*(w ⬝ᵥ (residualMatrix G *ᵥ y z)) ∂P)=0 := by
  rw [mean P G y integrable w a,fitted,mulVec_mulVec,residual_matrix_annihilates,zero_mulVec,dotProduct_zero,mul_zero]

/-- For centred observations, covariance propagation at arbitrary pairs
of fixed thresholds uses the actual second-moment matrix. -/
theorem kernel (P : Measure Ω) [IsProbabilityMeasure P] (G : Matrix I D ℝ) (e : Ω → I → ℝ)
    (h2 : ∀ i, MemLp (fun z ↦ e z i) 2 P) (V : Matrix I I ℝ)
    (cov : ∀ i j, (∫ z,e z i*e z j ∂P)=V i j) (w v : I → ℝ) (a : ℝ) :
    let R := residualMatrix G
    (∫ z,(a*(w ⬝ᵥ (R *ᵥ e z)))*(a*(v ⬝ᵥ (R *ᵥ e z))) ∂P)=a^2*(w ⬝ᵥ ((R*V*R) *ᵥ v)) := by
  intro R
  let C : Matrix Bool I ℝ := fun b ↦ if b then R *ᵥ w else R *ᵥ v
  have swap (f y : I → ℝ) : f ⬝ᵥ (R *ᵥ y) = (R *ᵥ f) ⬝ᵥ y := by
    rw [dotProduct_mulVec,← mulVec_transpose,residual_matrix_symmetric]
  have e0 z : (a*(w ⬝ᵥ (R *ᵥ e z)))*(a*(v ⬝ᵥ (R *ᵥ e z))) =
      a^2*((C *ᵥ e z) true*(C *ᵥ e z) false) := by
    rw [swap w,swap v]
    change a*_*(a*_) = a^2*((R *ᵥ w) ⬝ᵥ e z*((R *ᵥ v) ⬝ᵥ e z)); ring
  simp_rw [e0]; rw [integral_const_mul,ProfileDesign.cross_moment C e h2 true false]
  simp only [C,ite_true,Bool.false_eq_true,ite_false,cov]
  rw [← mulVec_mulVec,← mulVec_mulVec,swap]
  congr 1
  rw [sum_comm]
  change (∑ i, ∑ j, (R *ᵥ w) i*V i j*(R *ᵥ v) j) = ∑ i, (R *ᵥ w) i*(∑ j, V i j*(R *ᵥ v) j)
  simp only [mul_sum,mul_assoc]
end P0.FixedPredictionMean
