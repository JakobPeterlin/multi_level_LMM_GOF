import Paper0.BalancedUnitMoments
import Paper0.CorrectedPartition
import Paper0.ObservationUnits

/-! The fixed-grid leverage calculation with independent, possibly
non-Gaussian observation errors. This uses deterministic projected
weights and only a common variance and a uniform fourth-moment bound. -/
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace P0.IndependentLeverage
open ResidualProcesses NonGaussianCLT CorrectedKernel BlockKernelEnergy
variable {I J U Ω : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype U] [DecidableEq U] [MeasurableSpace Ω]

theorem covariance (P : Measure Ω) [IsProbabilityMeasure P] (e : J → Ω → ℝ)
    (me : ∀ i, Measurable (e i)) (ind : iIndepFun e P) (int : ∀ i, Integrable (fun z ↦ e i z^4) P)
    (mean : ∀ i, ∫ z,e i z ∂P=0) (v M : ℝ) (hM : 0≤M) (var : ∀ i, ∫ z,e i z^2 ∂P=v)
    (m4 : ∀ i, ∫ z,e i z^4 ∂P≤M) (unit : I → U) (c d : I → ℝ) (B : Matrix I J ℝ) (b : ℝ)
    (bound : ∀ u, ∑ i ∈ univ.filter (fun i ↦ unit i=u), (d i)^2 ≤ b) :
    let H := B.transpose * productBlock unit c d * B
    (∫ z, ((∑ u, contribution unit c (B *ᵥ (fun i ↦ e i z)) u*
      contribution unit d (B *ᵥ (fun i ↦ e i z)) u)-v*H.trace)^2 ∂P)
      ≤ 4*(M+v^2)*‖B*B.transpose‖^2*(b*∑ i, (c i)^2) := by
  intro H
  simp_rw [quadratic unit c d B]
  have eq z : (fun i ↦ e i z) ⬝ᵥ (H *ᵥ (fun i ↦ e i z)) = ∑ i, ∑ j, e i z*H i j*e j z := by
    simp only [mulVec,dotProduct,mul_sum,mul_assoc]
  change (∫ z, ((fun i ↦ e i z) ⬝ᵥ (H *ᵥ (fun i ↦ e i z))-v*H.trace)^2 ∂P)≤_
  simp_rw [eq]
  apply (energy_quad_variance_bound_general v M me ind int mean var m4 H).trans
  have pre := congruence B.transpose (productBlock unit c d)
  simp only [Matrix.transpose_transpose] at pre
  have h := pre.trans (mul_le_mul_of_nonneg_left (blocks unit c d b bound) (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0≤4*(M+v^2))).trans_eq (by ring)

theorem fourth (P : Measure Ω) [IsProbabilityMeasure P] (e : I → Ω → ℝ)
    (me : ∀ i, Measurable (e i)) (ind : iIndepFun e P) (int : ∀ i, Integrable (fun z ↦ e i z^4) P)
    (mean : ∀ i, ∫ z,e i z ∂P=0) (v C : ℝ) (var : ∀ i, ∫ z,e i z^2 ∂P=v)
    (m4 : ∀ i, ∫ z,e i z^4 ∂P≤C) (M : Matrix U I ℝ) (w : I → ℝ) :
    let c := M *ᵥ w
    let score := fun z ↦ c ⬝ᵥ (BlockLeverage.adjust M *ᵥ (M *ᵥ (fun i ↦ e i z)))
    (∫ z, (score z)^4 ∂P)≤(8*C+10*v^2)*(c ⬝ᵥ c)^2 := by
  intro c score
  let a := M.transpose *ᵥ (BlockLeverage.adjust M *ᵥ c)
  have eq z : score z=∑ i, a i*e i z := by
    dsimp only [score,a]
    rw [dotProduct_mulVec,← mulVec_transpose,BlockLeverage.symmetric,dotProduct_mulVec,← mulVec_transpose]
    rfl
  have norm : (∑ i, (a i)^2)=c ⬝ᵥ c := by
    simpa only [dotProduct,← sq] using BlockLeverage.covariance_identity M w w
  simp_rw [eq]
  simpa only [norm] using (BalancedUnitMoments.fourth P e me ind int mean v C var m4 a).2
/-- For one observation per unit, any positive lower bound on the nonzero
residual leverages bounds the covariance operator after correction. -/
theorem singletons (R : Matrix I I ℝ) (sym : R.transpose=R) (idem : R*R=R)
    (δ : ℝ) (hp : 0<δ) (leverage : ∀ i, R i i=0 ∨ δ≤R i i) :
    let A := Matrix.diagonal (fun i ↦ (Real.sqrt (R i i))⁻¹)
    ‖A*R*A‖ ≤ δ⁻¹ := by
  intro A
  have rp := Matrix.l2_opNorm_conjTranspose_mul_self R
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial,sym,idem] at rp
  have contract : ‖R‖≤1 := by nlinarith [norm_nonneg R]
  have sqpos := Real.sqrt_pos.mpr hp
  have normA : ‖A‖≤(Real.sqrt δ)⁻¹ := by
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr sqpos.le)).mpr
    intro i
    rcases leverage i with z | z
    · simp [z,sqpos.le]
    · rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact inv_anti₀ sqpos (Real.sqrt_le_sqrt z)
  calc ‖A*R*A‖ ≤ ‖A*R‖*‖A‖ := norm_mul_le _ _
       _ ≤ (‖A‖*‖R‖)*‖A‖ := by gcongr; exact norm_mul_le _ _
       _ ≤ ((Real.sqrt δ)⁻¹*1)*(Real.sqrt δ)⁻¹ := by gcongr
       _ = _ := by rw [mul_one,← mul_inv,Real.mul_self_sqrt hp.le]
end P0.IndependentLeverage
