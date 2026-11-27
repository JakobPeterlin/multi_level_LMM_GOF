import Paper0.GaussianQuadraticVariance
import Paper0.CorrectedKernel

/-! Conditional moment bounds for the covariance and the largest unit score.
The matrix B consists of the rows of the residual projection after applying
the correction for each unit. The bounds use its Euclidean operator norm. -/
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace P0.CorrectedScoreBounds
open ResidualProcesses MLREMLGeneralMatrix RandomLMMKernels GaussianSubspaces
  ProjectedLikelihood PredictionMatrices TildeCalibration GaussianBlockMoments SphericalLeverage
  CorrectedKernel BlockKernelEnergy
variable {N k : ℕ} {I U : Type*} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]

theorem variance_bound (H : Matrix (Fin N) (Fin N) ℝ) :
    Var[fun z ↦ z ⬝ᵥ (H *ᵥ z);standardNormalLaw (Fin N)] ≤ 2*energy H := by
  rw [GaussianQuadraticVariance.exact_variance]
  have aux : (∑ i, ∑ j, ((H i j)^2+H i j*H j i)) ≤
      ∑ i, ∑ j, ((H i j)^2+((H i j)^2+(H j i)^2)/2) := by
    gcongr with i j
    nlinarith [sq_nonneg (H i j-H j i)]
  apply aux.trans_eq
  simp_rw [add_div,Finset.sum_add_distrib,← Finset.sum_div]
  have e : (∑ i, ∑ j, H j i^2)=energy H := sum_comm
  rw [e]; unfold energy; ring

variable (W : Matrix (Fin N) (Fin k) ℝ) (hr : 0 < noiseDimension W (noFixed N))
    (unit : I → U) (A : Matrix I (Fin N) ℝ)
local notation "R" => noiseProjection W (noFixed N)
local notation "G" => standardNormalLaw (Fin N)

noncomputable def kernel (c d : I → ℝ) (z : Fin N → ℝ) :=
  ∑ u, contribution unit c (A *ᵥ z) u*contribution unit d (A *ᵥ z) u

include hr in
theorem covariance_variance (c d : I → ℝ) (b : ℝ)
    (hb : ∀ u, ∑ i ∈ univ.filter (fun i ↦ unit i=u), (d i)^2 ≤ b) :
    let B := A*R
    Var[fun z ↦ kernel unit A c d (marks W z);G] ≤
      2*‖B*B.transpose‖^2*(b*∑ i, (c i)^2) := by
  let B := A*R
  let H := B.transpose * productBlock unit c d * B
  have eq (z : Fin N → ℝ) : kernel unit A c d (R *ᵥ z) = z ⬝ᵥ (H *ᵥ z) := by
    unfold kernel; simp only [mulVec_mulVec]; exact quadratic unit c d B z
  have hom (a : ℝ) (z : Fin N → ℝ) : kernel unit A c d (a • z)=a^2*kernel unit A c d z := by
    unfold kernel; rw [quadratic,quadratic,mulVec_smul,smul_dotProduct,dotProduct_smul]; change a*(a*_)=_; ring
  have cont : Continuous (kernel unit A c d) := by unfold kernel contribution mulVec dotProduct; fun_prop
  have lp : MemLp (fun z ↦ kernel unit A c d (R *ᵥ z)) 2 G := by
    simp_rw [eq]; exact GaussianQuadraticVariance.memLp H
  have h := variance_transfer W hr _ cont hom lp
  simp_rw [eq] at h
  have op := congruence B.transpose (productBlock unit c d)
  simp only [Matrix.transpose_transpose] at op
  have energyBound := op.trans (mul_le_mul_of_nonneg_left (blocks unit c d b hb) (sq_nonneg _))
  exact (h.trans (variance_bound H)).trans
    ((mul_le_mul_of_nonneg_left energyBound (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))

def mask (unit : I → U) (c : I → ℝ) (u : U) (i : I) := if unit i=u then c i else 0

theorem mask_energy (c : I → ℝ) (u : U) :
    (∑ i, (mask unit c u i)^2)=∑ i ∈ univ.filter (fun i ↦ unit i=u), (c i)^2 := by
  simp [mask,sum_filter,ite_pow]

theorem mask_dot (c y : I → ℝ) (u : U) : mask unit c u ⬝ᵥ y = contribution unit c y u := by
  simp only [mask,dotProduct,contribution,sum_filter,ite_mul,zero_mul]

include hr in
theorem score_fourth (c : I → ℝ) (u : U) :
    let B := A*R
    (∫ z, (contribution unit c (A *ᵥ marks W z) u)^4 ∂G) ≤
      3*‖B*B.transpose‖^2*(∑ i ∈ univ.filter (fun i ↦ unit i=u), (c i)^2)^2 := by
  let B := A*R
  let v := mask unit c u
  let a := B.transpose *ᵥ v
  let f (z : Fin N → ℝ) := (v ⬝ᵥ (A *ᵥ z))^4
  have h := fourth_transfer W hr f (by unfold f dotProduct mulVec; fun_prop)
    (fun z ↦ by unfold f; positivity) (fun t z ↦ by dsimp only [f]; rw [mulVec_smul,dotProduct_smul]; exact mul_pow ..)
  have eq z : f (R *ᵥ z)=(a ⬝ᵥ z)^4 := by dsimp only [f,a,B]; rw [mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
  simp_rw [eq] at h
  rw [linear_fourth] at h
  have e : ‖B.transpose‖^2=‖B*B.transpose‖ := by
    simpa only [sq,Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_transpose] using
      (Matrix.l2_opNorm_conjTranspose_mul_self B.transpose).symm
  have bound := sum_sq_mulVec_le B.transpose v
  rw [e,mask_energy] at bound
  have aa : a ⬝ᵥ a = ∑ i, (a i)^2 := by simp only [dotProduct,sq]
  rw [aa] at h
  simp_rw [← mask_dot]
  apply h.trans
  have b := sq_le_sq₀ (sum_nonneg (s:=univ) (fun i _ ↦ sq_nonneg (a i)))
    (mul_nonneg (norm_nonneg (B*B.transpose)) (sum_nonneg (s:=univ.filter (fun i ↦ unit i=u)) (fun i _ ↦ sq_nonneg (c i))))
  exact (mul_le_mul_of_nonneg_left (b.mpr bound) (by norm_num : (0:ℝ)≤3)).trans_eq (by ring)

include hr in
theorem total_fourth (c : I → ℝ) (b : ℝ)
    (hb : ∀ u, ∑ i ∈ univ.filter (fun i ↦ unit i=u), (c i)^2 ≤ b) :
    let B := A*R
    (∑ u, ∫ z, (contribution unit c (A *ᵥ marks W z) u)^4 ∂G) ≤
      3*‖B*B.transpose‖^2*(b*∑ i, (c i)^2) := by
  dsimp only
  let s (u : U) := ∑ i ∈ univ.filter (fun i ↦ unit i=u), (c i)^2
  have total : (∑ u,s u) = ∑ i, (c i)^2 := by
    simp only [s,sum_filter]; rw [sum_comm]; simp
  calc _ ≤ ∑ u, 3*‖(A*R)*(A*R).transpose‖^2*(s u)^2 := sum_le_sum (fun u _ ↦ score_fourth W hr unit A c u)
       _ ≤ ∑ u, 3*‖(A*R)*(A*R).transpose‖^2*(b*s u) := by
         apply sum_le_sum; intro u _; gcongr
         rw [sq]; exact mul_le_mul_of_nonneg_right (hb u) (sum_nonneg (fun _ _ ↦ sq_nonneg _))
       _ = _ := by rw [← mul_sum,← mul_sum,total]
end P0.CorrectedScoreBounds
