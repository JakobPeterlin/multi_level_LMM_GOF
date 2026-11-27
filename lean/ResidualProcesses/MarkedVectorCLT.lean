import ResidualProcesses.MarkedCLT
import Mathlib.Probability.CramerWold
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Vector limits for iid Gaussian-marked bounded weights.
The covariance and Gaussian projection laws of a specified candidate
identify the limit; no finite-dimensional convergence is assumed. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset WithLp
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace MarkedVectorCLT

/-- Expand the second moment of a finite weighted sum. All exchanges of
sum and integral are justified by the component L2 assumptions. -/
theorem integral_sq_sum {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (X : ι → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 P) (a : ι → ℝ) :
    (∫ ω, (∑ i, a i*X i ω)^2 ∂P) =
      ∑ i, ∑ j, a i*a j*(∫ ω, X i ω*X j ω ∂P) := by
  have hp (ω : Ω) : (∑ i, a i*X i ω)^2 =
      ∑ i, ∑ j, a i*a j*(X i ω*X j ω) := by
    simp only [pow_two,sum_mul,mul_sum]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    ring
  simp_rw [hp]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro i hi
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · intro j hj
      exact ((hX i).integrable_mul (hX j)).const_mul _
  · intro i hi
    exact integrable_finsetSum _ (fun j _ ↦ ((hX i).integrable_mul (hX j)).const_mul _)

/-- Bounded measurable vector weights of iid orderings, multiplied by
independent standard normals, converge jointly to any centered Gaussian
candidate with the corresponding second-moment matrix. -/
theorem bounded_weight_vector_clt
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (C η : ℕ → Ω → ℝ) (g : ι → ℝ → ℝ) (K : ι → ℝ)
    (hC : ∀ n, Measurable (C n)) (hη : ∀ n, Measurable (η n))
    (hg : ∀ i, Measurable (g i)) (hgK : ∀ i x, |g i x| ≤ K i)
    (hi : iIndepFun (fun n ω ↦ (C n ω,η n ω)) P)
    (hd : ∀ n, IdentDistrib (fun ω ↦ (C n ω,η n ω))
      (fun ω ↦ (C 0 ω,η 0 ω)) P P)
    (hCη : IndepFun (C 0) (η 0) P)
    (hηLaw : HasLaw (η 0) (gaussianReal 0 1) P)
    (Y : Ω' → ι → ℝ) (hY : ∀ i, Measurable (fun ω ↦ Y ω i))
    (hYG : ∀ a : ι → ℝ, HasGaussianLaw (fun ω ↦ ∑ i, a i*Y ω i) P')
    (hYmean : ∀ i, (∫ ω, Y ω i ∂P') = 0)
    (hYcov : ∀ i j, cov[fun ω ↦ Y ω i,fun ω ↦ Y ω j; P'] =
      ∫ ω, g i (C 0 ω)*g j (C 0 ω) ∂P) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) (i : ι) ↦
        (√n)⁻¹*∑ j ∈ range n, η j ω*g i (C j ω))
      atTop Y (fun _ ↦ P) P' := by
  classical
  have hYLp (i : ι) : MemLp (fun ω ↦ Y ω i) 2 P' := by
    have hh := (hYG (fun j ↦ if j = i then 1 else 0)).memLp_two
    simpa using hh
  have hgLp (i : ι) : MemLp (fun ω ↦ g i (C 0 ω)) 2 P := by
    apply MemLp.of_bound ((hg i).comp (hC 0)).aestronglyMeasurable (K i)
    exact Eventually.of_forall (fun ω ↦ by simpa only [Real.norm_eq_abs,Function.comp_apply] using hgK i (C 0 ω))
  have hscalar (a : ι → ℝ) : TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦ (√n)⁻¹*
        ∑ j ∈ range n, η j ω*(∑ i, a i*g i (C j ω)))
      atTop (fun ω ↦ ∑ i, a i*Y ω i) (fun _ ↦ P) P' := by
    let w : ℝ → ℝ := fun x ↦ ∑ i, a i*g i x
    have hw : Measurable w := Finset.measurable_sum _ (fun i _ ↦ (hg i).const_mul (a i))
    have hbound (x : ℝ) : |w x| ≤ ∑ i, |a i| *K i := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hgK i x) (abs_nonneg _)
    have hv := MarkedCLT.gaussian_mark_variance (C 0) (η 0) w (∑ i, |a i| *K i)
      (hC 0) (hη 0) hw hbound hCη hηLaw
    have hym : (∫ ω, ∑ i, a i*Y ω i ∂P') = 0 := by
      rw [integral_finsetSum _ (fun i _ ↦ (hYLp i).integrable (by norm_num) |>.const_mul (a i))]
      simp only [integral_const_mul,hYmean,mul_zero,sum_const_zero]
    have hyv : Var[fun ω ↦ ∑ i, a i*Y ω i; P'] =
        Var[fun ω ↦ η 0 ω*w (C 0 ω); P] := by
      rw [variance_fun_sum (fun i ↦ (hYLp i).const_mul (a i)),hv]
      simp only [covariance_const_mul_left,covariance_const_mul_right,hYcov]
      rw [show (fun ω ↦ (w (C 0 ω))^2) =
        (fun ω ↦ (∑ i, a i*g i (C 0 ω))^2) from rfl,integral_sq_sum P _ hgLp a]
      simp only [mul_assoc,mul_left_comm]
    have hyl : HasLaw (fun ω ↦ ∑ i, a i*Y ω i)
        (gaussianReal 0 (Var[fun ω ↦ η 0 ω*w (C 0 ω); P]).toNNReal) P' :=
      ⟨(hYG a).aemeasurable,by rw [(hYG a).map_eq_gaussianReal,hym,hyv]⟩
    exact MarkedCLT.bounded_weight_clt C η w (∑ i, |a i| *K i) hC hη hw hbound
      hi hd hCη (hηLaw.memLp (memLp_id_gaussianReal 2))
      (by rw [hηLaw.integral_eq]; simp) _ hyl
  have hv : TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦ (toLp 2 (fun i ↦
        (√n)⁻¹*∑ j ∈ range n, η j ω*g i (C j ω)) : EuclideanSpace ℝ ι))
      atTop (fun ω ↦ (toLp 2 (Y ω) : EuclideanSpace ℝ ι)) (fun _ ↦ P) P' := by
    apply TendstoInDistribution.of_inner
      ((WithLp.measurable_toLp 2 _).comp (Measurable.of_eval hY)).aemeasurable
      (fun n ↦ ((WithLp.measurable_toLp 2 _).comp (Measurable.of_eval (fun i ↦
        (Finset.measurable_sum _ (fun j _ ↦ (hη j).mul ((hg i).comp (hC j)))).const_mul _))).aemeasurable)
    intro a
    convert hscalar (fun i ↦ a i) using 1
    · funext n ω
      simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,
        star_trivial,Function.comp_apply,Pi.mul_apply]
      simp_rw [mul_sum,← mul_assoc]
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro i hi
      ring
    · funext ω
      simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,
        star_trivial,Function.comp_apply]
  exact hv.continuous_comp (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ))

end MarkedVectorCLT
end ResidualProcesses
