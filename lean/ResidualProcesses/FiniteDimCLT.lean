import Mathlib.Probability.CramerWold
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A finite-dimensional iid CLT obtained from mathlib's scalar CLT and
Cramér--Wold theorem. It is used conceptually for the finitely many
thresholds in the paired indicator example. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped BigOperators Real

namespace ResidualProcesses
namespace FiniteDimCLT

/-- The multivariate iid CLT in a finite-dimensional real inner product
space. The target is specified by its genuine Gaussian scalar-projection
laws and the covariance of one summand, not by assuming convergence. -/
theorem centered_iid_clt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P']
    (X : ℕ → Ω → E) (Y : Ω' → E)
    (hX : ∀ n, AEMeasurable (X n) P) (hY : AEMeasurable Y P')
    (hi : iIndepFun X P)
    (hd : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hcenter : ∀ t : E, (∫ ω, inner ℝ (X 0 ω) t ∂P) = 0)
    (hLp : ∀ t : E, MemLp (fun ω ↦ inner ℝ (X 0 ω) t) 2 P)
    (hYlaw : ∀ t : E, HasLaw (fun ω ↦ inner ℝ (Y ω) t)
      (gaussianReal 0 (Var[fun ω ↦ inner ℝ (X 0 ω) t; P]).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) ↦ (√n)⁻¹ • ∑ k ∈ range n, X k ω)
      atTop Y (fun _ ↦ P) P' := by
  apply TendstoInDistribution.of_inner hY
    (fun n ↦ (Finset.aemeasurable_fun_sum _ fun k _ ↦ hX k).const_smul _)
  intro t
  let Z : ℕ → Ω → ℝ := fun n ω ↦ inner ℝ (X n ω) t
  have hscalar := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub
    (X := Z) (Y := fun ω ↦ inner ℝ (Y ω) t)
    (hYlaw t) (hLp t)
    (hi.comp (fun _ (x : E) ↦ inner ℝ x t) (fun _ ↦ by fun_prop))
    (fun n ↦ (hd n).comp (show Measurable (fun (x : E) ↦ inner ℝ x t) by fun_prop))
  have heq (n : ℕ) (ω : Ω) :
      inner ℝ ((√n)⁻¹ • ∑ k ∈ range n, X k ω) t =
        (√n)⁻¹ * (∑ k ∈ range n, inner ℝ (X k ω) t - n * 0) := by
    simp [real_inner_smul_left, sum_inner]
  have hmeanZ : (∫ ω, Z 0 ω ∂P) = 0 := hcenter t
  convert hscalar using 1
  · ext n ω
    simpa only [Pi.smul_apply, Finset.sum_apply, hmeanZ, mul_zero, sub_zero, Z]
      using heq n ω

end FiniteDimCLT
end ResidualProcesses
