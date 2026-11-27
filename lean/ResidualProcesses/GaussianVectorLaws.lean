import ResidualProcesses.JointVectorCLT

/-! Exact equality of finite Gaussian vector laws from their moments.
This is used for conditional Gaussian samples as well as limiting laws. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset WithLp
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace GaussianVectorLaws

theorem identDistrib_of_scalar_projections
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (X : Ω → ι → ℝ) (Y : Ω' → ι → ℝ)
    (hX : Measurable X) (hY : Measurable Y)
    (hscalar : ∀ a : ι → ℝ, IdentDistrib (fun ω ↦ ∑ i, a i*X ω i)
      (fun ω ↦ ∑ i, a i*Y ω i) P P') : IdentDistrib X Y P P' := by
  have hc : TendstoInDistribution
      (fun (_ : ℕ) ω ↦ (toLp 2 (X ω) : EuclideanSpace ℝ ι)) atTop
      (fun ω ↦ (toLp 2 (Y ω) : EuclideanSpace ℝ ι)) (fun _ ↦ P) P' := by
    apply TendstoInDistribution.of_inner
      ((WithLp.measurable_toLp 2 _).comp hY).aemeasurable
      (fun _ ↦ ((WithLp.measurable_toLp 2 _).comp hX).aemeasurable)
    intro a
    have hd := hscalar (fun i ↦ a i)
    have hh := tendstoInDistribution_of_identDistrib (l := (atTop : Filter ℕ))
      (μ := fun _ ↦ P) (μ' := P')
      (X := fun _ ω ↦ ∑ i, a i*X ω i) 0
      (fun _ ↦ IdentDistrib.refl hd.aemeasurable_fst) hd
    simpa only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,
      star_trivial,Function.comp_apply] using hh
  have hh : TendstoInDistribution (fun _ : ℕ ↦ X) atTop Y (fun _ ↦ P) P' :=
    hc.continuous_comp (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ))
  exact ⟨hX.aemeasurable,hY.aemeasurable,
    tendstoInDistribution_unique _ (tendstoInDistribution_const hX.aemeasurable) hh⟩

/-- Centered jointly Gaussian finite vectors with the same covariance
have the same law, including degenerate covariance matrices. -/
theorem centered_gaussian_identDistrib
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (X : Ω → ι → ℝ) (Y : Ω' → ι → ℝ)
    (hX : Measurable X) (hY : Measurable Y)
    (hXG : ∀ a : ι → ℝ, HasGaussianLaw (fun ω ↦ ∑ i, a i*X ω i) P)
    (hYG : ∀ a : ι → ℝ, HasGaussianLaw (fun ω ↦ ∑ i, a i*Y ω i) P')
    (hXm : ∀ i, (∫ ω, X ω i ∂P) = 0) (hYm : ∀ i, (∫ ω, Y ω i ∂P') = 0)
    (hcov : ∀ i j, cov[fun ω ↦ X ω i,fun ω ↦ X ω j;P] =
      cov[fun ω ↦ Y ω i,fun ω ↦ Y ω j;P']) : IdentDistrib X Y P P' := by
  classical
  have hXLp (i : ι) : MemLp (fun ω ↦ X ω i) 2 P := by
    simpa using (hXG (fun j ↦ if j = i then 1 else 0)).memLp_two
  have hYLp (i : ι) : MemLp (fun ω ↦ Y ω i) 2 P' := by
    simpa using (hYG (fun j ↦ if j = i then 1 else 0)).memLp_two
  apply identDistrib_of_scalar_projections X Y hX hY
  intro a
  have hmX : (∫ ω, ∑ i, a i*X ω i ∂P) = 0 := by
    rw [integral_finsetSum _ (fun i _ ↦ ((hXLp i).integrable (by norm_num)).const_mul (a i))]
    simp only [integral_const_mul,hXm,mul_zero,sum_const_zero]
  have hmY : (∫ ω, ∑ i, a i*Y ω i ∂P') = 0 := by
    rw [integral_finsetSum _ (fun i _ ↦ ((hYLp i).integrable (by norm_num)).const_mul (a i))]
    simp only [integral_const_mul,hYm,mul_zero,sum_const_zero]
  have hv : Var[fun ω ↦ ∑ i, a i*X ω i;P] = Var[fun ω ↦ ∑ i, a i*Y ω i;P'] := by
    rw [variance_fun_sum (fun i ↦ (hXLp i).const_mul (a i)),
      variance_fun_sum (fun i ↦ (hYLp i).const_mul (a i))]
    simp only [covariance_const_mul_left,covariance_const_mul_right,hcov]
  refine ⟨(hXG a).aemeasurable,(hYG a).aemeasurable,?_⟩
  rw [(hXG a).map_eq_gaussianReal,(hYG a).map_eq_gaussianReal,hmX,hmY,hv]

end GaussianVectorLaws
end ResidualProcesses
