import ResidualProcesses.PairedBootstrapMatrices
import ResidualProcesses.GaussianMatrixLaws

/-! Exact equivalence between the covariance-square-root bootstrap in
the paper and the explicit pair-coordinate Gaussian construction. -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset
open scoped NNReal ENNReal BigOperators Real MatrixOrder

namespace ResidualProcesses
namespace PairedBootstrapLaws

open PairedMatrices PairedMatrixLimit PairedBootstrapMatrices BoundedProcesses PairedFiniteLimits

theorem indicator_sum_continuous {ι : Type*} [Fintype ι] (u : ι → ℝ) (c : ℝ) :
    Continuous (fun r : ι → ℝ ↦ indicatorSumPath u r c) := by
  have hrepr (r : ι → ℝ) : indicatorSumPath u r c =
      ∑ i, r i • indicatorSumPath (fun _ : Unit ↦ u i) (fun _ ↦ 1) c := by
    ext t
    simp only [lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    change c*∑ i, threshold (u i) t*r i = ∑ i, r i*(c*∑ _ : Unit, threshold (u i) t*1)
    simp only [Fintype.sum_unique,mul_one,mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  simp_rw [hrepr]
  exact continuous_finsetSum _ (fun i _ ↦ (continuous_apply i).smul continuous_const)

noncomputable def relativeCovariance (m : ℕ) (v w : ℝ) : Matrix (Row m) (Row m) ℝ :=
  1+(2*w)⁻¹ • randomCovariance m v w

noncomputable def rootFactor (m : ℕ) (v w : ℝ) : Matrix (Row m) (Row m) ℝ :=
  √(2*w) • CFC.sqrt (relativeCovariance m v w)

theorem relative_covariance_eq (m : ℕ) (v w : ℝ) (hw : w ≠ 0) :
    relativeCovariance m v w = (2*w)⁻¹ • PairedMatrices.covariance m v w := by
  rw [relativeCovariance,covariance_decomposition,smul_add,smul_smul,
    inv_mul_cancel₀ (mul_ne_zero (by norm_num) hw),one_smul]

theorem covariance_posSemidef (m : ℕ) (v w : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    (PairedMatrices.covariance m v w).PosSemidef := by
  rw [← factor_gram m v w hv hw]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (covarianceFactor m v w)

theorem root_factor_gram (m : ℕ) (v w : ℝ) (hv : 0 ≤ v) (hw : 0 < w) :
    rootFactor m v w*(rootFactor m v w).transpose = PairedMatrices.covariance m v w := by
  have hS := covariance_posSemidef m v w hv hw.le
  have hV : (relativeCovariance m v w).PosSemidef := by
    rw [relative_covariance_eq m v w hw.ne']
    exact hS.smul (by positivity : (0:ℝ) ≤ (2*w)⁻¹)
  rw [rootFactor,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    Real.mul_self_sqrt (by positivity : 0 ≤ 2*w),GaussianMatrixLaws.sqrt_gram _ hV,
    relative_covariance_eq m v w hw.ne',smul_smul,
    mul_inv_cancel₀ (mul_ne_zero (by norm_num) hw.ne'),one_smul]

noncomputable def secondaryFromNoise (m : ℕ) (v w : ℝ) (y r : Row m → ℝ) : BoundedPath ℝ :=
  let b := gls m v w y
  let y' := design m *ᵥ b+r
  indicatorSumPath (ordering m v w y (b 0) (b 1))
    (projection m *ᵥ (y'-design m *ᵥ gls m v w y')) ((√(2*m:ℝ))⁻¹/√(2*w))

theorem secondary_from_noise_continuous (m : ℕ) (v w : ℝ) (y : Row m → ℝ) :
    Continuous (secondaryFromNoise m v w y) := by
  unfold secondaryFromNoise
  apply (indicator_sum_continuous _ _).comp
  unfold gls
  fun_prop

noncomputable def rootSecondary (m : ℕ) (v w : ℝ) (y z : Row m → ℝ) : BoundedPath ℝ :=
  secondaryFromNoise m v w y (rootFactor m v w *ᵥ z)

/-- Conditional on the original sample, the paper's symmetric-square-root
pseudo-outcome and the pair-coordinate pseudo-outcome induce exactly the
same law on the full supremum-norm path space after GLS re-estimation. -/
theorem root_secondary_law
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace (BoundedPath ℝ)] [BorelSpace (BoundedPath ℝ)]
    (m : ℕ) (v w : ℝ) (hv : 0 ≤ v) (hw : 0 < w) (y : Row m → ℝ)
    (ξ : Row m → Ω → ℝ) (hmξ : ∀ i, Measurable (ξ i)) (hiξ : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P) :
    IdentDistrib (fun ω ↦ rootSecondary m v w y (fun i ↦ ξ i ω))
      (fun ω ↦ secondaryPath m v w y (fun i ↦ ξ i ω)) P P := by
  have hGram : rootFactor m v w*(rootFactor m v w).transpose =
      covarianceFactor m v w*(covarianceFactor m v w).transpose := by
    rw [root_factor_gram m v w hv hw,factor_gram m v w hv hw.le]
  exact (GaussianMatrixLaws.gram_identDistrib _ _ ξ ξ hmξ hmξ hiξ hiξ hξ hξ hGram).comp
    (secondary_from_noise_continuous m v w y).measurable

noncomputable def fittedRootSecondary {E Ω : Type*} (useREML : Bool)
    (M D : ℕ → E → ℝ) (ξ : Fin 2 × ℕ → Ω → ℝ) (n : ℕ) (e : E) (ω : Ω) : BoundedPath ℝ :=
  let fit := ExampleLimits.fittedVariances useREML M D n e
  rootSecondary n fit.1 fit.2 (observations M D n e) (fun i ↦ ξ (i.1,i.2.val) ω)

theorem fitted_root_scalar_law
    {E Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace (BoundedPath ℝ)] [BorelSpace (BoundedPath ℝ)]
    (useREML : Bool) (M D : ℕ → E → ℝ)
    (ξ : Fin 2 × ℕ → Ω → ℝ) (hmξ : ∀ i, Measurable (ξ i)) (hiξ : iIndepFun ξ P)
    (hξ : ∀ i, HasLaw (ξ i) (gaussianReal 0 1) P)
    (n : ℕ) (hn : n ≠ 0) (e : E)
    (hv : 0 < (ExampleLimits.fittedVariances useREML M D n e).1)
    (hw : 0 < (ExampleLimits.fittedVariances useREML M D n e).2) :
    IdentDistrib (fittedRootSecondary useREML M D ξ n e)
      (PairedBootstrap.fittedProcess useREML M D (fun j ↦ ξ (1,j)) n e) P P := by
  have hinj : Function.Injective (fun i : Row n ↦ (i.1,i.2.val)) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Fin.ext h.2)
  have hh := root_secondary_law n _ _ hv.le hw (observations M D n e)
    (fun i ↦ ξ (i.1,i.2.val)) (fun i ↦ hmξ _) (hiξ.precomp hinj) (fun i ↦ hξ _)
  have heq : fittedSecondary useREML M D ξ n e =
      PairedBootstrap.fittedProcess useREML M D (fun j ↦ ξ (1,j)) n e := by
    funext ω
    exact fitted_secondary_eq_scalar useREML M D ξ n hn e hv.ne' hw ω
  change IdentDistrib (fittedRootSecondary useREML M D ξ n e)
    (fittedSecondary useREML M D ξ n e) P P at hh
  rwa [heq] at hh

/-- The full matrix secondary statistic in the paper, with its symmetric
covariance square root and GLS re-estimation, has the constructed conditional
functional limit under the primitive sampling assumptions and actual ML/REML.
No eventual nonsingularity or estimator consistency is assumed. -/
theorem original_array_matrix_conditional_functional_limit
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    [MeasurableSpace (BoundedPath ℝ)] [BorelSpace (BoundedPath ℝ)]
    {ν : Measure E} {P : Measure Ω} [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (X : ℕ × Fin 3 → E → ℝ) (hX : ∀ p, Measurable (X p)) (hi : iIndepFun X ν)
    (b e : ℝ≥0) (hb : 0 < b) (he : 0 < e)
    (hB : ∀ j, HasLaw (X (j,0)) (gaussianReal 0 b) ν)
    (hplus : ∀ j, HasLaw (X (j,1)) (gaussianReal 0 e) ν)
    (hminus : ∀ j, HasLaw (X (j,2)) (gaussianReal 0 e) ν)
    (a β : ℝ) (hβ : 0 ≤ β) (useREML : Bool)
    (ξ : Fin 2 × ℕ → Ω → ℝ) (hmξ : ∀ j, Measurable (ξ j)) (hiξ : iIndepFun ξ P)
    (hξ : ∀ j, HasLaw (ξ j) (gaussianReal 0 1) P) :
    let v : ℝ≥0 := b+e/2
    let w : ℝ≥0 := e/2
    let vC : ℝ≥0 := NNReal.mk ((1-(w:ℝ)/(v:ℝ))^2) (sq_nonneg _)*v
    let M := fun j ω ↦ PairedSampling.pairMean a (fun i ↦ X (j,i) ω)
    let D := fun j ω ↦ PairedSampling.pairDifference β (fun i ↦ X (j,i) ω)
    ∃ (P' : Measure (ℕ → ℝ)) (Z : (ℕ → ℝ) → BoundedPath ℝ),
      ∃ hP' : IsProbabilityMeasure P', letI := hP'
      Measurable Z ∧ IsTightMeasureSet {P'.map Z} ∧
      (∀ t, (∫ ω, Z ω t ∂P') = 0) ∧
      (∀ s t, cov[fun ω ↦ Z ω s,fun ω ↦ Z ω t;P'] =
        Paired.oracleKernel (cdf (gaussianReal a vC)) β s t-
          indicatorMean a vC β s*indicatorMean a vC β t/4) ∧
      (∀ (d : ℕ) (t : Fin d → ℝ) (c : Fin d → ℝ),
        HasGaussianLaw (fun ω ↦ ∑ i, c i*Z ω (t i)) P') ∧
      (∀ᵐ x ∂ν, ∀ f : BoundedContinuousFunction (BoundedPath ℝ) ℝ,
        Tendsto (fun n ↦ ∫ ω, f (fittedRootSecondary useREML M D ξ n x ω) ∂P)
          atTop (𝓝 (∫ ω, f (Z ω) ∂P'))) := by
  intro v w vC M D
  have hi1 : iIndepFun (fun j ↦ ξ (1,j)) P :=
    hiξ.precomp (fun _ _ h ↦ (Prod.mk.inj h).2)
  obtain ⟨P',Z,hP',hmZ,htight,hmean,hcov,hgauss,hlimit⟩ :=
    PairedBootstrap.original_array_conditional_functional_limit X hX hi b e hb he hB hplus hminus
      a β hβ useREML (fun j ↦ ξ (1,j)) (fun j ↦ hmξ _) hi1 (fun j ↦ hξ _)
  let := hP'
  refine ⟨P',Z,hP',hmZ,htight,hmean,hcov,hgauss,?_⟩
  obtain ⟨hML,hDL,hiM,hiD,_⟩ :=
    PairedSampling.original_array_sampling_laws X hX hi b e hB hplus hminus a β
  have hVM : Var[M 0;ν] = (v:ℝ) := by rw [(hML 0).variance_eq]; simp [v]
  have hVD : Var[D 0;ν] = (w:ℝ) := by rw [(hDL 0).variance_eq]; simp [w]
  have hw : (0:ℝ) < w := by dsimp [w]; positivity
  have hv : (w:ℝ) < v := by dsimp [v,w]; linarith [show (0:ℝ) < b from hb]
  have hc := ExampleLimits.fittedVariances_consistency M D
    (hML 0).hasGaussianLaw (hDL 0).hasGaussianLaw
    (fun _ _ hij ↦ hiM.indepFun hij) (fun _ _ hij ↦ hiD.indepFun hij)
    (fun j ↦ (hML j).identDistrib (hML 0)) (fun j ↦ (hDL j).identDistrib (hDL 0))
    (by rw [hVD]; exact hw) (by rw [hVM,hVD]; exact hv) useREML
  simp only [hVM,hVD] at hc
  filter_upwards [hc,hlimit] with x hfit hx
  have hposv := (tendsto_order.1 hfit.fst_nhds).1 0 (hw.trans hv)
  have hposw := (tendsto_order.1 hfit.snd_nhds).1 0 hw
  intro f
  apply (hx f).congr'
  filter_upwards [hposv,hposw,eventually_ge_atTop 1] with n hvn hwn hn
  exact ((fitted_root_scalar_law useREML M D ξ hmξ hiξ hξ n (by omega) x hvn hwn).comp
    f.continuous.measurable).integral_eq.symm

end PairedBootstrapLaws
end ResidualProcesses
