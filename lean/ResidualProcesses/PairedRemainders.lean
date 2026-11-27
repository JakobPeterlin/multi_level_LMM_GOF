import ResidualProcesses.PairedMatrixLimit
import ResidualProcesses.PairedCovarianceMatrices
import ResidualProcesses.StochasticBounds

/-! Conditions (E3) and (E4) of the paper for the paired example, stated
for the original matrix plug-in remainders (eq. plugin-remainders) on the
original sample space. For the process O = O_1 the residual transformations
are B = B-hat = Q, the full residual projection. The remainders are built
from the actual GLS fit, the fitted and true BLUP orderings and the
constrained ML/REML covariance fit; no remainder bound is assumed. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace PairedRemainders

open BoundedProcesses PairedMatrices PairedMatrixLimit

/-- The fitted GLS coefficient, computed at the fitted ML/REML covariance. -/
noncomputable def fittedGLS {Ω : Type*} (useREML : Bool) (M D : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : Fin 2 → ℝ :=
  gls n (ExampleLimits.fittedVariances useREML M D n ω).1
    (ExampleLimits.fittedVariances useREML M D n ω).2 (observations M D n ω)

/-- The fitted BLUP ordering vector u-hat (fitted covariance and fitted
fixed effects). -/
noncomputable def fittedOrdering {Ω : Type*} (useREML : Bool) (M D : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : Row n → ℝ :=
  ordering n (ExampleLimits.fittedVariances useREML M D n ω).1
    (ExampleLimits.fittedVariances useREML M D n ω).2 (observations M D n ω)
    (fittedGLS useREML M D n ω 0) (fittedGLS useREML M D n ω 1)

/-- The true BLUP ordering vector u (true covariance and fixed effects). -/
noncomputable def trueOrdering {Ω : Type*} (M D : ℕ → Ω → ℝ) (a β : ℝ) (v w : ℝ≥0)
    (n : ℕ) (ω : Ω) : Row n → ℝ :=
  ordering n v w (observations M D n ω) a β

/-- The projected GLS residual Q(r - X d) = Q(y - X beta-hat). -/
noncomputable def fittedResidual {Ω : Type*} (useREML : Bool) (M D : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : Row n → ℝ :=
  projection n *ᵥ (observations M D n ω-design n *ᵥ fittedGLS useREML M D n ω)

/-- The paper's e-bar = sigma⁻¹ B (r - X d) with B = Q and sigma = √(2w). -/
noncomputable def ebar {Ω : Type*} (useREML : Bool) (M D : ℕ → Ω → ℝ) (w : ℝ≥0)
    (n : ℕ) (ω : Ω) : Row n → ℝ :=
  (√(2*(w:ℝ)))⁻¹ • fittedResidual useREML M D n ω

/-- The paper's ordering remainder R_ord (eq. plugin-remainders) for the
process O = O_1 of the paired example, with B = Q:
R_ord(t) = N^{-1/2} {a_t(u-hat) - a_t(u)}ᵀ e-bar, where N = 2n is the
number of observations (n pairs), a_t(u) is the vector of indicators
1{u_i ≤ t}, u-hat is the fitted and u the true BLUP ordering. -/
noncomputable def ordRemainder {Ω : Type*} (useREML : Bool) (M D : ℕ → Ω → ℝ)
    (a β : ℝ) (v w : ℝ≥0) (n : ℕ) (ω : Ω) : BoundedPath ℝ :=
  indicatorSumPath (fittedOrdering useREML M D n ω) (ebar useREML M D w n ω) (√(2*n:ℝ))⁻¹-
    indicatorSumPath (trueOrdering M D a β v w n ω) (ebar useREML M D w n ω) (√(2*n:ℝ))⁻¹

set_option linter.unusedVariables false in
/-- The paper's scale/covariance remainder R_cov (eq. plugin-remainders)
for the process O = O_1 of the paired example, with B = B-hat = Q:
R_cov(t) = N^{-1/2} a_t(u-hat)ᵀ {sigma-hat⁻¹ Q - sigma⁻¹ Q}(r - X d), N = 2n,
with sigma = √(2w) and sigma-hat = √(2 w-hat) from the ML/REML fit.
The arguments a, β, v are kept so that both remainders share one signature. -/
noncomputable def covRemainder {Ω : Type*} (useREML : Bool) (M D : ℕ → Ω → ℝ)
    (a β : ℝ) (v w : ℝ≥0) (n : ℕ) (ω : Ω) : BoundedPath ℝ :=
  indicatorSumPath (fittedOrdering useREML M D n ω)
    (((√(2*(ExampleLimits.fittedVariances useREML M D n ω).2))⁻¹-(√(2*(w:ℝ)))⁻¹) •
      fittedResidual useREML M D n ω) (√(2*n:ℝ))⁻¹

/-- A weighted indicator sum over the paired rows, when the ordering is
a common coordinate shifted by plus and minus a constant and the weights
are antisymmetric within pairs. -/
theorem indicator_pair_sum {n : ℕ} (u r : Row n → ℝ) (c t b : ℝ) (C d : Fin n → ℝ)
    (hu0 : ∀ j, u (0,j) = C j+b) (hu1 : ∀ j, u (1,j) = C j-b)
    (hr0 : ∀ j, r (0,j) = d j) (hr1 : ∀ j, r (1,j) = -d j) :
    indicatorSumPath u r c t = c*∑ j, d j*Paired.h b t (C j) := by
  change c*∑ i, threshold (u i) t*r i = _
  rw [Fintype.sum_prod_type,Fin.sum_univ_two,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [hu0,hu1,hr0,hr1]
  unfold Paired.h
  ring

theorem sample_mean_shift {Ω : Type*} (D η : ℕ → Ω → ℝ) (β τ : ℝ) (n : ℕ) (hn : n ≠ 0)
    (ω : Ω) (hDη : ∀ i, D i ω = β+τ*η i ω) :
    Probability.sampleMean D n ω = β+τ*Probability.sampleMean η n ω := by
  have h : Probability.sampleMean D n ω =
      Probability.sampleMean (fun i x ↦ β+τ*η i x) n ω := by
    simp only [Probability.sampleMean,hDη]
  rw [h,PairedScale.sample_mean_affine η β τ n hn ω]

/-- On the regular-fit event the matrix remainders are exactly the
scalar paired processes: R_ord is the fitted-minus-true ordering
difference of the sample-centered marked sums, and R_cov is the scale
error times the fitted marked sum. The marks are η with D = β+√w η. -/
theorem remainder_identities {Ω : Type*} (useREML : Bool) (M D η : ℕ → Ω → ℝ)
    (a β : ℝ) (v w : ℝ≥0) (hv : (v:ℝ) ≠ 0) (hw : 0 < (w:ℝ)) (n : ℕ) (hn : n ≠ 0) (ω : Ω)
    (hfv : (ExampleLimits.fittedVariances useREML M D n ω).1 ≠ 0)
    (hfw : 0 < (ExampleLimits.fittedVariances useREML M D n ω).2)
    (hDη : ∀ i, D i ω = β+√(w:ℝ)*η i ω) (t : ℝ) :
    ordRemainder useREML M D a β v w n ω t =
      PairedOrdering.fittedPair useREML M D η n (ω,ω) t-
        PairedOrdering.affineCenteredPair M η a β (1-(w:ℝ)/(v:ℝ)) n (ω,ω) t ∧
    covRemainder useREML M D a β v w n ω t =
      (PairedScale.scaleRatio useREML M D √(w:ℝ) n (ω,ω)-1)*
        PairedOrdering.fittedPair useREML M D η n (ω,ω) t := by
  simp only [ordRemainder,covRemainder,lp.coeFn_sub,Pi.sub_apply]
  set fit := ExampleLimits.fittedVariances useREML M D n ω with hfit
  set y := observations M D n ω with hy
  set Mb := Probability.sampleMean M n ω with hMb
  set Db := Probability.sampleMean D n ω with hDb
  have hτ : 0 < √(w:ℝ) := Real.sqrt_pos.mpr hw
  have hp (j : Fin n) : (y (0,j)+y (1,j))/2 = M j.val ω := by simp [hy,observations]
  have hd (j : Fin n) : (y (0,j)-y (1,j))/2 = D j.val ω := by simp [hy,observations]
  have hgls : fittedGLS useREML M D n ω = ![Mb,Db] :=
    PairedCovarianceMatrices.observation_gls_eq M D n hn ω _ _ hfv hfw.ne'
  have hres0 (j : Fin n) : fittedResidual useREML M D n ω (0,j) = D j.val ω-Db := by
    rw [fittedResidual,hgls,(projected_residual n _ Mb Db j).1,← hy,hd]
  have hres1 (j : Fin n) : fittedResidual useREML M D n ω (1,j) = -(D j.val ω-Db) := by
    rw [fittedResidual,hgls,(projected_residual n _ Mb Db j).2,← hy,hd]
  have hfo0 (j : Fin n) : fittedOrdering useREML M D n ω (0,j) =
      (Mb+(1-fit.2/fit.1)*(M j.val ω-Mb))+Db := by
    rw [fittedOrdering,hgls,← hfit,← hy,ordering_apply n _ _ hfv hfw.ne',hp]
    simp
  have hfo1 (j : Fin n) : fittedOrdering useREML M D n ω (1,j) =
      (Mb+(1-fit.2/fit.1)*(M j.val ω-Mb))-Db := by
    rw [fittedOrdering,hgls,← hfit,← hy,ordering_apply n _ _ hfv hfw.ne',hp]
    simp
  have hto0 (j : Fin n) : trueOrdering M D a β v w n ω (0,j) =
      (a+(1-(w:ℝ)/(v:ℝ))*(M j.val ω-a))+β := by
    rw [trueOrdering,← hy,ordering_apply n _ _ hv hw.ne',hp]
    simp
  have hto1 (j : Fin n) : trueOrdering M D a β v w n ω (1,j) =
      (a+(1-(w:ℝ)/(v:ℝ))*(M j.val ω-a))-β := by
    rw [trueOrdering,← hy,ordering_apply n _ _ hv hw.ne',hp]
    simp
  have hηb : Db = β+√(w:ℝ)*Probability.sampleMean η n ω := sample_mean_shift D η β _ n hn ω hDη
  have hnorm : (√(2*n:ℝ))⁻¹*(√(2*(w:ℝ)))⁻¹*√(w:ℝ) = (√(n:ℝ))⁻¹/2 := by
    have h := paired_normalization n (w:ℝ)
    rw [div_eq_mul_inv] at h
    rw [h]
    field_simp
  have hsum (C : ℕ → ℝ) (b : ℝ) :
      (√(2*n:ℝ))⁻¹*∑ j : Fin n, (√(2*(w:ℝ)))⁻¹*(D j.val ω-Db)*Paired.h b t (C j.val) =
        (√(n:ℝ))⁻¹/2*∑ j ∈ range n, (η j ω-Probability.sampleMean η n ω)*Paired.h b t (C j) := by
    rw [Finset.sum_range (fun j ↦ (η j ω-Probability.sampleMean η n ω)*Paired.h b t (C j)),
      mul_sum,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [hDη,hηb]
    linear_combination ((η j ω-Probability.sampleMean η n ω)*Paired.h b t (C j))*hnorm
  have hFP : PairedOrdering.fittedPair useREML M D η n (ω,ω) t =
      (√(n:ℝ))⁻¹/2*∑ j ∈ range n, (η j ω-Probability.sampleMean η n ω)*
        Paired.h Db t (Mb+(1-fit.2/fit.1)*(M j ω-Mb)) := rfl
  have hAP : PairedOrdering.affineCenteredPair M η a β (1-(w:ℝ)/(v:ℝ)) n (ω,ω) t =
      (√(n:ℝ))⁻¹/2*∑ j ∈ range n, (η j ω-Probability.sampleMean η n ω)*
        Paired.h β t (a+(1-(w:ℝ)/(v:ℝ))*(M j ω-a)) := rfl
  have hSR : PairedScale.scaleRatio useREML M D √(w:ℝ) n (ω,ω) = √(w:ℝ)/√fit.2 := rfl
  have hfsum := indicator_pair_sum (fittedOrdering useREML M D n ω) (ebar useREML M D w n ω)
    (√(2*n:ℝ))⁻¹ t Db (fun j ↦ Mb+(1-fit.2/fit.1)*(M j.val ω-Mb))
    (fun j ↦ (√(2*(w:ℝ)))⁻¹*(D j.val ω-Db)) hfo0 hfo1
    (fun j ↦ by simp [ebar,hres0]) (fun j ↦ by simp only [ebar,Pi.smul_apply,smul_eq_mul,hres1]; ring)
  have htsum := indicator_pair_sum (trueOrdering M D a β v w n ω) (ebar useREML M D w n ω)
    (√(2*n:ℝ))⁻¹ t β (fun j ↦ a+(1-(w:ℝ)/(v:ℝ))*(M j.val ω-a))
    (fun j ↦ (√(2*(w:ℝ)))⁻¹*(D j.val ω-Db)) hto0 hto1
    (fun j ↦ by simp [ebar,hres0]) (fun j ↦ by simp only [ebar,Pi.smul_apply,smul_eq_mul,hres1]; ring)
  have hcsum := indicator_pair_sum (fittedOrdering useREML M D n ω)
    (((√(2*fit.2))⁻¹-(√(2*(w:ℝ)))⁻¹) • fittedResidual useREML M D n ω)
    (√(2*n:ℝ))⁻¹ t Db (fun j ↦ Mb+(1-fit.2/fit.1)*(M j.val ω-Mb))
    (fun j ↦ ((√(2*fit.2))⁻¹-(√(2*(w:ℝ)))⁻¹)*(D j.val ω-Db)) hfo0 hfo1
    (fun j ↦ by simp [hres0]) (fun j ↦ by simp only [Pi.smul_apply,smul_eq_mul,hres1]; ring)
  have hscale : (√(2*fit.2))⁻¹-(√(2*(w:ℝ)))⁻¹ =
      (√(w:ℝ)/√fit.2-1)*(√(2*(w:ℝ)))⁻¹ := by
    have hf : 0 < √fit.2 := Real.sqrt_pos.mpr hfw
    rw [Real.sqrt_mul (by norm_num) fit.2,Real.sqrt_mul (by norm_num) (w:ℝ)]
    field_simp
  refine ⟨?_,?_⟩
  · rw [hfsum,htsum,hsum (fun j ↦ Mb+(1-fit.2/fit.1)*(M j ω-Mb)) Db,
      hsum (fun j ↦ a+(1-(w:ℝ)/(v:ℝ))*(M j ω-a)) β,hFP,hAP]
  · rw [hcsum,hSR,hFP,← hsum (fun j ↦ Mb+(1-fit.2/fit.1)*(M j ω-Mb)) Db,hscale,
      mul_sum,mul_sum,mul_sum]
    apply sum_congr rfl
    intro j _
    ring

/-- The sup norm of a bounded path exceeds a level exactly when some
coordinate does; the supremum need not be attained. -/
theorem path_norm_gt_iff (f : BoundedPath ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ε < ‖f‖ ↔ ∃ t, ε < |f t| := by
  have h := path_dist_gt_iff f 0 hε
  simpa only [dist_zero_right,lp.coeFn_zero,Pi.zero_apply,sub_zero] using h

/-- Outer-probability smallness of possibly nonmeasurable random paths,
transported through a measurable sampling map. Off an exceptional event
of vanishing probability, the paths are represented by a process on the
sampling space whose supremum exceedances have vanishing outer measure.
Only the monotonicity of the outer measure and the pushforward bound
P(φ⁻¹ A) ≤ (P.map φ) A for arbitrary sets A are used. -/
theorem small_of_regular_representation {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (μ : Measure E) (φ : Ω → E) (hφ : HasLaw φ μ P)
    (R : ℕ → Ω → BoundedPath ℝ) (F : ℕ → E → ℝ → ℝ) (bad : ℕ → Set Ω)
    (hbad : Tendsto (fun n ↦ P (bad n)) atTop (𝓝 0))
    (hrep : ∀ n ω, ω ∉ bad n → ∀ t, R n ω t = F n (φ ω) t)
    (hF : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ μ {p | ∃ t, ε < |F n p t|}) atTop (𝓝 0)) :
    StochasticBounds.Small (fun _ ↦ P) R := by
  intro ε hε
  have ht := hbad.add (hF ε hε)
  rw [add_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le)
  intro n
  calc
    P {ω | ε < ‖R n ω‖} ≤ P (bad n ∪ φ ⁻¹' {p | ∃ t, ε < |F n p t|}) := by
      apply measure_mono
      intro ω hω
      by_cases hb : ω ∈ bad n
      · exact Or.inl hb
      · right
        obtain ⟨t,ht⟩ := (path_norm_gt_iff (R n ω) hε.le).1 hω
        exact ⟨t,by rwa [hrep n ω hb t] at ht⟩
    _ ≤ P (bad n)+P (φ ⁻¹' {p | ∃ t, ε < |F n p t|}) := measure_union_le _ _
    _ ≤ P (bad n)+μ {p | ∃ t, ε < |F n p t|} := by
      gcongr
      rw [← hφ.map_eq]
      exact Measure.le_map_apply hφ.aemeasurable _

/-- The fitted paired process depends only on the realized values of
the samples, not on the sampling space carrying them. -/
theorem fitted_pair_congr {E Ω E' Ω' : Type*} (useREML : Bool)
    (M : ℕ → E → ℝ) (D η : ℕ → Ω → ℝ) (M' : ℕ → E' → ℝ) (D' η' : ℕ → Ω' → ℝ)
    (p : E × Ω) (q : E' × Ω') (hM : ∀ i, M i p.1 = M' i q.1)
    (hD : ∀ i, D i p.2 = D' i q.2) (hη : ∀ i, η i p.2 = η' i q.2) (n : ℕ) (t : ℝ) :
    PairedOrdering.fittedPair useREML M D η n p t =
      PairedOrdering.fittedPair useREML M' D' η' n q t := by
  simp only [PairedOrdering.fittedPair,PairedOrdering.affineCenteredPair,
    PairedOrdering.shrinkage,ExampleLimits.fittedVariances,Probability.mlVariance,
    Probability.remlVariance,Probability.sampleMean,hM,hD,hη]

theorem scale_ratio_congr {E Ω E' Ω' : Type*} (useREML : Bool)
    (M : ℕ → E → ℝ) (D : ℕ → Ω → ℝ) (M' : ℕ → E' → ℝ) (D' : ℕ → Ω' → ℝ)
    (p : E × Ω) (q : E' × Ω') (hM : ∀ i, M i p.1 = M' i q.1)
    (hD : ∀ i, D i p.2 = D' i q.2) (τ : ℝ) (n : ℕ) :
    PairedScale.scaleRatio useREML M D τ n p = PairedScale.scaleRatio useREML M' D' τ n q := by
  simp only [PairedScale.scaleRatio,ExampleLimits.fittedVariances,Probability.mlVariance,
    Probability.remlVariance,Probability.sampleMean,hM,hD]

/-- (E3) and (E4) for the original matrix remainders, on any sampling
space carrying two independent iid Gaussian samples of pair averages and
pair differences. The canonical product-space representation is
constructed from their laws; the exceptional fit event is controlled by
the consistency of the actual constrained ML/REML estimates. -/
theorem independent_samples_remainders
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M D : ℕ → Ω → ℝ) (hM : ∀ i, Measurable (M i)) (hD : ∀ i, Measurable (D i))
    (hiM : iIndepFun M P) (hiD : iIndepFun D P)
    (hMD : IndepFun (fun ω i ↦ M i ω) (fun ω i ↦ D i ω) P)
    (a β : ℝ) (v w : ℝ≥0) (hw : 0 < w) (hgap : w < v)
    (hMLaw : ∀ i, HasLaw (M i) (gaussianReal a v) P)
    (hDLaw : ∀ i, HasLaw (D i) (gaussianReal β w) P) (useREML : Bool) :
    StochasticBounds.Small (fun _ ↦ P) (fun n ω ↦ ordRemainder useREML M D a β v w n ω) ∧
    StochasticBounds.Small (fun _ ↦ P) (fun n ω ↦ covRemainder useREML M D a β v w n ω) := by
  let σ := √(w:ℝ)
  have hwR : 0 < (w:ℝ) := hw
  have hvR : (v:ℝ) ≠ 0 := (NNReal.coe_pos.mpr (hw.trans hgap)).ne'
  have hσ : 0 < σ := Real.sqrt_pos.mpr hw
  have hσsq : σ^2 = (w:ℝ) := Real.sq_sqrt w.coe_nonneg
  have hgapR : σ^2 < (v:ℝ) := by rw [hσsq]; exact_mod_cast hgap
  let η : ℕ → Ω → ℝ := fun i ω ↦ (D i ω-β)/σ
  have hmη (i : ℕ) : Measurable (η i) := ((hD i).sub_const β).div_const σ
  have hηLaw (i : ℕ) : HasLaw (η i) (gaussianReal 0 1) P :=
    PairedOriginalLimit.standardized_normal_law (D i) β w hw (hDLaw i)
  have hiη : iIndepFun η P := hiD.comp (fun _ x ↦ (x-β)/σ) (fun _ ↦ by fun_prop)
  have hMη : IndepFun (fun ω i ↦ M i ω) (fun ω i ↦ η i ω) P :=
    hMD.comp measurable_id
      (show Measurable (fun x : ℕ → ℝ ↦ fun i ↦ (x i-β)/σ) by fun_prop)
  let ν : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal a v)
  let ρ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  let eval : ℕ → (ℕ → ℝ) → ℝ := fun i x ↦ x i
  have hmeval (i : ℕ) : Measurable (eval i) := measurable_pi_apply i
  have hν (i : ℕ) : HasLaw (eval i) (gaussianReal a v) ν :=
    ⟨(measurable_pi_apply i).aemeasurable,Measure.infinitePi_map_eval _ i⟩
  have hρ (i : ℕ) : HasLaw (eval i) (gaussianReal 0 1) ρ :=
    ⟨(measurable_pi_apply i).aemeasurable,Measure.infinitePi_map_eval _ i⟩
  have hiν : iIndepFun eval ν := iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hiρ : iIndepFun eval ρ := iIndepFun_infinitePi (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  let φ : Ω → (ℕ → ℝ) × (ℕ → ℝ) := fun ω ↦ (fun i ↦ M i ω,fun i ↦ η i ω)
  have hφ : HasLaw φ (ν.prod ρ) P := hMη.hasLaw_prod
    (hiM.hasLaw_infinitePi hMLaw (Measurable.of_eval hM).aemeasurable)
    (hiη.hasLaw_infinitePi hηLaw (Measurable.of_eval hmη).aemeasurable)
  have hVM : Var[M 0;P] = (v:ℝ) := by rw [(hMLaw 0).variance_eq]; simp
  have hVD : Var[D 0;P] = (w:ℝ) := by rw [(hDLaw 0).variance_eq]; simp
  have hbad := PairedMatrixLimit.bad_fit_probability_vanishes M D hM hD
    (hMLaw 0).hasGaussianLaw (hDLaw 0).hasGaussianLaw
    (fun _ _ hij ↦ hiM.indepFun hij) (fun _ _ hij ↦ hiD.indepFun hij)
    (fun i ↦ (hMLaw i).identDistrib (hMLaw 0)) (fun i ↦ (hDLaw i).identDistrib (hDLaw 0))
    (by rw [hVD]; exact hw) (by rw [hVM,hVD]; exact_mod_cast hgap) useREML
  have hDrec (i : ℕ) (ω : Ω) : D i ω = β+σ*η i ω := by
    dsimp only [η]
    field_simp
    ring
  let Dp : ℕ → (ℕ → ℝ) → ℝ := fun i x ↦ β+σ*eval i x
  have hrep (n : ℕ) (ω : Ω) (hω : ω ∉ {ω | n = 0 ∨
      (ExampleLimits.fittedVariances useREML M D n ω).1 ≤ 0 ∨
      (ExampleLimits.fittedVariances useREML M D n ω).2 ≤ 0}) (t : ℝ) :
      ordRemainder useREML M D a β v w n ω t =
        PairedOrdering.fittedPair useREML eval Dp eval n (φ ω) t-
          PairedOrdering.affineCenteredPair eval eval a β (1-σ^2/(v:ℝ)) n (φ ω) t ∧
      covRemainder useREML M D a β v w n ω t =
        (PairedScale.scaleRatio useREML eval Dp σ n (φ ω)-1)*
          PairedOrdering.fittedPair useREML eval Dp eval n (φ ω) t := by
    simp only [Set.mem_ofPred_eq,not_or,not_le] at hω
    obtain ⟨hn,hfv,hfw⟩ := hω
    have hid := remainder_identities useREML M D η a β v w hvR hwR n hn ω hfv.ne' hfw
      (fun i ↦ hDrec i ω) t
    have hFP : PairedOrdering.fittedPair useREML eval Dp eval n (φ ω) t =
        PairedOrdering.fittedPair useREML M D η n (ω,ω) t :=
      fitted_pair_congr useREML eval Dp eval M D η (φ ω) (ω,ω) (fun _ ↦ rfl)
        (fun i ↦ (hDrec i ω).symm) (fun _ ↦ rfl) n t
    have hSR : PairedScale.scaleRatio useREML eval Dp σ n (φ ω) =
        PairedScale.scaleRatio useREML M D σ n (ω,ω) :=
      scale_ratio_congr useREML eval Dp M D (φ ω) (ω,ω) (fun _ ↦ rfl)
        (fun i ↦ (hDrec i ω).symm) σ n
    have hAP : PairedOrdering.affineCenteredPair eval eval a β (1-σ^2/(v:ℝ)) n (φ ω) t =
        PairedOrdering.affineCenteredPair M η a β (1-(w:ℝ)/(v:ℝ)) n (ω,ω) t := by
      rw [hσsq]
      rfl
    rw [hFP,hSR,hAP]
    exact hid
  constructor
  · apply small_of_regular_representation P (ν.prod ρ) φ hφ _
      (fun n p t ↦ PairedOrdering.fittedPair useREML eval Dp eval n p t-
          PairedOrdering.affineCenteredPair eval eval a β (1-σ^2/(v:ℝ)) n p t) _ hbad
      (fun n ω hω t ↦ (hrep n ω hω t).1)
    intro ε hε
    exact PairedOrdering.normal_sample_fitted_pair_replacement ν ρ eval eval hmeval hmeval
      (fun _ _ hij ↦ hiν.indepFun hij) (fun i ↦ (hν i).identDistrib (hν 0)) hiρ hρ
      a β σ v hσ hgapR (hν 0) useREML hε
  · apply small_of_regular_representation P (ν.prod ρ) φ hφ _
      (fun n p t ↦ (PairedScale.scaleRatio useREML eval Dp σ n p-1)*
          PairedOrdering.fittedPair useREML eval Dp eval n p t) _ hbad
      (fun n ω hω t ↦ (hrep n ω hω t).2)
    intro ε hε
    exact PairedScale.vanishing_scalar_times_bounded_path (fun _ ↦ ν.prod ρ)
      (fun n p ↦ PairedScale.scaleRatio useREML eval Dp σ n p-1)
      (PairedOrdering.fittedPair useREML eval Dp eval)
      (fun _ hδ ↦ PairedScale.normal_sample_scale_in_probability ν ρ eval eval hmeval hmeval
        (fun _ _ hij ↦ hiν.indepFun hij) (fun i ↦ (hν i).identDistrib (hν 0)) hiρ hρ
        a β σ v hσ hgapR (hν 0) useREML hδ)
      (fun _ hγ ↦ PairedScale.normal_sample_fitted_pair_bounded ν ρ eval eval hmeval hmeval
        (fun _ _ hij ↦ hiν.indepFun hij) (fun i ↦ (hν i).identDistrib (hν 0)) hiρ hρ
        a β σ v hσ hgapR (hν 0) useREML hγ) hε

/-- (E3) and (E4) jointly, from the independent primitive array of
random intercepts and errors of the paired example. -/
theorem original_array_remainders
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ × Fin 3 → Ω → ℝ) (hX : ∀ p, Measurable (X p)) (hi : iIndepFun X P)
    (b e : ℝ≥0) (hb : 0 < b) (he : 0 < e)
    (hB : ∀ j, HasLaw (X (j,0)) (gaussianReal 0 b) P)
    (hplus : ∀ j, HasLaw (X (j,1)) (gaussianReal 0 e) P)
    (hminus : ∀ j, HasLaw (X (j,2)) (gaussianReal 0 e) P)
    (a β : ℝ) (useREML : Bool) :
    let v : ℝ≥0 := b+e/2
    let w : ℝ≥0 := e/2
    let M := fun j ω ↦ PairedSampling.pairMean a (fun i ↦ X (j,i) ω)
    let D := fun j ω ↦ PairedSampling.pairDifference β (fun i ↦ X (j,i) ω)
    StochasticBounds.Small (fun _ ↦ P) (fun n ω ↦ ordRemainder useREML M D a β v w n ω) ∧
    StochasticBounds.Small (fun _ ↦ P) (fun n ω ↦ covRemainder useREML M D a β v w n ω) := by
  obtain ⟨hML,hDL,hiM,hiD,hMD⟩ :=
    PairedSampling.original_array_sampling_laws X hX hi b e hB hplus hminus a β
  have hm (j : ℕ) : Measurable (fun ω ↦ PairedSampling.pairMean a (fun i ↦ X (j,i) ω)) := by
    unfold PairedSampling.pairMean
    fun_prop
  have hd (j : ℕ) : Measurable (fun ω ↦ PairedSampling.pairDifference β (fun i ↦ X (j,i) ω)) := by
    unfold PairedSampling.pairDifference
    fun_prop
  exact independent_samples_remainders _ _ hm hd hiM hiD hMD a β (b+e/2) (e/2)
    (by positivity) (lt_add_of_pos_left _ hb) hML hDL useREML

/-- Condition (E3) of the paper for the paired example: the original
matrix ordering remainder satisfies sup_t |R_ord(t)| → 0 in outer
probability, under constrained ML or REML, from the primitive sampling
model alone (v = b+e/2, w = e/2). -/
theorem original_array_E3
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ × Fin 3 → Ω → ℝ) (hX : ∀ p, Measurable (X p)) (hi : iIndepFun X P)
    (b e : ℝ≥0) (hb : 0 < b) (he : 0 < e)
    (hB : ∀ j, HasLaw (X (j,0)) (gaussianReal 0 b) P)
    (hplus : ∀ j, HasLaw (X (j,1)) (gaussianReal 0 e) P)
    (hminus : ∀ j, HasLaw (X (j,2)) (gaussianReal 0 e) P)
    (a β : ℝ) (useREML : Bool) :
    let v : ℝ≥0 := b+e/2
    let w : ℝ≥0 := e/2
    let M := fun j ω ↦ PairedSampling.pairMean a (fun i ↦ X (j,i) ω)
    let D := fun j ω ↦ PairedSampling.pairDifference β (fun i ↦ X (j,i) ω)
    StochasticBounds.Small (fun _ ↦ P) (fun n ω ↦ ordRemainder useREML M D a β v w n ω) :=
  (original_array_remainders X hX hi b e hb he hB hplus hminus a β useREML).1

/-- Condition (E4) of the paper for the paired example: the original
matrix scale/covariance remainder satisfies sup_t |R_cov(t)| → 0 in
outer probability, under constrained ML or REML, from the primitive
sampling model alone (v = b+e/2, w = e/2). -/
theorem original_array_E4
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ × Fin 3 → Ω → ℝ) (hX : ∀ p, Measurable (X p)) (hi : iIndepFun X P)
    (b e : ℝ≥0) (hb : 0 < b) (he : 0 < e)
    (hB : ∀ j, HasLaw (X (j,0)) (gaussianReal 0 b) P)
    (hplus : ∀ j, HasLaw (X (j,1)) (gaussianReal 0 e) P)
    (hminus : ∀ j, HasLaw (X (j,2)) (gaussianReal 0 e) P)
    (a β : ℝ) (useREML : Bool) :
    let v : ℝ≥0 := b+e/2
    let w : ℝ≥0 := e/2
    let M := fun j ω ↦ PairedSampling.pairMean a (fun i ↦ X (j,i) ω)
    let D := fun j ω ↦ PairedSampling.pairDifference β (fun i ↦ X (j,i) ω)
    StochasticBounds.Small (fun _ ↦ P) (fun n ω ↦ covRemainder useREML M D a β v w n ω) :=
  (original_array_remainders X hX hi b e hb he hB hplus hminus a β useREML).2

end PairedRemainders
end ResidualProcesses
