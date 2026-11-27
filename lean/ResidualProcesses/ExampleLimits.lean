import ResidualProcesses.GaussianCDF
import ResidualProcesses.Paired

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace ResidualProcesses
namespace ExampleLimits

/-- The ordering and kernel limits of the paired example, uniformly and almost surely,
from iid normal sampling. There is no kernel-convergence hypothesis. -/
theorem paired_oracle_uniform_limits {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (C : ℕ → Ω → ℝ)
    (hi : Pairwise (fun i j ↦ IndepFun (C i) (C j) μ))
    (hd : ∀ i, IdentDistrib (C i) (C 0) μ μ)
    (a β : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (hLaw : HasLaw (C 0) (gaussianReal a v) μ) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∀ t, |Paired.orderingCDF (EmpiricalCDF.ecdf C n ω) β t -
        Paired.orderingCDF (cdf (gaussianReal a v)) β t| < ε) ∧
      (∀ s t, |Paired.oracleKernel (EmpiricalCDF.ecdf C n ω) β s t -
        Paired.oracleKernel (cdf (gaussianReal a v)) β s t| < ε) := by
  filter_upwards [GaussianCDF.gaussian_uniform_empirical_cdf C hi hd a v hv hLaw] with ω hω
  intro ε hε
  filter_upwards [hω (ε/2) (by linarith)] with n hn
  constructor
  · intro t
    have h := Paired.ordering_cdf_error (EmpiricalCDF.ecdf C n ω)
      (cdf (gaussianReal a v)) (ε/2) β (fun x ↦ (hn x).le) t
    unfold Paired.orderingCDF
    linarith
  · intro s t
    have h := Paired.oracle_kernel_error (EmpiricalCDF.ecdf C n ω)
      (cdf (gaussianReal a v)) (ε/2) β (fun x ↦ (hn x).le) s t
    linarith

/-- The variance in the stated bridge limit is positive under primitive parameter
conditions; positivity is not inserted as a separate assumption. -/
theorem paired_limit_positive (a β : ℝ) (v : ℝ≥0) (hv : v ≠ 0)
    (hβ : 0 < β) (t : ℝ) :
    let G := cdf (gaussianReal a v)
    0 < ((G (t+β)-G (t-β)) - (G (t+β)-G (t-β))^2)/4 := by
  exact Paired.nondegenerate_from_cdf (cdf (gaussianReal a v))
    (GaussianCDF.strictMono_gaussian_cdf a v hv)
    (fun x ↦ (GaussianCDF.gaussian_cdf_between a v hv x).1)
    (fun x ↦ (GaussianCDF.gaussian_cdf_between a v hv x).2) β t hβ

/-- Inverse of the fitted affine BLUP ordering map. The sign `r` is `1` or
`-1` for the two members of a pair. -/
noncomputable def inverseOrdering (a β κ r t : ℝ) : ℝ :=
  a + (t - a - r * β) / κ

theorem inverseOrdering_affine (a β κ r t : ℝ) (hκ : κ ≠ 0) :
    inverseOrdering a β κ r t = (a - (a + r*β)/κ) + (1/κ)*t := by
  unfold inverseOrdering
  field_simp
  ring

theorem inverseOrdering_strictMono (a β κ r : ℝ) (hκ : 0 < κ) :
    StrictMono (inverseOrdering a β κ r) := by
  intro s t hst
  unfold inverseOrdering
  have hd := div_lt_div_of_pos_right
    (show s-a-r*β < t-a-r*β by linarith) hκ
  linarith

theorem inverseOrdering_plus_le_minus (a β κ : ℝ)
    (hκ : 0 < κ) (hβ : 0 ≤ β) (t : ℝ) :
    inverseOrdering a β κ 1 t ≤ inverseOrdering a β κ (-1) t := by
  unfold inverseOrdering
  have hd := div_le_div_of_nonneg_right
    (show t-a-1*β ≤ t-a-(-1)*β by nlinarith) hκ.le
  linarith

/-- The inverse ordering thresholds obtained from any consistent covariance
and mean estimates converge uniformly in population-cdf distance. The
inputs are only parameter consistency; no indicator-replacement conclusion
is assumed. -/
theorem paired_inverse_ordering_cdf (J : ℝ → ℝ)
    (hJ : Continuous J) (hstrict : StrictMono J)
    (h0 : Tendsto J atBot (𝓝 0)) (h1 : Tendsto J atTop (𝓝 1))
    (hJ0 : ∀ t, 0 ≤ J t) (hJ1 : ∀ t, J t < 1)
    (a β v w r : ℝ) (hw : 0 < w) (hwv : w < v)
    (an βn vn wn : ℕ → ℝ)
    (ha : Tendsto an atTop (𝓝 a)) (hβ : Tendsto βn atTop (𝓝 β))
    (hv : Tendsto vn atTop (𝓝 v)) (hwn : Tendsto wn atTop (𝓝 w)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ℝ,
      |J (inverseOrdering (an n) (βn n) (1-wn n/vn n) r t) -
        J (inverseOrdering a β (1-w/v) r t)| < ε := by
  have hvpos : 0 < v := lt_trans hw hwv
  have hκpos : 0 < 1-w/v := (Paired.shrinkage_bounds v w hw hwv).1
  have hκ : Tendsto (fun n ↦ 1-wn n/vn n) atTop (𝓝 (1-w/v)) := by
    exact tendsto_const_nhds.sub (hwn.div hv hvpos.ne')
  have hκne : ∀ᶠ n in atTop, 1-wn n/vn n ≠ 0 := by
    have hp : ∀ᶠ n in atTop, 0 < 1-wn n/vn n := (tendsto_order.1 hκ).1 0 hκpos
    filter_upwards [hp] with n hn
    exact hn.ne'
  have hshift : Tendsto
      (fun n ↦ an n - (an n+r*βn n)/(1-wn n/vn n)) atTop
      (𝓝 (a-(a+r*β)/(1-w/v))) := by
    exact ha.sub ((ha.add (tendsto_const_nhds.mul hβ)).div hκ hκpos.ne')
  have hslope : Tendsto (fun n ↦ 1/(1-wn n/vn n)) atTop (𝓝 (1/(1-w/v))) := by
    exact tendsto_const_nhds.div hκ hκpos.ne'
  have huniform := EmpiricalCDF.uniform_affine_cdf J hJ hstrict h0 h1 hJ0 hJ1
    (a-(a+r*β)/(1-w/v)) (1/(1-w/v)) (one_div_pos.mpr hκpos)
    (fun n ↦ an n-(an n+r*βn n)/(1-wn n/vn n))
    (fun n ↦ 1/(1-wn n/vn n)) hshift hslope
  intro ε hε
  filter_upwards [hκne, huniform ε hε] with n hn hu
  intro t
  rw [inverseOrdering_affine _ _ _ _ _ hn,
    inverseOrdering_affine _ _ _ _ _ hκpos.ne']
  exact hu t

/-- Turn the iid Gaussian strong laws and a variance-estimator consistency
result into uniform threshold-distance control. The corollaries below supply
the consistency result from the actual ML and REML formulas. -/
private theorem paired_threshold_distance_of_covariance_consistency
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M D : ℕ → Ω → ℝ) (hM : HasGaussianLaw (M 0) μ)
    (hD : HasGaussianLaw (D 0) μ)
    (hiM : Pairwise (fun i j ↦ IndepFun (M i) (M j) μ))
    (hiD : Pairwise (fun i j ↦ IndepFun (D i) (D j) μ))
    (hdM : ∀ i, IdentDistrib (M i) (M 0) μ μ)
    (hdD : ∀ i, IdentDistrib (D i) (D 0) μ μ)
    (a : ℝ) (v₀ : ℝ≥0) (hv₀ : v₀ ≠ 0)
    (hLaw : HasLaw (M 0) (gaussianReal a v₀) μ)
    (hpos : 0 < Var[D 0; μ]) (hgap : Var[D 0; μ] < Var[M 0; μ])
    (Vhat : ℕ → Ω → ℝ × ℝ)
    (hV : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Vhat n ω) atTop
      (𝓝 (Var[M 0; μ], Var[D 0; μ]))) (r : ℝ) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ℝ,
      |cdf (gaussianReal a v₀)
          (inverseOrdering (Probability.sampleMean M n ω)
            (Probability.sampleMean D n ω)
            (1-(Vhat n ω).2/(Vhat n ω).1) r t) -
       cdf (gaussianReal a v₀)
          (inverseOrdering a (∫ x, D 0 x ∂μ)
            (1-Var[D 0; μ]/Var[M 0; μ]) r t)| < ε := by
  have hmean : (∫ x, M 0 x ∂μ) = a := by
    rw [hLaw.integral_eq, integral_id_gaussianReal]
  filter_upwards [Probability.gaussian_ml_consistency M hM hiM hdM,
    Probability.gaussian_ml_consistency D hD hiD hdD, hV] with ω hm hd hcv
  have h := paired_inverse_ordering_cdf (cdf (gaussianReal a v₀))
    (GaussianCDF.continuous_gaussian_cdf a v₀ hv₀)
    (GaussianCDF.strictMono_gaussian_cdf a v₀ hv₀)
    (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) (cdf_nonneg _)
    (fun t ↦ (GaussianCDF.gaussian_cdf_between a v₀ hv₀ t).2)
    (∫ x, M 0 x ∂μ) (∫ x, D 0 x ∂μ)
    (Var[M 0; μ]) (Var[D 0; μ]) r hpos hgap
    (fun n ↦ Probability.sampleMean M n ω)
    (fun n ↦ Probability.sampleMean D n ω)
    (fun n ↦ (Vhat n ω).1) (fun n ↦ (Vhat n ω).2)
    hm.1 hd.1 hcv.fst_nhds hcv.snd_nhds
  simpa only [hmean] using h

/-- Uniform ML threshold-distance control follows from the actual constrained
ML estimators and iid Gaussian sampling. -/
theorem paired_ml_threshold_distance
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M D : ℕ → Ω → ℝ) (hM : HasGaussianLaw (M 0) μ)
    (hD : HasGaussianLaw (D 0) μ)
    (hiM : Pairwise (fun i j ↦ IndepFun (M i) (M j) μ))
    (hiD : Pairwise (fun i j ↦ IndepFun (D i) (D j) μ))
    (hdM : ∀ i, IdentDistrib (M i) (M 0) μ μ)
    (hdD : ∀ i, IdentDistrib (D i) (D 0) μ μ)
    (a : ℝ) (v₀ : ℝ≥0) (hv₀ : v₀ ≠ 0)
    (hLaw : HasLaw (M 0) (gaussianReal a v₀) μ)
    (hpos : 0 < Var[D 0; μ]) (hgap : Var[D 0; μ] < Var[M 0; μ])
    (r : ℝ) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ℝ,
      |cdf (gaussianReal a v₀)
          (inverseOrdering (Probability.sampleMean M n ω)
            (Probability.sampleMean D n ω)
            (1-(Probability.constrain (Probability.mlVariance M n ω)
                 (Probability.mlVariance D n ω)).2 /
               (Probability.constrain (Probability.mlVariance M n ω)
                 (Probability.mlVariance D n ω)).1) r t) -
       cdf (gaussianReal a v₀)
          (inverseOrdering a (∫ x, D 0 x ∂μ)
            (1-Var[D 0; μ]/Var[M 0; μ]) r t)| < ε := by
  exact paired_threshold_distance_of_covariance_consistency M D hM hD hiM hiD hdM hdD
    a v₀ hv₀ hLaw hpos hgap _
    (Probability.paired_ml_covariance_consistency M D hM hD hiM hiD hdM hdD hpos hgap) r

/-- The same uniform threshold result for ordinary constrained REML. -/
theorem paired_reml_threshold_distance
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M D : ℕ → Ω → ℝ) (hM : HasGaussianLaw (M 0) μ)
    (hD : HasGaussianLaw (D 0) μ)
    (hiM : Pairwise (fun i j ↦ IndepFun (M i) (M j) μ))
    (hiD : Pairwise (fun i j ↦ IndepFun (D i) (D j) μ))
    (hdM : ∀ i, IdentDistrib (M i) (M 0) μ μ)
    (hdD : ∀ i, IdentDistrib (D i) (D 0) μ μ)
    (a : ℝ) (v₀ : ℝ≥0) (hv₀ : v₀ ≠ 0)
    (hLaw : HasLaw (M 0) (gaussianReal a v₀) μ)
    (hpos : 0 < Var[D 0; μ]) (hgap : Var[D 0; μ] < Var[M 0; μ])
    (r : ℝ) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ℝ,
      |cdf (gaussianReal a v₀)
          (inverseOrdering (Probability.sampleMean M n ω)
            (Probability.sampleMean D n ω)
            (1-(Probability.constrain (Probability.remlVariance M n ω)
                 (Probability.remlVariance D n ω)).2 /
               (Probability.constrain (Probability.remlVariance M n ω)
                 (Probability.remlVariance D n ω)).1) r t) -
       cdf (gaussianReal a v₀)
          (inverseOrdering a (∫ x, D 0 x ∂μ)
            (1-Var[D 0; μ]/Var[M 0; μ]) r t)| < ε := by
  exact paired_threshold_distance_of_covariance_consistency M D hM hD hiM hiD hdM hdD
    a v₀ hv₀ hLaw hpos hgap _
    (Probability.paired_reml_covariance_consistency M D hM hD hiM hiD hdM hdD hpos hgap) r

/-- `false` selects constrained ML and `true` selects constrained REML. -/
noncomputable def fittedVariances {Ω : Type*} (useREML : Bool)
    (M D : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ × ℝ :=
  Probability.constrain
    (if useREML then Probability.remlVariance M n ω else Probability.mlVariance M n ω)
    (if useREML then Probability.remlVariance D n ω else Probability.mlVariance D n ω)

noncomputable def fittedInverse {Ω : Type*} (useREML : Bool)
    (M D : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (r t : ℝ) : ℝ :=
  inverseOrdering (Probability.sampleMean M n ω) (Probability.sampleMean D n ω)
    (1-(fittedVariances useREML M D n ω).2 /
       (fittedVariances useREML M D n ω).1) r t

/-- In either method, the variance estimates used in the threshold maps are
the actual constrained likelihood estimates. Their consistency follows from
the Gaussian strong law, including eventual escape from the pooled branch. -/
theorem fittedVariances_consistency
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M D : ℕ → Ω → ℝ) (hM : HasGaussianLaw (M 0) μ)
    (hD : HasGaussianLaw (D 0) μ)
    (hiM : Pairwise (fun i j ↦ IndepFun (M i) (M j) μ))
    (hiD : Pairwise (fun i j ↦ IndepFun (D i) (D j) μ))
    (hdM : ∀ i, IdentDistrib (M i) (M 0) μ μ)
    (hdD : ∀ i, IdentDistrib (D i) (D 0) μ μ)
    (hpos : 0 < Var[D 0; μ]) (hgap : Var[D 0; μ] < Var[M 0; μ])
    (useREML : Bool) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ fittedVariances useREML M D n ω) atTop
      (𝓝 (Var[M 0; μ], Var[D 0; μ])) := by
  cases useREML with
  | false =>
    simpa [fittedVariances] using Probability.paired_ml_covariance_consistency
      M D hM hD hiM hiD hdM hdD hpos hgap
  | true =>
    simpa [fittedVariances] using Probability.paired_reml_covariance_consistency
      M D hM hD hiM hiD hdM hdD hpos hgap

/-- The fitted affine ordering is eventually increasing under either ML or
REML, and the fitted within-pair coefficient keeps its positive sign. -/
theorem fitted_ordering_eventually_regular
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M D : ℕ → Ω → ℝ) (hM : HasGaussianLaw (M 0) μ)
    (hD : HasGaussianLaw (D 0) μ)
    (hiM : Pairwise (fun i j ↦ IndepFun (M i) (M j) μ))
    (hiD : Pairwise (fun i j ↦ IndepFun (D i) (D j) μ))
    (hdM : ∀ i, IdentDistrib (M i) (M 0) μ μ)
    (hdD : ∀ i, IdentDistrib (D i) (D 0) μ μ)
    (hpos : 0 < Var[D 0; μ]) (hgap : Var[D 0; μ] < Var[M 0; μ])
    (hβ : 0 < ∫ x, D 0 x ∂μ) (useREML : Bool) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      0 < 1-(fittedVariances useREML M D n ω).2 /
        (fittedVariances useREML M D n ω).1 ∧
      0 < Probability.sampleMean D n ω := by
  filter_upwards [fittedVariances_consistency M D hM hD hiM hiD hdM hdD
      hpos hgap useREML,
    Probability.gaussian_ml_consistency D hD hiD hdD] with ω hv hd
  have hi := Probability.eventually_interior
    (fun n ↦ (fittedVariances useREML M D n ω).1)
    (fun n ↦ (fittedVariances useREML M D n ω).2)
    (Var[M 0; μ]) (Var[D 0; μ]) hv.fst_nhds hv.snd_nhds hpos hgap
  have hb : ∀ᶠ n in atTop, 0 < Probability.sampleMean D n ω :=
    (tendsto_order.1 hd.1).1 0 hβ
  filter_upwards [hi, hb] with n hn hbn
  exact ⟨(Paired.shrinkage_bounds _ _ hn.1 hn.2).1, hbn⟩

/-- On the event derived from the ML/REML fit, the cdf intersection formula
is exactly the empirical product kernel of the fitted indicator differences.
No limiting assertion is used in this finite-sample identity. -/
theorem paired_fitted_empirical_kernel_identity
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M D : ℕ → Ω → ℝ) (hM : HasGaussianLaw (M 0) μ)
    (hD : HasGaussianLaw (D 0) μ)
    (hiM : Pairwise (fun i j ↦ IndepFun (M i) (M j) μ))
    (hiD : Pairwise (fun i j ↦ IndepFun (D i) (D j) μ))
    (hdM : ∀ i, IdentDistrib (M i) (M 0) μ μ)
    (hdD : ∀ i, IdentDistrib (D i) (D 0) μ μ)
    (hpos : 0 < Var[D 0; μ]) (hgap : Var[D 0; μ] < Var[M 0; μ])
    (hβ : 0 < ∫ x, D 0 x ∂μ) (useREML : Bool) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ s t : ℝ,
      (∑ i ∈ Finset.range n,
        (threshold (M i ω) (fittedInverse useREML M D n ω 1 s) -
         threshold (M i ω) (fittedInverse useREML M D n ω (-1) s)) *
        (threshold (M i ω) (fittedInverse useREML M D n ω 1 t) -
         threshold (M i ω) (fittedInverse useREML M D n ω (-1) t))) / n / 4 =
      Paired.thresholdKernel (EmpiricalCDF.ecdf M n ω)
        (fittedInverse useREML M D n ω 1)
        (fittedInverse useREML M D n ω (-1)) s t := by
  filter_upwards [fitted_ordering_eventually_regular M D hM hD hiM hiD hdM hdD
    hpos hgap hβ useREML] with ω hω
  filter_upwards [hω] with n hn
  have hp : Monotone (fittedInverse useREML M D n ω 1) :=
    (inverseOrdering_strictMono _ _ _ _ hn.1).monotone
  have hm : Monotone (fittedInverse useREML M D n ω (-1)) :=
    (inverseOrdering_strictMono _ _ _ _ hn.1).monotone
  have ho (t : ℝ) : fittedInverse useREML M D n ω 1 t ≤
      fittedInverse useREML M D n ω (-1) t :=
    inverseOrdering_plus_le_minus _ _ _ hn.1 hn.2.le t
  exact Paired.empirical_indicator_kernel M n ω _ _ hp hm ho

/-- The empirical mean and conditional leading kernel evaluated at fitted
indicator thresholds converge uniformly, for ordinary ML and REML alike.
This verifies the explicit uniform-covariance step used in the paired
secondary proof, without assuming a kernel limit. -/
theorem paired_fitted_mean_kernel_limits
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M D : ℕ → Ω → ℝ) (hM : HasGaussianLaw (M 0) μ)
    (hD : HasGaussianLaw (D 0) μ)
    (hiM : Pairwise (fun i j ↦ IndepFun (M i) (M j) μ))
    (hiD : Pairwise (fun i j ↦ IndepFun (D i) (D j) μ))
    (hdM : ∀ i, IdentDistrib (M i) (M 0) μ μ)
    (hdD : ∀ i, IdentDistrib (D i) (D 0) μ μ)
    (a : ℝ) (v₀ : ℝ≥0) (hv₀ : v₀ ≠ 0)
    (hLaw : HasLaw (M 0) (gaussianReal a v₀) μ)
    (hpos : 0 < Var[D 0; μ]) (hgap : Var[D 0; μ] < Var[M 0; μ])
    (useREML : Bool) :
    let J := cdf (gaussianReal a v₀)
    let qp := inverseOrdering a (∫ x, D 0 x ∂μ)
      (1-Var[D 0; μ]/Var[M 0; μ]) 1
    let qm := inverseOrdering a (∫ x, D 0 x ∂μ)
      (1-Var[D 0; μ]/Var[M 0; μ]) (-1)
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∀ t, |Paired.thresholdMean (EmpiricalCDF.ecdf M n ω)
          (fittedInverse useREML M D n ω 1)
          (fittedInverse useREML M D n ω (-1)) t -
          Paired.thresholdMean J qp qm t| < ε) ∧
      (∀ s t, |Paired.thresholdKernel (EmpiricalCDF.ecdf M n ω)
          (fittedInverse useREML M D n ω 1)
          (fittedInverse useREML M D n ω (-1)) s t -
          Paired.thresholdKernel J qp qm s t| < ε) ∧
      (∀ t, |Paired.thresholdOrderingCDF (EmpiricalCDF.ecdf M n ω)
          (fittedInverse useREML M D n ω 1)
          (fittedInverse useREML M D n ω (-1)) t -
          Paired.thresholdOrderingCDF J qp qm t| < ε) := by
  let Vhat := fittedVariances useREML M D
  have hV := fittedVariances_consistency M D hM hD hiM hiD hdM hdD hpos hgap useREML
  have hp := paired_threshold_distance_of_covariance_consistency M D hM hD hiM hiD
    hdM hdD a v₀ hv₀ hLaw hpos hgap Vhat hV 1
  have hm := paired_threshold_distance_of_covariance_consistency M D hM hD hiM hiD
    hdM hdD a v₀ hv₀ hLaw hpos hgap Vhat hV (-1)
  have he := GaussianCDF.gaussian_uniform_empirical_cdf M hiM hdM a v₀ hv₀ hLaw
  filter_upwards [hp, hm, he] with ω hpω hmω heω
  intro ε hε
  filter_upwards [hpω (ε/8) (by linarith), hmω (ε/8) (by linarith),
    heω (ε/8) (by linarith)] with n hpn hmn hen
  have hbound := Paired.fitted_threshold_errors
    (EmpiricalCDF.ecdf M n ω) (cdf (gaussianReal a v₀))
    (fittedInverse useREML M D n ω 1)
    (fittedInverse useREML M D n ω (-1))
    (inverseOrdering a (∫ x, D 0 x ∂μ)
      (1-Var[D 0; μ]/Var[M 0; μ]) 1)
    (inverseOrdering a (∫ x, D 0 x ∂μ)
      (1-Var[D 0; μ]/Var[M 0; μ]) (-1))
    (ε/8) (ε/8) (fun x ↦ (hen x).le)
    (fun t ↦ (hpn t).le) (fun t ↦ (hmn t).le)
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have := hbound.1 t
    dsimp [fittedInverse, Vhat] at *
    linarith
  · intro s t
    have := hbound.2 s t
    dsimp [fittedInverse, Vhat] at *
    linarith
  · intro t
    have hh := Paired.fitted_ordering_cdf_error
      (EmpiricalCDF.ecdf M n ω) (cdf (gaussianReal a v₀))
      (fittedInverse useREML M D n ω 1)
      (fittedInverse useREML M D n ω (-1))
      (inverseOrdering a (∫ x, D 0 x ∂μ)
        (1-Var[D 0; μ]/Var[M 0; μ]) 1)
      (inverseOrdering a (∫ x, D 0 x ∂μ)
        (1-Var[D 0; μ]/Var[M 0; μ]) (-1))
      (ε/8) (ε/8) (fun x ↦ (hen x).le)
      (fun t ↦ (hpn t).le) (fun t ↦ (hmn t).le) t
    dsimp [fittedInverse, Vhat] at *
    linarith

/-- Uniform convergence of the *centered* conditional kernel, with the
fixed-effect mean correction, under the same primitive ML/REML sampling
assumptions. This is the covariance displayed for the secondary process in
the manuscript. -/
theorem paired_fitted_centered_kernel_limit
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M D : ℕ → Ω → ℝ) (hM : HasGaussianLaw (M 0) μ)
    (hD : HasGaussianLaw (D 0) μ)
    (hiM : Pairwise (fun i j ↦ IndepFun (M i) (M j) μ))
    (hiD : Pairwise (fun i j ↦ IndepFun (D i) (D j) μ))
    (hdM : ∀ i, IdentDistrib (M i) (M 0) μ μ)
    (hdD : ∀ i, IdentDistrib (D i) (D 0) μ μ)
    (a : ℝ) (v₀ : ℝ≥0) (hv₀ : v₀ ≠ 0)
    (hLaw : HasLaw (M 0) (gaussianReal a v₀) μ)
    (hpos : 0 < Var[D 0; μ]) (hgap : Var[D 0; μ] < Var[M 0; μ])
    (useREML : Bool) :
    let J := cdf (gaussianReal a v₀)
    let qp := inverseOrdering a (∫ x, D 0 x ∂μ)
      (1-Var[D 0; μ]/Var[M 0; μ]) 1
    let qm := inverseOrdering a (∫ x, D 0 x ∂μ)
      (1-Var[D 0; μ]/Var[M 0; μ]) (-1)
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t,
      |Paired.centeredThresholdKernel (EmpiricalCDF.ecdf M n ω)
          (fittedInverse useREML M D n ω 1)
          (fittedInverse useREML M D n ω (-1)) s t -
       Paired.centeredThresholdKernel J qp qm s t| < ε := by
  have hlim := paired_fitted_mean_kernel_limits M D hM hD hiM hiD hdM hdD
    a v₀ hv₀ hLaw hpos hgap useREML
  filter_upwards [hlim] with ω hω
  intro ε hε
  filter_upwards [hω (ε/3) (by linarith)] with n hn
  let Fm := EmpiricalCDF.ecdf M n ω
  let J := cdf (gaussianReal a v₀)
  let qpm := fittedInverse useREML M D n ω 1
  let qmm := fittedInverse useREML M D n ω (-1)
  let qp := inverseOrdering a (∫ x, D 0 x ∂μ)
    (1-Var[D 0; μ]/Var[M 0; μ]) 1
  let qm := inverseOrdering a (∫ x, D 0 x ∂μ)
    (1-Var[D 0; μ]/Var[M 0; μ]) (-1)
  have hboundm (t : ℝ) : |Paired.thresholdMean Fm qpm qmm t| ≤ 1 := by
    unfold Paired.thresholdMean
    rw [abs_le]
    constructor <;> dsimp [Fm] at * <;>
      linarith [EmpiricalCDF.ecdf_nonneg M n ω (qpm t),
        EmpiricalCDF.ecdf_le_one M n ω (qpm t),
        EmpiricalCDF.ecdf_nonneg M n ω (qmm t),
        EmpiricalCDF.ecdf_le_one M n ω (qmm t)]
  have hbound0 (t : ℝ) : |Paired.thresholdMean J qp qm t| ≤ 1 := by
    unfold Paired.thresholdMean
    rw [abs_le]
    constructor <;> dsimp [J] at * <;>
      linarith [cdf_nonneg (gaussianReal a v₀) (qp t),
        cdf_le_one (gaussianReal a v₀) (qp t),
        cdf_nonneg (gaussianReal a v₀) (qm t),
        cdf_le_one (gaussianReal a v₀) (qm t)]
  intro s t
  have hh := Paired.corrected_threshold_kernel_error
    (Paired.thresholdMean Fm qpm qmm) (Paired.thresholdMean J qp qm)
    (Paired.thresholdKernel Fm qpm qmm) (Paired.thresholdKernel J qp qm)
    (ε/3) (fun t ↦ (hn.1 t).le) (fun s t ↦ (hn.2.1 s t).le)
    hboundm hbound0 s t
  change |Paired.centeredThresholdKernel Fm qpm qmm s t -
    Paired.centeredThresholdKernel J qp qm s t| ≤ 3*(ε/3)/2 at hh
  exact lt_of_le_of_lt hh (by linarith)
end ExampleLimits
end ResidualProcesses
