import ResidualProcesses.PairedSecondaryConditions
import ResidualProcesses.OrderingSubMeasurability
import ResidualProcesses.PairedSampling

/-! **Lemma `lem:paired-oracle`.** For the paired example, conditions
(O1)–(O3) hold for the actual matrix oracle, that is, for the empirical cdf
`F_n^O` of the true BLUP ordering and the kernel
`K_n^O(s,t) = n⁻¹ a_s(u)ᵀ Q V Q a_t(u)`, with the deterministic limits
`F^O(t) = {G(t−β)+G(t+β)}/2`, `K^O(s,t) = p(s,t)/4` and
`ρ₀(s,t) = |F^O(t)−F^O(s)|^{1/2}`. The error in (O3) is `2 sup_t |F_n^O−F^O|`,
a function of the ordering vector alone. The oracle limit is represented
as `{B(G(t−β))−B(G(t+β))}/2` for a constructed Brownian motion `B`: a
measurable tight centered Gaussian element with covariance `K^O`. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace PairedOracleConditions

open PairedMatrices PairedCovarianceMatrices PairedMatrixLimit PairedFiniteLimits
open BrownianProperties OrderingSubMeasurability OrderingDomination CDFGeometry

/-- The pair-level BLUP centers `C_j = α + κ (M_j − α)`. -/
noncomputable def centers {Ω : Type*} (M : ℕ → Ω → ℝ) (a κ : ℝ) : ℕ → Ω → ℝ :=
  fun j ω ↦ a+κ*(M j ω-a)

theorem threshold_shift (x β t : ℝ) : threshold (x+β) t = threshold x (t-β) := by
  unfold threshold
  by_cases h : x+β ≤ t
  · rw [if_pos h,if_pos (by linarith)]
  · rw [if_neg h,if_neg (by linarith)]

/-- The matrix oracle cdf is the ordering cdf of the empirical cdf of the
BLUP centers. -/
theorem matrix_cdf_eq_centers {Ω : Type*} (M D : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (v w a β : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) (t : ℝ) :
    matrixOrderingCDF n v w (observations M D n ω) a β t =
      Paired.orderingCDF (EmpiricalCDF.ecdf (centers M a (1-w/v)) n ω) β t := by
  have hm (j : Fin n) : (observations M D n ω (0,j)+observations M D n ω (1,j))/2 =
      M j.val ω := by dsimp [observations]; ring
  unfold matrixOrderingCDF empiricalOrderingCDF Paired.orderingCDF EmpiricalCDF.ecdf
  rw [Fintype.sum_prod_type,Fin.sum_univ_two]
  simp only [ordering_apply n v w hv hw,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,hm]
  have h1 : ∑ j : Fin n, threshold (a+(1-w/v)*(M j.val ω-a)+β) t =
      ∑ j ∈ range n, threshold (centers M a (1-w/v) j ω) (t-β) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ threshold (centers M a (1-w/v) j ω) (t-β))]
    exact sum_congr rfl (fun j _ ↦ threshold_shift _ _ _)
  have h2 : ∑ j : Fin n, threshold (a+(1-w/v)*(M j.val ω-a)-β) t =
      ∑ j ∈ range n, threshold (centers M a (1-w/v) j ω) (t+β) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ threshold (centers M a (1-w/v) j ω) (t+β))]
    apply sum_congr rfl
    intro j _
    have := threshold_shift (a+(1-w/v)*(M j.val ω-a)-β) β (t+β)
    simp only [sub_add_cancel,add_sub_cancel_right] at this
    exact this.symm
  rw [h1,h2]
  by_cases hn : n = 0
  · simp [hn]
  · have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp

/-- The matrix oracle kernel is the oracle kernel of the empirical cdf of
the BLUP centers. -/
theorem matrix_kernel_eq_centers {Ω : Type*} (M D : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (v w a β : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) (hβ : 0 ≤ β) (s t : ℝ) :
    matrixKernel n v w (observations M D n ω) a β s t =
      Paired.oracleKernel (EmpiricalCDF.ecdf (centers M a (1-w/v)) n ω) β s t := by
  have hm (j : Fin n) : (observations M D n ω (0,j)+observations M D n ω (1,j))/2 =
      M j.val ω := by dsimp [observations]; ring
  unfold matrixKernel
  rw [leading_kernel_pair_formula]
  simp only [ordering_apply n v w hv hw,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one,hm]
  have hd (x r : ℝ) : threshold (x+β) r-threshold (x-β) r =
      threshold x (r-β)-threshold x (r+β) := by
    rw [threshold_shift]
    have := threshold_shift (x-β) β (r+β)
    simp only [sub_add_cancel,add_sub_cancel_right] at this
    rw [this]
  simp_rw [hd]
  change (∑ j : Fin n,
    (threshold (centers M a (1-w/v) j ω) (s-β)-threshold (centers M a (1-w/v) j ω) (s+β))*
      (threshold (centers M a (1-w/v) j ω) (t-β)-
        threshold (centers M a (1-w/v) j ω) (t+β)))/n/4 = _
  rw [Fin.sum_univ_eq_sum_range (fun j ↦
    (threshold (centers M a (1-w/v) j ω) (s-β)-threshold (centers M a (1-w/v) j ω) (s+β))*
      (threshold (centers M a (1-w/v) j ω) (t-β)-threshold (centers M a (1-w/v) j ω) (t+β)))]
  rw [Paired.empirical_indicator_kernel (centers M a (1-w/v)) n ω (fun r ↦ r-β) (fun r ↦ r+β)
    (fun _ _ h ↦ by simp only; linarith) (fun _ _ h ↦ by simp only; linarith)
    (fun _ ↦ by linarith) s t]
  simp only [Paired.thresholdKernel,Paired.oracleKernel,Paired.intervalMass]
  rw [min_add_add_right,max_sub_sub_right]

/-- The oracle ordering cdf of the paired matrix statistic. -/
noncomputable def oracleCDF {Ω : Type*} (M D : ℕ → Ω → ℝ) (a β v w : ℝ)
    (n : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
  matrixOrderingCDF n v w (observations M D n ω) a β t

/-- The oracle covariance kernel `K_n^O` of the paired matrix statistic. -/
noncomputable def oracleKernelMatrix {Ω : Type*} (M D : ℕ → Ω → ℝ) (a β v w : ℝ)
    (n : ℕ) (ω : Ω) (s t : ℝ) : ℝ :=
  matrixKernel n v w (observations M D n ω) a β s t

/-- The squared canonical increment semimetric
`ρ_n²(s,t) = K_n(s,s)+K_n(t,t)−2K_n(s,t)` of the paired matrix oracle. -/
noncomputable def oracleSemimetricSq {Ω : Type*} (M D : ℕ → Ω → ℝ) (a β v w : ℝ)
    (n : ℕ) (ω : Ω) (s t : ℝ) : ℝ :=
  oracleKernelMatrix M D a β v w n ω s s+oracleKernelMatrix M D a β v w n ω t t-
    2*oracleKernelMatrix M D a β v w n ω s t

theorem oracle_semimetric_nonneg {Ω : Type*} (M D : ℕ → Ω → ℝ) (a β v w : ℝ)
    (n : ℕ) (ω : Ω) (s t : ℝ) : 0 ≤ oracleSemimetricSq M D a β v w n ω s t := by
  unfold oracleSemimetricSq oracleKernelMatrix matrixKernel
  set u := ordering n v w (observations M D n ω) a β
  simp only [leading_kernel_pair_formula]
  rw [div_div,div_div,div_div,← add_div,mul_div_assoc',← sub_div]
  apply div_nonneg _ (by positivity)
  rw [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_nonneg
  intro j _
  nlinarith [sq_nonneg ((threshold (u (0,j)) s-threshold (u (1,j)) s)-
    (threshold (u (0,j)) t-threshold (u (1,j)) t))]

/-- The modulus `ρ_n²(s,t) ≤ |F_n(t) − F_n(s)|` for the paired matrix oracle. -/
theorem oracle_semimetric_modulus {Ω : Type*} (M D : ℕ → Ω → ℝ) (a β v w : ℝ)
    (n : ℕ) (ω : Ω) (s t : ℝ) :
    oracleSemimetricSq M D a β v w n ω s t ≤
      |oracleCDF M D a β v w n ω s-oracleCDF M D a β v w n ω t| := by
  unfold oracleSemimetricSq oracleKernelMatrix oracleCDF matrixKernel matrixOrderingCDF
  rcases le_total s t with hst|hts
  · rw [abs_sub_comm]
    exact (leading_kernel_modulus n v w _ s t hst).trans (le_abs_self _)
  · have h := leading_kernel_modulus n v w (ordering n v w (observations M D n ω) a β) t s hts
    have hsym : leadingKernel n v w (ordering n v w (observations M D n ω) a β) s t =
        leadingKernel n v w (ordering n v w (observations M D n ω) a β) t s := by
      rw [leading_kernel_pair_formula,leading_kernel_pair_formula]
      congr 2
      exact sum_congr rfl (fun j _ ↦ mul_comm _ _)
    have heq : leadingKernel n v w (ordering n v w (observations M D n ω) a β) s s+
        leadingKernel n v w (ordering n v w (observations M D n ω) a β) t t-
        2*leadingKernel n v w (ordering n v w (observations M D n ω) a β) s t =
        leadingKernel n v w (ordering n v w (observations M D n ω) a β) t t+
        leadingKernel n v w (ordering n v w (observations M D n ω) a β) s s-
        2*leadingKernel n v w (ordering n v w (observations M D n ω) a β) t s := by
      rw [hsym]
      ring
    rw [heq]
    exact h.trans (le_abs_self _)

section Limits

variable {Ω : Type*} [MeasurableSpace Ω]

theorem observations_measurable (M D : ℕ → Ω → ℝ) (hM : ∀ j, Measurable (M j))
    (hD : ∀ j, Measurable (D j)) (n : ℕ) : Measurable (fun ω ↦ observations M D n ω) := by
  apply measurable_pi_iff.mpr
  rintro ⟨k,j⟩
  fin_cases k
  · simp only [observations]
    exact ((hM _).add (hD _))
  · simp only [observations]
    exact ((hM _).sub (hD _))

theorem ordering_measurable (M D : ℕ → Ω → ℝ) (hM : ∀ j, Measurable (M j))
    (hD : ∀ j, Measurable (D j)) (n : ℕ) (v w a β : ℝ) :
    Measurable (fun ω ↦ ordering n v w (observations M D n ω) a β) := by
  have hc : Continuous (fun y : Row n → ℝ ↦ ordering n v w y a β) := by
    unfold ordering
    fun_prop
  exact hc.measurable.comp (observations_measurable M D hM hD n)

theorem empirical_cdf_coordinate_measurable (n : ℕ) (t : ℝ) :
    Measurable (fun u : Row n → ℝ ↦ empiricalOrderingCDF n u t) := by
  unfold empiricalOrderingCDF
  apply Measurable.div_const
  exact Finset.measurable_sum _ (fun i _ ↦ ConditionalIndicators.random_threshold_measurable
    _ _ (measurable_pi_apply i) measurable_const)

theorem leading_kernel_coordinate_measurable (n : ℕ) (v w s t : ℝ) :
    Measurable (fun u : Row n → ℝ ↦ leadingKernel n v w u s t) := by
  simp_rw [leading_kernel_pair_formula]
  apply Measurable.div_const
  apply Measurable.div_const
  exact Finset.measurable_sum _ (fun j _ ↦
    ((ConditionalIndicators.random_threshold_measurable _ _ (measurable_pi_apply _)
        measurable_const).sub
      (ConditionalIndicators.random_threshold_measurable _ _ (measurable_pi_apply _)
        measurable_const)).mul
    ((ConditionalIndicators.random_threshold_measurable _ _ (measurable_pi_apply _)
        measurable_const).sub
      (ConditionalIndicators.random_threshold_measurable _ _ (measurable_pi_apply _)
        measurable_const)))

/-- The deterministic ordering cdf `F^O` as a Stieltjes function. -/
noncomputable def orderingStieltjes (G : ℝ → ℝ) (hG : Continuous G) (hGm : Monotone G)
    (β : ℝ) : StieltjesFunction ℝ where
  toFun := Paired.orderingCDF G β
  mono' s t h := by
    unfold Paired.orderingCDF
    have h1 := hGm (sub_le_sub_right h β)
    have h2 : G (s+β) ≤ G (t+β) := hGm (by linarith)
    linarith
  right_continuous' _ := (by unfold Paired.orderingCDF; fun_prop :
    Continuous (Paired.orderingCDF G β)).continuousAt.continuousWithinAt

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- Almost-sure uniform limits of the matrix oracle cdf and kernel, derived
from the Gaussian pair-average sample. -/
theorem oracle_limits_ae (M D : ℕ → Ω → ℝ) (a β : ℝ) (v w : ℝ≥0) (hw : 0 < w) (hgap : w < v)
    (hβ : 0 ≤ β) (hiM : iIndepFun M P) (hML : ∀ j, HasLaw (M j) (gaussianReal a v) P) :
    let κ : ℝ := 1-(w:ℝ)/(v:ℝ)
    let vC : ℝ≥0 := NNReal.mk (κ^2) (sq_nonneg κ)*v
    let G := cdf (gaussianReal a vC)
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (∀ t, |oracleCDF M D a β v w n ω t-Paired.orderingCDF G β t| < ε) ∧
      (∀ s t, |oracleKernelMatrix M D a β v w n ω s t-Paired.oracleKernel G β s t| < ε) := by
  intro κ vC G
  have hwR : (0:ℝ) < w := by exact_mod_cast hw
  have hgapR : (w:ℝ) < v := by exact_mod_cast hgap
  have hκ := Paired.shrinkage_bounds (v:ℝ) (w:ℝ) hwR hgapR
  have hvR : (v:ℝ) ≠ 0 := (hwR.trans hgapR).ne'
  have hvC : vC ≠ 0 := by
    intro h
    have h' := congrArg NNReal.toReal h
    simp only [vC,NNReal.coe_mul,NNReal.coe_mk,NNReal.coe_zero] at h'
    rcases mul_eq_zero.mp h' with h1|h1
    · exact (pow_ne_zero 2 hκ.1.ne') h1
    · exact hvR h1
  have hC (j : ℕ) : HasLaw (centers M a κ j) (gaussianReal a vC) P :=
    GaussianCDF.blup_center_law (hML j) κ
  have haff : Measurable (fun x : ℝ ↦ a+κ*(x-a)) := by fun_prop
  have hpair : Pairwise (fun i j ↦ IndepFun (centers M a κ i) (centers M a κ j) P) :=
    fun i j hij ↦ (hiM.indepFun hij).comp haff haff
  have hid (i : ℕ) : IdentDistrib (centers M a κ i) (centers M a κ 0) P P :=
    (hC i).identDistrib (hC 0)
  have h := ExampleLimits.paired_oracle_uniform_limits (centers M a κ) hpair hid a β vC hvC (hC 0)
  filter_upwards [h] with ω hω ε hε
  filter_upwards [hω ε hε] with n hn
  refine ⟨fun t ↦ ?_,fun s t ↦ ?_⟩
  · rw [oracleCDF,matrix_cdf_eq_centers M D n ω v w a β hvR hwR.ne' t]
    exact hn.1 t
  · rw [oracleKernelMatrix,matrix_kernel_eq_centers M D n ω v w a β hvR hwR.ne' hβ s t]
    exact hn.2 s t

end Limits

section Conditions

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem oracle_cdf_coordinate_measurable (M D : ℕ → Ω → ℝ) (hM : ∀ j, Measurable (M j))
    (hD : ∀ j, Measurable (D j)) (a β v w : ℝ) (n : ℕ) (t : ℝ) :
    Measurable (fun ω ↦ oracleCDF M D a β v w n ω t) :=
  (empirical_cdf_coordinate_measurable n t).comp (ordering_measurable M D hM hD n v w a β)

theorem oracle_kernel_measurable (M D : ℕ → Ω → ℝ) (hM : ∀ j, Measurable (M j))
    (hD : ∀ j, Measurable (D j)) (a β v w : ℝ) (n : ℕ) (s t : ℝ) :
    Measurable (fun ω ↦ oracleKernelMatrix M D a β v w n ω s t) :=
  (leading_kernel_coordinate_measurable n v w s t).comp (ordering_measurable M D hM hD n v w a β)

theorem ordering_cdf_continuous (a : ℝ) (vC : ℝ≥0) (hvC : vC ≠ 0) (β : ℝ) :
    Continuous (Paired.orderingCDF (cdf (gaussianReal a vC)) β) := by
  have hG := GaussianCDF.continuous_gaussian_cdf a vC hvC
  unfold Paired.orderingCDF
  fun_prop

theorem ordering_cdf_bounds (a : ℝ) (vC : ℝ≥0) (β t : ℝ) :
    0 ≤ Paired.orderingCDF (cdf (gaussianReal a vC)) β t ∧
      Paired.orderingCDF (cdf (gaussianReal a vC)) β t ≤ 1 := by
  unfold Paired.orderingCDF
  have h1 := cdf_nonneg (gaussianReal a vC) (t-β)
  have h2 := cdf_nonneg (gaussianReal a vC) (t+β)
  have h3 := cdf_le_one (gaussianReal a vC) (t-β)
  have h4 := cdf_le_one (gaussianReal a vC) (t+β)
  constructor <;> linarith

/-- `K^O(s,t) = p(s,t)/4`, where `p(s,t)` is the probability that the BLUP
center lies in both intervals `(s−β,s+β]` and `(t−β,t+β]`. -/
theorem oracle_kernel_eq_quarter_p (a : ℝ) (vC : ℝ≥0) (β s t : ℝ) :
    Paired.oracleKernel (cdf (gaussianReal a vC)) β s t =
      (gaussianReal a vC).real (Set.Ioc (s-β) (s+β) ∩ Set.Ioc (t-β) (t+β))/4 := by
  rw [Set.Ioc_inter_Ioc,Paired.oracleKernel,Paired.intervalMass]
  congr 1
  rw [Measure.real]
  conv_rhs => rw [← measure_cdf (μ := gaussianReal a vC)]
  rw [StieltjesFunction.measure_Ioc,ENNReal.toReal_ofReal']

theorem oracle_kernel_symmetric (G : ℝ → ℝ) (β s t : ℝ) :
    Paired.oracleKernel G β s t = Paired.oracleKernel G β t s := by
  simp only [Paired.oracleKernel,max_comm (s-β),min_comm (s+β)]

section Parameters

variable (M D : ℕ → Ω → ℝ) (a β : ℝ) (v w : ℝ≥0)

/-- **(O1)** for the paired matrix oracle. -/
theorem oracle_cdf_small (hM : ∀ j, Measurable (M j)) (hD : ∀ j, Measurable (D j))
    (hw : 0 < w) (hgap : w < v) (hβ : 0 ≤ β)
    (hiM : iIndepFun M P) (hML : ∀ j, HasLaw (M j) (gaussianReal a v) P) :
    let κ : ℝ := 1-(w:ℝ)/(v:ℝ)
    let vC : ℝ≥0 := NNReal.mk (κ^2) (sq_nonneg κ)*v
    StochasticBounds.Small (fun _ ↦ P) (fun n ω ↦ UniformCDFError.error
      (oracleCDF M D a β v w n ω) (Paired.orderingCDF (cdf (gaussianReal a vC)) β)) := by
  intro κ vC ε hε
  have hwR : (0:ℝ) < w := by exact_mod_cast hw
  have hgapR : (w:ℝ) < v := by exact_mod_cast hgap
  have hκ := Paired.shrinkage_bounds (v:ℝ) (w:ℝ) hwR hgapR
  have hvC : vC ≠ 0 := by
    intro h
    have h' := congrArg NNReal.toReal h
    simp only [vC,NNReal.coe_mul,NNReal.coe_mk,NNReal.coe_zero] at h'
    rcases mul_eq_zero.mp h' with h1|h1
    · exact (pow_ne_zero 2 hκ.1.ne') h1
    · exact (hwR.trans hgapR).ne' h1
  have hmeas (n : ℕ) : Measurable (fun ω ↦ UniformCDFError.error
      (oracleCDF M D a β v w n ω) (Paired.orderingCDF (cdf (gaussianReal a vC)) β)) :=
    UniformCDFError.error_measurable _ _ (fun ω ↦ empirical_ordering_monotone n _)
      (fun t ↦ oracle_cdf_coordinate_measurable M D hM hD a β v w n t)
      (ordering_cdf_continuous a vC hvC β) (fun ω t ↦ empirical_ordering_bounds n _ t)
      (ordering_cdf_bounds a vC β)
  apply CDFProbability.measure_events_tendsto_zero P _
    (fun n ↦ measurableSet_lt measurable_const (hmeas n).norm)
  filter_upwards [oracle_limits_ae M D a β v w hw hgap hβ hiM hML] with ω hω
  filter_upwards [hω (ε/2) (by positivity)] with n hn
  intro hin
  have hnn := (UniformCDFError.error_bounds (oracleCDF M D a β v w n ω)
    (Paired.orderingCDF (cdf (gaussianReal a vC)) β)
    (fun t ↦ empirical_ordering_bounds n _ t) (ordering_cdf_bounds a vC β)).1
  have hle : UniformCDFError.error (oracleCDF M D a β v w n ω)
      (Paired.orderingCDF (cdf (gaussianReal a vC)) β) ≤ ε/2 :=
    ciSup_le (fun t ↦ (hn.1 t).le)
  simp only [Set.mem_setOf_eq,Real.norm_eq_abs,abs_of_nonneg hnn] at hin
  linarith

/-- **(O2)** for the paired matrix oracle. -/
theorem oracle_kernel_in_probability (hM : ∀ j, Measurable (M j)) (hD : ∀ j, Measurable (D j))
    (hw : 0 < w) (hgap : w < v) (hβ : 0 ≤ β)
    (hiM : iIndepFun M P) (hML : ∀ j, HasLaw (M j) (gaussianReal a v) P) :
    let κ : ℝ := 1-(w:ℝ)/(v:ℝ)
    let vC : ℝ≥0 := NNReal.mk (κ^2) (sq_nonneg κ)*v
    ∀ s t ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ε < |oracleKernelMatrix M D a β v w n ω s t-
        Paired.oracleKernel (cdf (gaussianReal a vC)) β s t|}) atTop (𝓝 0) := by
  intro κ vC s t ε hε
  apply CDFProbability.measure_events_tendsto_zero P _
    (fun n ↦ measurableSet_lt measurable_const
      (continuous_abs.measurable.comp
        ((oracle_kernel_measurable M D hM hD a β v w n s t).sub_const _)))
  filter_upwards [oracle_limits_ae M D a β v w hw hgap hβ hiM hML] with ω hω
  filter_upwards [hω ε hε] with n hn
  exact not_lt.mpr (hn.2 s t).le

/-- **(O3)** for the paired matrix oracle, with the error measurable for the
σ-algebra generated by the oracle ordering vector. -/
theorem oracle_global_domination (hM : ∀ j, Measurable (M j)) (hD : ∀ j, Measurable (D j))
    (hw : 0 < w) (hgap : w < v) (hβ : 0 ≤ β)
    (hiM : iIndepFun M P) (hML : ∀ j, HasLaw (M j) (gaussianReal a v) P) :
    let κ : ℝ := 1-(w:ℝ)/(v:ℝ)
    let vC : ℝ≥0 := NNReal.mk (κ^2) (sq_nonneg κ)*v
    GlobalDominationSub (fun _ ↦ P)
      (fun n ↦ MeasurableSpace.comap
        (fun ω ↦ ordering n v w (observations M D n ω) a β) inferInstance)
      (fun n ω s t ↦ Real.sqrt (oracleSemimetricSq M D a β v w n ω s t)) := by
  intro κ vC
  have hwR : (0:ℝ) < w := by exact_mod_cast hw
  have hgapR : (w:ℝ) < v := by exact_mod_cast hgap
  have hκ := Paired.shrinkage_bounds (v:ℝ) (w:ℝ) hwR hgapR
  have hvC : vC ≠ 0 := by
    intro h
    have h' := congrArg NNReal.toReal h
    simp only [vC,NNReal.coe_mul,NNReal.coe_mk,NNReal.coe_zero] at h'
    rcases mul_eq_zero.mp h' with h1|h1
    · exact (pow_ne_zero 2 hκ.1.ne') h1
    · exact (hwR.trans hgapR).ne' h1
  set G := cdf (gaussianReal a vC) with hGdef
  have hGc : Continuous (Paired.orderingCDF G β) := ordering_cdf_continuous a vC hvC β
  let FO : StieltjesFunction ℝ := orderingStieltjes G
    (GaussianCDF.continuous_gaussian_cdf a vC hvC) (monotone_cdf _) β
  have hFO : ∀ t, 0 ≤ FO t ∧ FO t ≤ 1 := ordering_cdf_bounds a vC β
  have hsmall := oracle_cdf_small (P := P) M D a β v w hM hD hw hgap hβ hiM hML
  have hg (n : ℕ) : Measurable (fun u : Row n → ℝ ↦
      2*UniformCDFError.error (empiricalOrderingCDF n u) (Paired.orderingCDF G β)) :=
    (UniformCDFError.error_measurable _ _ (fun u ↦ empirical_ordering_monotone n u)
      (fun t ↦ empirical_cdf_coordinate_measurable n t) hGc
      (fun u t ↦ empirical_ordering_bounds n u t) (ordering_cdf_bounds a vC β)).const_mul 2
  refine ⟨cdfPseudoMetric FO 1 1 one_pos one_le_two,
    cdf_geometry_totally_bounded FO hFO 1 1 one_pos one_pos one_le_two,
    fun n ω ↦ 2*UniformCDFError.error (oracleCDF M D a β v w n ω) (Paired.orderingCDF G β),
    fun n ω ↦ mul_nonneg (by norm_num) (UniformCDFError.error_bounds _ _
      (fun t ↦ empirical_ordering_bounds n _ t) (ordering_cdf_bounds a vC β)).1,
    fun n ↦ (hg n).comp (comap_measurable _),
    StochasticBounds.small_const_mul (fun _ ↦ P) _ hsmall 2,?_⟩
  intro n ω s t
  have hb := (UniformCDFError.error_bounds (oracleCDF M D a β v w n ω)
    (Paired.orderingCDF G β) (fun t ↦ empirical_ordering_bounds n _ t)
    (ordering_cdf_bounds a vC β)).2
  rw [Real.sq_sqrt (oracle_semimetric_nonneg M D a β v w n ω s t)]
  change _ ≤ (cdfDistance FO 1 1 s t)^2+_
  rw [cdf_distance_sq FO 1 1 zero_le_one,Real.rpow_one,one_mul]
  have hmod := oracle_semimetric_modulus M D a β v w n ω s t
  have h1 := hb s
  have h2 := hb t
  have htri : |oracleCDF M D a β v w n ω s-oracleCDF M D a β v w n ω t| ≤
      |oracleCDF M D a β v w n ω s-Paired.orderingCDF G β s|+
        |FO s-FO t|+|oracleCDF M D a β v w n ω t-Paired.orderingCDF G β t| := by
    change _ ≤ _+|Paired.orderingCDF G β s-Paired.orderingCDF G β t|+_
    calc
      _ = |(oracleCDF M D a β v w n ω s-Paired.orderingCDF G β s)+
          (Paired.orderingCDF G β s-Paired.orderingCDF G β t)-
          (oracleCDF M D a β v w n ω t-Paired.orderingCDF G β t)| := by ring_nf
      _ ≤ _ := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

end Parameters

/-- The oracle limit of the paired example: for a constructed continuous
Brownian motion `B`, the process `{B(G(t−β))−B(G(t+β))}/2` is a measurable
tight centered Gaussian element of `ℓ^∞(ℝ)` with covariance `K^O`. -/
theorem oracle_limit_representation [MeasurableSpace (BoundedProcesses.BoundedPath ℝ)]
    [BorelSpace (BoundedProcesses.BoundedPath ℝ)] (a : ℝ) (vC : ℝ≥0) (β : ℝ) (hβ : 0 ≤ β) :
    ∃ (P' : Measure (ℕ → ℝ)) (Y : (ℕ → ℝ) → C(Time,ℝ)) (hP' : IsProbabilityMeasure P'),
      letI := hP'
      Measurable Y ∧ HasBrownianLaws (fun x t ↦ Y x t) P' ∧
      let 𝔾 := fun x ↦ pairedPath (fun t ↦ normalTime a vC (t-β))
        (fun t ↦ normalTime a vC (t+β)) (Y x)
      Measurable 𝔾 ∧ IsTightMeasureSet {P'.map 𝔾} ∧
      (∀ t, (∫ x, 𝔾 x t ∂P') = 0) ∧
      (∀ s t, cov[fun x ↦ 𝔾 x s,fun x ↦ 𝔾 x t;P'] =
        Paired.oracleKernel (cdf (gaussianReal a vC)) β s t) ∧
      (∀ (d : ℕ) (t : Fin d → ℝ) (c : Fin d → ℝ),
        HasGaussianLaw (fun x ↦ ∑ i, c i*𝔾 x (t i)) P') := by
  obtain ⟨P',Y,hP',hY,hB⟩ := BrownianConstruction.exists_continuous_brownian
  let := hP'
  have hBL : HasBrownianLaws (fun x t ↦ Y x t) P' := hB
  refine ⟨P',Y,hP',hY,hBL,?_⟩
  intro 𝔾
  have happ (x : ℕ → ℝ) (t : ℝ) : 𝔾 x t =
      (Y x (normalTime a vC (t-β))-Y x (normalTime a vC (t+β)))/2 := paired_path_apply _ _ _ _
  refine ⟨(paired_path_continuous _ _).measurable.comp hY,paired_path_law_tight _ _ Y hY,
    ?_,?_,?_⟩
  · intro t
    simp only [happ]
    rw [integral_div,integral_sub ((eval_law hBL _).hasGaussianLaw.integrable)
      ((eval_law hBL _).hasGaussianLaw.integrable),eval_mean hBL,eval_mean hBL]
    simp
  · intro s t
    simp only [happ]
    exact cdf_increment_covariance hBL (normalTime a vC) (normal_time_monotone a vC) β hβ s t
  · intro d t c
    have hg := hBL (d+d) (Fin.append (fun i ↦ normalTime a vC (t i-β))
      (fun i ↦ normalTime a vC (t i+β))) (Fin.append (fun i ↦ c i/2) (fun i ↦ -(c i/2)))
    convert hg.hasGaussianLaw using 1
    funext x
    simp only [happ,Fin.sum_univ_add,Fin.append_left,Fin.append_right,neg_mul,
      Finset.sum_neg_distrib]
    rw [← sub_eq_add_neg,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

end Conditions

/-- **Lemma `lem:paired-oracle`.** In the paired example, starting from the
original independent random intercepts and observation errors:
(O1) the oracle ordering cdf converges uniformly in probability to
`F^O = {G(·−β)+G(·+β)}/2`; (O2) every oracle kernel value converges in
probability to `K^O = p/4`, a symmetric positive semidefinite kernel; (O3)
holds with `ρ₀(s,t) = |F^O(t)−F^O(s)|^{1/2}` (totally bounded) and the error
`2 sup |F_n^O−F^O|`, measurable for the σ-algebra of the ordering vector; and
the oracle limit is represented by `{B(G(t−β))−B(G(t+β))}/2` for a
constructed Brownian motion `B`. -/
theorem paired_oracle_lemma
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace (BoundedProcesses.BoundedPath ℝ)]
    [BorelSpace (BoundedProcesses.BoundedPath ℝ)]
    (X : ℕ × Fin 3 → Ω → ℝ) (hX : ∀ p, Measurable (X p)) (hi : iIndepFun X P)
    (b e : ℝ≥0) (hb : 0 < b) (he : 0 < e)
    (hB : ∀ j, HasLaw (X (j,0)) (gaussianReal 0 b) P)
    (hplus : ∀ j, HasLaw (X (j,1)) (gaussianReal 0 e) P)
    (hminus : ∀ j, HasLaw (X (j,2)) (gaussianReal 0 e) P)
    (a β : ℝ) (hβ : 0 ≤ β) :
    let v : ℝ≥0 := b+e/2
    let w : ℝ≥0 := e/2
    let κ : ℝ := 1-(w:ℝ)/(v:ℝ)
    let vC : ℝ≥0 := NNReal.mk (κ^2) (sq_nonneg κ)*v
    let G := cdf (gaussianReal a vC)
    let M := fun j ω ↦ PairedSampling.pairMean a (fun i ↦ X (j,i) ω)
    let D := fun j ω ↦ PairedSampling.pairDifference β (fun i ↦ X (j,i) ω)
    -- (O1)
    StochasticBounds.Small (fun _ ↦ P) (fun n ω ↦ UniformCDFError.error
      (oracleCDF M D a β v w n ω) (Paired.orderingCDF G β)) ∧
    -- (O2)
    (∀ s t ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ε < |oracleKernelMatrix M D a β v w n ω s t-Paired.oracleKernel G β s t|}) atTop (𝓝 0)) ∧
    (∀ s t, Paired.oracleKernel G β s t = Paired.oracleKernel G β t s) ∧
    (∀ (d : ℕ) (t c : Fin d → ℝ), 0 ≤ ∑ i, ∑ j, c i*c j*Paired.oracleKernel G β (t i) (t j)) ∧
    (∀ s t, Paired.oracleKernel G β s t =
      (gaussianReal a vC).real (Set.Ioc (s-β) (s+β) ∩ Set.Ioc (t-β) (t+β))/4) ∧
    -- (O3)
    GlobalDominationSub (fun _ ↦ P)
      (fun n ↦ MeasurableSpace.comap
        (fun ω ↦ ordering n v w (observations M D n ω) a β) inferInstance)
      (fun n ω s t ↦ Real.sqrt (oracleSemimetricSq M D a β v w n ω s t)) ∧
    -- the oracle limit
    ∃ (P' : Measure (ℕ → ℝ)) (Y : (ℕ → ℝ) → C(Time,ℝ)) (hP' : IsProbabilityMeasure P'),
      letI := hP'
      Measurable Y ∧ HasBrownianLaws (fun x t ↦ Y x t) P' ∧
      let 𝔾 := fun x ↦ pairedPath (fun t ↦ normalTime a vC (t-β))
        (fun t ↦ normalTime a vC (t+β)) (Y x)
      Measurable 𝔾 ∧ IsTightMeasureSet {P'.map 𝔾} ∧
      (∀ t, (∫ x, 𝔾 x t ∂P') = 0) ∧
      (∀ s t, cov[fun x ↦ 𝔾 x s,fun x ↦ 𝔾 x t;P'] = Paired.oracleKernel G β s t) ∧
      (∀ (d : ℕ) (t : Fin d → ℝ) (c : Fin d → ℝ),
        HasGaussianLaw (fun x ↦ ∑ i, c i*𝔾 x (t i)) P') := by
  intro v w κ vC G M D
  obtain ⟨hML,-,hiM,-,-⟩ :=
    PairedSampling.original_array_sampling_laws X hX hi b e hB hplus hminus a β
  have hm (j : ℕ) : Measurable (M j) := by dsimp [M,PairedSampling.pairMean]; fun_prop
  have hd (j : ℕ) : Measurable (D j) := by dsimp [D,PairedSampling.pairDifference]; fun_prop
  have hw : 0 < w := by positivity
  have hgap : w < v := by
    change e/2 < b+e/2
    exact lt_add_of_pos_left _ hb
  obtain ⟨P',Y,hP',hY,hBL,hrep⟩ := oracle_limit_representation a vC β hβ
  let := hP'
  obtain ⟨hmG,htG,hmean,hcov,hgauss⟩ := hrep
  have hpsd (d : ℕ) (t c : Fin d → ℝ) :
      0 ≤ ∑ i, ∑ j, c i*c j*Paired.oracleKernel G β (t i) (t j) := by
    set 𝔾 := fun x ↦ pairedPath (fun t ↦ normalTime a vC (t-β))
      (fun t ↦ normalTime a vC (t+β)) (Y x)
    have hmem (i : Fin d) : MemLp (fun x ↦ c i*𝔾 x (t i)) 2 P' := by
      have h1 := hgauss 1 (fun _ ↦ t i) (fun _ ↦ 1)
      simp only [Finset.univ_unique,Fin.default_eq_zero,Finset.sum_singleton,one_mul] at h1
      exact h1.memLp_two.const_mul (c i)
    have hvar := variance_fun_sum (μ := P') hmem
    have heq : ∑ i, ∑ j, c i*c j*Paired.oracleKernel G β (t i) (t j) =
        ∑ i, ∑ j, cov[fun x ↦ c i*𝔾 x (t i),fun x ↦ c j*𝔾 x (t j);P'] := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [covariance_const_mul_left,covariance_const_mul_right,hcov]
      ring
    rw [heq,← hvar]
    exact variance_nonneg _ _
  exact ⟨oracle_cdf_small M D a β v w hm hd hw hgap hβ hiM hML,
    oracle_kernel_in_probability M D a β v w hm hd hw hgap hβ hiM hML,
    oracle_kernel_symmetric G β,hpsd,oracle_kernel_eq_quarter_p a vC β,
    oracle_global_domination M D a β v w hm hd hw hgap hβ hiM hML,
    P',Y,hP',hY,hBL,hmG,htG,hmean,hcov,hgauss⟩

end PairedOracleConditions
end ResidualProcesses
