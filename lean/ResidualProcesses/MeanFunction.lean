import ResidualProcesses.RandomLMMKernels
import ResidualProcesses.QuinticSmoothing
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-! Mean functions of residual processes under Gaussian alternatives
(Proposition `prop:mean-function`). The core is Stein's identity for
linear functionals of a standard normal vector. -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped NNReal ENNReal BigOperators Real MatrixOrder

namespace ResidualProcesses
namespace MeanFunction

open RandomLMMKernels GeneralProjection LMMOracle GaussianMatrixLaws

/-! ### One-dimensional Gaussian identities -/

section Gaussian1D

variable (v : ℝ≥0)

lemma gaussianPDFReal_zero_eq (x : ℝ) :
    gaussianPDFReal 0 v x = (√(2*π*v))⁻¹ * rexp (-(2*(v:ℝ))⁻¹ * x^2) := by
  simp only [gaussianPDFReal, sub_zero]
  congr 2
  ring

lemma tendsto_gaussianPDFReal_zero (hv : v ≠ 0) :
    Tendsto (gaussianPDFReal 0 v) (cocompact ℝ) (𝓝 0) := by
  have hv' : (0:ℝ) < v := by positivity
  have h := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact
    (a := (2*v)⁻¹) (by positivity) 0).const_mul (√(2*π*v))⁻¹
  rw [mul_zero] at h
  refine h.congr (fun x ↦ ?_)
  rw [gaussianPDFReal_zero_eq, Real.rpow_zero, one_mul]

lemma hasDerivAt_gaussianPDFReal (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 v) (-(x / v) * gaussianPDFReal 0 v x) x := by
  have hv' : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  have h1 : HasDerivAt (fun y : ℝ ↦ -(y - 0)^2/(2*v))
      (-((2:ℕ) * (x - 0)^(2-1) * 1)/(2*v)) x :=
    (((hasDerivAt_id x).sub_const 0).pow 2).neg.div_const (2*v)
  have h2 := (h1.exp).const_mul (√(2*π*v))⁻¹
  convert h2 using 1
  · funext y
    simp [gaussianPDFReal]
  · simp only [gaussianPDFReal]
    field_simp
    ring

lemma hasDerivAt_neg_var_pdf (hv : v ≠ 0) (x : ℝ) :
    HasDerivAt (fun y ↦ -(v:ℝ) * gaussianPDFReal 0 v y) (x * gaussianPDFReal 0 v x) x := by
  have hv' : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  have := (hasDerivAt_gaussianPDFReal v hv x).const_mul (-(v:ℝ))
  convert this using 1
  field_simp

lemma integrable_mul_pdf (hv : v ≠ 0) :
    Integrable (fun x ↦ x * gaussianPDFReal 0 v x) := by
  have hv' : (0:ℝ) < v := by positivity
  have h := (integrable_mul_exp_neg_mul_sq (b := (2*v)⁻¹) (by positivity)).const_mul (√(2*π*v))⁻¹
  refine h.congr (ae_of_all _ (fun x ↦ ?_))
  beta_reduce
  rw [gaussianPDFReal_zero_eq]
  ring

lemma tendsto_neg_var_pdf_atBot (hv : v ≠ 0) :
    Tendsto (fun y ↦ -(v:ℝ) * gaussianPDFReal 0 v y) atBot (𝓝 0) := by
  have h := ((tendsto_gaussianPDFReal_zero v hv).const_mul (-(v:ℝ))).mono_left
    atBot_le_cocompact
  simpa only [mul_zero] using h

lemma threshold_add_eq_indicator (c t : ℝ) :
    (fun x ↦ gaussianPDFReal 0 v x • (x * threshold (c + x) t)) =
      Set.indicator (Set.Iic (t - c)) (fun x ↦ x * gaussianPDFReal 0 v x) := by
  funext x
  simp only [threshold, Set.indicator, Set.mem_Iic, smul_eq_mul]
  by_cases h : c + x ≤ t
  · have h' : x ≤ t - c := by linarith
    simp [h, h']
    ring
  · have h' : ¬ x ≤ t - c := by intro h'; exact h (by linarith)
    simp [h, h']

/-- The one-dimensional indicator identity `∫ x 1{c + x ≤ t} dN(0,v) = -v φ_v(t - c)`. -/
lemma integral_mul_threshold_gaussian (hv : v ≠ 0) (c t : ℝ) :
    ∫ x, x * threshold (c + x) t ∂gaussianReal 0 v = -(v:ℝ) * gaussianPDFReal 0 v (t - c) := by
  rw [integral_gaussianReal_eq_integral_smul hv, threshold_add_eq_indicator v c t,
    integral_indicator measurableSet_Iic,
    integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ ↦ hasDerivAt_neg_var_pdf v hv x)
      (integrable_mul_pdf v hv).integrableOn (tendsto_neg_var_pdf_atBot v hv)]
  simp

lemma hasDerivAt_shift (g g' : ℝ → ℝ) (hg : ∀ x, HasDerivAt g (g' x) x) (c t x : ℝ) :
    HasDerivAt (fun x ↦ g (c + x - t)) (g' (c + x - t)) x := by
  have h : HasDerivAt (fun x : ℝ ↦ c + x - t) 1 x := ((hasDerivAt_id x).const_add c).sub_const t
  have := (hg (c + x - t)).comp x h
  rw [mul_one] at this
  exact this

/-- The one-dimensional smooth identity `∫ x g(c + x - t) dN(0,v) = v ∫ g'(c + x - t) dN(0,v)`. -/
lemma integral_mul_smooth_gaussian (hv : v ≠ 0) (c t : ℝ) (g g' : ℝ → ℝ)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hgb : ∃ C, ∀ x, |g x| ≤ C)
    (hg'b : ∃ C, ∀ x, |g' x| ≤ C) (hg'c : Continuous g') :
    ∫ x, x * g (c + x - t) ∂gaussianReal 0 v = v * ∫ x, g' (c + x - t) ∂gaussianReal 0 v := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 (fun x ↦ (hg x).continuousAt)
  obtain ⟨C, hC⟩ := hgb
  obtain ⟨C', hC'⟩ := hg'b
  have hu : ∀ x, HasDerivAt (fun x ↦ g (c + x - t)) (g' (c + x - t)) x := hasDerivAt_shift g g' hg c t
  have hmu : AEStronglyMeasurable (fun x ↦ g (c + x - t)) volume :=
    (hgc.comp (by fun_prop : Continuous (fun x : ℝ ↦ c + x - t))).aestronglyMeasurable
  have hmu' : AEStronglyMeasurable (fun x ↦ g' (c + x - t)) volume :=
    (hg'c.comp (by fun_prop : Continuous (fun x : ℝ ↦ c + x - t))).aestronglyMeasurable
  have hbu : ∀ᵐ x ∂volume, ‖g (c + x - t)‖ ≤ C := ae_of_all _ (fun x ↦ by simpa using hC (c + x - t))
  have hbu' : ∀ᵐ x ∂volume, ‖g' (c + x - t)‖ ≤ C' :=
    ae_of_all _ (fun x ↦ by simpa using hC' (c + x - t))
  have hpdf : Integrable (fun x ↦ -(v:ℝ) * gaussianPDFReal 0 v x) :=
    (integrable_gaussianPDFReal 0 v).const_mul _
  have huv' : Integrable (fun x ↦ g (c + x - t) * (x * gaussianPDFReal 0 v x)) :=
    (integrable_mul_pdf v hv).bdd_mul hmu hbu
  have hu'v : Integrable (fun x ↦ g' (c + x - t) * (-(v:ℝ) * gaussianPDFReal 0 v x)) :=
    hpdf.bdd_mul hmu' hbu'
  have huv : Integrable (fun x ↦ g (c + x - t) * (-(v:ℝ) * gaussianPDFReal 0 v x)) :=
    hpdf.bdd_mul hmu hbu
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ ↦ hu x)
    (fun x _ ↦ hasDerivAt_neg_var_pdf v hv x) huv' hu'v huv
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
  have e1 : (fun x ↦ gaussianPDFReal 0 v x • (x * g (c + x - t))) =
      fun x ↦ g (c + x - t) * (x * gaussianPDFReal 0 v x) := by
    funext x
    simp only [smul_eq_mul]
    ring
  have e2 : (fun x ↦ g' (c + x - t) * (-(v:ℝ) * gaussianPDFReal 0 v x)) =
      fun x ↦ (-(v:ℝ)) * (gaussianPDFReal 0 v x • g' (c + x - t)) := by
    funext x
    simp only [smul_eq_mul]
    ring
  rw [e1, key, e2, integral_const_mul]
  ring

end Gaussian1D

/-! ### Stein's identity for linear functionals of a standard normal vector -/

section Stein

variable {ι : Type*} [Fintype ι]

lemma measurable_dot (a : ι → ℝ) : Measurable (fun ξ : ι → ℝ ↦ a ⬝ᵥ ξ) := by
  unfold dotProduct
  exact Finset.measurable_sum _ (fun i _ ↦ by fun_prop)

lemma standard_gaussian : HasGaussianLaw (fun z : ι → ℝ ↦ z) (standardNormalLaw ι) :=
  iIndepFun.hasGaussianLaw (fun i ↦ (standard_normal_coordinate_law i).hasGaussianLaw)
    (standard_normal_independent ι)

lemma dot_gaussian (a : ι → ℝ) : HasGaussianLaw (fun ξ : ι → ℝ ↦ a ⬝ᵥ ξ) (standardNormalLaw ι) :=
  EmpiricalBridge.weighted_normal_gaussian (fun i (z : ι → ℝ) ↦ z i)
    (standard_normal_independent ι) standard_normal_coordinate_law a

lemma integrable_dot (a : ι → ℝ) : Integrable (fun ξ : ι → ℝ ↦ a ⬝ᵥ ξ) (standardNormalLaw ι) :=
  (dot_gaussian a).integrable

lemma integral_dot (a : ι → ℝ) : ∫ ξ, a ⬝ᵥ ξ ∂standardNormalLaw ι = 0 := by
  unfold dotProduct
  rw [integral_finsetSum _ (fun i _ ↦
    ((standard_normal_coordinate_law (ι := ι) i).hasGaussianLaw.integrable.const_mul (a i)))]
  have hm (i : ι) : ∫ z : ι → ℝ, z i ∂standardNormalLaw ι = 0 := by
    rw [(standard_normal_coordinate_law i).integral_eq]
    simp
  simp only [integral_const_mul, hm, mul_zero, sum_const_zero]

lemma dot_covariance (a b : ι → ℝ) :
    cov[fun ξ : ι → ℝ ↦ a ⬝ᵥ ξ, fun ξ ↦ b ⬝ᵥ ξ; standardNormalLaw ι] = a ⬝ᵥ b :=
  EmpiricalBridge.weighted_normal_covariance (fun i (z : ι → ℝ) ↦ z i)
    (standard_normal_independent ι) standard_normal_coordinate_law a b

lemma dot_variance (a : ι → ℝ) :
    Var[fun ξ : ι → ℝ ↦ a ⬝ᵥ ξ; standardNormalLaw ι] = a ⬝ᵥ a := by
  rw [← covariance_self (measurable_dot a).aemeasurable]
  exact dot_covariance a a

lemma dot_law (a : ι → ℝ) :
    HasLaw (fun ξ : ι → ℝ ↦ a ⬝ᵥ ξ) (gaussianReal 0 (a ⬝ᵥ a).toNNReal) (standardNormalLaw ι) where
  aemeasurable := (measurable_dot a).aemeasurable
  map_eq := by rw [(dot_gaussian a).map_eq_gaussianReal, integral_dot, dot_variance]

/-- The dot product with a fixed vector as a continuous linear map. -/
noncomputable def dotCLM (a : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, a i • ContinuousLinearMap.proj i

lemma dotCLM_apply (a z : ι → ℝ) : dotCLM a z = a ⬝ᵥ z := by
  simp [dotCLM, dotProduct]

lemma dot_pair_gaussian (a b : ι → ℝ) :
    HasGaussianLaw (fun ξ : ι → ℝ ↦ (a ⬝ᵥ ξ, b ⬝ᵥ ξ)) (standardNormalLaw ι) := by
  have h := (standard_gaussian (ι := ι)).map_fun ((dotCLM a).prod (dotCLM b))
  simpa only [ContinuousLinearMap.prod_apply, dotCLM_apply] using h

lemma dot_indep (a b : ι → ℝ) (h : a ⬝ᵥ b = 0) :
    IndepFun (fun ξ : ι → ℝ ↦ a ⬝ᵥ ξ) (fun ξ ↦ b ⬝ᵥ ξ) (standardNormalLaw ι) :=
  (dot_pair_gaussian a b).indepFun_of_covariance_eq_zero (by rw [dot_covariance, h])

lemma integral_comp_dot (b : ι → ℝ) (F : ℝ → ℝ) (hF : Measurable F) :
    ∫ ξ, F (b ⬝ᵥ ξ) ∂standardNormalLaw ι = ∫ x, F x ∂gaussianReal 0 (b ⬝ᵥ b).toNNReal :=
  (dot_law b).integral_comp hF.aestronglyMeasurable

lemma dotProduct_self_pos {b : ι → ℝ} (hb : b ≠ 0) : 0 < b ⬝ᵥ b := by
  rcases (Finset.sum_nonneg (fun i _ ↦ mul_self_nonneg (b i)) :
    (0:ℝ) ≤ b ⬝ᵥ b).lt_or_eq with h | h
  · exact h
  · exact absurd (dotProduct_self_eq_zero.1 h.symm) hb

lemma integral_perp_mul (a b : ι → ℝ) (h : a ⬝ᵥ b = 0) (F : ℝ → ℝ) (hF : Measurable F) :
    ∫ ξ, (a ⬝ᵥ ξ) * F (b ⬝ᵥ ξ) ∂standardNormalLaw ι = 0 := by
  have hi := (dot_indep a b h).comp measurable_id hF
  have := hi.integral_mul_eq_mul_integral (measurable_dot a).aestronglyMeasurable
    (hF.comp (measurable_dot b)).aestronglyMeasurable
  simp only [Function.comp_def, id] at this
  change ∫ ξ, (a ⬝ᵥ ξ) * F (b ⬝ᵥ ξ) ∂standardNormalLaw ι = _ at this
  rw [this, integral_dot, zero_mul]

/-- Reduction of `E[(a·ξ) F(b·ξ)]` to a one-dimensional Gaussian integral. -/
lemma stein_reduce (a b : ι → ℝ) (hb : b ≠ 0) (F : ℝ → ℝ) (hF : Measurable F)
    (hFb : ∃ C, ∀ x, |F x| ≤ C) :
    ∫ ξ, (a ⬝ᵥ ξ) * F (b ⬝ᵥ ξ) ∂standardNormalLaw ι =
      (a ⬝ᵥ b) / (b ⬝ᵥ b) * ∫ x, x * F x ∂gaussianReal 0 (b ⬝ᵥ b).toNNReal := by
  obtain ⟨C, hC⟩ := hFb
  have hs : 0 < b ⬝ᵥ b := dotProduct_self_pos hb
  set l := (a ⬝ᵥ b) / (b ⬝ᵥ b) with hl
  set a' := a - l • b with ha'
  have hdecomp : ∀ ξ, a ⬝ᵥ ξ = l * (b ⬝ᵥ ξ) + a' ⬝ᵥ ξ := by
    intro ξ
    simp only [ha', sub_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  have hperp : a' ⬝ᵥ b = 0 := by
    simp only [ha', sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [hl, div_mul_cancel₀ _ hs.ne', sub_self]
  have hbd : ∀ᵐ ξ ∂standardNormalLaw ι, ‖F (b ⬝ᵥ ξ)‖ ≤ C :=
    ae_of_all _ (fun ξ ↦ by simpa using hC (b ⬝ᵥ ξ))
  have hmF : AEStronglyMeasurable (fun ξ : ι → ℝ ↦ F (b ⬝ᵥ ξ)) (standardNormalLaw ι) :=
    (hF.comp (measurable_dot b)).aestronglyMeasurable
  have hint1 : Integrable (fun ξ : ι → ℝ ↦ (b ⬝ᵥ ξ) * F (b ⬝ᵥ ξ)) (standardNormalLaw ι) :=
    (integrable_dot b).mul_bdd hmF hbd
  have hint2 : Integrable (fun ξ : ι → ℝ ↦ (a' ⬝ᵥ ξ) * F (b ⬝ᵥ ξ)) (standardNormalLaw ι) :=
    (integrable_dot a').mul_bdd hmF hbd
  have e : (fun ξ : ι → ℝ ↦ (a ⬝ᵥ ξ) * F (b ⬝ᵥ ξ)) =
      fun ξ ↦ l * ((b ⬝ᵥ ξ) * F (b ⬝ᵥ ξ)) + (a' ⬝ᵥ ξ) * F (b ⬝ᵥ ξ) := by
    funext ξ
    rw [hdecomp ξ]
    ring
  rw [e, integral_add (hint1.const_mul l) hint2, integral_const_mul, integral_perp_mul a' b hperp F hF,
    add_zero, integral_comp_dot b (fun x ↦ x * F x) (measurable_id.mul hF)]

lemma measurable_threshold_add (c t : ℝ) : Measurable (fun x : ℝ ↦ threshold (c + x) t) := by
  unfold threshold
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const
    measurable_const

lemma abs_threshold_le (x t : ℝ) : |threshold x t| ≤ 1 := by
  unfold threshold
  split_ifs <;> norm_num

/-- **Proposition `prop:mean-function`**, core Stein identity (indicator case):
for a standard normal vector `ξ`, `E[(a·ξ) 1{c + b·ξ ≤ t}] = -(a·b) φ_{c, b·b}(t)`. -/
theorem stein_indicator (a b : ι → ℝ) (c t : ℝ) :
    ∫ ξ, (a ⬝ᵥ ξ) * threshold (c + b ⬝ᵥ ξ) t ∂standardNormalLaw ι =
      -(a ⬝ᵥ b) * gaussianPDFReal c (b ⬝ᵥ b).toNNReal t := by
  by_cases hb : b = 0
  · subst hb
    simp only [zero_dotProduct, dotProduct_zero, add_zero, integral_mul_const, integral_dot,
      zero_mul, neg_zero]
  · have hs : 0 < b ⬝ᵥ b := dotProduct_self_pos hb
    have hv : (b ⬝ᵥ b).toNNReal ≠ 0 := (Real.toNNReal_pos.2 hs).ne'
    have hvc : ((b ⬝ᵥ b).toNNReal : ℝ) = b ⬝ᵥ b := Real.coe_toNNReal _ hs.le
    rw [stein_reduce a b hb (fun x ↦ threshold (c + x) t) (measurable_threshold_add c t)
      ⟨1, fun x ↦ abs_threshold_le _ _⟩, integral_mul_threshold_gaussian _ hv c t,
      gaussianPDFReal_sub, zero_add, hvc]
    field_simp

/-- **Proposition `prop:mean-function`**, core Stein identity (smooth case):
for a standard normal vector `ξ`, `E[(a·ξ) g(c + b·ξ - t)] = (a·b) E[g'(c + b·ξ - t)]`. -/
theorem stein_smooth (a b : ι → ℝ) (c t : ℝ) (g g' : ℝ → ℝ)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hgb : ∃ C, ∀ x, |g x| ≤ C)
    (hg'b : ∃ C, ∀ x, |g' x| ≤ C) (hg'c : Continuous g') :
    ∫ ξ, (a ⬝ᵥ ξ) * g (c + b ⬝ᵥ ξ - t) ∂standardNormalLaw ι =
      (a ⬝ᵥ b) * ∫ ξ, g' (c + b ⬝ᵥ ξ - t) ∂standardNormalLaw ι := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 (fun x ↦ (hg x).continuousAt)
  by_cases hb : b = 0
  · subst hb
    simp only [zero_dotProduct, dotProduct_zero, add_zero, integral_mul_const, integral_dot,
      zero_mul]
  · have hs : 0 < b ⬝ᵥ b := dotProduct_self_pos hb
    have hv : (b ⬝ᵥ b).toNNReal ≠ 0 := (Real.toNNReal_pos.2 hs).ne'
    have hvc : ((b ⬝ᵥ b).toNNReal : ℝ) = b ⬝ᵥ b := Real.coe_toNNReal _ hs.le
    obtain ⟨C, hC⟩ := hgb
    rw [stein_reduce a b hb (fun x ↦ g (c + x - t))
      (hgc.measurable.comp (by fun_prop)) ⟨C, fun x ↦ hC _⟩,
      integral_mul_smooth_gaussian _ hv c t g g' hg ⟨C, hC⟩ hg'b hg'c, hvc,
      integral_comp_dot b (fun x ↦ g' (c + x - t)) (hg'c.measurable.comp (by fun_prop))]
    field_simp

end Stein

/-! ### Mean functions of the residual processes -/

section MeanFunctions

variable {n : ℕ} {κ : Type*} [Fintype κ]

/-- Residual at the pseudo-true parameters: `e*(ξ) = σ⁻¹ B (μ - Xβ + Ω^{1/2} ξ)`. -/
noncomputable def residual (B Ω : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) κ ℝ) (β : κ → ℝ)
    (μ : Fin n → ℝ) (σ : ℝ) (ξ : Fin n → ℝ) : Fin n → ℝ :=
  σ⁻¹ • (B *ᵥ (μ - X *ᵥ β + CFC.sqrt Ω *ᵥ ξ))

/-- Fitted (ordering) values: `y*(ξ) = Xβ + J (μ - Xβ + Ω^{1/2} ξ)`. -/
noncomputable def fitted (J Ω : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) κ ℝ) (β : κ → ℝ)
    (μ : Fin n → ℝ) (ξ : Fin n → ℝ) : Fin n → ℝ :=
  X *ᵥ β + J *ᵥ (μ - X *ᵥ β + CFC.sqrt Ω *ᵥ ξ)

/-- Bias vector `w = σ⁻¹ B (μ - Xβ)`. -/
noncomputable def bias (B : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) κ ℝ) (β : κ → ℝ)
    (μ : Fin n → ℝ) (σ : ℝ) : Fin n → ℝ :=
  σ⁻¹ • (B *ᵥ (μ - X *ᵥ β))

/-- Mark–ordering covariance `γ_i = σ⁻¹ (B Ω Jᵀ)_{ii}`. -/
noncomputable def markCovariance (B J Ω : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (i : Fin n) : ℝ :=
  σ⁻¹ * (B * Ω * J.transpose) i i

/-- Mean `ν_i` of the ordering value `y*_i`. -/
noncomputable def condMean (J : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) κ ℝ) (β : κ → ℝ)
    (μ : Fin n → ℝ) (i : Fin n) : ℝ :=
  (X *ᵥ β + J *ᵥ (μ - X *ᵥ β)) i

/-- Variance `s²_i = (J Ω Jᵀ)_{ii}` of the ordering value `y*_i`. -/
noncomputable def condVariance (J Ω : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  (J * Ω * J.transpose) i i

/-- The mean function `m(t) = n⁻¹ ∑ᵢ E[g(y*_i - t) e*_i]` under the standard normal law. -/
noncomputable def meanFunction (g : ℝ → ℝ) (B J Ω : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) κ ℝ) (β : κ → ℝ) (μ : Fin n → ℝ) (σ : ℝ) (t : ℝ) : ℝ :=
  (∑ i, ∫ ξ, g (fitted J Ω X β μ ξ i - t) * residual B Ω X β μ σ ξ i
    ∂standardNormalLaw (Fin n)) / n

/-- Row `i` of `σ⁻¹ B Ω^{1/2}`: the mark's linear coefficient. -/
noncomputable def aRow (B Ω : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) (i : Fin n) : Fin n → ℝ :=
  σ⁻¹ • (B * CFC.sqrt Ω) i

/-- Row `i` of `J Ω^{1/2}`: the ordering's linear coefficient. -/
noncomputable def bRow (J Ω : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : Fin n → ℝ :=
  (J * CFC.sqrt Ω) i

lemma mulVec_apply' (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (i : Fin n) :
    (M *ᵥ v) i = M i ⬝ᵥ v := rfl

lemma residual_coord (B Ω : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) κ ℝ) (β : κ → ℝ)
    (μ : Fin n → ℝ) (σ : ℝ) (ξ : Fin n → ℝ) (i : Fin n) :
    residual B Ω X β μ σ ξ i = bias B X β μ σ i + aRow B Ω σ i ⬝ᵥ ξ := by
  simp only [residual, bias, aRow, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Pi.add_apply, mulVec_apply', smul_dotProduct]
  ring

lemma fitted_coord (J Ω : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) κ ℝ) (β : κ → ℝ)
    (μ : Fin n → ℝ) (ξ : Fin n → ℝ) (i : Fin n) :
    fitted J Ω X β μ ξ i = condMean J X β μ i + bRow J Ω i ⬝ᵥ ξ := by
  simp only [fitted, condMean, bRow, Matrix.mulVec_add, Matrix.mulVec_mulVec, Pi.add_apply,
    mulVec_apply']
  ring

lemma row_dot_row (M N : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    M i ⬝ᵥ N j = (M * N.transpose) i j := by
  simp [Matrix.mul_apply, dotProduct]

lemma aRow_dot_bRow (B J Ω : Matrix (Fin n) (Fin n) ℝ) (hΩ : Ω.PosSemidef) (σ : ℝ) (i : Fin n) :
    aRow B Ω σ i ⬝ᵥ bRow J Ω i = markCovariance B J Ω σ i := by
  have h : (B * CFC.sqrt Ω) * (J * CFC.sqrt Ω).transpose = B * Ω * J.transpose := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc B, sqrt_gram Ω hΩ]
  simp only [aRow, bRow, markCovariance, smul_dotProduct, smul_eq_mul, row_dot_row, h]

lemma bRow_dot_bRow (J Ω : Matrix (Fin n) (Fin n) ℝ) (hΩ : Ω.PosSemidef) (i : Fin n) :
    bRow J Ω i ⬝ᵥ bRow J Ω i = condVariance J Ω i := by
  have h : (J * CFC.sqrt Ω) * (J * CFC.sqrt Ω).transpose = J * Ω * J.transpose := by
    rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc J, sqrt_gram Ω hΩ]
  simp only [bRow, condVariance, row_dot_row, h]

lemma threshold_sub_zero (y t : ℝ) : threshold (y - t) 0 = threshold y t := by
  simp [threshold]

lemma integral_threshold_dot (m : ℝ) (b : Fin n → ℝ) (t : ℝ) :
    ∫ ξ, threshold (m + b ⬝ᵥ ξ) t ∂standardNormalLaw (Fin n) =
      (standardNormalLaw (Fin n)).real {ξ | m + b ⬝ᵥ ξ ≤ t} := by
  have hs : MeasurableSet {ξ : Fin n → ℝ | m + b ⬝ᵥ ξ ≤ t} :=
    measurableSet_le (measurable_const.add (measurable_dot b)) measurable_const
  have e : (fun ξ : Fin n → ℝ ↦ threshold (m + b ⬝ᵥ ξ) t) =
      Set.indicator {ξ | m + b ⬝ᵥ ξ ≤ t} 1 := by
    funext ξ
    simp only [threshold, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  rw [e, integral_indicator_one hs]

lemma coord_integral_indicator (w m : ℝ) (a b : Fin n → ℝ) (t : ℝ) :
    ∫ ξ, threshold (m + b ⬝ᵥ ξ) t * (w + a ⬝ᵥ ξ) ∂standardNormalLaw (Fin n) =
      w * (standardNormalLaw (Fin n)).real {ξ | m + b ⬝ᵥ ξ ≤ t}
        - (a ⬝ᵥ b) * gaussianPDFReal m (b ⬝ᵥ b).toNNReal t := by
  have hm : AEStronglyMeasurable (fun ξ : Fin n → ℝ ↦ threshold (m + b ⬝ᵥ ξ) t)
      (standardNormalLaw (Fin n)) :=
    ((measurable_threshold_add m t).comp (measurable_dot b)).aestronglyMeasurable
  have hb : ∀ᵐ ξ ∂standardNormalLaw (Fin n), ‖threshold (m + b ⬝ᵥ ξ) t‖ ≤ 1 :=
    ae_of_all _ (fun ξ ↦ by simpa using abs_threshold_le (m + b ⬝ᵥ ξ) t)
  have h1 : Integrable (fun ξ : Fin n → ℝ ↦ threshold (m + b ⬝ᵥ ξ) t * w)
      (standardNormalLaw (Fin n)) := (integrable_const w).bdd_mul hm hb
  have h2 : Integrable (fun ξ : Fin n → ℝ ↦ (a ⬝ᵥ ξ) * threshold (m + b ⬝ᵥ ξ) t)
      (standardNormalLaw (Fin n)) := (integrable_dot a).mul_bdd hm hb
  have e : (fun ξ : Fin n → ℝ ↦ threshold (m + b ⬝ᵥ ξ) t * (w + a ⬝ᵥ ξ)) =
      fun ξ ↦ threshold (m + b ⬝ᵥ ξ) t * w + (a ⬝ᵥ ξ) * threshold (m + b ⬝ᵥ ξ) t := by
    funext ξ
    ring
  rw [e, integral_add h1 h2, integral_mul_const, integral_threshold_dot, stein_indicator]
  ring

lemma coord_integral_smooth (w m : ℝ) (a b : Fin n → ℝ) (t : ℝ) (g g' : ℝ → ℝ)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hgb : ∃ C, ∀ x, |g x| ≤ C)
    (hg'b : ∃ C, ∀ x, |g' x| ≤ C) (hg'c : Continuous g') :
    ∫ ξ, g (m + b ⬝ᵥ ξ - t) * (w + a ⬝ᵥ ξ) ∂standardNormalLaw (Fin n) =
      w * ∫ ξ, g (m + b ⬝ᵥ ξ - t) ∂standardNormalLaw (Fin n)
        + (a ⬝ᵥ b) * ∫ ξ, g' (m + b ⬝ᵥ ξ - t) ∂standardNormalLaw (Fin n) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 (fun x ↦ (hg x).continuousAt)
  obtain ⟨C, hC⟩ := hgb
  have hlin : Measurable (fun ξ : Fin n → ℝ ↦ m + b ⬝ᵥ ξ - t) :=
    (measurable_const.add (measurable_dot b)).sub measurable_const
  have hm : AEStronglyMeasurable (fun ξ : Fin n → ℝ ↦ g (m + b ⬝ᵥ ξ - t))
      (standardNormalLaw (Fin n)) := (hgc.measurable.comp hlin).aestronglyMeasurable
  have hb : ∀ᵐ ξ ∂standardNormalLaw (Fin n), ‖g (m + b ⬝ᵥ ξ - t)‖ ≤ C :=
    ae_of_all _ (fun ξ ↦ by simpa using hC (m + b ⬝ᵥ ξ - t))
  have h1 : Integrable (fun ξ : Fin n → ℝ ↦ g (m + b ⬝ᵥ ξ - t) * w)
      (standardNormalLaw (Fin n)) := (integrable_const w).bdd_mul hm hb
  have h2 : Integrable (fun ξ : Fin n → ℝ ↦ (a ⬝ᵥ ξ) * g (m + b ⬝ᵥ ξ - t))
      (standardNormalLaw (Fin n)) := (integrable_dot a).mul_bdd hm hb
  have e : (fun ξ : Fin n → ℝ ↦ g (m + b ⬝ᵥ ξ - t) * (w + a ⬝ᵥ ξ)) =
      fun ξ ↦ g (m + b ⬝ᵥ ξ - t) * w + (a ⬝ᵥ ξ) * g (m + b ⬝ᵥ ξ - t) := by
    funext ξ
    ring
  rw [e, integral_add h1 h2, integral_mul_const, stein_smooth a b m t g g' hg ⟨C, hC⟩ hg'b hg'c]
  ring

variable (B J Ω : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) κ ℝ) (β : κ → ℝ)
  (μ : Fin n → ℝ) (σ : ℝ)

/-- **Proposition `prop:mean-function`**, main formula (indicator weight `g = 1{· ≤ 0}`):
`m(t) = n⁻¹ ∑ᵢ [wᵢ P(y*_i ≤ t) - γᵢ φ_{νᵢ, s²ᵢ}(t)]`. -/
theorem mean_function_indicator (hΩ : Ω.PosSemidef) (t : ℝ) :
    meanFunction (fun x ↦ threshold x 0) B J Ω X β μ σ t =
      (∑ i, (bias B X β μ σ i * (standardNormalLaw (Fin n)).real {ξ | fitted J Ω X β μ ξ i ≤ t}
        - markCovariance B J Ω σ i *
          gaussianPDFReal (condMean J X β μ i) (condVariance J Ω i).toNNReal t)) / n := by
  unfold meanFunction
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [threshold_sub_zero, fitted_coord, residual_coord]
  rw [coord_integral_indicator, aRow_dot_bRow B J Ω hΩ, bRow_dot_bRow J Ω hΩ]

/-- **Proposition `prop:mean-function`**, main formula (smooth weight):
`m(t) = n⁻¹ ∑ᵢ [wᵢ E g(y*_i - t) + γᵢ E g'(y*_i - t)]`, i.e. `-γᵢ κᵢ(t)` with
`κᵢ(t) = -E g'(y*_i - t)`. -/
theorem mean_function_smooth (hΩ : Ω.PosSemidef) (g g' : ℝ → ℝ)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hgb : ∃ C, ∀ x, |g x| ≤ C)
    (hg'b : ∃ C, ∀ x, |g' x| ≤ C) (hg'c : Continuous g') (t : ℝ) :
    meanFunction g B J Ω X β μ σ t =
      (∑ i, (bias B X β μ σ i * ∫ ξ, g (fitted J Ω X β μ ξ i - t) ∂standardNormalLaw (Fin n)
        + markCovariance B J Ω σ i *
          ∫ ξ, g' (fitted J Ω X β μ ξ i - t) ∂standardNormalLaw (Fin n))) / n := by
  unfold meanFunction
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [fitted_coord, residual_coord]
  rw [coord_integral_smooth _ _ _ _ _ g g' hg hgb hg'b hg'c, aRow_dot_bRow B J Ω hΩ]

/-! ### The quintic smoothing weight -/

open QuinticSmoothing in
lemma sigma_hasDerivAt (lam x : ℝ) :
    HasDerivAt (sigma lam) (lam * baseFirst (lam * x)) x := by
  have h := (base_hasDerivAt (lam * x)).comp x ((hasDerivAt_id x).const_mul lam)
  exact h.congr_deriv (by simp [mul_comm])

open QuinticSmoothing in
lemma first_ge (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : -30 ≤ first x := by
  have hx1 : x^2 ≤ 1 := by nlinarith
  have hx2 : (1 - x)^2 ≤ 1 := by nlinarith
  have hx3 : x^2 * (1 - x)^2 ≤ 1 := by
    have := mul_le_mul hx1 hx2 (sq_nonneg _) zero_le_one
    linarith
  have heq : first x = -30 * (x^2 * (1 - x)^2) := by unfold first; ring
  rw [heq]
  linarith

open QuinticSmoothing in
lemma abs_baseFirst_le (x : ℝ) : |baseFirst x| ≤ 30 := by
  unfold baseFirst SmoothSplice.splice
  split_ifs with h0 h1
  · simp
  · rw [abs_le]
    exact ⟨first_ge x (le_of_not_ge h0) h1, by linarith [first_nonpos x]⟩
  · simp

open QuinticSmoothing in
lemma baseFirst_continuous : Continuous baseFirst :=
  continuous_iff_continuousAt.2 (fun x ↦ (base_first_hasDerivAt x).continuousAt)

open QuinticSmoothing in
lemma abs_sigma_le (lam x : ℝ) : |sigma lam x| ≤ 1 := by
  obtain ⟨h0, h1⟩ := base_bounds (lam * x)
  exact abs_le.2 ⟨by unfold sigma; linarith, h1⟩

open QuinticSmoothing in
/-- **Proposition `prop:mean-function`**, main formula for the paper's quintic weight
`σ_λ(x) = base(λ x)`, whose derivative is `λ baseFirst(λ x)`. -/
theorem mean_function_quintic (hΩ : Ω.PosSemidef) (lam t : ℝ) :
    meanFunction (sigma lam) B J Ω X β μ σ t =
      (∑ i, (bias B X β μ σ i * ∫ ξ, sigma lam (fitted J Ω X β μ ξ i - t) ∂standardNormalLaw (Fin n)
        + markCovariance B J Ω σ i *
          ∫ ξ, lam * baseFirst (lam * (fitted J Ω X β μ ξ i - t)) ∂standardNormalLaw (Fin n))) / n := by
  apply mean_function_smooth B J Ω X β μ σ hΩ (sigma lam) (fun x ↦ lam * baseFirst (lam * x))
    (sigma_hasDerivAt lam) ⟨1, abs_sigma_le lam⟩ ⟨|lam| * 30, fun x ↦ ?_⟩
    (continuous_const.mul (baseFirst_continuous.comp (continuous_const.mul continuous_id)))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_baseFirst_le _) (abs_nonneg _)

/-! ### Part (a): the F process (`J = 0`) -/

/-- **Proposition `prop:mean-function`**, part (a): for the F process (`J = 0`) the mean
function is `n⁻¹ ∑ᵢ wᵢ g((Xβ*)ᵢ - t)`, for every weight `g`. -/
theorem fixed_effect_mean_function (g : ℝ → ℝ) (t : ℝ) :
    meanFunction g B 0 Ω X β μ σ t = (∑ i, bias B X β μ σ i * g ((X *ᵥ β) i - t)) / n := by
  unfold meanFunction
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hf : ∀ ξ, fitted 0 Ω X β μ ξ i = (X *ᵥ β) i := by
    intro ξ
    simp [fitted]
  simp_rw [hf, residual_coord]
  rw [integral_const_mul, integral_add (integrable_const _) (integrable_dot _), integral_dot,
    integral_const]
  simp [mul_comm]

/-- **Proposition `prop:mean-function`**, part (a), indicator case:
`m(t) = n⁻¹ ∑ᵢ wᵢ 1{(Xβ*)ᵢ ≤ t}`. -/
theorem fixed_effect_mean_function_indicator (t : ℝ) :
    meanFunction (fun x ↦ threshold x 0) B 0 Ω X β μ σ t =
      (∑ i, bias B X β μ σ i * threshold ((X *ᵥ β) i) t) / n := by
  rw [fixed_effect_mean_function]
  simp_rw [threshold_sub_zero]

/-- **Proposition `prop:mean-function`**, part (a): with distinct fitted values the
step function `t ↦ ∑ᵢ wᵢ 1{yᵢ ≤ t}` vanishes identically iff `w = 0`. -/
theorem fixed_effect_vanishes_iff (y w : Fin n → ℝ) (hy : Function.Injective y) :
    (∀ t, ∑ i, w i * threshold (y i) t = 0) ↔ w = 0 := by
  constructor
  · intro h
    have hsum : ∀ t, ∑ i ∈ univ.filter (fun j ↦ y j ≤ t), w i = 0 := by
      intro t
      rw [Finset.sum_filter]
      convert h t using 2 with i
      simp [threshold]
    funext i
    have hsplit : univ.filter (fun j ↦ y j ≤ y i) = insert i (univ.filter (fun j ↦ y j < y i)) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · intro hj
        rcases hj.lt_or_eq with h | h
        · exact Or.inr h
        · exact Or.inl (hy h)
      · rintro (rfl | h)
        · exact le_rfl
        · exact h.le
    have hnot : i ∉ univ.filter (fun j ↦ y j < y i) := by simp
    have hlt : ∑ j ∈ univ.filter (fun j ↦ y j < y i), w j = 0 := by
      rcases (univ.filter (fun j ↦ y j < y i)).eq_empty_or_nonempty with he | hne
      · rw [he, sum_empty]
      · obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image _ y hne
        have hF : univ.filter (fun j ↦ y j < y i) = univ.filter (fun j ↦ y j ≤ y j₀) := by
          ext j
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · intro hj
            exact hmax j (by simpa using hj)
          · intro hj
            exact lt_of_le_of_lt hj (by simpa using hj₀)
        rw [hF]
        exact hsum (y j₀)
    have := hsum (y i)
    rw [hsplit, sum_insert hnot, hlt, add_zero] at this
    simpa using this
  · rintro rfl
    simp

/-- **Proposition `prop:mean-function`**, part (a): with an injective residual map `B`
and `σ* ≠ 0`, the bias vanishes iff the mean is correctly specified. -/
theorem bias_zero_iff (hB : ∀ z, B *ᵥ z = 0 → z = 0) (hσ : σ ≠ 0) :
    bias B X β μ σ = 0 ↔ μ = X *ᵥ β := by
  constructor
  · intro h
    rcases smul_eq_zero.1 h with h | h
    · exact absurd h (inv_ne_zero hσ)
    · exact sub_eq_zero.1 (hB _ h)
  · intro h
    simp [bias, h]

/-! ### Part (b): the null hypothesis -/

/-- **Proposition `prop:mean-function`**, part (b): under a correctly specified mean the
bias vanishes. -/
theorem null_bias_zero (h : μ = X *ᵥ β) : bias B X β μ σ = 0 := by
  simp [bias, h]

/-- **Proposition `prop:mean-function`**, part (b): under the mixed-model covariance
`Ω = τ² (1 + G Λ Gᵀ)` with `B = residualMatrix G` and `J = predictor G Λ ΛS`, all
mark–ordering covariances `γᵢ` vanish. -/
theorem null_covariance_zero {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (G : Matrix (Fin n) κ' ℝ) (Λ ΛS : Matrix κ' κ' ℝ) (hΛ : Λ.PosSemidef)
    (hΛS : ΛS.transpose = ΛS) (τ : ℝ) (hΩ : Ω = τ^2 • relativeCovariance G Λ) (i : Fin n) :
    markCovariance (residualMatrix G) (predictor G Λ ΛS) Ω σ i = 0 := by
  simp only [markCovariance, hΩ, Matrix.mul_smul, Matrix.smul_mul,
    residual_predictor_cross_covariance G Λ ΛS hΛ hΛS, smul_zero, Matrix.zero_apply, mul_zero]

/-! ### Part (c): projected residuals -/

/-- **Proposition `prop:mean-function`**, part (c): for `B = residualMatrix G` and
`J = predictor G Λ ΛS` and an arbitrary covariance `Ω`, `∑ᵢ γᵢ = 0` (a trace identity). -/
theorem projected_covariance_sum_zero {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (G : Matrix (Fin n) κ' ℝ) (Λ ΛS : Matrix κ' κ' ℝ) :
    ∑ i, markCovariance (residualMatrix G) (predictor G Λ ΛS) Ω σ i = 0 := by
  have hJP : (predictor G Λ ΛS).transpose * residualMatrix G = 0 := by
    calc (predictor G Λ ΛS).transpose * residualMatrix G
        = (predictor G Λ ΛS).transpose * (residualMatrix G).transpose := by
          rw [residual_matrix_symmetric]
      _ = (residualMatrix G * predictor G Λ ΛS).transpose := by rw [Matrix.transpose_mul]
      _ = 0 := by rw [residual_predictor_annihilates, Matrix.transpose_zero]
  have htr : ∑ i, markCovariance (residualMatrix G) (predictor G Λ ΛS) Ω σ i =
      σ⁻¹ * Matrix.trace (residualMatrix G * Ω * (predictor G Λ ΛS).transpose) := by
    simp only [markCovariance, Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
  rw [htr, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hJP, Matrix.mul_zero,
    Matrix.trace_zero, mul_zero]

/-- **Proposition `prop:mean-function`**, part (c): if the bias vanishes and all ordering
values share one mean and one variance, the indicator mean function is identically zero. -/
theorem homogeneous_covariance_mean_zero {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (G : Matrix (Fin n) κ' ℝ) (Λ ΛS : Matrix κ' κ' ℝ) (hΩ : Ω.PosSemidef)
    (hw : bias (residualMatrix G) X β μ σ = 0)
    (hm : ∃ m, ∀ i, condMean (predictor G Λ ΛS) X β μ i = m)
    (hs : ∃ s, ∀ i, condVariance (predictor G Λ ΛS) Ω i = s) (t : ℝ) :
    meanFunction (fun x ↦ threshold x 0) (residualMatrix G) (predictor G Λ ΛS) Ω X β μ σ t = 0 := by
  obtain ⟨m, hm⟩ := hm
  obtain ⟨s, hs⟩ := hs
  rw [mean_function_indicator _ _ _ _ _ _ _ hΩ, hw]
  simp only [Pi.zero_apply, zero_mul, zero_sub, hm, hs]
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul, projected_covariance_sum_zero, zero_mul, neg_zero,
    zero_div]

/-! ### Part (d): mean shifts in the random-effect span -/

/-- **Proposition `prop:mean-function`**, part (d): a mean shift `μ - Xβ* = G c` in the
column span of the random-effect design is annihilated by `residualMatrix G`. -/
theorem random_effect_span_bias_zero {κ' : Type*} [Fintype κ'] [DecidableEq κ']
    (G : Matrix (Fin n) κ' ℝ) (c : κ' → ℝ) (hμ : μ - X *ᵥ β = G *ᵥ c) :
    bias (residualMatrix G) X β μ σ = 0 := by
  simp [bias, hμ, Matrix.mulVec_mulVec, residual_matrix_annihilates]

end MeanFunctions

end MeanFunction
end ResidualProcesses
