import ResidualProcesses.FiniteGaussianLaws
import ResidualProcesses.StochasticBounds
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-! Independent triangular-array Gaussian approximation.

The scalar and vector Lyapunov proofs are shared with the companion graph-calibration
development (FGCLT). Unlike an iid CLT this permits growing, unequal group contributions. The
finite-sample characteristic-function error is exposed explicitly.
-/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped BigOperators Real NNReal
set_option maxHeartbeats 2000000

namespace P0.ProfileCLT

theorem product_difference {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖(∏ i ∈ s, a i) - (∏ i ∈ s, b i)‖ ≤ ∑ i ∈ s, ‖a i-b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    have hpa : ‖∏ j ∈ s, a j‖ ≤ 1 := by
      calc
        _ ≤ ∏ j ∈ s, ‖a j‖ := norm_prod_le _ _
        _ ≤ ∏ _j ∈ s, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _)
            (fun j hj ↦ ha j (mem_insert_of_mem hj))
        _ = 1 := by simp
    have he : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j =
        (a i-b i)*(∏ j ∈ s, a j)+b i*((∏ j ∈ s, a j)-(∏ j ∈ s, b j)) := by ring
    rw [he]
    calc
      _ ≤ ‖(a i-b i)*(∏ j ∈ s, a j)‖ +
        ‖b i*((∏ j ∈ s, a j)-(∏ j ∈ s, b j))‖ := norm_add_le _ _
      _ ≤ ‖a i-b i‖ + ‖(∏ j ∈ s, a j)-(∏ j ∈ s, b j)‖ := by
        rw [norm_mul, norm_mul]
        exact add_le_add
          (by simpa using mul_le_mul_of_nonneg_left hpa (norm_nonneg (a i-b i)))
          (by simpa using mul_le_mul_of_nonneg_right (hb i (mem_insert_self i s)) (norm_nonneg _))
      _ ≤ _ := add_le_add le_rfl
        (ih (fun j hj ↦ ha j (mem_insert_of_mem hj))
          (fun j hj ↦ hb j (mem_insert_of_mem hj)))

section Concentration
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
/-- Mean-square rates also imply concentration for linear fit remainders. -/
theorem variance_consistent (Z : ℕ → Ω → ℝ)
    (hZ : ∀ n, MemLp (Z n) 2 P) (v : ℕ → ℝ)
    (hv : ∀ n, Var[Z n;P] ≤ v n)
    (hlim : Tendsto v atTop (𝓝 0)) :
    ResidualProcesses.StochasticBounds.Small (fun _ ↦ P)
      (fun n ω ↦ Z n ω - ∫ x, Z n x ∂P) := by
  intro ε hε
  have ht := ENNReal.tendsto_ofReal (hlim.div_const (ε^2))
  simp only [zero_div, ENNReal.ofReal_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ zero_le)
  intro n
  simp only [Real.norm_eq_abs]
  calc
    _ ≤ P {ω | ε ≤ |Z n ω - ∫ x, Z n x ∂P|} :=
      measure_mono (by
        intro ω hω
        exact le_of_lt (show ε < |Z n ω - ∫ x, Z n x ∂P| from hω))
    _ ≤ _ := (meas_ge_le_variance_div_sq (hZ n) hε).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hv n) (sq_nonneg ε)))

end Concentration

/-- A global third-order bound for a pure-imaginary exponential. -/
theorem exp_imaginary_remainder (x : ℝ) :
    ‖Complex.exp (x*Complex.I) - (1+x*Complex.I-(x:ℂ)^2/2)‖ ≤
      (Real.exp 1+4)*|x|^3 := by
  have hnorm : ‖(x:ℂ)*Complex.I‖ = |x| := by simp
  have hx0 : 0 ≤ |x| := abs_nonneg _
  have he0 : 0 < Real.exp 1 := Real.exp_pos _
  by_cases hx : |x| ≤ 1
  · have ht := Complex.norm_exp_sub_sum_le_norm_mul_exp ((x:ℂ)*Complex.I) 3
    have he : (∑ m ∈ range 3, ((x:ℂ)*Complex.I)^m/(m.factorial:ℂ)) =
        1+x*Complex.I-(x:ℂ)^2/2 := by
      norm_num [sum_range_succ, mul_pow, Complex.I_sq]
      ring
    rw [he, hnorm] at ht
    have hb : Real.exp |x| ≤ Real.exp 1+4 :=
      (Real.exp_le_exp.mpr hx).trans (by linarith)
    exact ht.trans (by nlinarith [pow_nonneg hx0 3])
  · have hx1 : 1 ≤ |x| := le_of_lt (lt_of_not_ge hx)
    have he : ‖Complex.exp ((x:ℂ)*Complex.I)‖ = 1 := by simp
    have hlinear : ‖(1:ℂ)+(x:ℂ)*Complex.I-(x:ℂ)^2/2‖ ≤
        1+|x|+|x|^2/2 := by
      calc
        _ ≤ ‖(1:ℂ)+(x:ℂ)*Complex.I‖+‖(x:ℂ)^2/2‖ := norm_sub_le _ _
        _ ≤ ‖(1:ℂ)‖+‖(x:ℂ)*Complex.I‖+‖(x:ℂ)^2/2‖ :=
          add_le_add (norm_add_le _ _) le_rfl
        _ = _ := by simp [norm_div, norm_pow]
    have hb := (norm_sub_le (Complex.exp ((x:ℂ)*Complex.I))
      (1+(x:ℂ)*Complex.I-(x:ℂ)^2/2)).trans (add_le_add (le_of_eq he) hlinear)
    have h2 : |x| ≤ |x|^2 := by nlinarith
    have h3 : |x|^2 ≤ |x|^3 := by nlinarith [mul_nonneg (sq_nonneg |x|) (sub_nonneg.mpr hx1)]
    nlinarith [pow_nonneg hx0 3, mul_nonneg he0.le (pow_nonneg hx0 3)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Integrating the global Taylor bound requires a third absolute moment,
not existence of a moment-generating function. -/
theorem characteristic_taylor_bound (X : Ω → ℝ) (hX : MemLp X 2 P)
    (h3 : Integrable (fun ω ↦ |X ω|^3) P) (hm : (∫ ω, X ω ∂P)=0) (t : ℝ) :
    ‖charFun (P.map X) t -
      (1-(t:ℂ)^2*((∫ ω, (X ω)^2 ∂P : ℝ):ℂ)/2)‖ ≤
      (Real.exp 1+4)*|t|^3*(∫ ω, |X ω|^3 ∂P) := by
  let F : Ω → ℂ := fun ω ↦ Complex.exp ((t:ℂ)*X ω*Complex.I)
  let G : Ω → ℂ := fun ω ↦ 1+((t:ℂ)*Complex.I)*(X ω:ℂ)-
    ((t:ℂ)^2/2)*((X ω)^2:ℝ)
  have hXi : Integrable X P := hX.integrable (by norm_num)
  have hXc : Integrable (fun ω ↦ (X ω:ℂ)) P := hXi.ofReal
  have hX2c : Integrable (fun ω ↦ (((X ω)^2:ℝ):ℂ)) P := hX.integrable_sq.ofReal
  have hFi : Integrable F P := by
    apply Integrable.of_bound (by dsimp [F]; fun_prop) 1
    filter_upwards [] with ω
    simp [F, ← Complex.ofReal_mul]
  have hGi : Integrable G P :=
    ((integrable_const _).add (hXc.const_mul _)).sub (hX2c.const_mul _)
  have hG : (∫ ω, G ω ∂P) = 1-(t:ℂ)^2*((∫ ω, (X ω)^2 ∂P : ℝ):ℂ)/2 := by
    have he := integral_sub
      ((integrable_const (1:ℂ)).add (hXc.const_mul ((t:ℂ)*Complex.I)))
      (hX2c.const_mul ((t:ℂ)^2/2))
    change (∫ ω, G ω ∂P) = _ at he
    rw [he]
    simp only [Pi.add_apply]
    have ha := integral_add (integrable_const (1:ℂ)) (hXc.const_mul ((t:ℂ)*Complex.I))
    rw [ha]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_complex_ofReal, hm, Complex.ofReal_zero, mul_zero, add_zero,
      one_smul]
    ring
  have hF : charFun (P.map X) t = ∫ ω, F ω ∂P := by
    rw [charFun_apply_real, integral_map hX.aemeasurable (by fun_prop)]
  rw [hF, ← hG, ← integral_sub hFi hGi]
  calc
    _ ≤ ∫ ω, ‖F ω-G ω‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, (Real.exp 1+4)*|t|^3*|X ω|^3 ∂P := by
      apply integral_mono (hFi.sub hGi).norm (h3.const_mul _)
      intro ω
      change ‖F ω-G ω‖ ≤ (Real.exp 1+4)*|t|^3*|X ω|^3
      have h := exp_imaginary_remainder (t*X ω)
      have he : F ω-G ω =
          Complex.exp ((t*X ω:ℝ)*Complex.I)-
          (1+(t*X ω:ℝ)*Complex.I-((t*X ω:ℝ):ℂ)^2/2) := by
        dsimp [F,G]
        push_cast
        ring
      rw [he]
      simpa only [abs_mul, mul_pow, mul_assoc] using h
    _ = _ := integral_const_mul _ _

theorem negative_exp_remainder (x : ℝ) (hx : 0 ≤ x) :
    ‖Complex.exp (-(x:ℂ))-(1-(x:ℂ))‖ ≤ x^2 := by
  by_cases hsmall : x ≤ 1
  · have h := Complex.norm_exp_sub_one_sub_id_le (x := -(x:ℂ)) (by simpa [abs_of_nonneg hx])
    have he : Complex.exp (-(x:ℂ))-(1-(x:ℂ)) =
        Complex.exp (-(x:ℂ))-1-(-(x:ℂ)) := by ring
    rw [he]
    simpa [abs_of_nonneg hx] using h
  · have hlarge : 1 ≤ x := le_of_lt (lt_of_not_ge hsmall)
    have he : Complex.exp (-(x:ℂ))-(1-(x:ℂ)) = ((Real.exp (-x)-1+x:ℝ):ℂ) := by
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_exp, Complex.ofReal_neg]
      ring
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    · have hu := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
      nlinarith
    · have hl := Real.add_one_le_exp (-x)
      linarith

/-- Finite-sample Gaussian characteristic approximation for one centred
summand. The error uses only its third absolute moment and variance. -/
theorem characteristic_gaussian_bound (X : Ω → ℝ) (hX : MemLp X 2 P)
    (h3 : Integrable (fun ω ↦ |X ω|^3) P) (hm : (∫ ω, X ω ∂P)=0)
    (v : ℝ≥0) (hv : (∫ ω, (X ω)^2 ∂P)=(v:ℝ)) (t : ℝ) :
    ‖charFun (P.map X) t-Complex.exp (-((v:ℝ):ℂ)*t^2/2)‖ ≤
      (Real.exp 1+4)*|t|^3*(∫ ω, |X ω|^3 ∂P)+(t^4/4)*(v:ℝ)^2 := by
  have ht := characteristic_taylor_bound X hX h3 hm t
  rw [hv] at ht
  have hn := negative_exp_remainder ((v:ℝ)*t^2/2) (by positivity)
  have he : Complex.exp (-((v:ℝ):ℂ)*t^2/2) -
      (1-(t:ℂ)^2*(v:ℝ)/2) =
      Complex.exp (-(((v:ℝ)*t^2/2:ℝ):ℂ)) -
      (1-(((v:ℝ)*t^2/2:ℝ):ℂ)) := by
    push_cast
    congr 1 <;> ring
  have hn' : ‖(1-(t:ℂ)^2*(v:ℝ)/2) -
      Complex.exp (-((v:ℝ):ℂ)*t^2/2)‖ ≤ (t^4/4)*(v:ℝ)^2 := by
    rw [norm_sub_rev, he]
    convert hn using 1 <;> ring
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ht hn')

/-- The CLT is derived from independent summands and vanishing SUM of
finite-sample Gaussian characteristic errors, not an assumed weak limit. -/
theorem triangular_scalar_clt {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (Z : ∀ n, I n → Ω → ℝ)
    (hm : ∀ n i, AEMeasurable (Z n i) P)
    (hi : ∀ n, iIndepFun (Z n) P)
    (v : ∀ n, I n → ℝ≥0) (V : ℝ≥0)
    (hv : Tendsto (fun n ↦ ∑ i, (v n i : ℝ)) atTop (𝓝 (V:ℝ)))
    (herr : ∀ t : ℝ, Tendsto (fun n ↦ ∑ i,
      ‖charFun (P.map (Z n i)) t -
        Complex.exp (-((v n i : ℝ):ℂ)*t^2/2)‖) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ ∑ i, Z n i ω) atTop id
      (fun _ ↦ P) (gaussianReal 0 V) where
  forall_aemeasurable n := Finset.aemeasurable_fun_sum _ (fun i _ ↦ hm n i)
  tendsto := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro t
    change Tendsto (fun n ↦ charFun (P.map (fun ω ↦ ∑ i, Z n i ω)) t)
      atTop (𝓝 (charFun ((gaussianReal 0 V).map id) t))
    rw [Measure.map_id]
    have hdiff : Tendsto (fun n ↦
        charFun (P.map (fun ω ↦ ∑ i, Z n i ω)) t -
        Complex.exp (-((∑ i, (v n i : ℝ) : ℝ):ℂ)*t^2/2)) atTop (𝓝 0) := by
      apply squeeze_zero_norm _ (herr t)
      intro n
      rw [hi n |>.charFun_map_fun_sum_eq_prod (hm n), Finset.prod_apply]
      have he : Complex.exp (-((∑ i, (v n i : ℝ) : ℝ):ℂ)*t^2/2) =
          ∏ i, Complex.exp (-((v n i : ℝ):ℂ)*t^2/2) := by
        rw [← Complex.exp_sum]
        congr 1
        push_cast
        simp only [← sum_div, ← sum_mul, ← sum_neg_distrib]
      rw [he]
      apply product_difference
      · intro i _
        exact norm_charFun_le_one (μ := P.map (Z n i)) t
      · intro i _
        rw [Complex.norm_exp]
        apply Real.exp_le_one_iff.mpr
        have he : -((v n i : ℝ):ℂ)*(t:ℂ)^2/2 =
            ((-(v n i : ℝ)*t^2/2 : ℝ):ℂ) := by push_cast; rfl
        rw [he, Complex.ofReal_re]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (v n i).coe_nonneg) (sq_nonneg t))
          (by norm_num)
    have hmain : Tendsto (fun n ↦
        Complex.exp (-((∑ i, (v n i : ℝ) : ℝ):ℂ)*t^2/2)) atTop
        (𝓝 (Complex.exp (-((V:ℝ):ℂ)*t^2/2))) := by
      have hf : Continuous (fun x : ℝ ↦ Complex.exp (-(x:ℂ)*(t:ℂ)^2/2)) := by fun_prop
      exact (hf.tendsto (V:ℝ)).comp hv
    have hh := hdiff.add hmain
    simp only [sub_add_cancel, zero_add] at hh
    simpa [charFun_gaussianReal, neg_div] using hh

/-- A Lyapunov-type triangular-array CLT, including nonidentically
distributed summands. Both rates are moment conditions on independent
group contributions; no Gaussian random effects are assumed. -/
theorem triangular_moment_clt {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (Z : ∀ n, I n → Ω → ℝ)
    (h2 : ∀ n i, MemLp (Z n i) 2 P)
    (h3 : ∀ n i, Integrable (fun ω ↦ |Z n i ω|^3) P)
    (hm : ∀ n i, (∫ ω, Z n i ω ∂P)=0)
    (hi : ∀ n, iIndepFun (Z n) P)
    (v : ∀ n, I n → ℝ≥0) (V : ℝ≥0)
    (hvar : ∀ n i, (∫ ω, (Z n i ω)^2 ∂P)=(v n i:ℝ))
    (hv : Tendsto (fun n ↦ ∑ i, (v n i:ℝ)) atTop (𝓝 (V:ℝ)))
    (hv2 : Tendsto (fun n ↦ ∑ i, (v n i:ℝ)^2) atTop (𝓝 0))
    (hm3 : Tendsto (fun n ↦ ∑ i, ∫ ω, |Z n i ω|^3 ∂P) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ ∑ i, Z n i ω) atTop id
      (fun _ ↦ P) (gaussianReal 0 V) := by
  apply triangular_scalar_clt Z (fun n i ↦ (h2 n i).aemeasurable) hi v V hv
  intro t
  have ht := (hm3.const_mul ((Real.exp 1+4)*|t|^3)).add (hv2.const_mul (t^4/4))
  simp only [mul_zero, add_zero] at ht
  apply squeeze_zero (fun n ↦ sum_nonneg (fun i _ ↦ norm_nonneg _)) _ ht
  intro n
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum (fun i _ ↦ characteristic_gaussian_bound (Z n i)
    (h2 n i) (h3 n i) (hm n i) (v n i) (hvar n i) t)

end P0.ProfileCLT

namespace P0.ProfileCLT
open ResidualProcesses

/-- The same scalar CLT with any realization of the limiting normal law. -/
theorem triangular_moment_clt_to
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (Z : ∀ n, I n → Ω → ℝ)
    (h2 : ∀ n i, MemLp (Z n i) 2 P)
    (h3 : ∀ n i, Integrable (fun ω ↦ |Z n i ω|^3) P)
    (hm : ∀ n i, (∫ ω, Z n i ω ∂P)=0)
    (hi : ∀ n, iIndepFun (Z n) P)
    (v : ∀ n, I n → ℝ≥0) (V : ℝ≥0)
    (hvar : ∀ n i, (∫ ω, (Z n i ω)^2 ∂P)=(v n i:ℝ))
    (hv : Tendsto (fun n ↦ ∑ i, (v n i:ℝ)) atTop (𝓝 (V:ℝ)))
    (hv2 : Tendsto (fun n ↦ ∑ i, (v n i:ℝ)^2) atTop (𝓝 0))
    (hm3 : Tendsto (fun n ↦ ∑ i, ∫ ω, |Z n i ω|^3 ∂P) atTop (𝓝 0))
    (Y : Ω' → ℝ) (hY : HasLaw Y (gaussianReal 0 V) P') :
    TendstoInDistribution (fun n ω ↦ ∑ i, Z n i ω) atTop Y (fun _ ↦ P) P' := by
  have hs := triangular_moment_clt Z h2 h3 hm hi v V hvar hv hv2 hm3
  refine ⟨hs.forall_aemeasurable, hY.aemeasurable, ?_⟩
  simpa only [hY.map_eq, Measure.map_id] using hs.tendsto

/-- Multivariate triangular-array CLT for the fixed finite process grid.
Unequal contributions and singular Gaussian limits are allowed. -/
theorem triangular_vector_clt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (Z : ∀ n, I n → Ω → E) (hZ : ∀ n i, AEMeasurable (Z n i) P)
    (hi : ∀ n, iIndepFun (Z n) P)
    (v : E → ∀ n, I n → ℝ≥0) (V : E → ℝ≥0)
    (h2 : ∀ a n i, MemLp (fun ω ↦ inner ℝ (Z n i ω) a) 2 P)
    (h3 : ∀ a n i, Integrable (fun ω ↦ |inner ℝ (Z n i ω) a|^3) P)
    (hm : ∀ a n i, (∫ ω, inner ℝ (Z n i ω) a ∂P)=0)
    (hvar : ∀ a n i, (∫ ω, (inner ℝ (Z n i ω) a)^2 ∂P)=(v a n i:ℝ))
    (hv : ∀ a, Tendsto (fun n ↦ ∑ i, (v a n i:ℝ)) atTop (𝓝 (V a:ℝ)))
    (hv2 : ∀ a, Tendsto (fun n ↦ ∑ i, (v a n i:ℝ)^2) atTop (𝓝 0))
    (hm3 : ∀ a, Tendsto (fun n ↦ ∑ i, ∫ ω, |inner ℝ (Z n i ω) a|^3 ∂P) atTop (𝓝 0))
    (Y : Ω' → E) (hY : AEMeasurable Y P')
    (hYlaw : ∀ a, HasLaw (fun ω ↦ inner ℝ (Y ω) a) (gaussianReal 0 (V a)) P') :
    TendstoInDistribution (fun n ω ↦ ∑ i, Z n i ω) atTop Y (fun _ ↦ P) P' := by
  apply TendstoInDistribution.of_inner hY
    (fun n ↦ Finset.aemeasurable_fun_sum _ (fun i _ ↦ hZ n i))
  intro a
  have hs := triangular_moment_clt_to (fun n i ω ↦ inner ℝ (Z n i ω) a)
    (h2 a) (h3 a) (hm a)
    (fun n ↦ (hi n).comp (fun _ x ↦ inner ℝ x a) (fun _ ↦ by fun_prop))
    (v a) (V a) (hvar a) (hv a) (hv2 a) (hm3 a)
    (fun ω ↦ inner ℝ (Y ω) a) (hYlaw a)
  simpa only [sum_inner] using hs

end P0.ProfileCLT
