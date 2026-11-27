import Paper0.ProfileScores
import ResidualProcesses.WeakRankFiniteGrid

/-! Common grid limit for heterogeneous independent whole-profile errors and
their data-conditional multiplier reference. The hypotheses are population
moments, not convergence of the observed process or its empirical kernel. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped BigOperators Real ENNReal
namespace P0.ProfileValidity
open ResidualProcesses ProfileScores FiniteGaussianLaws LikelihoodPrediction WeakRankContinuity

variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
  {P : Measure Ω} [IsProbabilityMeasure P]
set_option maxHeartbeats 1200000

def contrast (t z : J → ℝ) := ∑ i, t i * z i

/-- Population second moment of a scalar contrast, expanded by coordinates. -/
theorem second_contrast (X : Ω → J → ℝ) (h2 : ∀ i, MemLp (fun ω ↦ X ω i) 2 P)
    (t : J → ℝ) :
    (∫ ω, contrast t (X ω)^2 ∂P) =
      ∑ i, ∑ j, t i * (∫ ω, X ω i * X ω j ∂P) * t j := by
  have hterm i j : Integrable (fun ω ↦ t i * (X ω i * X ω j) * t j) P :=
    (((h2 i).integrable_mul (h2 j)).const_mul _).mul_const _
  have he ω : contrast t (X ω)^2 = ∑ i, ∑ j, t i * (X ω i * X ω j) * t j := by
    rw [contrast, sq, Finset.sum_mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _; ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hterm i j))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hterm _ j), integral_mul_const, integral_const_mul]

/-- Scaling m uniformly bounded absolute third and fourth moments by m^(-1/2)
makes both Lyapunov sums vanish. -/
theorem scaled_moments (Y : (n : ℕ) → Fin n → Ω → ℝ)
    (q : ℕ) (hq : q = 3 ∨ q = 4) (C : ℝ)
    (bound : ∀ n g, (∫ ω, |Y n g ω|^q ∂P) ≤ C) :
    Tendsto (fun n : ℕ ↦ ∑ g, ∫ ω, |(√(n:ℝ))⁻¹ * Y n g ω|^q ∂P) atTop (𝓝 0) := by
  have hr : Tendsto (fun n : ℕ ↦ (√(n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun n : ℕ ↦ (n:ℝ)*(√(n:ℝ))⁻¹^q*C) atTop (𝓝 0) := by
    rcases hq with rfl | rfl
    · apply (show Tendsto (fun n : ℕ ↦ (√(n:ℝ))⁻¹*C) atTop (𝓝 0) by simpa using hr.mul_const C).congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0:ℝ)<n := by exact_mod_cast hn
      have hs := Real.sq_sqrt hn'.le
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hn')]; rw [hs]; ring
    · apply (show Tendsto (fun n : ℕ ↦ (√(n:ℝ))⁻¹^2*C) atTop (𝓝 0) by simpa using (hr.pow 2).mul_const C).congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (0:ℝ)<n := by exact_mod_cast hn
      have hs := Real.sq_sqrt hn'.le
      field_simp [ne_of_gt (Real.sqrt_pos.mpr hn')]; rw [hs]; ring
  apply squeeze_zero (fun n ↦ sum_nonneg (fun g _ ↦ integral_nonneg (fun ω ↦ by positivity))) _ hlim
  intro n
  simp_rw [abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, integral_const_mul]
  calc ∑ g, (√(n:ℝ))⁻¹^q * (∫ ω, |Y n g ω|^q ∂P)
      ≤ ∑ _g : Fin n, (√(n:ℝ))⁻¹^q * C :=
        sum_le_sum (fun g _ ↦ mul_le_mul_of_nonneg_left (bound n g) (by positivity))
    _ = _ := by simp [mul_assoc]

/-- The finite-dimensional profile theorem, in normalized score coordinates.
Uniformly bounded unscaled profile moments imply its two Lyapunov rates
by scaled_moments. Rows can be nonidentically distributed and singular. -/
theorem profile_limits (X : Rows Ω J) (hm : ∀ n g, Measurable (X n g))
    (hi : ∀ n, iIndepFun (X n) P) (K : Matrix J J ℝ) (hK : K.PosSemidef)
    (h2 : ∀ n g i, MemLp (fun ω ↦ X n g ω i) 2 P)
    (hc : ∀ n g i, (∫ ω, X n g ω i ∂P) = 0)
    (hcov : ∀ i j, Tendsto (fun n ↦ ∑ g, ∫ ω, X n g ω i * X n g ω j ∂P) atTop (𝓝 (K i j)))
    (h3 : ∀ t n g, Integrable (fun ω ↦ |contrast t (X n g ω)|^3) P)
    (h3lim : ∀ t, Tendsto (fun n ↦ ∑ g, ∫ ω, |contrast t (X n g ω)|^3 ∂P) atTop (𝓝 0))
    (h4 : ∀ t n g, Integrable (fun ω ↦ contrast t (X n g ω)^4) P)
    (h4lim : ∀ t, Tendsto (fun n ↦ ∑ g, ∫ ω, contrast t (X n g ω)^4 ∂P) atTop (𝓝 0))
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ0 : ∫ s, s ∂μ = 0) (hμ2 : ∫ s, s^2 ∂μ = 1) :
    TendstoInDistribution (fun n ω i ↦ ∑ g, X n g ω i) atTop id (fun _ ↦ P) (centeredLaw K) ∧
    (∀ i j, Converges (fun _ ↦ P) (fun n ω ↦ ∑ g, X n g ω i * X n g ω j) (K i j)) ∧
    ConditionalBL (fun _ ↦ P) (fun n ω ↦ ProfileMultiplier.multiplierLaw μ (fun g ↦ X n g ω))
      (centeredLaw K) := by
  classical
  let Z := fun n (g : Fin n) ω ↦ (WithLp.toLp 2 (X n g ω) : EuclideanSpace ℝ J)
  have hinner t n (g : Fin n) ω :
      inner ℝ (Z n g ω) t = contrast (WithLp.ofLp t) (X n g ω) := by
    simp [Z, contrast, PiLp.inner_apply, mul_comm]
  let V := fun (t : EuclideanSpace ℝ J) ↦ ∑ i, ∑ j, t i*K i j*t j
  let v := fun (t : EuclideanSpace ℝ J) n (g : Fin n) ↦ ∫ ω, contrast (WithLp.ofLp t) (X n g ω)^2 ∂P
  have hv0 t n g : 0 ≤ v t n g := integral_nonneg (fun _ ↦ sq_nonneg _)
  have hv t : Tendsto (fun n ↦ ∑ g, v t n g) atTop (𝓝 (V t)) := by
    have e n : (∑ g, v t n g) = ∑ i, ∑ j, t i * (∑ g, ∫ ω, X n g ω i * X n g ω j ∂P) * t j := by
      simp only [v, second_contrast _ (h2 _ _)]
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro i _
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro j _
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp_rw [e]
    exact tendsto_finsetSum _ (fun i _ ↦ tendsto_finsetSum _ (fun j _ ↦ ((hcov i j).const_mul (t i)).mul_const (t j)))
  have hV0 t : 0 ≤ V t := le_of_tendsto_of_tendsto' tendsto_const_nhds (hv t)
    (fun n ↦ sum_nonneg (fun g _ ↦ hv0 t n g))
  have hL2 t n g : MemLp (fun ω ↦ contrast t (X n g ω)) 2 P :=
    memLp_finsetSum _ (fun i _ ↦ (h2 n g i).const_mul (t i))
  have hv2 t : Tendsto (fun n ↦ ∑ g, (v t n g)^2) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ ↦ sum_nonneg (fun _ _ ↦ sq_nonneg _)) _ (h4lim (WithLp.ofLp t))
    intro n; apply sum_le_sum; intro g _
    have hh : MemLp (fun ω ↦ contrast (WithLp.ofLp t) (X n g ω)^2) 2 P := by
      apply (memLp_two_iff_integrable_sq ((hL2 _ n g).aestronglyMeasurable.pow 2)).mpr
      simpa only [Pi.pow_apply, ← pow_mul] using h4 (WithLp.ofLp t) n g
    have h := variance_nonneg (fun ω ↦ contrast (WithLp.ofLp t) (X n g ω)^2) P
    rw [variance_eq_sub hh] at h
    simp only [Pi.pow_apply, ← pow_mul] at h
    exact sub_nonneg.mp h
  have hY := ProfileCLT.triangular_vector_clt Z (fun n g ↦
      (WithLp.measurable_toLp 2 _).comp_aemeasurable (hm n g).aemeasurable)
    (fun n ↦ (hi n).comp (fun _ ↦ WithLp.toLp 2) (fun _ ↦ WithLp.measurable_toLp 2 _))
    (fun t n g ↦ (v t n g).toNNReal) (fun t ↦ (V t).toNNReal)
    (fun t n g ↦ by simpa only [hinner] using hL2 (WithLp.ofLp t) n g)
    (fun t n g ↦ by simpa only [hinner] using h3 (WithLp.ofLp t) n g)
    (fun t n g ↦ by simp only [hinner,contrast,integral_finsetSum _ (fun i _ ↦ ((h2 n g i).integrable (by norm_num)).const_mul _), integral_const_mul, hc, mul_zero, sum_const_zero])
    (fun t n g ↦ by simp [v,hinner,hv0])
    (fun t ↦ by simpa only [Real.coe_toNNReal _ (hv0 _ _ _), Real.coe_toNNReal _ (hV0 _)] using hv t)
    (fun t ↦ by simpa only [Real.coe_toNNReal _ (hv0 _ _ _)] using hv2 t)
    (fun t ↦ by simpa only [hinner] using h3lim (WithLp.ofLp t))
    (fun z ↦ (WithLp.toLp 2 z : EuclideanSpace ℝ J))
    (WithLp.measurable_toLp 2 _).aemeasurable (NonGaussianOracle.centered_law_inner K hK)
  have hprim := hY.continuous_comp (PiLp.continuous_ofLp 2 (fun _ : J ↦ ℝ))
  have he (i : J) (z : J → ℝ) : contrast (Pi.single i 1) z = z i := by
    simp [contrast, Pi.single_apply, ite_mul]
  have h4coord i n g : Integrable (fun ω ↦ X n g ω i ^ 4) P := by simpa only [he] using h4 (Pi.single i 1) n g
  have h4coordlim i : Tendsto (fun n ↦ ∑ g, ∫ ω, X n g ω i ^ 4 ∂P) atTop (𝓝 0) := by
    simpa only [he] using h4lim (Pi.single i 1)
  have hgram := fun i j ↦ gram_consistent P X hm hi i j (K i j) (fun n g i ↦ h4coord i n g) h4coordlim (hcov i j)
  refine ⟨?_, hgram, ProfileMultiplier.multiplier_conditionalBL μ hμ0 hμ2 _ K hK _ hgram ?_⟩
  · convert hprim using 1 <;> first | (ext; simp [Function.comp_def,Z, WithLp.ofLp_sum, Finset.sum_apply]) | rfl
  · intro i
    exact maximum_small P (fun n g ω ↦ X n g ω i) (fun n g ↦ h4coord i n g) (h4coordlim i)
end P0.ProfileValidity
