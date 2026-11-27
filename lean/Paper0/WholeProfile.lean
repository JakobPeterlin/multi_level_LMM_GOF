import Paper0.ProfileValidity

/-! Primitive repeated-profile theorem. Y is the vector of raw profile
contrasts Cu/sqrt(d), identified with the observed profile contributions by
ProfileScores.observed_score. The coordinate and contrast formulations of
the population covariance and fourth moments permit different profile laws. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped BigOperators Real ENNReal
namespace P0.WholeProfile
open ResidualProcesses ProfileScores ProfileValidity FiniteGaussianLaws WeakRankContinuity
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
variable {P : Measure Ω} [IsProbabilityMeasure P]
set_option maxHeartbeats 1400000

noncomputable def normalized (Y : Rows Ω J) : Rows Ω J :=
  fun n g ω i ↦ (√(n:ℝ))⁻¹ * Y n g ω i

omit [MeasurableSpace Ω] [DecidableEq J] in
theorem contrast_normalized (Y : Rows Ω J) (t : J → ℝ) (n) (g : Fin n) (ω) :
    contrast t (normalized Y n g ω) = (√(n:ℝ))⁻¹ * contrast t (Y n g ω) := by
  unfold contrast normalized
  rw [Finset.mul_sum]; apply sum_congr rfl; intro i _; ring

private theorem pow_bound (u : ℝ) (q : ℕ) (hq : q ≤ 4) :
    |u|^q ≤ 1 + |u|^4 := by
  rcases le_total |u| 1 with h | h
  · have := pow_le_one₀ (abs_nonneg u) h (n := q)
    linarith [pow_nonneg (abs_nonneg u) 4]
  · linarith [pow_le_pow_right₀ h hq]

/-- Uniform fourth moments imply the integrability and bounds for each
lower power required by the independent-array CLT. -/
theorem lower_moment {Y : Ω → ℝ} (hm : Measurable Y)
    (h4 : Integrable (fun ω ↦ |Y ω|^4) P) (q : ℕ) (hq : q ≤ 4) :
    Integrable (fun ω ↦ |Y ω|^q) P ∧
    (∫ ω, |Y ω|^q ∂P) ≤ 1 + ∫ ω, |Y ω|^4 ∂P := by
  have hI := (integrable_const (μ := P) (1:ℝ)).add h4
  have hi : Integrable (fun ω ↦ |Y ω|^q) P := hI.mono' (hm.abs.pow_const q).aestronglyMeasurable
    (Eventually.of_forall (fun ω ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg (Y ω)) q), Pi.add_apply]
        using pow_bound (Y ω) q hq))
  refine ⟨hi, ?_⟩
  simpa [integral_add (integrable_const (μ := P) (1:ℝ)) h4] using
    integral_mono hi hI (fun ω ↦ pow_bound (Y ω) q hq)

theorem calibration (Y : Rows Ω J) (hm : ∀ n g, Measurable (Y n g))
    (hi : ∀ n, iIndepFun (Y n) P)
    (hc : ∀ n g i, (∫ ω, Y n g ω i ∂P) = 0)
    (moments : ∀ t : J → ℝ, ∃ M : ℝ, ∀ n g,
      Integrable (fun ω ↦ |contrast t (Y n g ω)|^4) P ∧
        (∫ ω, |contrast t (Y n g ω)|^4 ∂P) ≤ M)
    (K : Matrix J J ℝ) (hK : K.PosSemidef)
    (cov : ∀ i j, Tendsto (fun n : ℕ ↦ (∑ g, ∫ ω, Y n g ω i * Y n g ω j ∂P)/(n:ℝ))
      atTop (𝓝 (K i j)))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ0 : ∫ s, s ∂μ = 0) (hμ2 : ∫ s, s^2 ∂μ = 1) :
    TendstoInDistribution (fun n ω i ↦ ∑ g, normalized Y n g ω i) atTop id
      (fun _ ↦ P) (centeredLaw K) ∧
    (∀ i j, LikelihoodPrediction.Converges (fun _ ↦ P)
      (fun n ω ↦ ∑ g, normalized Y n g ω i * normalized Y n g ω j) (K i j)) ∧
    ConditionalBL (fun _ ↦ P) (fun n ω ↦ ProfileMultiplier.multiplierLaw μ (fun g ↦ normalized Y n g ω))
      (centeredLaw K) := by
  have hmeas t n g : Measurable (fun ω ↦ contrast t (Y n g ω)) :=
    Finset.measurable_sum _ (fun i _ ↦ ((measurable_pi_apply i).comp (hm n g)).const_mul _)
  have hlow t n g q (hq : q ≤ 4) := lower_moment (hmeas t n g) ((moments t).choose_spec n g).1 q hq
  have hcoord (i : J) (z : J → ℝ) : contrast (Pi.single i 1) z = z i := by
    simp [contrast, Pi.single_apply, ite_mul]
  have hmoment t q (hq : q = 3 ∨ q = 4) : Tendsto
      (fun n ↦ ∑ g, ∫ ω, |contrast t (normalized Y n g ω)|^q ∂P) atTop (𝓝 0) := by
    simp_rw [contrast_normalized]
    apply scaled_moments _ q hq (1 + (moments t).choose)
    have hle : q ≤ 4 := by rcases hq with rfl | rfl <;> decide
    intro n g
    exact (hlow t n g q hle).2.trans (by linarith [((moments t).choose_spec n g).2])
  apply profile_limits (normalized Y)
  · intro n g; exact Measurable.of_eval (fun i ↦ ((measurable_pi_apply i).comp (hm n g)).const_mul _)
  · intro n; exact (hi n).comp (fun _ z i ↦ (√(n:ℝ))⁻¹*z i) (fun _ ↦ by fun_prop)
  · exact hK
  · intro n g i
    have hy : MemLp (fun ω ↦ Y n g ω i) 2 P := by
      apply (memLp_two_iff_integrable_sq ((measurable_pi_apply i).comp (hm n g)).aestronglyMeasurable).mpr
      simpa only [hcoord, sq_abs, Function.comp_def] using (hlow (Pi.single i 1) n g 2 (by decide)).1
    exact hy.const_mul _
  · intro n g i; simp [normalized, integral_const_mul, hc]
  · intro i j
    apply (cov i j).congr
    intro n
    have e ω (g : Fin n) : normalized Y n g ω i * normalized Y n g ω j =
        (n:ℝ)⁻¹*(Y n g ω i * Y n g ω j) := by
      have h := Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)
      dsimp [normalized]
      rw [show (√(n:ℝ))⁻¹ * Y n g ω i * ((√(n:ℝ))⁻¹ * Y n g ω j) =
        ((√(n:ℝ))^2)⁻¹*(Y n g ω i * Y n g ω j) by rw [← inv_pow]; ring, h]
    simp_rw [e, integral_const_mul, ← Finset.mul_sum, div_eq_inv_mul]
  · intro t n g
    simp_rw [contrast_normalized, abs_mul, mul_pow]
    exact (hlow t n g 3 (by decide)).1.const_mul _
  · intro t; exact hmoment t 3 (Or.inl rfl)
  · intro t n g
    simp_rw [contrast_normalized, mul_pow]
    exact (show Integrable (fun ω ↦ contrast t (Y n g ω)^4) P by
      simpa only [Even.pow_abs (by decide : Even 4)] using ((moments t).choose_spec n g).1).const_mul _
  · intro t; simpa only [Even.pow_abs (by decide : Even 4)] using hmoment t 4 (Or.inr rfl)
  · exact hμ0
  · exact hμ2
end P0.WholeProfile
