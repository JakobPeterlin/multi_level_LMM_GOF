import Paper0.QuinticTaylor
import ResidualProcesses.FittedGridConsistency

/-! The sharp slope bound for the quintic weight and grid visibility for a fitted scale. -/
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal
namespace P0.QuinticVisibility
open ResidualProcesses
section Quintic

/-- `|p'(z)| ≤ 15/8` for the derivative of the quintic transition
`p(z) = 1 − 10z³ + 15z⁴ − 6z⁵` on `[0,1]` (zero outside). -/
theorem baseFirst_abs_le (z : ℝ) : |QuinticSmoothing.baseFirst z| ≤ 15 / 8 := by
  simp only [QuinticSmoothing.baseFirst, SmoothSplice.splice]
  split_ifs with h0 h1
  · norm_num
  · have hf : QuinticSmoothing.first z = -30 * (z * (1 - z)) ^ 2 := by
      unfold QuinticSmoothing.first; ring
    rw [hf]
    have hw0 : 0 ≤ z * (1 - z) := mul_nonneg (by linarith) (by linarith)
    have hw1 : z * (1 - z) ≤ 1 / 4 := by nlinarith [sq_nonneg (z - 1 / 2)]
    rw [abs_mul, abs_of_neg (by norm_num : (-30:ℝ) < 0), abs_of_nonneg (sq_nonneg _)]
    nlinarith
  · norm_num

/-- The derivative of the quintic weight `σ_λ(x) = base(λx)`. -/
theorem quintic_hasDerivAt (lam x : ℝ) :
    HasDerivAt (QuinticSmoothing.sigma lam) (lam * QuinticSmoothing.baseFirst (lam * x)) x := by
  have h := (QuinticSmoothing.base_hasDerivAt (lam * x)).comp x ((hasDerivAt_id x).const_mul lam)
  simp only [mul_one] at h
  have h' : HasDerivAt (QuinticSmoothing.sigma lam) (QuinticSmoothing.baseFirst (lam * x) * lam) x :=
    h
  exact h'.congr_deriv (by ring)

/-- On `(0, 1/λ)` the derivative of `σ_λ` is `−30λ(λx)²(1 − λx)²`. -/
theorem quintic_deriv_formula (lam : ℝ) (hlam : 0 < lam) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1 / lam) :
    HasDerivAt (QuinticSmoothing.sigma lam) (-30 * lam * (lam * x) ^ 2 * (1 - lam * x) ^ 2) x := by
  have h0 : 0 < lam * x := mul_pos hlam hx0
  have h1 : lam * x < 1 := by
    rw [lt_div_iff₀ hlam] at hx1
    linarith
  refine (quintic_hasDerivAt lam x).congr_deriv ?_
  simp only [QuinticSmoothing.baseFirst, SmoothSplice.splice, QuinticSmoothing.first]
  split_ifs with ha hb
  · exact absurd ha (not_le.mpr h0)
  · ring
  · exact absurd h1.le hb

/-- **The quintic weight is Lipschitz with constant `15λ/8`.** -/
theorem quintic_lipschitz (lam : ℝ) (hlam : 0 < lam) (x y : ℝ) :
    |QuinticSmoothing.sigma lam x - QuinticSmoothing.sigma lam y| ≤ 15 / 8 * lam * |x - y| := by
  have hb : ∀ z ∈ (Set.univ : Set ℝ), ‖lam * QuinticSmoothing.baseFirst (lam * z)‖ ≤ 15 / 8 * lam := by
    intro z _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hlam]
    nlinarith [baseFirst_abs_le (lam * z)]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := QuinticSmoothing.sigma lam)
    (fun z _ ↦ (quintic_hasDerivAt lam z).hasDerivWithinAt) hb convex_univ (Set.mem_univ y)
    (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using h

/-- **The visibility bound of (P1-G) for the quintic weight** (the display in
the discussion of (P1-G)): `|Σ_i {σ_λ(y_i − g) − σ_λ(y_i − t)} e_i| ≤
(15λ/8) |g − t| Σ_i |e_i|`, from `FittedGridConsistency.lipschitz_visibility`. -/
theorem quintic_visibility (lam : ℝ) (hlam : 0 < lam) {N : ℕ} (y e : Fin N → ℝ) (g t : ℝ) :
    |∑ i, (QuinticSmoothing.sigma lam (y i - g) - QuinticSmoothing.sigma lam (y i - t)) * e i| ≤
      15 / 8 * lam * |g - t| * ∑ i, |e i| :=
  FittedGridConsistency.lipschitz_visibility _ _ (quintic_lipschitz lam hlam) y e g t

end Quintic

/-! ### (P1-G) from a Lipschitz weight, and the ML/REML variance condition -/

section Sufficient

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `o_p(1) · O_p(1) = o_p(1)` for nonnegative sequences, in the form used for
(P1-G). -/
theorem tendsto_mul_of_bounded (P : Measure Ω) (Xs S : ℕ → Ω → ℝ) (hX0 : ∀ m ω, 0 ≤ Xs m ω)
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ε < Xs m ω}) atTop (𝓝 0))
    (hS : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ m in atTop, P {ω | M < S m ω} ≤ η)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ε < Xs m ω * S m ω}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  have hδ2 : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  obtain ⟨M, hM, hev⟩ := hS (δ / 2) hδ2
  have h2 := (ENNReal.tendsto_nhds_zero.mp (hX (ε / M) (div_pos hε hM))) (δ / 2) hδ2
  filter_upwards [hev, h2] with m hm1 hm2
  calc P {ω | ε < Xs m ω * S m ω}
      ≤ P ({ω | M < S m ω} ∪ {ω | ε / M < Xs m ω}) := by
        apply measure_mono
        intro ω hω
        simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
        by_contra hcon
        push Not at hcon
        have h1 : Xs m ω * S m ω ≤ ε / M * M :=
          mul_le_mul hcon.2 hcon.1 (by
            by_contra hneg
            push Not at hneg
            have : Xs m ω * S m ω ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (hX0 m ω) hneg.le
            linarith) (div_nonneg hε.le hM.le)
        rw [div_mul_cancel₀ ε hM.ne'] at h1
        linarith
    _ ≤ P {ω | M < S m ω} + P {ω | ε / M < Xs m ω} := measure_union_le _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add hm1 hm2
    _ = δ := ENNReal.add_halves δ

/-- **The sufficient condition for (P1-G) at a finite scale** (discussion of
(P1-G)): for the quintic weight at a scale `λ > 0` that may depend on the data
(a fitted relative scale), if some grid points `g_n` satisfy
`λ|g_n − t_n| → 0` in probability and the fitted marks satisfy
`n⁻¹ Σ_i |ê_i| = O_p(1)`, then
`n^{-1/2}|Ŵ(g_n) − Ŵ(t_n)| = n⁻¹ |Σ_i {σ_λ(ŷ_i − g_n) − σ_λ(ŷ_i − t_n)} ê_i| → 0`
in probability (through `quintic_visibility`). -/
theorem p1g_of_quintic (P : Measure Ω) (N : ℕ → ℕ) (lam : ℕ → Ω → ℝ)
    (hlam : ∀ m ω, 0 < lam m ω) (y e : (m : ℕ) → Ω → Fin (N m) → ℝ) (g t : ℕ → Ω → ℝ)
    (hgt : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ε < lam m ω * |g m ω - t m ω|})
      atTop (𝓝 0))
    (he : ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ m in atTop,
      P {ω | M < (∑ i, |e m ω i|) / N m} ≤ η)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun m ↦ P {ω | ε < |∑ i, (QuinticSmoothing.sigma (lam m ω) (y m ω i - g m ω) -
      QuinticSmoothing.sigma (lam m ω) (y m ω i - t m ω)) * e m ω i| / N m}) atTop (𝓝 0) := by
  have hX : ∀ ε' : ℝ, 0 < ε' → Tendsto (fun m ↦ P {ω | ε' <
      15 / 8 * (lam m ω * |g m ω - t m ω|)}) atTop (𝓝 0) := by
    intro ε' hε'
    have h := hgt (ε' / (15 / 8)) (by positivity)
    refine h.congr (fun m ↦ ?_)
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [div_lt_iff₀ (by norm_num), mul_comm]
  have hmain := tendsto_mul_of_bounded P (fun m ω ↦ 15 / 8 * (lam m ω * |g m ω - t m ω|))
    (fun m ω ↦ (∑ i, |e m ω i|) / N m)
    (fun m ω ↦ by have := (hlam m ω).le; positivity) hX he ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmain
    (fun _ ↦ bot_le) (fun m ↦ measure_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine lt_of_lt_of_le hω ?_
  have hv := quintic_visibility (lam m ω) (hlam m ω) (y m ω) (e m ω) (g m ω) (t m ω)
  rw [mul_div_assoc', ← mul_assoc]
  exact div_le_div_of_nonneg_right hv (Nat.cast_nonneg _)
end Sufficient
end P0.QuinticVisibility
