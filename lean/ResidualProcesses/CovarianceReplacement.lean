import ResidualProcesses.WeightedSupremum
import ResidualProcesses.SmoothMatrices
import ResidualProcesses.LMMGlobalOracle
import ResidualProcesses.TextFacts

/-! **Covariance replacement** (paper Theorem "Covariance replacement",
parts (a) and (b)). The plug-in remainder of the scale/covariance
replacement is `R_cov(t) = n^{-1/2} σ_λ(ŷ, t)ᵀ {σ̂⁻¹ B̂ − σ⁻¹ B} (e − X d)`.

Part (a): for the `O_S` processes `B̂ = B` is the projection, so the
remainder is `(σ/σ̂ − 1)` times the fitted process at the true scale, and
the latter is stochastically bounded by (E3), the bounded oracle process
and the normalized design.

Part (b): for the `F` process the whitening difference is expanded as
`∑_k γ'_k M'_k + R_n` with `√n γ'` bounded, `‖M'_k S‖_op ≤ C`,
`n^{-1/2} ‖M'_k X‖_op ≤ CMX`, `‖R_n S‖_op ≤ ρ`, `n^{-1/2}‖R_n X‖_op ≤ ρ` and
`√n ρ → 0` (trace-form conditions: no operator bound on `S = V^{1/2}` alone is
used, so crossed designs with `‖V‖_op → ∞` are covered). Each `M'_k` term is a Gaussian linear
process of contracted marks evaluated at the estimated fitted values; its
supremum is `O_p(1)` (smooth weights, Lipschitz) or `o_p(√n)` (indicator
weights, under the local non-concentration condition (D_{1/2}) at scale
`n^{-1/2}`, applied at the random scale `‖X d‖_∞ = O_p(n^{-1/2})` on an event
of probability `≥ 1 − η`), so multiplied
by `γ'_k = O_p(n^{-1/2})` it vanishes. The remainder is handled by the
operator norm bound. Sample sizes `N m` tend to infinity; all bounds are
nonasymptotic except where `N m ≥ 1` is needed. -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ENNReal NNReal BigOperators

namespace ResidualProcesses
namespace CovarianceReplacement

open StochasticBounds BoundedProcesses SmoothWeights LMMIndicatorOracle RandomLMMKernels
open WeightedSupremum SmoothMatrices LMMGlobalOracle

/-! ### Calculus of stochastic bounds -/

section Calculus

variable {Ω : Type*} [MeasurableSpace Ω]

theorem bounded_of_norm_le {E F : Type*} [Norm E] [Norm F]
    (P : ℕ → Measure Ω) (X : ℕ → Ω → E) (Y : ℕ → Ω → F)
    (hY : Bounded P Y) (h : ∀ n ω, ‖X n ω‖ ≤ ‖Y n ω‖) : Bounded P X := by
  intro η hη
  obtain ⟨B, hB, hb⟩ := hY η hη
  refine ⟨B, hB, hb.mono (fun n hn ↦ lt_of_le_of_lt (measure_mono ?_) hn)⟩
  intro ω hω
  exact lt_of_lt_of_le hω (h n ω)

theorem bounded_of_eventually_norm_le {E F : Type*} [Norm E] [Norm F]
    (P : ℕ → Measure Ω) (X : ℕ → Ω → E) (Y : ℕ → Ω → F)
    (hY : Bounded P Y) (h : ∀ᶠ n in atTop, ∀ ω, ‖X n ω‖ ≤ ‖Y n ω‖) : Bounded P X := by
  intro η hη
  obtain ⟨B, hB, hb⟩ := hY η hη
  refine ⟨B, hB, ?_⟩
  filter_upwards [hb, h] with n hn hle
  exact lt_of_le_of_lt (measure_mono (fun ω hω ↦ lt_of_lt_of_le hω (hle ω))) hn

theorem small_of_eventually_norm_le {E F : Type*} [Norm E] [Norm F]
    (P : ℕ → Measure Ω) (X : ℕ → Ω → E) (Y : ℕ → Ω → F)
    (hY : Small P Y) (h : ∀ᶠ n in atTop, ∀ ω, ‖X n ω‖ ≤ ‖Y n ω‖) : Small P X := by
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY ε hε)
    (Eventually.of_forall (fun _ ↦ zero_le))
  filter_upwards [h] with n hle
  exact measure_mono (fun ω hω ↦ lt_of_lt_of_le hω (hle ω))

theorem bounded_norm {E : Type*} [NormedAddCommGroup E]
    (P : ℕ → Measure Ω) (X : ℕ → Ω → E) (hX : Bounded P X) :
    Bounded P (fun n ω ↦ ‖X n ω‖) := by
  simpa only [StochasticBounds.Bounded, Real.norm_eq_abs, abs_norm] using hX

theorem small_norm {E : Type*} [NormedAddCommGroup E]
    (P : ℕ → Measure Ω) (X : ℕ → Ω → E) (hX : Small P X) :
    Small P (fun n ω ↦ ‖X n ω‖) := by
  simpa only [StochasticBounds.Small, Real.norm_eq_abs, abs_norm] using hX

theorem bounded_const (P : ℕ → Measure Ω) (c : ℝ) : Bounded P (fun _ _ ↦ c) := by
  intro η hη
  refine ⟨|c| + 1, by positivity, Eventually.of_forall (fun n ↦ ?_)⟩
  have h : {ω : Ω | |c| + 1 < ‖c‖} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, Real.norm_eq_abs]
    linarith
  rw [h, measure_empty]
  exact ENNReal.ofReal_pos.mpr hη

theorem bounded_mul (P : ℕ → Measure Ω) (X Y : ℕ → Ω → ℝ)
    (hX : Bounded P X) (hY : Bounded P Y) : Bounded P (fun n ω ↦ X n ω * Y n ω) := by
  intro η hη
  obtain ⟨B, hB, hb⟩ := hX (η/2) (by positivity)
  obtain ⟨C, hC, hc⟩ := hY (η/2) (by positivity)
  refine ⟨B*C, by positivity, ?_⟩
  filter_upwards [hb, hc] with n hn hnc
  have hsub : {ω | B*C < ‖X n ω * Y n ω‖} ⊆ {ω | B < ‖X n ω‖} ∪ {ω | C < ‖Y n ω‖} := by
    intro ω hω
    by_contra hh
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hh
    have := mul_le_mul hh.1 hh.2 (norm_nonneg _) hB.le
    change B*C < ‖X n ω * Y n ω‖ at hω
    rw [norm_mul] at hω
    linarith
  calc _ ≤ P n {ω | B < ‖X n ω‖} + P n {ω | C < ‖Y n ω‖} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ < ENNReal.ofReal (η/2) + ENNReal.ofReal (η/2) := ENNReal.add_lt_add hn hnc
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

theorem bounded_const_mul (P : ℕ → Measure Ω) (c : ℝ) (X : ℕ → Ω → ℝ) (hX : Bounded P X) :
    Bounded P (fun n ω ↦ c * X n ω) :=
  bounded_mul P _ _ (bounded_const P c) hX

theorem small_zero {E : Type*} [NormedAddCommGroup E] (P : ℕ → Measure Ω) :
    Small P (fun _ _ ↦ (0 : E)) := by
  intro ε hε
  have h : (fun n ↦ P n {ω : Ω | ε < ‖(fun _ _ ↦ (0 : E)) n ω‖}) = fun _ ↦ 0 := by
    funext n
    have hempty : {ω : Ω | ε < ‖(fun _ _ ↦ (0 : E)) n ω‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, norm_zero, Set.mem_empty_iff_false, iff_false, not_lt]
      exact hε.le
    rw [hempty, measure_empty]
  rw [h]
  exact tendsto_const_nhds

/-- A deterministic sequence tending to zero is small. -/
theorem small_of_tendsto_zero (P : ℕ → Measure Ω) (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0)) :
    Small P (fun n _ ↦ c n) := by
  intro ε hε
  have hev : ∀ᶠ n in atTop, |c n| < ε := by
    have := Metric.tendsto_nhds.mp hc ε hε
    simpa only [Real.dist_eq, sub_zero] using this
  apply tendsto_const_nhds.congr'
  filter_upwards [hev] with n hn
  have h : {ω : Ω | ε < ‖c n‖} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Set.mem_empty_iff_false, iff_false, not_lt]
    exact hn.le
  rw [h, measure_empty]

theorem small_sum {E ι : Type*} [NormedAddCommGroup E] (P : ℕ → Measure Ω) (s : Finset ι)
    (X : ι → ℕ → Ω → E) (h : ∀ k ∈ s, Small P (X k)) :
    Small P (fun n ω ↦ ∑ k ∈ s, X k n ω) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp only [sum_empty]
    exact small_zero P
  · intro a s ha ih h
    simp only [sum_insert ha]
    exact small_add P _ _ (h a (mem_insert_self a s)) (ih (fun k hk ↦ h k (mem_insert_of_mem hk)))

theorem norm_le_norm_of_le {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : ‖a‖ ≤ ‖b‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg (ha.trans h)]
  exact h

theorem norm_le_norm_real {E : Type*} [Norm E] (x : E) {b : ℝ} (hb : 0 ≤ b) (h : ‖x‖ ≤ b) :
    ‖x‖ ≤ ‖b‖ := by
  rw [Real.norm_eq_abs, abs_of_nonneg hb]
  exact h

theorem tendsto_zero_of_forall_eventually_lt (f : ℕ → ℝ≥0∞)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, f n < ENNReal.ofReal η) :
    Tendsto f atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | htop
  · exact Eventually.of_forall (fun n ↦ le_top)
  · have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
    filter_upwards [h ε.toReal hpos] with n hn
    rw [ENNReal.ofReal_toReal htop] at hn
    exact hn.le

/-- Smallness from a bound that holds outside events of small probability: if
for every `η > 0` there are a small real `Y` and events `A n` with eventually
`P n (A n) < η`, such that `‖X n ω‖ ≤ Y n ω` for `ω ∉ A n`, then `X` is small. -/
theorem small_of_norm_le_off_events {E : Type*} [Norm E] (P : ℕ → Measure Ω) (X : ℕ → Ω → E)
    (h : ∀ η : ℝ, 0 < η → ∃ (Y : ℕ → Ω → ℝ) (A : ℕ → Set Ω), Small P Y ∧
      (∀ᶠ n in atTop, P n (A n) < ENNReal.ofReal η) ∧
      (∀ᶠ n in atTop, ∀ ω, ω ∉ A n → ‖X n ω‖ ≤ Y n ω)) :
    Small P X := by
  intro ε hε
  apply tendsto_zero_of_forall_eventually_lt
  intro η hη
  obtain ⟨Y, A, hY, hA, hle⟩ := h (η/2) (by positivity)
  filter_upwards [hA, hle,
    (hY ε hε).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : (0:ℝ) < η/2)))]
    with n hAn hlen hYn
  have hsub : {ω | ε < ‖X n ω‖} ⊆ A n ∪ {ω | ε < ‖Y n ω‖} := by
    intro ω hω
    change ε < ‖X n ω‖ at hω
    by_cases hωA : ω ∈ A n
    · exact Or.inl hωA
    · right
      change ε < ‖Y n ω‖
      rw [Real.norm_eq_abs]
      exact lt_of_lt_of_le hω ((hlen ω hωA).trans (le_abs_self _))
  calc P n {ω | ε < ‖X n ω‖} ≤ P n (A n) + P n {ω | ε < ‖Y n ω‖} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ < ENNReal.ofReal (η/2) + ENNReal.ofReal (η/2) := ENNReal.add_lt_add hAn hYn
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end Calculus

/-! ### Euclidean norm of finite vectors -/

section Euclid

variable {n : ℕ}

/-- The Euclidean norm `‖x‖₂ = √(∑ xᵢ²)` of a finite real vector. -/
noncomputable def l2 (x : Fin n → ℝ) : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖

theorem l2_nonneg (x : Fin n → ℝ) : 0 ≤ l2 x := norm_nonneg _

theorem l2_sq (x : Fin n → ℝ) : l2 x ^ 2 = ∑ i, (x i)^2 := by
  unfold l2
  rw [EuclideanSpace.real_norm_sq_eq]

theorem l2_eq_sqrt (x : Fin n → ℝ) : l2 x = Real.sqrt (∑ i, (x i)^2) := by
  rw [← l2_sq, Real.sqrt_sq (l2_nonneg x)]

theorem dotProduct_self_eq_l2_sq (x : Fin n → ℝ) : x ⬝ᵥ x = l2 x ^ 2 := by
  rw [l2_sq]
  simp only [dotProduct, sq]

theorem l2_le_of_sq_le {m : ℕ} (x : Fin n → ℝ) (y : Fin m → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∑ i, (x i)^2 ≤ c^2 * ∑ i, (y i)^2) : l2 x ≤ c * l2 y := by
  have h2 : l2 x ^ 2 ≤ (c * l2 y)^2 := by
    rw [mul_pow, l2_sq, l2_sq]
    exact h
  calc l2 x = Real.sqrt (l2 x ^ 2) := (Real.sqrt_sq (l2_nonneg x)).symm
    _ ≤ Real.sqrt ((c * l2 y)^2) := Real.sqrt_le_sqrt h2
    _ = c * l2 y := Real.sqrt_sq (mul_nonneg hc (l2_nonneg y))

theorem l2_add_le (x y : Fin n → ℝ) : l2 (x + y) ≤ l2 x + l2 y := by
  unfold l2
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

theorem l2_sub_le (x y : Fin n → ℝ) : l2 (x - y) ≤ l2 x + l2 y := by
  unfold l2
  rw [WithLp.toLp_sub]
  exact norm_sub_le _ _

theorem l2_smul (c : ℝ) (x : Fin n → ℝ) : l2 (c • x) = |c| * l2 x := by
  unfold l2
  rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

theorem abs_le_l2 (x : Fin n → ℝ) (i : Fin n) : |x i| ≤ l2 x := by
  rw [l2_eq_sqrt]
  apply Real.abs_le_sqrt
  exact single_le_sum (fun j _ ↦ sq_nonneg (x j)) (mem_univ i)

/-- The sup norm is dominated by the Euclidean norm. -/
theorem sup_le_l2 (x : Fin n → ℝ) : ‖x‖ ≤ l2 x := by
  rw [pi_norm_le_iff_of_nonneg (l2_nonneg x)]
  intro i
  rw [Real.norm_eq_abs]
  exact abs_le_l2 x i

/-- Cauchy–Schwarz: `∑ |xᵢ| ≤ √n ‖x‖₂`. -/
theorem sum_abs_le_sqrt_mul_l2 (x : Fin n → ℝ) : ∑ i, |x i| ≤ Real.sqrt n * l2 x := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ ↦ (1:ℝ)) (fun i ↦ |x i|)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    sq_abs] at h
  have hnn : 0 ≤ ∑ i, |x i| := sum_nonneg (fun i _ ↦ abs_nonneg _)
  calc ∑ i, |x i| = Real.sqrt ((∑ i, |x i|)^2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (n * ∑ i, (x i)^2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt n * l2 x := by rw [Real.sqrt_mul (Nat.cast_nonneg n), l2_eq_sqrt]

theorem inv_sqrt_eq_zero_of_eq_zero {k : ℕ} (h : k = 0) : (Real.sqrt (k:ℝ))⁻¹ = 0 := by
  rw [show ((k:ℕ):ℝ) = 0 by exact_mod_cast h, Real.sqrt_zero, _root_.inv_zero]

/-- `n^{-1/2} ∑ |xᵢ| ≤ ‖x‖₂`, also for `n = 0`. -/
theorem inv_sqrt_mul_sum_abs_le_l2 (x : Fin n → ℝ) : (Real.sqrt n)⁻¹ * ∑ i, |x i| ≤ l2 x := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [inv_sqrt_eq_zero_of_eq_zero h0, zero_mul]
    exact l2_nonneg x
  · have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hpos)
    calc (Real.sqrt n)⁻¹ * ∑ i, |x i| ≤ (Real.sqrt n)⁻¹ * (Real.sqrt n * l2 x) :=
          mul_le_mul_of_nonneg_left (sum_abs_le_sqrt_mul_l2 x) (inv_nonneg.mpr hs.le)
      _ = l2 x := by rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

/-- `‖x‖₂ ≤ √n ‖x‖_∞`. -/
theorem l2_le_sqrt_mul_sup (x : Fin n → ℝ) : l2 x ≤ Real.sqrt n * ‖x‖ := by
  have h : ∑ i, (x i)^2 ≤ (n:ℝ) * ‖x‖^2 := by
    calc ∑ i, (x i)^2 ≤ ∑ _i : Fin n, ‖x‖^2 := sum_le_sum (fun i _ ↦ by
          rw [← sq_abs, ← Real.norm_eq_abs]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2)
      _ = n * ‖x‖^2 := by simp
  calc l2 x = Real.sqrt (∑ i, (x i)^2) := l2_eq_sqrt x
    _ ≤ Real.sqrt (n * ‖x‖^2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt n * ‖x‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg _)]

/-- An operator bound `∑ ((A x)ᵢ)² ≤ c² ∑ xᵢ²` in Euclidean-norm form. -/
theorem l2_mulVec_le {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hA : ∀ x : Fin n → ℝ, ∑ i, ((A *ᵥ x) i)^2 ≤ c^2 * ∑ i, (x i)^2) (x : Fin n → ℝ) :
    l2 (A *ᵥ x) ≤ c * l2 x :=
  l2_le_of_sq_le _ _ c hc (hA x)

/-- A design with entries bounded by `CX` maps `d` to a vector of sup norm at most
`p CX ‖d‖_∞`. -/
theorem sup_mulVec_le {p : ℕ} (Xd : Matrix (Fin n) (Fin p) ℝ) (CX : ℝ) (hCX : 0 ≤ CX)
    (hX : ∀ i j, |Xd i j| ≤ CX) (d : Fin p → ℝ) : ‖Xd *ᵥ d‖ ≤ p * CX * ‖d‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  calc |(Xd *ᵥ d) i| = |∑ j, Xd i j * d j| := rfl
    _ ≤ ∑ j, |Xd i j * d j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin p, CX * ‖d‖ := sum_le_sum (fun j _ ↦ by
        rw [abs_mul]
        refine mul_le_mul (hX i j) ?_ (abs_nonneg _) hCX
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm d j)
    _ = p * CX * ‖d‖ := by simp [mul_assoc]

theorem abs_dotProduct_le (x y : Fin n → ℝ) : |x ⬝ᵥ y| ≤ l2 x * l2 y := by
  have h := sum_mul_sq_le_sq_mul_sq univ x y
  rw [← l2_sq, ← l2_sq, ← mul_pow] at h
  exact abs_le_of_sq_le_sq h (mul_nonneg (l2_nonneg x) (l2_nonneg y))

/-- A Euclidean contraction is a contraction in the transposed sense used by
`WeightedSupremum`: `‖Γᵀ x‖² = ⟨x, Γ Γᵀ x⟩ ≤ ‖x‖ ‖Γ Γᵀ x‖ ≤ ‖x‖ ‖Γᵀ x‖`. -/
theorem transpose_contraction_of_l2_le (Γ : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ x, l2 (Γ *ᵥ x) ≤ l2 x) (x : Fin n → ℝ) :
    (Γ.transpose *ᵥ x) ⬝ᵥ (Γ.transpose *ᵥ x) ≤ x ⬝ᵥ x := by
  obtain ⟨y, hy⟩ : ∃ y, y = Γ.transpose *ᵥ x := ⟨_, rfl⟩
  have h1 : x ⬝ᵥ (Γ *ᵥ y) = y ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hy]
  have h2 : l2 y ^ 2 ≤ l2 x * l2 y := by
    rw [← dotProduct_self_eq_l2_sq, ← h1]
    exact (le_abs_self _).trans ((abs_dotProduct_le x (Γ *ᵥ y)).trans
      (mul_le_mul_of_nonneg_left (h y) (l2_nonneg x)))
  have h3 : l2 y ≤ l2 x := by
    rcases (l2_nonneg y).eq_or_lt with h0 | hpos
    · rw [← h0]
      exact l2_nonneg x
    · rw [sq] at h2
      exact le_of_mul_le_mul_right h2 hpos
  rw [← hy, dotProduct_self_eq_l2_sq, dotProduct_self_eq_l2_sq]
  exact pow_le_pow_left₀ (l2_nonneg y) h3 2

end Euclid

/-! ### Linearity and norm bounds of the smooth paths -/

section SmoothPaths

variable {n : ℕ} {I : Type*}

theorem process_add (w : Weight) (u z₁ z₂ : Fin n → ℝ) (s : ℝ) :
    process w u (z₁ + z₂) s = process w u z₁ s + process w u z₂ s := by
  simp only [process, Pi.add_apply, mul_add, sum_add_distrib]

theorem process_smul (w : Weight) (u z : Fin n → ℝ) (c s : ℝ) :
    process w u (c • z) s = c * process w u z s := by
  simp only [process, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl (fun i _ ↦ by ring)

theorem process_zero (w : Weight) (u : Fin n → ℝ) (s : ℝ) : process w u 0 s = 0 := by
  simp [process]

theorem process_sub (w : Weight) (u z₁ z₂ : Fin n → ℝ) (s : ℝ) :
    process w u (z₁ - z₂) s = process w u z₁ s - process w u z₂ s := by
  simp only [process, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem path_ext (f g : BoundedPath I) (h : ∀ i, f i = g i) : f = g :=
  lp.ext (funext h)

theorem path_add (w : Weight) (t : I → ℝ) (u z₁ z₂ : Fin n → ℝ) :
    path w t u (z₁ + z₂) = path w t u z₁ + path w t u z₂ := by
  apply path_ext
  intro i
  rw [lp.coeFn_add, Pi.add_apply, path_apply, path_apply, path_apply, process_add]

theorem path_smul (w : Weight) (t : I → ℝ) (u z : Fin n → ℝ) (c : ℝ) :
    path w t u (c • z) = c • path w t u z := by
  apply path_ext
  intro i
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, path_apply, path_apply, process_smul]

theorem path_sub (w : Weight) (t : I → ℝ) (u z₁ z₂ : Fin n → ℝ) :
    path w t u (z₁ - z₂) = path w t u z₁ - path w t u z₂ := by
  apply path_ext
  intro i
  rw [lp.coeFn_sub, Pi.sub_apply, path_apply, path_apply, path_apply, process_sub]

theorem path_norm_le (w : Weight) (t : I → ℝ) (u z : Fin n → ℝ) :
    ‖path w t u z‖ ≤ (Real.sqrt n)⁻¹ * ∑ i, |z i| := by
  apply lp.norm_le_of_forall_le (by positivity)
  intro i
  rw [path_apply, Real.norm_eq_abs]
  exact process_abs_bound w u z (t i)

theorem path_norm_le_l2 (w : Weight) (t : I → ℝ) (u z : Fin n → ℝ) :
    ‖path w t u z‖ ≤ l2 z :=
  (path_norm_le w t u z).trans (inv_sqrt_mul_sum_abs_le_l2 z)

theorem path_norm_le_of_forall (w : Weight) (t : I → ℝ) (u z : Fin n → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ s, |process w u z s| ≤ c) : ‖path w t u z‖ ≤ c := by
  apply lp.norm_le_of_forall_le hc
  intro i
  rw [path_apply, Real.norm_eq_abs]
  exact h (t i)

theorem exists_lt_of_lt_path_norm (w : Weight) (t : I → ℝ) (u z : Fin n → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (h : B < ‖path w t u z‖) : ∃ s, B < |process w u z s| := by
  by_contra hcon
  have hall : ∀ s, |process w u z s| ≤ B := fun s ↦ not_lt.mp (not_exists.mp hcon s)
  exact absurd h (not_lt.mpr (path_norm_le_of_forall w t u z B hB hall))

/-- Lipschitz weights: perturbing the fitted values by `u' − u` changes the
smooth process by at most `L n^{-1/2} ∑ |u'ᵢ − uᵢ| |zᵢ|`. -/
theorem process_sub_process_abs_le (w : Weight) (L : ℝ)
    (hw : ∀ x y, |w x - w y| ≤ L * |x - y|) (u u' z : Fin n → ℝ) (s : ℝ) :
    |process w u' z s - process w u z s| ≤
      L * ((Real.sqrt n)⁻¹ * ∑ i, |u' i - u i| * |z i|) := by
  have hinv : (0:ℝ) ≤ (Real.sqrt n)⁻¹ := by positivity
  have hsum : |∑ i, (w (u' i - s) * z i - w (u i - s) * z i)| ≤
      L * ∑ i, |u' i - u i| * |z i| := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ ↦ ?_))
    rw [← sub_mul, abs_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    calc |w (u' i - s) - w (u i - s)| ≤ L * |(u' i - s) - (u i - s)| := hw _ _
      _ = L * |u' i - u i| := by rw [show (u' i - s) - (u i - s) = u' i - u i by ring]
  calc |process w u' z s - process w u z s|
      = (Real.sqrt n)⁻¹ * |∑ i, (w (u' i - s) * z i - w (u i - s) * z i)| := by
        simp only [process]
        rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg hinv]
    _ ≤ (Real.sqrt n)⁻¹ * (L * ∑ i, |u' i - u i| * |z i|) :=
        mul_le_mul_of_nonneg_left hsum hinv
    _ = L * ((Real.sqrt n)⁻¹ * ∑ i, |u' i - u i| * |z i|) := by ring

/-- Lipschitz weights: if the fitted values move by at most `δ`, the smooth
path moves by at most `L δ ‖z‖₂` in the supremum norm. -/
theorem path_sub_norm_le_lipschitz (w : Weight) (L : ℝ) (hL : 0 ≤ L)
    (hw : ∀ x y, |w x - w y| ≤ L * |x - y|) (t : I → ℝ) (u u' z : Fin n → ℝ)
    (δ : ℝ) (hδ : 0 ≤ δ) (hclose : ∀ i, |u' i - u i| ≤ δ) :
    ‖path w t u' z - path w t u z‖ ≤ L * δ * l2 z := by
  apply lp.norm_le_of_forall_le (mul_nonneg (mul_nonneg hL hδ) (l2_nonneg z))
  intro i
  rw [lp.coeFn_sub, Pi.sub_apply, path_apply, path_apply, Real.norm_eq_abs]
  refine (process_sub_process_abs_le w L hw u u' z (t i)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hL
  calc (Real.sqrt n)⁻¹ * ∑ i, |u' i - u i| * |z i|
      ≤ (Real.sqrt n)⁻¹ * ∑ i, δ * |z i| := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (hclose i) (abs_nonneg _))
    _ = δ * ((Real.sqrt n)⁻¹ * ∑ i, |z i|) := by rw [← mul_sum]; ring
    _ ≤ δ * l2 z := mul_le_mul_of_nonneg_left (inv_sqrt_mul_sum_abs_le_l2 z) hδ

end SmoothPaths

/-! ### Linearity and norm bounds of the indicator paths -/

section IndicatorPaths

variable {n : ℕ} {I : Type*}

theorem indicatorProcess_add (u z₁ z₂ : Fin n → ℝ) (s : ℝ) :
    indicatorProcess u (z₁ + z₂) s = indicatorProcess u z₁ s + indicatorProcess u z₂ s := by
  simp only [indicatorProcess, Pi.add_apply, mul_add, sum_add_distrib]

theorem indicatorProcess_sub (u z₁ z₂ : Fin n → ℝ) (s : ℝ) :
    indicatorProcess u (z₁ - z₂) s = indicatorProcess u z₁ s - indicatorProcess u z₂ s := by
  simp only [indicatorProcess, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem indicatorProcess_abs_bound (u z : Fin n → ℝ) (t : ℝ) :
    |indicatorProcess u z t| ≤ (Real.sqrt n)⁻¹ * ∑ i, |z i| := by
  unfold indicatorProcess
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (Real.sqrt n)⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  unfold threshold
  split_ifs <;> simp

theorem oraclePath_add (t : I → ℝ) (u z₁ z₂ : Fin n → ℝ) :
    oraclePath t u (z₁ + z₂) = oraclePath t u z₁ + oraclePath t u z₂ := by
  apply path_ext
  intro i
  rw [lp.coeFn_add, Pi.add_apply, oracle_path_apply, oracle_path_apply, oracle_path_apply,
    indicatorProcess_add]

theorem oraclePath_smul (t : I → ℝ) (u z : Fin n → ℝ) (c : ℝ) :
    oraclePath t u (c • z) = c • oraclePath t u z := by
  apply path_ext
  intro i
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, oracle_path_apply, oracle_path_apply,
    TextFacts.indicatorProcess_smul]

theorem oraclePath_sub (t : I → ℝ) (u z₁ z₂ : Fin n → ℝ) :
    oraclePath t u (z₁ - z₂) = oraclePath t u z₁ - oraclePath t u z₂ := by
  apply path_ext
  intro i
  rw [lp.coeFn_sub, Pi.sub_apply, oracle_path_apply, oracle_path_apply, oracle_path_apply,
    indicatorProcess_sub]

theorem oraclePath_norm_le (t : I → ℝ) (u z : Fin n → ℝ) :
    ‖oraclePath t u z‖ ≤ (Real.sqrt n)⁻¹ * ∑ i, |z i| := by
  apply lp.norm_le_of_forall_le (by positivity)
  intro i
  rw [oracle_path_apply, Real.norm_eq_abs]
  exact indicatorProcess_abs_bound u z (t i)

theorem oraclePath_norm_le_l2 (t : I → ℝ) (u z : Fin n → ℝ) : ‖oraclePath t u z‖ ≤ l2 z :=
  (oraclePath_norm_le t u z).trans (inv_sqrt_mul_sum_abs_le_l2 z)

theorem oraclePath_norm_le_of_forall (t : I → ℝ) (u z : Fin n → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (h : ∀ s, |indicatorProcess u z s| ≤ c) : ‖oraclePath t u z‖ ≤ c := by
  apply lp.norm_le_of_forall_le hc
  intro i
  rw [oracle_path_apply, Real.norm_eq_abs]
  exact h (t i)

theorem exists_lt_of_lt_oraclePath_norm (t : I → ℝ) (u z : Fin n → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (h : B < ‖oraclePath t u z‖) : ∃ s, B < |indicatorProcess u z s| := by
  by_contra hcon
  have hall : ∀ s, |indicatorProcess u z s| ≤ B := fun s ↦ not_lt.mp (not_exists.mp hcon s)
  exact absurd h (not_lt.mpr (oraclePath_norm_le_of_forall t u z B hB hall))

/-- Band confinement: if the fitted values move by at most `δ` and the band
`{i : |uᵢ − s| ≤ δ}` has at most `K` elements for every `s`, the indicator
process changes by at most `n^{-1/2} K ‖z‖_∞`. -/
theorem indicatorProcess_sub_abs_le_band (u u' z : Fin n → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hclose : ∀ i, |u' i - u i| ≤ δ) (K : ℝ)
    (hband : ∀ s : ℝ, ((univ.filter (fun i ↦ |u i - s| ≤ δ)).card : ℝ) ≤ K) (s : ℝ) :
    |indicatorProcess u' z s - indicatorProcess u z s| ≤ (Real.sqrt n)⁻¹ * (K * ‖z‖) := by
  refine (TextFacts.abs_indicatorProcess_sub_le u u' z s).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hsub : univ.filter (fun i ↦ threshold (u' i) s ≠ threshold (u i) s) ⊆
      univ.filter (fun i ↦ |u i - s| ≤ δ) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact TextFacts.abs_sub_le_of_threshold_ne (u' i) (u i) s δ hδ (hclose i) hi
  calc ∑ i ∈ univ.filter (fun i ↦ threshold (u' i) s ≠ threshold (u i) s), |z i|
      ≤ ∑ i ∈ univ.filter (fun i ↦ |u i - s| ≤ δ), |z i| :=
        sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ abs_nonneg _)
    _ ≤ ((univ.filter (fun i ↦ |u i - s| ≤ δ)).card : ℝ) * ‖z‖ := by
        have h := sum_le_card_nsmul (univ.filter (fun i ↦ |u i - s| ≤ δ)) (fun i ↦ |z i|) ‖z‖
          (fun i _ ↦ by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm z i)
        simpa only [nsmul_eq_mul] using h
    _ ≤ K * ‖z‖ := mul_le_mul_of_nonneg_right (hband s) (norm_nonneg _)

theorem oraclePath_sub_norm_le_band (t : I → ℝ) (u u' z : Fin n → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hclose : ∀ i, |u' i - u i| ≤ δ) (K : ℝ) (hK : 0 ≤ K)
    (hband : ∀ s : ℝ, ((univ.filter (fun i ↦ |u i - s| ≤ δ)).card : ℝ) ≤ K) :
    ‖oraclePath t u' z - oraclePath t u z‖ ≤ (Real.sqrt n)⁻¹ * (K * ‖z‖) := by
  apply lp.norm_le_of_forall_le (by positivity)
  intro i
  rw [lp.coeFn_sub, Pi.sub_apply, oracle_path_apply, oracle_path_apply, Real.norm_eq_abs]
  exact indicatorProcess_sub_abs_le_band u u' z δ hδ hclose K hband (t i)

end IndicatorPaths

/-! ### Tail bounds transferred to the sample space -/

section Tails

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A uniform dyadic tail `P{‖X_m‖ > 96K + 160} ≤ 60·2^{-K}` gives stochastic
boundedness. -/
theorem bounded_of_uniform_tail {E : Type*} [NormedAddCommGroup E]
    (P : Measure Ω) (X : ℕ → Ω → E)
    (h : ∀ (K : ℕ) m, P {ω | 96 * (K:ℝ) + 160 < ‖X m ω‖} ≤ ENNReal.ofReal (60 / (2:ℝ)^K)) :
    Bounded (fun _ ↦ P) X := by
  intro η hη
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (1/2 : ℝ)^K < η/60 :=
    exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  refine ⟨96 * K + 160, by positivity, Eventually.of_forall (fun m ↦ ?_)⟩
  refine lt_of_le_of_lt (h K m) ?_
  rw [ENNReal.ofReal_lt_ofReal_iff hη]
  rw [_root_.one_div_pow] at hK
  calc (60:ℝ) / 2^K = 60 * (1 / 2^K) := by ring
    _ < 60 * (η/60) := by gcongr
    _ = η := by ring

/-- The smooth oracle process of contracted standard-normal marks at
deterministic fitted values is stochastically bounded in the supremum norm. -/
theorem oracle_process_bounded_smooth {I : Type*} (P : Measure Ω) [IsProbabilityMeasure P]
    (w : Weight) (t : I → ℝ) (N : ℕ → ℕ)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (Γ : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hΓ : ∀ m (x : Fin (N m) → ℝ), ((Γ m).transpose *ᵥ x) ⬝ᵥ ((Γ m).transpose *ᵥ x) ≤ x ⬝ᵥ x)
    (U : (m : ℕ) → Fin (N m) → ℝ) :
    Bounded (fun _ ↦ P) (fun m ω ↦ path w t (U m) (Γ m *ᵥ ξ m ω)) := by
  apply bounded_of_uniform_tail
  intro K m
  have hK : (0:ℝ) ≤ 96 * K + 160 := by positivity
  rcases Nat.eq_zero_or_pos (N m) with h0 | hpos
  · have hempty : {ω | 96 * (K:ℝ) + 160 < ‖path w t (U m) (Γ m *ᵥ ξ m ω)‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      refine (path_norm_le _ _ _ _).trans ?_
      rw [inv_sqrt_eq_zero_of_eq_zero h0, zero_mul]
      exact hK
    rw [hempty, measure_empty]
    exact zero_le
  · have hn : (0:ℝ) < N m := by exact_mod_cast hpos
    have hbound := weighted_smooth_sup_tail w (Γ m) (U m) (fun _ ↦ 1) (hΓ m) K
    simp only [one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      div_self hn.ne', Real.sqrt_one] at hbound
    refine (measure_mono ?_).trans ((Measure.le_map_apply (hξm m).aemeasurable _).trans
      (by rw [hξ m]; exact hbound))
    intro ω hω
    obtain ⟨s, hs⟩ := exists_lt_of_lt_path_norm w t (U m) (Γ m *ᵥ ξ m ω) _ hK hω
    exact ⟨s, by simpa only [process] using hs⟩

/-- The indicator oracle process of contracted standard-normal marks at
deterministic fitted values is stochastically bounded in the supremum norm. -/
theorem oracle_process_bounded_indicator {I : Type*} (P : Measure Ω) [IsProbabilityMeasure P]
    (t : I → ℝ) (N : ℕ → ℕ)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (Γ : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hΓ : ∀ m (x : Fin (N m) → ℝ), ((Γ m).transpose *ᵥ x) ⬝ᵥ ((Γ m).transpose *ᵥ x) ≤ x ⬝ᵥ x)
    (U : (m : ℕ) → Fin (N m) → ℝ) :
    Bounded (fun _ ↦ P) (fun m ω ↦ oraclePath t (U m) (Γ m *ᵥ ξ m ω)) := by
  apply bounded_of_uniform_tail
  intro K m
  have hK : (0:ℝ) ≤ 96 * K + 160 := by positivity
  have hbound := contraction_indicator_sup_tail (Γ m) (U m) (hΓ m) K
  refine (measure_mono ?_).trans ((Measure.le_map_apply (hξm m).aemeasurable _).trans
    (by rw [hξ m]; exact hbound))
  intro ω hω
  exact exists_lt_of_lt_oraclePath_norm t (U m) (Γ m *ᵥ ξ m ω) _ hK hω

theorem tendsto_two_mul_exp_neg_sqrt :
    Tendsto (fun n : ℕ ↦ 2 * (n:ℝ) * Real.exp (-(Real.sqrt n)/2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt n / 2) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const two_pos
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp h1
  have h3 := h2.const_mul 8
  rw [mul_zero] at h3
  refine h3.congr (fun n ↦ ?_)
  simp only [Function.comp_apply]
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n), neg_div]
  ring

theorem tendsto_inv_sqrt (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun m ↦ (Real.sqrt (N m : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN))

theorem tendsto_inv_sqrt_sqrt (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun m ↦ (Real.sqrt (Real.sqrt (N m : ℝ)))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)))

/-- **Coordinate maximum of contracted marks is `o_p(n^{1/4})`**: by the
union bound `P{max_i |(Γ ξ)_i| ≥ n^{1/4}} ≤ 2 n e^{-√n/2} → 0`. -/
theorem coordinate_max_bounded (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (Γ : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hΓ : ∀ m (x : Fin (N m) → ℝ), ((Γ m).transpose *ᵥ x) ⬝ᵥ ((Γ m).transpose *ᵥ x) ≤ x ⬝ᵥ x) :
    Bounded (fun _ ↦ P) (fun m ω ↦ (Real.sqrt (Real.sqrt (N m : ℝ)))⁻¹ * ‖Γ m *ᵥ ξ m ω‖) := by
  intro η hη
  refine ⟨1, one_pos, ?_⟩
  have hlim := ENNReal.tendsto_ofReal (tendsto_two_mul_exp_neg_sqrt.comp hN)
  rw [ENNReal.ofReal_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη)),
    hN.eventually (eventually_ge_atTop 1)] with m hm hm1
  have hn : (0:ℝ) < N m := by exact_mod_cast hm1
  have hpos : 0 < Real.sqrt (Real.sqrt (N m : ℝ)) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn)
  have hbound := contraction_coordinate_max_tail (Γ m) (hΓ m) hpos.le
  rw [Real.sq_sqrt (Real.sqrt_nonneg _)] at hbound
  refine lt_of_le_of_lt ((measure_mono ?_).trans (Measure.le_map_apply (hξm m).aemeasurable _))
    (by rw [hξ m]; exact hbound.trans_lt hm)
  intro ω hω
  change 1 < ‖(Real.sqrt (Real.sqrt (N m : ℝ)))⁻¹ * ‖Γ m *ᵥ ξ m ω‖‖ at hω
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), lt_inv_mul_iff₀ hpos, mul_one] at hω
  by_contra hcon
  have hall : ∀ i, |(Γ m *ᵥ ξ m ω) i| ≤ Real.sqrt (Real.sqrt (N m : ℝ)) :=
    fun i ↦ (not_le.mp (not_exists.mp hcon i)).le
  have hle : ‖Γ m *ᵥ ξ m ω‖ ≤ Real.sqrt (Real.sqrt (N m : ℝ)) :=
    (pi_norm_le_iff_of_nonneg hpos.le).mpr (fun i ↦ by rw [Real.norm_eq_abs]; exact hall i)
  linarith

/-- Markov: `P{∑ ξᵢ² ≥ B² n} ≤ 1/B²` under `ξ ~ N(0, I_n)`. -/
theorem sum_sq_tail (n : ℕ) (B : ℝ) (hB : 0 < B) (hn : 0 < n) :
    standardNormalLaw (Fin n) {z | B^2 * n ≤ ∑ i, (z i)^2} ≤ ENNReal.ofReal (1 / B^2) := by
  set μ := standardNormalLaw (Fin n) with hμ
  have hf : Integrable (fun z : Fin n → ℝ ↦ ∑ i, (z i)^2) μ := by
    have h := integrable_finsetSum (μ := μ) univ
      (fun i _ ↦ SecondarySufficient.coordinate_sq_integrable (1 : Matrix (Fin n) (Fin n) ℝ) i)
    simpa only [Matrix.one_mulVec] using h
  have hnn : 0 ≤ᵐ[μ] (fun z : Fin n → ℝ ↦ ∑ i, (z i)^2) :=
    Eventually.of_forall (fun z ↦ sum_nonneg (fun i _ ↦ sq_nonneg _))
  have hint : ∫ z, ∑ i, (z i)^2 ∂μ = n := by
    have h := SecondarySufficient.sum_sq_second_moment (1 : Matrix (Fin n) (Fin n) ℝ)
    simpa only [Matrix.one_mulVec, Matrix.transpose_one, Matrix.one_mul, Matrix.trace_one,
      Fintype.card_fin] using h
  have hmarkov := mul_meas_ge_le_integral_of_nonneg hnn hf (B^2 * n)
  rw [hint] at hmarkov
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hreal : μ.real {z | B^2 * n ≤ ∑ i, (z i)^2} ≤ 1 / B^2 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : μ.real {z | B^2 * n ≤ ∑ i, (z i)^2} * B^2 * n ≤ 1 * n := by linarith
    exact le_of_mul_le_mul_right h1 hn'
  calc μ {z | B^2 * n ≤ ∑ i, (z i)^2}
      = ENNReal.ofReal (μ.real {z | B^2 * n ≤ ∑ i, (z i)^2}) :=
        (ofReal_measureReal (by finiteness)).symm
    _ ≤ ENNReal.ofReal (1 / B^2) := ENNReal.ofReal_le_ofReal hreal

/-- `n^{-1/2} ‖ξ‖₂ = O_p(1)` for `ξ ~ N(0, I_n)`, by Markov on `∑ ξᵢ²`. -/
theorem markov_l2_bounded (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m))) :
    Bounded (fun _ ↦ P) (fun m ω ↦ (Real.sqrt (N m : ℝ))⁻¹ * l2 (ξ m ω)) := by
  intro η hη
  have hB : 0 < Real.sqrt (2/η) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨Real.sqrt (2/η), hB, Eventually.of_forall (fun m ↦ ?_)⟩
  set B := Real.sqrt (2/η) with hBdef
  have hB2 : B^2 = 2/η := Real.sq_sqrt (by positivity)
  rcases Nat.eq_zero_or_pos (N m) with h0 | hpos
  · have hempty : {ω | B < ‖(Real.sqrt (N m : ℝ))⁻¹ * l2 (ξ m ω)‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt,
        inv_sqrt_eq_zero_of_eq_zero h0, zero_mul, norm_zero]
      exact hB.le
    rw [hempty, measure_empty]
    exact ENNReal.ofReal_pos.mpr hη
  · have hsq : 0 < Real.sqrt (N m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hpos)
    have hsub : {ω | B < ‖(Real.sqrt (N m : ℝ))⁻¹ * l2 (ξ m ω)‖} ⊆
        ξ m ⁻¹' {z | B^2 * (N m : ℝ) ≤ ∑ i, (z i)^2} := by
      intro ω hω
      change B < ‖(Real.sqrt (N m : ℝ))⁻¹ * l2 (ξ m ω)‖ at hω
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (l2_nonneg _)),
        lt_inv_mul_iff₀ hsq] at hω
      show B^2 * (N m : ℝ) ≤ ∑ i, (ξ m ω i)^2
      rw [← l2_sq]
      have h2 : (Real.sqrt (N m : ℝ) * B)^2 ≤ l2 (ξ m ω)^2 :=
        pow_le_pow_left₀ (by positivity) hω.le 2
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h2
      linarith
    calc P {ω | B < ‖(Real.sqrt (N m : ℝ))⁻¹ * l2 (ξ m ω)‖}
        ≤ P (ξ m ⁻¹' {z | B^2 * (N m : ℝ) ≤ ∑ i, (z i)^2}) := measure_mono hsub
      _ ≤ P.map (ξ m) {z | B^2 * (N m : ℝ) ≤ ∑ i, (z i)^2} :=
          Measure.le_map_apply (hξm m).aemeasurable _
      _ = standardNormalLaw (Fin (N m)) {z | B^2 * (N m : ℝ) ≤ ∑ i, (z i)^2} := by rw [hξ m]
      _ ≤ ENNReal.ofReal (1 / B^2) := sum_sq_tail (N m) B hB hpos
      _ < ENNReal.ofReal η := by
          rw [ENNReal.ofReal_lt_ofReal_iff hη, hB2, one_div_div]
          linarith

end Tails

/-! ### The contraction `κ⁻¹ σ (M' S)` -/

section Whitening

variable {n : ℕ}

/-- `κ = |σ| C + 1 > 0`, a bound on the operator norm of `σ (M S)`. -/
noncomputable def kappa (σ C : ℝ) : ℝ := |σ| * C + 1

theorem kappa_pos (σ C : ℝ) (hC : 0 ≤ C) : 0 < kappa σ C := by
  unfold kappa
  positivity

/-- The contraction `κ⁻¹ σ (M S)`, built from the product `MS = M S`. -/
noncomputable def whitenedContraction (σ : ℝ) (MS : Matrix (Fin n) (Fin n) ℝ) (C : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := (kappa σ C)⁻¹ • (σ • MS)

theorem whitened_l2_le (σ : ℝ) (MS : Matrix (Fin n) (Fin n) ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hMS : ∀ x : Fin n → ℝ, ∑ i, ((MS *ᵥ x) i)^2 ≤ C^2 * ∑ i, (x i)^2) (x : Fin n → ℝ) :
    l2 ((σ • MS) *ᵥ x) ≤ kappa σ C * l2 x := by
  rw [Matrix.smul_mulVec, l2_smul]
  calc |σ| * l2 (MS *ᵥ x) ≤ |σ| * (C * l2 x) :=
        mul_le_mul_of_nonneg_left (l2_mulVec_le MS C hC hMS x) (abs_nonneg _)
    _ = (|σ| * C) * l2 x := by ring
    _ ≤ kappa σ C * l2 x := by
        unfold kappa
        exact mul_le_mul_of_nonneg_right (by linarith) (l2_nonneg x)

theorem whitenedContraction_contraction (σ : ℝ) (MS : Matrix (Fin n) (Fin n) ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hMS : ∀ x : Fin n → ℝ, ∑ i, ((MS *ᵥ x) i)^2 ≤ C^2 * ∑ i, (x i)^2)
    (x : Fin n → ℝ) :
    ((whitenedContraction σ MS C).transpose *ᵥ x) ⬝ᵥ
      ((whitenedContraction σ MS C).transpose *ᵥ x) ≤ x ⬝ᵥ x := by
  apply transpose_contraction_of_l2_le
  intro y
  have hκ := kappa_pos σ C hC
  unfold whitenedContraction
  rw [Matrix.smul_mulVec, l2_smul, abs_of_pos (inv_pos.mpr hκ)]
  calc (kappa σ C)⁻¹ * l2 ((σ • MS) *ᵥ y) ≤ (kappa σ C)⁻¹ * (kappa σ C * l2 y) :=
        mul_le_mul_of_nonneg_left (whitened_l2_le σ MS C hC hMS y) (inv_nonneg.mpr hκ.le)
    _ = l2 y := by rw [← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]

theorem whitened_eq_kappa_smul (σ : ℝ) (MS : Matrix (Fin n) (Fin n) ℝ) (C : ℝ) (hC : 0 ≤ C)
    (x : Fin n → ℝ) :
    σ • (MS *ᵥ x) = kappa σ C • (whitenedContraction σ MS C *ᵥ x) := by
  have hκ := (kappa_pos σ C hC).ne'
  unfold whitenedContraction
  rw [Matrix.smul_mulVec, Matrix.smul_mulVec, smul_smul, smul_smul]
  congr 1
  field_simp

/-- `A (σ S ξ − X d) = σ (A S) ξ − (A X) d`. -/
theorem mulVec_residual {p : ℕ} (A S : Matrix (Fin n) (Fin n) ℝ) (Xd : Matrix (Fin n) (Fin p) ℝ)
    (σ : ℝ) (ξ : Fin n → ℝ) (d : Fin p → ℝ) :
    A *ᵥ (σ • (S *ᵥ ξ) - Xd *ᵥ d) = σ • ((A * S) *ᵥ ξ) - (A * Xd) *ᵥ d := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- `‖B d‖₂ ≤ CB √n √p ‖d‖_∞` under the normalized bound `‖B v‖₂² ≤ CB² n ‖v‖₂²`. -/
theorem l2_design_le {p : ℕ} (BX : Matrix (Fin n) (Fin p) ℝ) (CB : ℝ) (hCB : 0 ≤ CB)
    (hBX : ∀ v : Fin p → ℝ, ∑ i, ((BX *ᵥ v) i)^2 ≤ CB^2 * (n : ℝ) * ∑ j, (v j)^2)
    (d : Fin p → ℝ) :
    l2 (BX *ᵥ d) ≤ CB * Real.sqrt n * (Real.sqrt p * ‖d‖) := by
  calc l2 (BX *ᵥ d) ≤ (CB * Real.sqrt (n : ℝ)) * l2 d := by
        apply l2_le_of_sq_le _ _ _ (by positivity)
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        exact hBX d
    _ ≤ (CB * Real.sqrt (n : ℝ)) * (Real.sqrt p * ‖d‖) :=
        mul_le_mul_of_nonneg_left (l2_le_sqrt_mul_sup _) (by positivity)

/-- `‖σ (M S) ξ − (M X) d‖₂ ≤ |σ| C ‖ξ‖₂ + CMX √n √p ‖d‖_∞`. -/
theorem term_l2_le {p : ℕ} (σ : ℝ) (MS : Matrix (Fin n) (Fin n) ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hMS : ∀ x : Fin n → ℝ, ∑ i, ((MS *ᵥ x) i)^2 ≤ C^2 * ∑ i, (x i)^2)
    (MX : Matrix (Fin n) (Fin p) ℝ) (CMX : ℝ) (hCMX : 0 ≤ CMX)
    (hMX : ∀ v : Fin p → ℝ, ∑ i, ((MX *ᵥ v) i)^2 ≤ CMX^2 * (n : ℝ) * ∑ j, (v j)^2)
    (ξ : Fin n → ℝ) (d : Fin p → ℝ) :
    l2 (σ • (MS *ᵥ ξ) - MX *ᵥ d) ≤
      |σ| * C * l2 ξ + CMX * Real.sqrt n * (Real.sqrt p * ‖d‖) := by
  refine (l2_sub_le _ _).trans (add_le_add ?_ (l2_design_le MX CMX hCMX hMX d))
  rw [l2_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (l2_mulVec_le MS C hC hMS ξ) (abs_nonneg _)

theorem remainder_arith (s r a l b : ℝ) (hs : 0 < s) :
    a * r * l + r * s * b = (s * r) * (a * (s⁻¹ * l) + b) := by
  field_simp

theorem smooth_arith (L p c D A l CMX s q : ℝ) (hs : 0 < s) :
    L * (p * c * D) * (A * l + CMX * s * (q * D)) =
      L * p * c * ((s * D) * (A * (s⁻¹ * l) + CMX * q * D)) := by
  field_simp

end Whitening

/-! ### Part (a): scale replacement for the `O_S` processes -/

section ScaleReplacement

variable {Ω I : Type*} [MeasurableSpace Ω]

/-- The scale identity `(σ̂⁻¹ Q − σ⁻¹ Q) r = (σ/σ̂ − 1) · σ⁻¹ Q r`; with Lean's
`0⁻¹ = 0` it holds for every `σ̂`, only `σ ≠ 0` is used. -/
theorem scale_mulVec_identity {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (σ sh : ℝ) (hσ : σ ≠ 0) :
    (sh⁻¹ • Q - σ⁻¹ • Q) *ᵥ r = (σ / sh - 1) • (σ⁻¹ • (Q *ᵥ r)) := by
  rw [TextFacts.scale_matrix_identity Q σ sh hσ, Matrix.smul_mulVec, Matrix.smul_mulVec]

/-- **Covariance replacement (a), smooth weights**: for the `O_S` processes the
plug-in remainder is `(σ/σ̂ − 1)` times the fitted process at the true scale,
hence `o_p(1)` once that process is `O_p(1)`. -/
theorem scale_replacement_smooth (P : Measure Ω) [IsProbabilityMeasure P]
    (w : SmoothWeights.Weight) (t : I → ℝ) (N : ℕ → ℕ)
    (σ : ℝ) (hσ : σ ≠ 0) (σhat : ℕ → Ω → ℝ)
    (hscale : Small (fun _ ↦ P) (fun m ω ↦ σ / σhat m ω - 1))
    (Bm : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (uhat rhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (hbdd : Bounded (fun _ ↦ P) (fun m ω ↦
      SmoothMatrices.path w t (uhat m ω) (σ⁻¹ • (Bm m ω *ᵥ rhat m ω)))) :
    Small (fun _ ↦ P) (fun m ω ↦ SmoothMatrices.path w t (uhat m ω)
      (((σhat m ω)⁻¹ • Bm m ω - σ⁻¹ • Bm m ω) *ᵥ rhat m ω)) := by
  have h := small_bilinear (fun _ ↦ P) (fun m ω ↦ σ / σhat m ω - 1)
    (fun m ω ↦ path w t (uhat m ω) (σ⁻¹ • (Bm m ω *ᵥ rhat m ω)))
    (fun (c : ℝ) (f : BoundedPath I) ↦ c • f) 1 zero_le_one
    (fun c f ↦ by rw [norm_smul, one_mul]) hscale hbdd
  apply small_of_norm_le _ _ _ h
  intro m ω
  rw [scale_mulVec_identity _ _ σ _ hσ, path_smul]

/-- **Covariance replacement (a), indicator weights**. -/
theorem scale_replacement_indicator (P : Measure Ω) [IsProbabilityMeasure P]
    (t : I → ℝ) (N : ℕ → ℕ)
    (σ : ℝ) (hσ : σ ≠ 0) (σhat : ℕ → Ω → ℝ)
    (hscale : Small (fun _ ↦ P) (fun m ω ↦ σ / σhat m ω - 1))
    (Bm : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (uhat rhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (hbdd : Bounded (fun _ ↦ P) (fun m ω ↦
      LMMGlobalOracle.oraclePath t (uhat m ω) (σ⁻¹ • (Bm m ω *ᵥ rhat m ω)))) :
    Small (fun _ ↦ P) (fun m ω ↦ LMMGlobalOracle.oraclePath t (uhat m ω)
      (((σhat m ω)⁻¹ • Bm m ω - σ⁻¹ • Bm m ω) *ᵥ rhat m ω)) := by
  have h := small_bilinear (fun _ ↦ P) (fun m ω ↦ σ / σhat m ω - 1)
    (fun m ω ↦ oraclePath t (uhat m ω) (σ⁻¹ • (Bm m ω *ᵥ rhat m ω)))
    (fun (c : ℝ) (f : BoundedPath I) ↦ c • f) 1 zero_le_one
    (fun c f ↦ by rw [norm_smul, one_mul]) hscale hbdd
  apply small_of_norm_le _ _ _ h
  intro m ω
  rw [scale_mulVec_identity _ _ σ _ hσ, oraclePath_smul]

/-- The design term `n^{-1/2} a_t(u)ᵀ (σ⁻¹ B X) d` is bounded by
`CB √p ‖√n d‖_∞` under the normalized-design bound (V3). -/
theorem design_term_norm_le {n p : ℕ} (F : (Fin n → ℝ) → BoundedPath I)
    (hF : ∀ z, ‖F z‖ ≤ (Real.sqrt n)⁻¹ * ∑ i, |z i|)
    (BX : Matrix (Fin n) (Fin p) ℝ) (CB : ℝ) (hCB : 0 ≤ CB)
    (hBX : ∀ v : Fin p → ℝ, ∑ i, ((BX *ᵥ v) i)^2 ≤ CB^2 * (n : ℝ) * ∑ j, (v j)^2)
    (d : Fin p → ℝ) :
    ‖F (BX *ᵥ d)‖ ≤ CB * Real.sqrt p * ‖Real.sqrt (n : ℝ) • d‖ := by
  calc ‖F (BX *ᵥ d)‖ ≤ l2 (BX *ᵥ d) := (hF _).trans (inv_sqrt_mul_sum_abs_le_l2 _)
    _ ≤ CB * Real.sqrt (n : ℝ) * (Real.sqrt p * ‖d‖) := l2_design_le BX CB hCB hBX d
    _ = CB * Real.sqrt p * ‖Real.sqrt (n : ℝ) • d‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        ring

/-- Generic form of the fitted-process bound: `F û (Z − BX d) = [F û (Z − BX d) − F U (Z − BX d)]
+ F U Z − F U (BX d)`, with the three pieces `o_p(1)`, `O_p(1)`, `O_p(1)`. -/
theorem fitted_true_scale_bounded_generic (P : Measure Ω) (N : ℕ → ℕ) (p : ℕ)
    (F : (m : ℕ) → (Fin (N m) → ℝ) → (Fin (N m) → ℝ) → BoundedPath I)
    (hFsub : ∀ m u z₁ z₂, F m u (z₁ - z₂) = F m u z₁ - F m u z₂)
    (hFnorm : ∀ m u z, ‖F m u z‖ ≤ (Real.sqrt (N m : ℝ))⁻¹ * ∑ i, |z i|)
    (U uhat Z : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (BX : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CB : ℝ) (hCB : 0 ≤ CB)
    (hBX : ∀ m (v : Fin p → ℝ), ∑ i, ((BX m *ᵥ v) i)^2 ≤ CB^2 * (N m : ℝ) * ∑ j, (v j)^2)
    (d : (m : ℕ) → Ω → Fin p → ℝ)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • d m ω))
    (hW : Bounded (fun _ ↦ P) (fun m ω ↦ F m (U m ω) (Z m ω)))
    (hord : Small (fun _ ↦ P) (fun m ω ↦ F m (uhat m ω) (Z m ω - BX m *ᵥ d m ω)
      - F m (U m ω) (Z m ω - BX m *ᵥ d m ω))) :
    Bounded (fun _ ↦ P) (fun m ω ↦ F m (uhat m ω) (Z m ω - BX m *ᵥ d m ω)) := by
  have hdesign : Bounded (fun _ ↦ P) (fun m ω ↦ F m (U m ω) (BX m *ᵥ d m ω)) := by
    refine bounded_of_norm_le _ _ (fun m ω ↦ CB * Real.sqrt p * ‖Real.sqrt (N m : ℝ) • d m ω‖)
      (bounded_const_mul _ _ _ (bounded_norm _ _ hd)) (fun m ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact design_term_norm_le (F m (U m ω)) (hFnorm m (U m ω)) (BX m) CB hCB (hBX m) (d m ω)
  have hsplit : ∀ m ω, F m (uhat m ω) (Z m ω - BX m *ᵥ d m ω) =
      (F m (uhat m ω) (Z m ω - BX m *ᵥ d m ω) - F m (U m ω) (Z m ω - BX m *ᵥ d m ω))
      + (F m (U m ω) (Z m ω) - F m (U m ω) (BX m *ᵥ d m ω)) := by
    intro m ω
    rw [← hFsub, sub_add_cancel]
  have hb := bounded_add (fun _ ↦ P) _ _ (small_bounded _ _ hord)
    (bounded_of_norm_le (fun _ ↦ P)
      (fun m ω ↦ F m (U m ω) (Z m ω) - F m (U m ω) (BX m *ᵥ d m ω))
      (fun m ω ↦ ‖F m (U m ω) (Z m ω)‖ + ‖F m (U m ω) (BX m *ᵥ d m ω)‖)
      (bounded_add _ _ _ (bounded_norm _ _ hW) (bounded_norm _ _ hdesign))
      (fun m ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact norm_sub_le _ _))
  refine bounded_of_norm_le _ _ _ hb (fun m ω ↦ ?_)
  exact (congrArg norm (hsplit m ω)).le

/-- **The fitted process at the true scale is `O_p(1)`, smooth weights**: from
(E3), the bounded oracle process and the normalized design. -/
theorem fitted_true_scale_bounded_smooth (P : Measure Ω) [IsProbabilityMeasure P]
    (w : SmoothWeights.Weight) (t : I → ℝ) (N : ℕ → ℕ) (p : ℕ)
    (U uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (Z : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (BX : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CB : ℝ) (hCB : 0 ≤ CB)
    (hBX : ∀ m (v : Fin p → ℝ), ∑ i, ((BX m *ᵥ v) i)^2 ≤ CB^2 * (N m : ℝ) * ∑ j, (v j)^2)
    (d : (m : ℕ) → Ω → Fin p → ℝ)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • d m ω))
    (hW : Bounded (fun _ ↦ P) (fun m ω ↦ SmoothMatrices.path w t (U m ω) (Z m ω)))
    (hord : Small (fun _ ↦ P) (fun m ω ↦
      SmoothMatrices.path w t (uhat m ω) (Z m ω - BX m *ᵥ d m ω)
      - SmoothMatrices.path w t (U m ω) (Z m ω - BX m *ᵥ d m ω))) :
    Bounded (fun _ ↦ P) (fun m ω ↦ SmoothMatrices.path w t (uhat m ω) (Z m ω - BX m *ᵥ d m ω)) :=
  fitted_true_scale_bounded_generic P N p (fun _ u z ↦ path w t u z)
    (fun _ u z₁ z₂ ↦ path_sub w t u z₁ z₂) (fun _ u z ↦ path_norm_le w t u z)
    U uhat Z BX CB hCB hBX d hd hW hord

/-- **The fitted process at the true scale is `O_p(1)`, indicator weights**. -/
theorem fitted_true_scale_bounded_indicator (P : Measure Ω) [IsProbabilityMeasure P]
    (t : I → ℝ) (N : ℕ → ℕ) (p : ℕ)
    (U uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (Z : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (BX : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CB : ℝ) (hCB : 0 ≤ CB)
    (hBX : ∀ m (v : Fin p → ℝ), ∑ i, ((BX m *ᵥ v) i)^2 ≤ CB^2 * (N m : ℝ) * ∑ j, (v j)^2)
    (d : (m : ℕ) → Ω → Fin p → ℝ)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • d m ω))
    (hW : Bounded (fun _ ↦ P) (fun m ω ↦ LMMGlobalOracle.oraclePath t (U m ω) (Z m ω)))
    (hord : Small (fun _ ↦ P) (fun m ω ↦
      LMMGlobalOracle.oraclePath t (uhat m ω) (Z m ω - BX m *ᵥ d m ω)
      - LMMGlobalOracle.oraclePath t (U m ω) (Z m ω - BX m *ᵥ d m ω))) :
    Bounded (fun _ ↦ P) (fun m ω ↦
      LMMGlobalOracle.oraclePath t (uhat m ω) (Z m ω - BX m *ᵥ d m ω)) :=
  fitted_true_scale_bounded_generic P N p (fun _ u z ↦ oraclePath t u z)
    (fun _ u z₁ z₂ ↦ oraclePath_sub t u z₁ z₂) (fun _ u z ↦ oraclePath_norm_le t u z)
    U uhat Z BX CB hCB hBX d hd hW hord

end ScaleReplacement

/-! ### Part (b): the whitening expansion for the `F` process -/

section WhiteningExpansion

variable {Ω I : Type*} [MeasurableSpace Ω]

/-- `‖d‖_∞ = O_p(1)` once `√n d = O_p(1)`, since eventually `n ≥ 1`. -/
theorem bounded_d (P : Measure Ω) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) {p : ℕ}
    (d : (m : ℕ) → Ω → Fin p → ℝ)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • d m ω)) :
    Bounded (fun _ ↦ P) (fun m ω ↦ d m ω) := by
  apply bounded_of_eventually_norm_le _ _ _ hd
  filter_upwards [hN.eventually (eventually_ge_atTop 1)] with m hm ω
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : (1:ℝ) ≤ Real.sqrt (N m : ℝ) := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg _), one_pow]
    exact_mod_cast hm
  exact le_mul_of_one_le_left (norm_nonneg _) h1

/-- The real-arithmetic core of the indicator rate: with `t = n^{-1/4}`
(so `t² = n^{-1/2}`), `n^{-1/2} C_b ‖y‖ ≤ t · C_b (κ t g + D a)` when
`‖y‖ ≤ κ g + D a`. -/
theorem indicator_rate_bound (t Cb y g a κ D : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hCb : 0 ≤ Cb) (hD : 0 ≤ D) (ha : 0 ≤ a) (hyb : y ≤ κ * g + D * a) :
    (t * t) * (Cb * y) ≤ t * (Cb * (κ * (t * g) + D * a)) := by
  have hcp : 0 ≤ D * a := mul_nonneg hD ha
  have h1 : t * y ≤ κ * (t * g) + D * a := by
    calc t * y ≤ t * (κ * g + D * a) := mul_le_mul_of_nonneg_left hyb ht0.le
      _ = κ * (t * g) + t * (D * a) := by ring
      _ ≤ κ * (t * g) + 1 * (D * a) := add_le_add le_rfl (mul_le_mul_of_nonneg_right ht1 hcp)
      _ = _ := by ring
  calc (t * t) * (Cb * y) = t * (Cb * (t * y)) := by ring
    _ ≤ t * (Cb * (κ * (t * g) + D * a)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hCb) ht0.le

/-- **Covariance replacement (b), generic in the path constructor `F`.**
`F m u z` is any mark-linear path with `‖F m u z‖ ≤ n^{-1/2} ∑ |zᵢ|` whose
oracle version at contracted standard-normal marks is `O_p(1)`, and whose
ordering difference `F û y − F U y` is `o_p(√n)` for `y = M'_k (e − X d)`.
The matrices enter only through the products `M'_k S`, `M'_k X`, `R_n S`,
`R_n X` (trace-form conditions). -/
theorem covariance_replacement_generic (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (p K' : ℕ)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (σ : ℝ) (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (U : (m : ℕ) → Fin (N m) → ℝ)
    (Xd : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ)
    (d : (m : ℕ) → Ω → Fin p → ℝ)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • d m ω))
    (γ' : (m : ℕ) → Ω → Fin K' → ℝ)
    (hγ' : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • γ' m ω))
    (M' : (m : ℕ) → Fin K' → Matrix (Fin (N m)) (Fin (N m)) ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hMS : ∀ m k (x : Fin (N m) → ℝ),
      ∑ i, (((M' m k * S m) *ᵥ x) i)^2 ≤ C^2 * ∑ i, (x i)^2)
    (CMX : ℝ) (hCMX : 0 ≤ CMX)
    (hMX : ∀ m k (v : Fin p → ℝ),
      ∑ i, (((M' m k * Xd m) *ᵥ v) i)^2 ≤ CMX^2 * (N m : ℝ) * ∑ j, (v j)^2)
    (Rn : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (N m)) ℝ) (ρ : ℕ → Ω → ℝ)
    (hρ : ∀ m ω (x : Fin (N m) → ℝ),
      ∑ i, (((Rn m ω * S m) *ᵥ x) i)^2 ≤ (ρ m ω)^2 * ∑ i, (x i)^2)
    (hρX : ∀ m ω (v : Fin p → ℝ),
      ∑ i, (((Rn m ω * Xd m) *ᵥ v) i)^2 ≤ (ρ m ω)^2 * (N m : ℝ) * ∑ j, (v j)^2)
    (hρS : Small (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * ρ m ω))
    (uhat rhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (hrhat : ∀ m ω, rhat m ω = σ • (S m *ᵥ ξ m ω) - Xd m *ᵥ d m ω)
    (F : (m : ℕ) → (Fin (N m) → ℝ) → (Fin (N m) → ℝ) → BoundedPath I)
    (hFadd : ∀ m u z₁ z₂, F m u (z₁ + z₂) = F m u z₁ + F m u z₂)
    (hFsmul : ∀ m u (c : ℝ) z, F m u (c • z) = c • F m u z)
    (hFnorm : ∀ m u z, ‖F m u z‖ ≤ (Real.sqrt (N m : ℝ))⁻¹ * ∑ i, |z i|)
    (hFor : ∀ Γ : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ,
      (∀ m (x : Fin (N m) → ℝ), ((Γ m).transpose *ᵥ x) ⬝ᵥ ((Γ m).transpose *ᵥ x) ≤ x ⬝ᵥ x) →
      Bounded (fun _ ↦ P) (fun m ω ↦ F m (U m) (Γ m *ᵥ ξ m ω)))
    (hFdiff : ∀ k, Small (fun _ ↦ P) (fun m ω ↦ (Real.sqrt (N m : ℝ))⁻¹ *
      ‖F m (uhat m ω) (M' m k *ᵥ rhat m ω) - F m (U m) (M' m k *ᵥ rhat m ω)‖)) :
    Small (fun _ ↦ P) (fun m ω ↦ F m (uhat m ω)
      ((∑ k, γ' m ω k • M' m k + Rn m ω) *ᵥ rhat m ω)) := by
  have hFzero : ∀ m u, F m u 0 = 0 := by
    intro m u
    have h := hFsmul m u 0 0
    rwa [zero_smul, zero_smul] at h
  have hFsub : ∀ m u z₁ z₂, F m u (z₁ - z₂) = F m u z₁ - F m u z₂ := by
    intro m u z₁ z₂
    rw [sub_eq_add_neg, hFadd, ← neg_one_smul ℝ z₂, hFsmul, neg_one_smul, ← sub_eq_add_neg]
  have hFsum : ∀ m u (z : Fin K' → Fin (N m) → ℝ) (s : Finset (Fin K')),
      F m u (∑ k ∈ s, z k) = ∑ k ∈ s, F m u (z k) := by
    intro m u z s
    refine Finset.induction_on s ?_ ?_
    · simp only [sum_empty]
      exact hFzero m u
    · intro a s ha ih
      rw [sum_insert ha, sum_insert ha, hFadd, ih]
  have hdec : ∀ m ω, F m (uhat m ω) ((∑ k, γ' m ω k • M' m k + Rn m ω) *ᵥ rhat m ω)
      = ∑ k, γ' m ω k • F m (uhat m ω) (M' m k *ᵥ rhat m ω)
        + F m (uhat m ω) (Rn m ω *ᵥ rhat m ω) := by
    intro m ω
    rw [Matrix.add_mulVec, Matrix.sum_mulVec, hFadd, hFsum]
    congr 1
    apply sum_congr rfl
    intro k _
    rw [Matrix.smul_mulVec, hFsmul]
  have hξl2 := markov_l2_bounded P N ξ hξm hξ
  have hdB := bounded_d P N hN d hd
  -- the operator-norm remainder: `R_n r̂ = σ (R_n S) ξ − (R_n X) d`
  have hrem : Small (fun _ ↦ P) (fun m ω ↦ F m (uhat m ω) (Rn m ω *ᵥ rhat m ω)) := by
    have hW : Bounded (fun _ ↦ P) (fun m ω ↦
        |σ| * ((Real.sqrt (N m : ℝ))⁻¹ * l2 (ξ m ω)) + Real.sqrt p * ‖d m ω‖) :=
      bounded_add _ _ _ (bounded_const_mul _ _ _ hξl2)
        (bounded_const_mul _ _ _ (bounded_norm _ _ hdB))
    have hsm := small_mul_bounded (fun _ ↦ P) _ _ (small_norm _ _ hρS) hW
    refine small_of_norm_le _ _ _ hsm (fun m ω ↦ ?_)
    have hRHS : 0 ≤ ‖Real.sqrt (N m : ℝ) * ρ m ω‖ *
        (|σ| * ((Real.sqrt (N m : ℝ))⁻¹ * l2 (ξ m ω)) + Real.sqrt p * ‖d m ω‖) :=
      mul_nonneg (norm_nonneg _) (add_nonneg
        (mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (l2_nonneg _))) (by positivity))
    apply norm_le_norm_real _ hRHS
    rcases Nat.eq_zero_or_pos (N m) with h0 | hpos
    · have hF0 : ‖F m (uhat m ω) (Rn m ω *ᵥ rhat m ω)‖ ≤ 0 := by
        refine (hFnorm _ _ _).trans ?_
        rw [inv_sqrt_eq_zero_of_eq_zero h0, zero_mul]
      exact hF0.trans hRHS
    · have hsq : 0 < Real.sqrt (N m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hpos)
      calc ‖F m (uhat m ω) (Rn m ω *ᵥ rhat m ω)‖
          ≤ l2 (Rn m ω *ᵥ rhat m ω) := (hFnorm _ _ _).trans (inv_sqrt_mul_sum_abs_le_l2 _)
        _ ≤ |σ| * |ρ m ω| * l2 (ξ m ω) +
              |ρ m ω| * Real.sqrt (N m : ℝ) * (Real.sqrt p * ‖d m ω‖) := by
            rw [hrhat, mulVec_residual]
            exact term_l2_le σ (Rn m ω * S m) |ρ m ω| (abs_nonneg _)
              (fun x ↦ by rw [sq_abs]; exact hρ m ω x) (Rn m ω * Xd m) |ρ m ω| (abs_nonneg _)
              (fun v ↦ by rw [sq_abs]; exact hρX m ω v) (ξ m ω) (d m ω)
        _ = ‖Real.sqrt (N m : ℝ) * ρ m ω‖ *
              (|σ| * ((Real.sqrt (N m : ℝ))⁻¹ * l2 (ξ m ω)) + Real.sqrt p * ‖d m ω‖) := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos hsq]
            exact remainder_arith (Real.sqrt (N m : ℝ)) |ρ m ω| |σ| (l2 (ξ m ω))
              (Real.sqrt p * ‖d m ω‖) hsq
  -- the `k`-th expansion term
  have hterm : ∀ k, Small (fun _ ↦ P)
      (fun m ω ↦ γ' m ω k • F m (uhat m ω) (M' m k *ᵥ rhat m ω)) := by
    intro k
    have hκ := kappa_pos σ C hC
    have hΓ : ∀ m (x : Fin (N m) → ℝ),
        ((whitenedContraction σ (M' m k * S m) C).transpose *ᵥ x) ⬝ᵥ
          ((whitenedContraction σ (M' m k * S m) C).transpose *ᵥ x) ≤ x ⬝ᵥ x :=
      fun m x ↦ whitenedContraction_contraction σ (M' m k * S m) C hC (hMS m k) x
    have hy : ∀ m ω, M' m k *ᵥ rhat m ω =
        kappa σ C • (whitenedContraction σ (M' m k * S m) C *ᵥ ξ m ω)
          - (M' m k * Xd m) *ᵥ d m ω := by
      intro m ω
      rw [hrhat, mulVec_residual, whitened_eq_kappa_smul σ (M' m k * S m) C hC]
    have hA : Bounded (fun _ ↦ P)
        (fun m ω ↦ F m (U m) (whitenedContraction σ (M' m k * S m) C *ᵥ ξ m ω)) :=
      hFor _ hΓ
    have hB : Bounded (fun _ ↦ P) (fun m ω ↦
        kappa σ C * ‖F m (U m) (whitenedContraction σ (M' m k * S m) C *ᵥ ξ m ω)‖
        + CMX * Real.sqrt p * ‖Real.sqrt (N m : ℝ) • d m ω‖) :=
      bounded_add _ _ _ (bounded_const_mul _ _ _ (bounded_norm _ _ hA))
        (bounded_const_mul _ _ _ (bounded_norm _ _ hd))
    have hFUy : ∀ m ω, ‖F m (U m) (M' m k *ᵥ rhat m ω)‖ ≤
        kappa σ C * ‖F m (U m) (whitenedContraction σ (M' m k * S m) C *ᵥ ξ m ω)‖
        + CMX * Real.sqrt p * ‖Real.sqrt (N m : ℝ) • d m ω‖ := by
      intro m ω
      rw [hy, hFsub, hFsmul]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
      · exact design_term_norm_le (F m (U m)) (hFnorm m (U m)) (M' m k * Xd m) CMX hCMX
          (hMX m k) (d m ω)
    have hsmall : Small (fun _ ↦ P) (fun m ω ↦
        (Real.sqrt (N m : ℝ))⁻¹ * ‖F m (uhat m ω) (M' m k *ᵥ rhat m ω)‖) := by
      have h1 := small_mul_bounded (fun _ ↦ P) _ _
        (small_of_tendsto_zero (fun _ ↦ P) _ (tendsto_inv_sqrt N hN)) hB
      have h2 := small_add (fun _ ↦ P) _ _ h1 (hFdiff k)
      refine small_of_norm_le _ _ _ h2 (fun m ω ↦ ?_)
      apply norm_le_norm_of_le (by positivity)
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc ‖F m (uhat m ω) (M' m k *ᵥ rhat m ω)‖
          = ‖F m (U m) (M' m k *ᵥ rhat m ω) +
              (F m (uhat m ω) (M' m k *ᵥ rhat m ω) - F m (U m) (M' m k *ᵥ rhat m ω))‖ := by
            congr 1
            abel
        _ ≤ ‖F m (U m) (M' m k *ᵥ rhat m ω)‖ +
              ‖F m (uhat m ω) (M' m k *ᵥ rhat m ω) - F m (U m) (M' m k *ᵥ rhat m ω)‖ :=
            norm_add_le _ _
        _ ≤ _ := add_le_add (hFUy m ω) le_rfl
    have h3 := small_mul_bounded (fun _ ↦ P) _ _ hsmall (bounded_norm _ _ hγ')
    refine small_of_norm_le _ _ _ h3 (fun m ω ↦ ?_)
    apply norm_le_norm_real _ (by positivity)
    rw [norm_smul, Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos (N m) with h0 | hpos
    · have hF0 : ‖F m (uhat m ω) (M' m k *ᵥ rhat m ω)‖ = 0 := by
        apply le_antisymm _ (norm_nonneg _)
        refine (hFnorm _ _ _).trans ?_
        rw [inv_sqrt_eq_zero_of_eq_zero h0, zero_mul]
      simp only [hF0, mul_zero, zero_mul, le_refl]
    · have hsq : 0 < Real.sqrt (N m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hpos)
      have hγk : |γ' m ω k| ≤ (Real.sqrt (N m : ℝ))⁻¹ * ‖Real.sqrt (N m : ℝ) • γ' m ω‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsq, inv_mul_cancel_left₀ hsq.ne',
          ← Real.norm_eq_abs]
        exact norm_le_pi_norm (γ' m ω) k
      calc |γ' m ω k| * ‖F m (uhat m ω) (M' m k *ᵥ rhat m ω)‖
          ≤ ((Real.sqrt (N m : ℝ))⁻¹ * ‖Real.sqrt (N m : ℝ) • γ' m ω‖) *
              ‖F m (uhat m ω) (M' m k *ᵥ rhat m ω)‖ :=
            mul_le_mul_of_nonneg_right hγk (norm_nonneg _)
        _ = (Real.sqrt (N m : ℝ))⁻¹ * ‖F m (uhat m ω) (M' m k *ᵥ rhat m ω)‖ *
              ‖Real.sqrt (N m : ℝ) • γ' m ω‖ := by ring
  have hsum := small_sum (fun _ ↦ P) univ
    (fun k m ω ↦ γ' m ω k • F m (uhat m ω) (M' m k *ᵥ rhat m ω)) (fun k _ ↦ hterm k)
  have hall := small_add (fun _ ↦ P) _ _ hsum hrem
  refine small_of_norm_le _ _ _ hall (fun m ω ↦ ?_)
  exact (congrArg norm (hdec m ω)).le

/-- **Covariance replacement (b), smooth (Lipschitz) weights.** -/
theorem covariance_replacement_smooth (P : Measure Ω) [IsProbabilityMeasure P]
    (w : SmoothWeights.Weight) (L : ℝ) (hL : 0 ≤ L) (hw : ∀ x y, |w x - w y| ≤ L * |x - y|)
    (t : I → ℝ) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (p K' : ℕ)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (σ : ℝ) (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (U : (m : ℕ) → Fin (N m) → ℝ)
    (Xd : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |Xd m i j| ≤ CX)
    (d : (m : ℕ) → Ω → Fin p → ℝ)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • d m ω))
    (γ' : (m : ℕ) → Ω → Fin K' → ℝ)
    (hγ' : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • γ' m ω))
    (M' : (m : ℕ) → Fin K' → Matrix (Fin (N m)) (Fin (N m)) ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hMS : ∀ m k (x : Fin (N m) → ℝ),
      ∑ i, (((M' m k * S m) *ᵥ x) i)^2 ≤ C^2 * ∑ i, (x i)^2)
    (CMX : ℝ) (hCMX : 0 ≤ CMX)
    (hMX : ∀ m k (v : Fin p → ℝ),
      ∑ i, (((M' m k * Xd m) *ᵥ v) i)^2 ≤ CMX^2 * (N m : ℝ) * ∑ j, (v j)^2)
    (Rn : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (N m)) ℝ) (ρ : ℕ → Ω → ℝ)
    (hρ : ∀ m ω (x : Fin (N m) → ℝ),
      ∑ i, (((Rn m ω * S m) *ᵥ x) i)^2 ≤ (ρ m ω)^2 * ∑ i, (x i)^2)
    (hρX : ∀ m ω (v : Fin p → ℝ),
      ∑ i, (((Rn m ω * Xd m) *ᵥ v) i)^2 ≤ (ρ m ω)^2 * (N m : ℝ) * ∑ j, (v j)^2)
    (hρS : Small (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * ρ m ω)) :
    let R := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let uhat := fun m ω ↦ U m + Xd m *ᵥ d m ω
    let rhat := fun m ω ↦ R m ω - Xd m *ᵥ d m ω
    Small (fun _ ↦ P) (fun m ω ↦ SmoothMatrices.path w t (uhat m ω)
      ((∑ k, γ' m ω k • M' m k + Rn m ω) *ᵥ rhat m ω)) := by
  intro R uhat rhat
  have hX' : ∀ m i j, |Xd m i j| ≤ |CX| := fun m i j ↦ (hX m i j).trans (le_abs_self _)
  refine covariance_replacement_generic P N hN p K' ξ hξm hξ σ S U Xd d hd γ' hγ' M' C hC hMS
    CMX hCMX hMX Rn ρ hρ hρX hρS uhat rhat (fun _ _ ↦ rfl) (fun _ u z ↦ path w t u z)
    (fun _ u z₁ z₂ ↦ path_add w t u z₁ z₂) (fun _ u c z ↦ path_smul w t u z c)
    (fun _ u z ↦ path_norm_le w t u z)
    (fun Γ hΓ ↦ oracle_process_bounded_smooth P w t N ξ hξm hξ Γ hΓ U) ?_
  intro k
  have hξl2 := markov_l2_bounded P N ξ hξm hξ
  have hdB := bounded_d P N hN d hd
  have hB : Bounded (fun _ ↦ P) (fun m ω ↦ L * p * |CX| *
      (‖Real.sqrt (N m : ℝ) • d m ω‖ *
        (|σ| * C * ((Real.sqrt (N m : ℝ))⁻¹ * l2 (ξ m ω)) + CMX * Real.sqrt p * ‖d m ω‖))) :=
    bounded_const_mul _ _ _ (bounded_mul _ _ _ (bounded_norm _ _ hd)
      (bounded_add _ _ _ (bounded_const_mul _ _ _ hξl2)
        (bounded_const_mul _ _ _ (bounded_norm _ _ hdB))))
  have h1 := small_mul_bounded (fun _ ↦ P) _ _
    (small_of_tendsto_zero (fun _ ↦ P) _ (tendsto_inv_sqrt N hN)) hB
  refine small_of_norm_le _ _ _ h1 (fun m ω ↦ ?_)
  have hl2 := l2_nonneg (ξ m ω)
  apply norm_le_norm_of_le (by positivity)
  rcases Nat.eq_zero_or_pos (N m) with h0 | hpos
  · simp only [inv_sqrt_eq_zero_of_eq_zero h0, zero_mul, le_refl]
  · have hsq : 0 < Real.sqrt (N m : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hpos)
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hsq.le)
    have hclose : ∀ i, |uhat m ω i - U m i| ≤ ‖Xd m *ᵥ d m ω‖ := by
      intro i
      show |(U m + Xd m *ᵥ d m ω) i - U m i| ≤ _
      rw [Pi.add_apply, add_sub_cancel_left, ← Real.norm_eq_abs]
      exact norm_le_pi_norm _ i
    have hy : M' m k *ᵥ rhat m ω =
        σ • ((M' m k * S m) *ᵥ ξ m ω) - (M' m k * Xd m) *ᵥ d m ω :=
      mulVec_residual (M' m k) (S m) (Xd m) σ (ξ m ω) (d m ω)
    calc ‖path w t (uhat m ω) (M' m k *ᵥ rhat m ω) - path w t (U m) (M' m k *ᵥ rhat m ω)‖
        ≤ L * ‖Xd m *ᵥ d m ω‖ * l2 (M' m k *ᵥ rhat m ω) :=
          path_sub_norm_le_lipschitz w L hL hw t (U m) (uhat m ω) _ _ (norm_nonneg _) hclose
      _ ≤ L * (p * |CX| * ‖d m ω‖) *
            (|σ| * C * l2 (ξ m ω) + CMX * Real.sqrt (N m : ℝ) * (Real.sqrt p * ‖d m ω‖)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left
            (sup_mulVec_le (Xd m) |CX| (abs_nonneg _) (hX' m) _) hL) ?_ (l2_nonneg _)
            (by positivity)
          rw [hy]
          exact term_l2_le σ (M' m k * S m) C hC (hMS m k) (M' m k * Xd m) CMX hCMX (hMX m k)
            (ξ m ω) (d m ω)
      _ = L * p * |CX| * (‖Real.sqrt (N m : ℝ) • d m ω‖ *
            (|σ| * C * ((Real.sqrt (N m : ℝ))⁻¹ * l2 (ξ m ω)) + CMX * Real.sqrt p * ‖d m ω‖)) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsq]
          exact smooth_arith L p |CX| ‖d m ω‖ (|σ| * C) (l2 (ξ m ω)) CMX
            (Real.sqrt (N m : ℝ)) (Real.sqrt p) hsq

/-- **Covariance replacement (b), indicator weights**, under the paper's local
non-concentration condition (D_{1/2}) at scale `n^{-1/2}`: for every `c > 0`
there is `C` with, eventually in `m`, `#{i : |U_i − s| ≤ c/√n} ≤ C √n` for all
`s`. The band is used at the random scale `δ = ‖X d‖_∞`, which on the event
`{‖√n d‖_∞ ≤ B}` (probability `≥ 1 − η` eventually) is at most
`(p |CX| B + 1)/√n`. -/
theorem covariance_replacement_indicator (P : Measure Ω) [IsProbabilityMeasure P]
    (t : I → ℝ) (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (p K' : ℕ)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (σ : ℝ) (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (U : (m : ℕ) → Fin (N m) → ℝ)
    (Xd : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hX : ∀ m i j, |Xd m i j| ≤ CX)
    (d : (m : ℕ) → Ω → Fin p → ℝ)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • d m ω))
    (γ' : (m : ℕ) → Ω → Fin K' → ℝ)
    (hγ' : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • γ' m ω))
    (M' : (m : ℕ) → Fin K' → Matrix (Fin (N m)) (Fin (N m)) ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hMS : ∀ m k (x : Fin (N m) → ℝ),
      ∑ i, (((M' m k * S m) *ᵥ x) i)^2 ≤ C^2 * ∑ i, (x i)^2)
    (CMX : ℝ) (hCMX : 0 ≤ CMX)
    (hMX : ∀ m k (v : Fin p → ℝ),
      ∑ i, (((M' m k * Xd m) *ᵥ v) i)^2 ≤ CMX^2 * (N m : ℝ) * ∑ j, (v j)^2)
    (Rn : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (N m)) ℝ) (ρ : ℕ → Ω → ℝ)
    (hρ : ∀ m ω (x : Fin (N m) → ℝ),
      ∑ i, (((Rn m ω * S m) *ᵥ x) i)^2 ≤ (ρ m ω)^2 * ∑ i, (x i)^2)
    (hρX : ∀ m ω (v : Fin p → ℝ),
      ∑ i, (((Rn m ω * Xd m) *ᵥ v) i)^2 ≤ (ρ m ω)^2 * (N m : ℝ) * ∑ j, (v j)^2)
    (hρS : Small (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * ρ m ω))
    (hband : ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ᶠ m in atTop, ∀ s : ℝ,
      ((Finset.univ.filter (fun i ↦ |U m i - s| ≤ c / Real.sqrt (N m : ℝ))).card : ℝ) ≤
        C * Real.sqrt (N m : ℝ)) :
    let R := fun m ω ↦ σ • (S m *ᵥ ξ m ω)
    let uhat := fun m ω ↦ U m + Xd m *ᵥ d m ω
    let rhat := fun m ω ↦ R m ω - Xd m *ᵥ d m ω
    Small (fun _ ↦ P) (fun m ω ↦ LMMGlobalOracle.oraclePath t (uhat m ω)
      ((∑ k, γ' m ω k • M' m k + Rn m ω) *ᵥ rhat m ω)) := by
  intro R uhat rhat
  have hX' : ∀ m i j, |Xd m i j| ≤ |CX| := fun m i j ↦ (hX m i j).trans (le_abs_self _)
  refine covariance_replacement_generic P N hN p K' ξ hξm hξ σ S U Xd d hd γ' hγ' M' C hC hMS
    CMX hCMX hMX Rn ρ hρ hρX hρS uhat rhat (fun _ _ ↦ rfl) (fun _ u z ↦ oraclePath t u z)
    (fun _ u z₁ z₂ ↦ oraclePath_add t u z₁ z₂) (fun _ u c z ↦ oraclePath_smul t u z c)
    (fun _ u z ↦ oraclePath_norm_le t u z)
    (fun Γ hΓ ↦ oracle_process_bounded_indicator P t N ξ hξm hξ Γ hΓ U) ?_
  intro k
  have hκ := kappa_pos σ C hC
  have hΓ : ∀ m (x : Fin (N m) → ℝ),
      ((whitenedContraction σ (M' m k * S m) C).transpose *ᵥ x) ⬝ᵥ
        ((whitenedContraction σ (M' m k * S m) C).transpose *ᵥ x) ≤ x ⬝ᵥ x :=
    fun m x ↦ whitenedContraction_contraction σ (M' m k * S m) C hC (hMS m k) x
  have hy : ∀ m ω, M' m k *ᵥ rhat m ω =
      kappa σ C • (whitenedContraction σ (M' m k * S m) C *ᵥ ξ m ω)
        - (M' m k * Xd m) *ᵥ d m ω := by
    intro m ω
    show M' m k *ᵥ (σ • (S m *ᵥ ξ m ω) - Xd m *ᵥ d m ω) = _
    rw [mulVec_residual, whitened_eq_kappa_smul σ (M' m k * S m) C hC]
  have hmax := coordinate_max_bounded P N hN ξ hξm hξ _ hΓ
  apply small_of_norm_le_off_events
  intro η hη
  -- the event `{‖√n d‖_∞ ≤ B}` and the band constant at scale `(p |CX| B + 1)/√n`
  obtain ⟨B, hB, hdB⟩ := hd η hη
  obtain ⟨Cb, hCb⟩ := hband (p * |CX| * B + 1) (by positivity)
  refine ⟨fun m ω ↦ (Real.sqrt (Real.sqrt (N m : ℝ)))⁻¹ * (|Cb| *
      (kappa σ C * ((Real.sqrt (Real.sqrt (N m : ℝ)))⁻¹ *
          ‖whitenedContraction σ (M' m k * S m) C *ᵥ ξ m ω‖)
        + CMX * Real.sqrt p * ‖Real.sqrt (N m : ℝ) • d m ω‖)),
    fun m ↦ {ω | B < ‖Real.sqrt (N m : ℝ) • d m ω‖}, ?_, hdB, ?_⟩
  · exact small_mul_bounded (fun _ ↦ P) _ _
      (small_of_tendsto_zero (fun _ ↦ P) _ (tendsto_inv_sqrt_sqrt N hN))
      (bounded_const_mul _ _ _ (bounded_add _ _ _ (bounded_const_mul _ _ _ hmax)
        (bounded_const_mul _ _ _ (bounded_norm _ _ hd))))
  filter_upwards [hN.eventually (eventually_ge_atTop 1), hCb] with m hm hCbm ω hωA
  have haB : ‖Real.sqrt (N m : ℝ) • d m ω‖ ≤ B := by
    simpa only [Set.mem_ofPred_eq, not_lt] using hωA
  have hn : (0:ℝ) < N m := by exact_mod_cast hm
  have hn1 : (1:ℝ) ≤ N m := by exact_mod_cast hm
  have hsq : 0 < Real.sqrt (N m : ℝ) := Real.sqrt_pos.mpr hn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  set r := Real.sqrt (Real.sqrt (N m : ℝ)) with hrdef
  have hr : 0 < r := Real.sqrt_pos.mpr hsq
  have hrr : r * r = Real.sqrt (N m : ℝ) := Real.mul_self_sqrt hsq.le
  have hr1 : 1 ≤ r := by
    rw [hrdef, Real.le_sqrt zero_le_one (Real.sqrt_nonneg _), one_pow,
      Real.le_sqrt zero_le_one (Nat.cast_nonneg _), one_pow]
    exact hn1
  set tt := r⁻¹ with httdef
  have ht0 : 0 < tt := inv_pos.mpr hr
  have ht1 : tt ≤ 1 := inv_le_one_of_one_le₀ hr1
  have htt : tt * tt = (Real.sqrt (N m : ℝ))⁻¹ := by
    rw [httdef, ← mul_inv, hrr]
  -- the band at the random scale `δ = ‖X d‖_∞`
  set δ := ‖Xd m *ᵥ d m ω‖ with hδdef
  have hδ : 0 ≤ δ := norm_nonneg _
  have hclose : ∀ i, |uhat m ω i - U m i| ≤ δ := by
    intro i
    show |(U m + Xd m *ᵥ d m ω) i - U m i| ≤ _
    rw [Pi.add_apply, add_sub_cancel_left, ← Real.norm_eq_abs]
    exact norm_le_pi_norm _ i
  set y := M' m k *ᵥ rhat m ω with hydef
  set a := ‖Real.sqrt (N m : ℝ) • d m ω‖ with hadef
  set g := ‖whitenedContraction σ (M' m k * S m) C *ᵥ ξ m ω‖ with hgdef
  have ha : a = Real.sqrt (N m : ℝ) * ‖d m ω‖ := by
    rw [hadef, norm_smul, Real.norm_eq_abs, abs_of_pos hsq]
  have hδc : δ ≤ (p * |CX| * B + 1) / Real.sqrt (N m : ℝ) := by
    rw [le_div_iff₀ hsq]
    calc δ * Real.sqrt (N m : ℝ) ≤ (p * |CX| * ‖d m ω‖) * Real.sqrt (N m : ℝ) :=
          mul_le_mul_of_nonneg_right (sup_mulVec_le (Xd m) |CX| (abs_nonneg _) (hX' m) _)
            (Real.sqrt_nonneg _)
      _ = p * |CX| * a := by rw [ha]; ring
      _ ≤ p * |CX| * B := mul_le_mul_of_nonneg_left haB (by positivity)
      _ ≤ p * |CX| * B + 1 := by linarith
  have hband' : ∀ s : ℝ, ((univ.filter (fun i ↦ |U m i - s| ≤ δ)).card : ℝ) ≤
      |Cb| * Real.sqrt (N m : ℝ) := by
    intro s
    have hsub : univ.filter (fun i ↦ |U m i - s| ≤ δ) ⊆
        univ.filter (fun i ↦ |U m i - s| ≤ (p * |CX| * B + 1) / Real.sqrt (N m : ℝ)) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact hi.trans hδc
    calc ((univ.filter (fun i ↦ |U m i - s| ≤ δ)).card : ℝ)
        ≤ ((univ.filter (fun i ↦ |U m i - s| ≤
            (p * |CX| * B + 1) / Real.sqrt (N m : ℝ))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ Cb * Real.sqrt (N m : ℝ) := hCbm s
      _ ≤ |Cb| * Real.sqrt (N m : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)
  have hyb : ‖y‖ ≤ kappa σ C * g + CMX * Real.sqrt p * a := by
    rw [hydef, hy]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
    · calc ‖(M' m k * Xd m) *ᵥ d m ω‖ ≤ l2 ((M' m k * Xd m) *ᵥ d m ω) := sup_le_l2 _
        _ ≤ CMX * Real.sqrt (N m : ℝ) * (Real.sqrt p * ‖d m ω‖) :=
            l2_design_le (M' m k * Xd m) CMX hCMX (hMX m k) (d m ω)
        _ = CMX * Real.sqrt p * a := by rw [ha]; ring
  calc (Real.sqrt (N m : ℝ))⁻¹ * ‖oraclePath t (uhat m ω) y - oraclePath t (U m) y‖
      ≤ (Real.sqrt (N m : ℝ))⁻¹ *
          ((Real.sqrt (N m : ℝ))⁻¹ * (|Cb| * Real.sqrt (N m : ℝ) * ‖y‖)) :=
        mul_le_mul_of_nonneg_left
          (oraclePath_sub_norm_le_band t (U m) (uhat m ω) y δ hδ hclose _ (by positivity) hband')
          (inv_nonneg.mpr hsq.le)
    _ = (tt * tt) * (|Cb| * ‖y‖) := by
        rw [show |Cb| * Real.sqrt (N m : ℝ) * ‖y‖ = Real.sqrt (N m : ℝ) * (|Cb| * ‖y‖) by ring,
          inv_mul_cancel_left₀ hsq.ne', htt]
    _ ≤ tt * (|Cb| * (kappa σ C * (tt * g) + CMX * Real.sqrt p * a)) :=
        indicator_rate_bound tt |Cb| ‖y‖ g a (kappa σ C) (CMX * Real.sqrt p) ht0 ht1
          (abs_nonneg _) (by positivity) (norm_nonneg _) hyb

end WhiteningExpansion

end CovarianceReplacement
end ResidualProcesses
