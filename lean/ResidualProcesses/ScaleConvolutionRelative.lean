import ResidualProcesses.ScaleConvolution
import ResidualProcesses.DataDrivenQuantile
import ResidualProcesses.StochasticBounds

/-! Lemma `lem:relative-scale` (supplement, Section "Calibration for
data-selected smoothing scales"): quantile identification of the relative scale
and replacement of the random relative scale `λ_n = c/I_n` by `λ_0 = c/I`.

Generic part (this file):

* `quantile_close`, `quantile_small`: an empirical `u`-quantile (any `q̂` with
  `Ĵ(x) ≤ u` for `x < q̂` and `u ≤ Ĵ(q̂)`, which covers the generalized inverse
  and the implemented ceiling order statistic) converges in probability to the
  limiting quantile when `‖Ĵ_n − J‖_∞ → 0` in probability and
  `J(q − ε) < u < J(q + ε)` for every `ε > 0`;
* `range_small`, `scale_small`, `log_ratio_small`: hence `I_n → I`,
  `λ_n → λ_0` and `log(λ_n/λ_0) → 0` in probability (any definition of `λ_n`
  on `{I_n ≤ 0}`);
* `path_replacement`: every path `t ↦ ∑_i c_i σ_λ(y_i − t)` with ordering values
  and coefficients not depending on the scale (the oracle, coefficient,
  smoothed-cdf and secondary paths) satisfies
  `sup_t |W_{λ_n} − W_{λ_0}| → 0` once its indicator path is bounded in
  probability, by the convolution bound;
* `fitted_increment_bound`: a deterministic bound for a path whose ordering
  `ŷ` differs from an oracle ordering `y`: the scale increment is at most
  `|log(λ/μ)| (C M + 362 max(λ,μ) ∑_i |c_i| |ŷ_i − y_i|)`, where `M` bounds the
  indicator path with the *oracle* ordering and the same coefficients.  This
  replaces the paper's locally uniform smooth-replacement remainders. -/

open MeasureTheory Filter Topology Set intervalIntegral
open scoped ENNReal

namespace ResidualProcesses
namespace ScaleConvolutionRelative

open ScaleConvolution QuinticSmoothing DataDrivenWeight StochasticBounds

/-! ### Empirical quantiles -/

/-- `q̂` is an empirical `u`-quantile of `Ĵ`. -/
def IsQuantile (Jh : ℝ → ℝ) (u q : ℝ) : Prop := (∀ x < q, Jh x ≤ u) ∧ u ≤ Jh q

/-- **Quantile identification, deterministic step.** -/
theorem quantile_close {J Jh : ℝ → ℝ} (hJh : Monotone Jh) {u q qh ε δ : ℝ}
    (hδ : ∀ x, |Jh x - J x| ≤ δ) (hq : IsQuantile Jh u qh)
    (hlo : J (q - ε) + δ < u) (hhi : u + δ < J (q + ε/2)) (hε : 0 < ε) :
    |qh - q| < ε := by
  rw [abs_lt]
  constructor
  · by_contra h
    push Not at h
    have h1 : Jh qh ≤ Jh (q - ε) := hJh (by linarith)
    have h2 := (abs_le.mp (hδ (q - ε))).2
    linarith [hq.2]
  · by_contra h
    push Not at h
    have h1 : Jh (q + ε/2) ≤ u := hq.1 _ (by linarith)
    have h2 := (abs_le.mp (hδ (q + ε/2))).1
    linarith

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Quantile identification.**  If `‖Ĵ_n − J‖_∞ → 0` in (outer) probability and the
limiting quantile is uniquely identified, every empirical `u`-quantile converges to it
in probability. -/
theorem quantile_small (P : ℕ → Measure Ω) (Jh : ℕ → Ω → ℝ → ℝ)
    (hmono : ∀ n ω, Monotone (Jh n ω)) (J : ℝ → ℝ)
    (hJ : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P n {ω | ∃ x, δ < |Jh n ω x - J x|}) atTop (𝓝 0))
    {u q : ℝ} (hid : ∀ ε : ℝ, 0 < ε → J (q - ε) < u ∧ u < J (q + ε))
    (qh : ℕ → Ω → ℝ) (hqh : ∀ n ω, IsQuantile (Jh n ω) u (qh n ω)) :
    Small P (fun n ω ↦ qh n ω - q) := by
  intro ε hε
  obtain ⟨h1, -⟩ := hid ε hε
  obtain ⟨-, h2⟩ := hid (ε/2) (by positivity)
  set δ := min (u - J (q - ε)) (J (q + ε/2) - u) / 2 with hδdef
  have hδ : 0 < δ := by
    have := lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
    positivity
  have hδ1 : J (q - ε) + δ < u := by
    have := min_le_left (u - J (q - ε)) (J (q + ε/2) - u)
    linarith
  have hδ2 : u + δ < J (q + ε/2) := by
    have := min_le_right (u - J (q - ε)) (J (q + ε/2) - u)
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hJ δ hδ)
    (fun _ ↦ zero_le) (fun n ↦ measure_mono ?_)
  intro ω hω
  simp only [mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  by_contra hcon
  push Not at hcon
  have := quantile_close (hmono n ω) hcon (hqh n ω) hδ1 hδ2 hε
  linarith

/-- The central range converges. -/
theorem range_small (P : ℕ → Measure Ω) (q1h q2h : ℕ → Ω → ℝ) (q1 q2 : ℝ)
    (h1 : Small P (fun n ω ↦ q1h n ω - q1)) (h2 : Small P (fun n ω ↦ q2h n ω - q2)) :
    Small P (fun n ω ↦ (q2h n ω - q1h n ω) - (q2 - q1)) := by
  have h := small_add P _ _ h2 (small_of_norm_le P (fun n ω ↦ -(q1h n ω - q1)) _ h1
    (fun n ω ↦ by rw [norm_neg]))
  refine small_of_norm_le P _ _ h (fun n ω ↦ le_of_eq ?_)
  congr 1
  ring

/-- **The relative scale converges**: `λ_n = c/I_n → c/I` in probability, whatever
the definition of `λ_n` on `{I_n ≤ I/2}`. -/
theorem scale_small (P : ℕ → Measure Ω) (In : ℕ → Ω → ℝ) {Ir c : ℝ} (hI : 0 < Ir) (hc : 0 < c)
    (hIn : Small P (fun n ω ↦ In n ω - Ir)) (lam : ℕ → Ω → ℝ)
    (hlam : ∀ n ω, Ir/2 < In n ω → lam n ω = c / In n ω) :
    Small P (fun n ω ↦ lam n ω - c / Ir) := by
  intro ε hε
  set δ := min (Ir/4) (ε * Ir^2 / (2*c)) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hIn δ hδ)
    (fun _ ↦ zero_le) (fun n ↦ measure_mono ?_)
  intro ω hω
  simp only [mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  by_contra hcon
  push Not at hcon
  have hd := abs_le.mp hcon
  have hδI : δ ≤ Ir/4 := min_le_left _ _
  have hδε : δ ≤ ε * Ir^2 / (2*c) := min_le_right _ _
  have hIn2 : 3*Ir/4 ≤ In n ω := by linarith [hd.1]
  have hInpos : 0 < In n ω := by linarith
  rw [hlam n ω (by linarith)] at hω
  have hdev := DataDrivenQuantile.scale_deviation hc hI hInpos hcon
  have h1 : c * δ ≤ ε * Ir^2 / 2 := by
    have := mul_le_mul_of_nonneg_left hδε hc.le
    calc c * δ ≤ c * (ε * Ir^2 / (2*c)) := this
      _ = ε * Ir^2 / 2 := by field_simp
  have hbound : c * δ / (Ir * In n ω) ≤ ε := by
    rw [div_le_iff₀ (mul_pos hI hInpos)]
    have : Ir * (3*Ir/4) ≤ Ir * In n ω := mul_le_mul_of_nonneg_left hIn2 hI.le
    nlinarith
  linarith

/-- `|log a − log b| ≤ |a − b| / min a b` for positive `a, b`. -/
theorem abs_log_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Real.log (a / b)| ≤ |a - b| / min a b := by
  have hm : 0 < min a b := lt_min ha hb
  rw [abs_le]
  constructor
  · -- `log(a/b) = -log(b/a) ≥ -(b/a - 1)`
    have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at h
    rw [Real.log_div ha.ne' hb.ne']
    have h2 : b / a - 1 ≤ |a - b| / min a b := by
      rw [div_sub_one ha.ne']
      apply div_le_div₀ (abs_nonneg _) (by rw [abs_sub_comm]; exact le_abs_self _) hm (min_le_left _ _)
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
    have h2 : a / b - 1 ≤ |a - b| / min a b := by
      rw [div_sub_one hb.ne']
      exact div_le_div₀ (abs_nonneg _) (le_abs_self _) hm (min_le_right _ _)
    linarith

/-- `log(λ_n/λ_0) → 0` in probability. -/
theorem log_ratio_small (P : ℕ → Measure Ω) (lam : ℕ → Ω → ℝ) {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hlam : Small P (fun n ω ↦ lam n ω - lam0)) :
    Small P (fun n ω ↦ Real.log (lam n ω / lam0)) := by
  intro ε hε
  set δ := min (lam0/2) (ε * lam0 / 2) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlam δ hδ)
    (fun _ ↦ zero_le) (fun n ↦ measure_mono ?_)
  intro ω hω
  simp only [mem_ofPred_eq, Real.norm_eq_abs] at hω ⊢
  by_contra hcon
  push Not at hcon
  have hd := abs_le.mp hcon
  have hδ1 : δ ≤ lam0/2 := min_le_left _ _
  have hδ2 : δ ≤ ε * lam0 / 2 := min_le_right _ _
  have hpos : lam0/2 ≤ lam n ω := by linarith [hd.1]
  have hl := abs_log_sub_le (by linarith : 0 < lam n ω) hlam0
  have hmin : lam0/2 ≤ min (lam n ω) lam0 := le_min hpos (by linarith)
  have hbound : |lam n ω - lam0| / min (lam n ω) lam0 ≤ ε := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-! ### Uniform smallness and boundedness of paths -/

/-- `X_n(·) → 0` uniformly, in (outer) probability. -/
def UnifSmall {T : Type*} (P : ℕ → Measure Ω) (X : ℕ → Ω → T → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω | ∃ t, ε < |X n ω t|}) atTop (𝓝 0)

/-- `sup_t |X_n(t)| = O_p(1)`, in outer probability. -/
def UnifBounded {T : Type*} (P : ℕ → Measure Ω) (X : ℕ → Ω → T → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop,
    P n {ω | ∃ t, M < |X n ω t|} < ENNReal.ofReal η

/-- If the path is dominated by a vanishing scalar times any uniform bound of a
uniformly bounded path, it is uniformly small. -/
theorem unifSmall_of_sup_le {T S : Type*} (P : ℕ → Measure Ω) (X : ℕ → Ω → T → ℝ)
    (Y : ℕ → Ω → S → ℝ) (s : ℕ → Ω → ℝ) (hs : Small P s) (hY : UnifBounded P Y)
    (h : ∀ n ω (M : ℝ), 0 ≤ M → (∀ v, |Y n ω v| ≤ M) → ∀ t, |X n ω t| ≤ |s n ω| * M) :
    UnifSmall P X := by
  intro ε hε
  apply ENNReal.tendsto_nhds_zero.mpr
  intro b hb
  by_cases htop : b = ∞
  · simp [htop]
  have hbR : 0 < b.toReal := ENNReal.toReal_pos hb.ne' htop
  obtain ⟨M, hM, hev⟩ := hY (b.toReal/2) (by positivity)
  have hs' := (hs (ε/(2*M)) (by positivity)).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ≥0∞) < ENNReal.ofReal (b.toReal/2)))
  filter_upwards [hev, hs'] with n hn hsn
  have hsub : {ω | ∃ t, ε < |X n ω t|} ⊆ {ω | ε/(2*M) < ‖s n ω‖} ∪ {ω | ∃ v, M < |Y n ω v|} := by
    rintro ω ⟨t, ht⟩
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_exists, Real.norm_eq_abs] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have := h n ω M hM.le h2 t
    have h3 : |s n ω| * M ≤ ε/(2*M) * M := mul_le_mul_of_nonneg_right h1 hM.le
    have h4 : ε/(2*M) * M = ε/2 := by field_simp
    linarith
  calc P n {ω | ∃ t, ε < |X n ω t|}
      ≤ P n ({ω | ε/(2*M) < ‖s n ω‖} ∪ {ω | ∃ v, M < |Y n ω v|}) := measure_mono hsub
    _ ≤ P n {ω | ε/(2*M) < ‖s n ω‖} + P n {ω | ∃ v, M < |Y n ω v|} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (b.toReal/2) + ENNReal.ofReal (b.toReal/2) := add_le_add hsn.le hn.le
    _ = b := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
          ENNReal.ofReal_toReal htop]

/-- Pathwise domination by a sum of a bounded scalar and a bounded path. -/
theorem unifBounded_of_le {T : Type*} (P : ℕ → Measure Ω) (X Y : ℕ → Ω → T → ℝ)
    (a : ℕ → Ω → ℝ) (ha : Bounded P a) (hY : UnifBounded P Y)
    (h : ∀ n ω t, |X n ω t| ≤ |a n ω| * (1 + |Y n ω t|)) : UnifBounded P X := by
  intro η hη
  obtain ⟨A, hA, hevA⟩ := ha (η/2) (by positivity)
  obtain ⟨M, hM, hevM⟩ := hY (η/2) (by positivity)
  refine ⟨A * (1 + M), by positivity, ?_⟩
  filter_upwards [hevA, hevM] with n hnA hnM
  have hsub : {ω | ∃ t, A * (1 + M) < |X n ω t|} ⊆
      {ω | A < ‖a n ω‖} ∪ {ω | ∃ t, M < |Y n ω t|} := by
    rintro ω ⟨t, ht⟩
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_exists, Real.norm_eq_abs] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have := h n ω t
    have h3 : |a n ω| * (1 + |Y n ω t|) ≤ A * (1 + M) :=
      mul_le_mul h1 (by linarith [h2 t]) (by positivity) hA.le
    linarith
  calc P n {ω | ∃ t, A * (1 + M) < |X n ω t|}
      ≤ P n ({ω | A < ‖a n ω‖} ∪ {ω | ∃ t, M < |Y n ω t|}) := measure_mono hsub
    _ ≤ P n {ω | A < ‖a n ω‖} + P n {ω | ∃ t, M < |Y n ω t|} := measure_union_le _ _
    _ < ENNReal.ofReal (η/2) + ENNReal.ofReal (η/2) := ENNReal.add_lt_add hnA hnM
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-! ### Replacement of the scale -/

/-- **Scale replacement for paths with scale-free ordering values and coefficients**
(the oracle, coefficient, smoothed-cdf and secondary paths of the lemma): if the
indicator path is bounded in probability and `λ_n → λ_0 > 0` in probability, then
`sup_t |W_{λ_n}(t) − W_{λ_0}(t)| → 0` in probability. -/
theorem path_replacement (P : ℕ → Measure Ω) {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (c y : (n : ℕ) → Ω → ι n → ℝ) (lam : ℕ → Ω → ℝ) {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hpos : ∀ n ω, 0 < lam n ω) (hlam : Small P (fun n ω ↦ lam n ω - lam0))
    (hZ : UnifBounded P (fun n ω t ↦ indicatorPath (c n ω) (y n ω) t)) :
    UnifSmall P (fun n ω t ↦ smoothPath (c n ω) (y n ω) (lam n ω) t -
      smoothPath (c n ω) (y n ω) lam0 t) := by
  have hlog := log_ratio_small P lam hlam0 hlam
  have hC : Small P (fun n ω ↦ C * Real.log (lam n ω / lam0)) :=
    small_of_norm_le P _ _ (small_const_mul P _ hlog C) (fun n ω ↦ le_rfl)
  apply unifSmall_of_sup_le P _ _ _ hC hZ
  intro n ω M hM hbound t
  have h := scale_lipschitz (c n ω) (y n ω) (hpos n ω) hlam0 hbound t
  have hC0 : 0 ≤ C := by rw [C_eq]; positivity
  rw [abs_mul, abs_of_nonneg hC0]
  exact h

/-- The smoothed distribution function `F_{n,λ}(t) = n⁻¹ ∑ σ_λ(y_i − t)` (unit
coefficients `1/n`): its indicator path is the raw empirical cdf, bounded by one, so
`sup_t |F_{n,λ_n} − F_{n,λ_0}| → 0` in probability. -/
theorem cdf_replacement (P : ℕ → Measure Ω) (N : ℕ → ℕ) (y : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (lam : ℕ → Ω → ℝ) {lam0 : ℝ} (hlam0 : 0 < lam0)
    (hpos : ∀ n ω, 0 < lam n ω) (hlam : Small P (fun n ω ↦ lam n ω - lam0)) :
    UnifSmall P (fun n ω t ↦ smoothPath (fun _ ↦ (1 : ℝ) / N n) (y n ω) (lam n ω) t -
      smoothPath (fun _ ↦ (1 : ℝ) / N n) (y n ω) lam0 t) := by
  apply path_replacement P (fun n _ _ ↦ (1 : ℝ) / N n) y lam hlam0 hpos hlam
  intro η hη
  refine ⟨1, one_pos, Eventually.of_forall (fun n ↦ ?_)⟩
  have hempty : {ω : Ω | ∃ t, 1 < |indicatorPath (fun _ ↦ (1 : ℝ) / N n) (y n ω) t|} = ∅ := by
    ext ω
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_lt]
    intro t
    unfold indicatorPath
    have h0 : 0 ≤ ∑ i, (1 : ℝ) / N n * (if y n ω i ≤ t then (1 : ℝ) else 0) :=
      Finset.sum_nonneg (fun i _ ↦ mul_nonneg (by positivity) (by split_ifs <;> norm_num))
    rw [abs_of_nonneg h0]
    calc (∑ i, (1 : ℝ) / N n * (if y n ω i ≤ t then (1 : ℝ) else 0))
        ≤ ∑ _i : Fin (N n), (1 : ℝ) / N n :=
          Finset.sum_le_sum (fun i _ ↦ by
            split_ifs
            · rw [mul_one]
            · rw [mul_zero]; positivity)
      _ ≤ 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rcases Nat.eq_zero_or_pos (N n) with h | h
          · simp [h]
          · rw [mul_one_div_cancel (by exact_mod_cast h.ne')]
  rw [hempty, measure_empty]
  positivity

/-! ### Paths whose ordering differs from an oracle ordering -/

/-- Replacing the ordering moves the bump sum by at most `362 ℓ ∑ |c_i| |ŷ_i − y_i|`
(`g` is `362`-Lipschitz). -/
theorem bump_perturbation {ι : Type*} [Fintype ι] (c y yh : ι → ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (t : ℝ) :
    |∑ i, c i * g (ℓ * (yh i - t)) - ∑ i, c i * g (ℓ * (y i - t))| ≤
      362 * ℓ * ∑ i, |c i| * |yh i - y i| := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ ↦ ?_))
  have hl := g_lipschitzWith.dist_le_mul (ℓ * (yh i - t)) (ℓ * (y i - t))
  rw [Real.dist_eq, Real.dist_eq] at hl
  have he : ℓ * (yh i - t) - ℓ * (y i - t) = ℓ * (yh i - y i) := by ring
  rw [he, abs_mul, abs_of_nonneg hℓ] at hl
  rw [← mul_sub, abs_mul]
  have h362 : ((362 : NNReal) : ℝ) = 362 := by norm_num
  rw [h362] at hl
  calc |c i| * |g (ℓ * (yh i - t)) - g (ℓ * (y i - t))| ≤ |c i| * (362 * (ℓ * |yh i - y i|)) :=
        mul_le_mul_of_nonneg_left hl (abs_nonneg _)
    _ = 362 * ℓ * (|c i| * |yh i - y i|) := by ring

/-- A logarithmic integral bound: if `|F ℓ| ≤ A + B ℓ` between the scales, then
`|∫_μ^λ ℓ⁻¹ F(ℓ) dℓ| ≤ |log(λ/μ)| (A + B max(λ,μ))`. -/
theorem log_integral_bound (F : ℝ → ℝ) (hF : Continuous F) {lam mu A B : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hbound : ∀ ℓ ∈ uIcc mu lam, |F ℓ| ≤ A + B * ℓ) :
    |∫ ℓ in mu..lam, ℓ⁻¹ * F ℓ| ≤ |Real.log (lam / mu)| * (A + B * max lam mu) := by
  wlog hle : mu ≤ lam generalizing lam mu
  · have h := this hmu hlam (fun ℓ hℓ ↦ hbound ℓ (by rwa [uIcc_comm])) (le_of_not_ge hle)
    rw [intervalIntegral.integral_symm, abs_neg, max_comm]
    have hlog : |Real.log (mu / lam)| = |Real.log (lam / mu)| := by
      rw [Real.log_div hmu.ne' hlam.ne', Real.log_div hlam.ne' hmu.ne', ← neg_sub, abs_neg]
    rw [← hlog]
    exact h
  have hsub : uIcc mu lam ⊆ {0}ᶜ := by
    intro ℓ hℓ
    rw [uIcc_of_le hle] at hℓ
    exact (hmu.trans_le hℓ.1).ne'
  have hinvc : ContinuousOn (fun ℓ : ℝ ↦ ℓ⁻¹) (uIcc mu lam) := continuousOn_inv₀.mono hsub
  have hint1 : IntervalIntegrable (fun ℓ ↦ |ℓ⁻¹ * F ℓ|) volume mu lam :=
    ((hinvc.mul hF.continuousOn).abs).intervalIntegrable
  have hint2 : IntervalIntegrable (fun ℓ ↦ (A + B * max lam mu) * ℓ⁻¹) volume mu lam :=
    (continuousOn_const.mul hinvc).intervalIntegrable
  calc |∫ ℓ in mu..lam, ℓ⁻¹ * F ℓ| ≤ ∫ ℓ in mu..lam, |ℓ⁻¹ * F ℓ| :=
        abs_integral_le_integral_abs hle
    _ ≤ ∫ ℓ in mu..lam, (A + B * max lam mu) * ℓ⁻¹ := by
        apply integral_mono_on hle hint1 hint2
        intro ℓ hℓ
        have hpos : 0 < ℓ := hmu.trans_le hℓ.1
        have hmax : ℓ ≤ max lam mu := hℓ.2.trans (le_max_left _ _)
        rw [abs_mul, abs_of_pos (inv_pos.mpr hpos)]
        have hb := hbound ℓ (by rw [uIcc_of_le hle]; exact hℓ)
        have hb' : |F ℓ| ≤ A + B * max lam mu :=
          hb.trans (add_le_add_right (mul_le_mul_of_nonneg_left hmax hB) A)
        calc ℓ⁻¹ * |F ℓ| ≤ ℓ⁻¹ * (A + B * max lam mu) :=
              mul_le_mul_of_nonneg_left hb' (inv_pos.mpr hpos).le
          _ = (A + B * max lam mu) * ℓ⁻¹ := by ring
    _ = (A + B * max lam mu) * Real.log (lam / mu) := by
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hmu hlam]
    _ = |Real.log (lam / mu)| * (A + B * max lam mu) := by
        rw [abs_of_nonneg (Real.log_nonneg ((one_le_div hmu).mpr hle))]
        ring

/-- **Scale increment of a path with a perturbed ordering**: with `M` any bound of the
indicator path that uses the oracle ordering `y` and the same coefficients `c`,
`|W_λ(t) − W_μ(t)| ≤ |log(λ/μ)| (C M + 362 max(λ,μ) ∑_i |c_i||ŷ_i − y_i|)`. -/
theorem fitted_increment_bound {ι : Type*} [Fintype ι] (c y yh : ι → ℝ) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) {M : ℝ} (hM : ∀ s, |indicatorPath c y s| ≤ M) (t : ℝ) :
    |smoothPath c yh lam t - smoothPath c yh mu t| ≤
      |Real.log (lam / mu)| * (C * M + 362 * (∑ i, |c i| * |yh i - y i|) * max lam mu) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hC0 : 0 ≤ C := by rw [C_eq]; positivity
  have hS0 : 0 ≤ ∑ i, |c i| * |yh i - y i| :=
    Finset.sum_nonneg (fun i _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
  rw [increment_eq c yh hlam hmu t]
  have hgc : Continuous g := continuous_id.mul ScaleConvolution.baseFirst_continuous
  apply log_integral_bound (fun ℓ ↦ ∑ i, c i * g (ℓ * (yh i - t)))
    (continuous_finsetSum _ (fun i _ ↦ continuous_const.mul
      (hgc.comp (continuous_id.mul continuous_const)))) hlam hmu (mul_nonneg hC0 hM0)
    (by positivity)
  intro ℓ hℓ
  have hpos : 0 < ℓ := by
    rcases le_total mu lam with h | h
    · rw [uIcc_of_le h] at hℓ; exact hmu.trans_le hℓ.1
    · rw [uIcc_of_ge h] at hℓ; exact hlam.trans_le hℓ.1
  have h1 := bump_bound c y hpos hM t
  have h2 := bump_perturbation c y yh hpos.le t
  have htri := abs_sub_abs_le_abs_sub (∑ i, c i * g (ℓ * (yh i - t))) (∑ i, c i * g (ℓ * (y i - t)))
  nlinarith

end ScaleConvolutionRelative
end ResidualProcesses
