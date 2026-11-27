import ResidualProcesses.ScaleConvolutionRelative
import ResidualProcesses.OrderingReplacementSmooth
import ResidualProcesses.GaussianLinear

/-! Lemma `lem:relative-scale`, model part: the fitted `O_S` primary process at the
relative scale, under the formalised conditions (V1)–(V3) of
`OrderingReplacementSmooth.ordering_replacement_smooth` (the paper's smooth
ordering-replacement theorem), Gaussian contracted marks, the residual-scale ratio
`σ/σ̂` bounded in probability and `λ_n → λ_0 > 0` in probability.

The fitted process with scale `λ` is `Ŵ_λ(t) = n^{-1/2} ∑_i σ_λ(ŷ_i − t) ê_i`
(`SmoothWeights.process` with the quintic weight), with the fitted ordering
`ŷ = y + M d + ∑_k γ_k u_k + r` of (V1) and the fitted marks
`ê = (σ/σ̂)(Γξ − B_X d)` of the `O_S` process.  We prove
`sup_t |Ŵ_{λ_n}(t) − Ŵ_{λ_0}(t)| → 0` in probability (`fitted_relative_scale`).

Route.  The paper makes the smooth replacement remainders locally uniform in `λ`.
Here the scale increment is written through the scale derivative
(`ScaleConvolution.increment_eq`); the derivative weights `g(ℓ(ŷ_i − t))` are
compared with `g(ℓ(y_i − t))` at the oracle ordering by the Lipschitz bound of `g`
(`ScaleConvolutionRelative.bump_perturbation`), which only needs
`‖ŷ − y‖_2 = O_p(1)` and `n^{-1/2}‖ê‖_2 = O_p(1)` because the increment carries
the factor `|log(λ_n/λ_0)| = o_p(1)`; the oracle-ordering derivative sum is bounded
by `C` times the oracle-ordering *indicator* path with the fitted marks
(`ScaleConvolution.bump_bound`), which is the Gaussian indicator process (bounded by
the contraction indicator tail and the independence (V2)) minus a correction bounded
by (V3).  No indicator ordering replacement is used. -/

open MeasureTheory ProbabilityTheory Filter Topology Set Finset Matrix
open scoped ENNReal

namespace ResidualProcesses
namespace ScaleConvolutionModel

open ScaleConvolution ScaleConvolutionRelative StochasticBounds QuinticSmoothing
open OrderingReplacementSmooth WeightedSupremum RandomLMMKernels LMMIndicatorOracle

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### The indicator process at the oracle ordering -/

theorem indicatorProcess_eq_of_vector {n : ℕ} (a z : Fin n → ℝ) (s t : ℝ)
    (h : GaussianLinear.indicatorVector a s = GaussianLinear.indicatorVector a t) :
    indicatorProcess a z s = indicatorProcess a z t := by
  have hh : ∀ i, threshold (a i) s = threshold (a i) t := by
    intro i
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i) h
    simpa [GaussianLinear.indicatorVector] using this
  simp only [indicatorProcess, hh]

/-- The supremum event of an indicator process is the union of finitely many
pattern events. -/
theorem indicator_sup_reduction {n : ℕ} (a z : Fin n → ℝ) (B : ℝ) :
    (∃ s, B < |indicatorProcess a z s|) ↔
      ∃ j : Option (Fin n), B < |indicatorProcess a z (GaussianLinear.patternRepresentative a j)| := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨j, hj⟩ := GaussianLinear.indicator_representative_exists a s
    exact ⟨j, by rwa [indicatorProcess_eq_of_vector a z _ _ hj]⟩
  · rintro ⟨j, hj⟩
    exact ⟨_, hj⟩

theorem patternRepresentative_measurable {n : ℕ} (j : Option (Fin n)) :
    Measurable (fun a : Fin n → ℝ ↦ GaussianLinear.patternRepresentative a j) := by
  cases j with
  | none =>
      simp only [GaussianLinear.patternRepresentative]
      exact ((Finset.measurable_sum _ (fun i _ ↦ (measurable_pi_apply i).abs)).neg).sub
        measurable_const
  | some i =>
      simp only [GaussianLinear.patternRepresentative]
      exact measurable_pi_apply i

theorem indicatorProcess_pattern_measurable {n : ℕ} (j : Option (Fin n)) :
    Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
      indicatorProcess q.1 q.2 (GaussianLinear.patternRepresentative q.1 j)) := by
  unfold indicatorProcess
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i _
  apply Measurable.mul _ ((measurable_pi_apply i).comp measurable_snd)
  unfold threshold
  apply Measurable.ite _ measurable_const measurable_const
  exact measurableSet_le ((measurable_pi_apply i).comp measurable_fst)
    ((patternRepresentative_measurable j).comp measurable_fst)

/-- **The Gaussian indicator process at an ordering independent of the contracted
marks has a bounded supremum** (anchored supremum / contraction indicator tail). -/
theorem oracle_indicator_bounded (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (Γ : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hΓ : ∀ m (x : Fin (N m) → ℝ), ((Γ m).transpose *ᵥ x) ⬝ᵥ ((Γ m).transpose *ᵥ x) ≤ x ⬝ᵥ x)
    (y : (m : ℕ) → Ω → Fin (N m) → ℝ) (hy : ∀ m, Measurable (y m))
    (hind : ∀ m, IndepFun (y m) (fun ω ↦ Γ m *ᵥ ξ m ω) P) :
    UnifBounded (fun _ ↦ P) (fun m ω t ↦ indicatorProcess (y m ω) (Γ m *ᵥ ξ m ω) t) := by
  intro η hη
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (1/2 : ℝ)^K < η/60 :=
    exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  refine ⟨96 * K + 160, by positivity, Eventually.of_forall (fun m ↦ ?_)⟩
  set B : ℝ := 96 * K + 160 with hB
  let E : Set ((Fin (N m) → ℝ) × (Fin (N m) → ℝ)) :=
    ⋃ j : Option (Fin (N m)), {q | B < |indicatorProcess q.1 q.2
      (GaussianLinear.patternRepresentative q.1 j)|}
  have hE : MeasurableSet E :=
    MeasurableSet.iUnion (fun j ↦ measurableSet_lt measurable_const
      (indicatorProcess_pattern_measurable j).abs)
  have hΓm : Measurable (fun z : Fin (N m) → ℝ ↦ Γ m *ᵥ z) :=
    (continuous_const.matrix_mulVec continuous_id).measurable
  have hsub : {ω | ∃ t, B < |indicatorProcess (y m ω) (Γ m *ᵥ ξ m ω) t|} ⊆
      {ω | (y m ω, Γ m *ᵥ ξ m ω) ∈ E} := by
    intro ω hω
    obtain ⟨j, hj⟩ := (indicator_sup_reduction _ _ B).mp hω
    simp only [E, mem_ofPred_eq, mem_iUnion]
    exact ⟨j, hj⟩
  have htail := indep_tail_transfer P (y m) (fun ω ↦ Γ m *ᵥ ξ m ω) (hy m) (hΓm.comp (hξm m))
    (hind m) E hE (ENNReal.ofReal (60/(2:ℝ)^K)) (fun a ↦ by
      have hmap : P.map (fun ω ↦ Γ m *ᵥ ξ m ω) = (standardNormalLaw (Fin (N m))).map
          (fun z ↦ Γ m *ᵥ z) := by
        rw [← hξ m, Measure.map_map hΓm (hξm m)]
        rfl
      rw [hmap, Measure.map_apply hΓm (hE.preimage measurable_prodMk_left)]
      refine (measure_mono ?_).trans (contraction_indicator_sup_tail (Γ m) a (hΓ m) K)
      intro z hz
      simp only [E, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq] at hz
      obtain ⟨j, hj⟩ := hz
      exact ⟨_, hj⟩)
  refine (measure_mono hsub).trans_lt (htail.trans_lt ?_)
  rw [ENNReal.ofReal_lt_ofReal_iff hη]
  rw [_root_.one_div_pow] at hK
  calc (60:ℝ) / 2^K = 60 * (1 / 2^K) := by ring
    _ < 60 * (η/60) := by gcongr
    _ = η := by ring

/-! ### Process algebra -/

theorem process_eq_smoothPath {n : ℕ} (lam : ℝ) (hlam : 0 < lam) (u z : Fin n → ℝ) (t : ℝ) :
    SmoothWeights.process (weight lam hlam) u z t =
      smoothPath (fun i ↦ (Real.sqrt (n:ℝ))⁻¹ * z i) u lam t := by
  unfold SmoothWeights.process smoothPath
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [weight_apply]
  ring

theorem indicatorPath_eq {n : ℕ} (y e : Fin n → ℝ) (t : ℝ) :
    indicatorPath (fun i ↦ (Real.sqrt (n:ℝ))⁻¹ * e i) y t = indicatorProcess y e t := by
  unfold indicatorPath indicatorProcess threshold
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring

theorem inv_sqrt_mul_sum_abs_le {n : ℕ} (e : Fin n → ℝ) :
    (Real.sqrt (n:ℝ))⁻¹ * ∑ i, |e i| ≤ l2 e := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [l2_nonneg]
  have hsn : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have h := sum_abs_mul_abs_le e (fun _ ↦ (1 : ℝ))
  have hl1 : l2 (fun _ : Fin n ↦ (1 : ℝ)) = Real.sqrt (n:ℝ) := by
    rw [l2_eq]; simp
  simp only [abs_one, mul_one, hl1] at h
  rw [inv_mul_le_iff₀ hsn]
  linarith

theorem abs_indicatorProcess_le_l2 {n : ℕ} (y e : Fin n → ℝ) (t : ℝ) :
    |indicatorProcess y e t| ≤ l2 e := by
  unfold indicatorProcess
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  calc (Real.sqrt (n:ℝ))⁻¹ * |∑ i, threshold (y i) t * e i|
      ≤ (Real.sqrt (n:ℝ))⁻¹ * ∑ i, |e i| := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ ↦ ?_))
        rw [abs_mul]
        unfold threshold
        split_ifs <;> simp
    _ ≤ l2 e := inv_sqrt_mul_sum_abs_le e

/-- Combination: a vanishing scalar times (uniform bound + bounded scalar). -/
theorem unifSmall_of_sup_add {T S : Type*} (P : ℕ → Measure Ω) (X : ℕ → Ω → T → ℝ)
    (Y : ℕ → Ω → S → ℝ) (a R : ℕ → Ω → ℝ) (ha : Small P a) (hY : UnifBounded P Y)
    (hR : Bounded P R)
    (h : ∀ n ω (Mv : ℝ), 0 ≤ Mv → (∀ v, |Y n ω v| ≤ Mv) → ∀ t, |X n ω t| ≤ |a n ω| * (Mv + |R n ω|)) :
    UnifSmall P X := by
  intro ε hε
  apply ENNReal.tendsto_nhds_zero.mpr
  intro b hb
  by_cases htop : b = ∞
  · simp [htop]
  have hbR : 0 < b.toReal := ENNReal.toReal_pos hb.ne' htop
  obtain ⟨Mv, hMv, hevY⟩ := hY (b.toReal/3) (by positivity)
  obtain ⟨Rb, hRb, hevR⟩ := hR (b.toReal/3) (by positivity)
  have ha' := (ha (ε/(2*(Mv + Rb))) (by positivity)).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ≥0∞) < ENNReal.ofReal (b.toReal/3)))
  filter_upwards [hevY, hevR, ha'] with n hnY hnR hna
  have hsub : {ω | ∃ t, ε < |X n ω t|} ⊆
      ({ω | ε/(2*(Mv + Rb)) < ‖a n ω‖} ∪ {ω | ∃ v, Mv < |Y n ω v|}) ∪ {ω | Rb < ‖R n ω‖} := by
    rintro ω ⟨t, ht⟩
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt, not_exists, Real.norm_eq_abs] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    have hX := h n ω Mv hMv.le h2 t
    have h4 : |a n ω| * (Mv + |R n ω|) ≤ ε/(2*(Mv + Rb)) * (Mv + Rb) :=
      mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    have h5 : ε/(2*(Mv + Rb)) * (Mv + Rb) = ε/2 := by field_simp
    linarith
  calc P n {ω | ∃ t, ε < |X n ω t|}
      ≤ P n (({ω | ε/(2*(Mv + Rb)) < ‖a n ω‖} ∪ {ω | ∃ v, Mv < |Y n ω v|}) ∪
          {ω | Rb < ‖R n ω‖}) := measure_mono hsub
    _ ≤ P n {ω | ε/(2*(Mv + Rb)) < ‖a n ω‖} + P n {ω | ∃ v, Mv < |Y n ω v|} +
          P n {ω | Rb < ‖R n ω‖} :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ ENNReal.ofReal (b.toReal/3) + ENNReal.ofReal (b.toReal/3) + ENNReal.ofReal (b.toReal/3) :=
        add_le_add (add_le_add hna.le hnY.le) hnR.le
    _ = b := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        have : b.toReal/3 + b.toReal/3 + b.toReal/3 = b.toReal := by ring
        rw [this, ENNReal.ofReal_toReal htop]

theorem indicatorProcess_smul_sub {n : ℕ} (y a b : Fin n → ℝ) (c v : ℝ) :
    indicatorProcess y (c • (a - b)) v = c * (indicatorProcess y a v - indicatorProcess y b v) := by
  unfold indicatorProcess
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem inv_sqrt_le_one (n : ℕ) : (Real.sqrt (n:ℝ))⁻¹ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  · apply inv_le_one_of_one_le₀
    rw [Real.one_le_sqrt]
    exact_mod_cast hn

/-- **Lemma `lem:relative-scale`, primary conclusion (general form).**  Under (V1)–(V3)
as formalised in `OrderingReplacementSmooth.ordering_replacement_smooth`, Gaussian
contracted marks, fitted marks `ê = s (Γξ − B_X d) + δe` with the scale ratio `s`
bounded in probability and a mark perturbation `δe` whose Euclidean norm is bounded in
probability, and any positive random scales `λ_n → λ_0 > 0` in probability, the fitted
process satisfies `sup_t |Ŵ_{λ_n}(t) − Ŵ_{λ_0}(t)| → 0` in probability.  For `O_S`,
`s = σ/σ̂` and `δe = 0`; for `F`, `s = 1` and `δe` collects the whitening-expansion terms
(`fitted_relative_scale_F`). -/
theorem fitted_relative_scale_general (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (p K : ℕ)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (Γ : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hΓ : ∀ m (x : Fin (N m) → ℝ), ((Γ m).transpose *ᵥ x) ⬝ᵥ ((Γ m).transpose *ᵥ x) ≤ x ⬝ᵥ x)
    (y : (m : ℕ) → Ω → Fin (N m) → ℝ) (hy : ∀ m, Measurable (y m))
    (u : (m : ℕ) → Ω → Fin K → Fin (N m) → ℝ)
    (hind : ∀ m, IndepFun (fun ω ↦ (y m ω, u m ω)) (fun ω ↦ Γ m *ᵥ ξ m ω) P)
    (d : (m : ℕ) → Ω → Fin p → ℝ) (γ : (m : ℕ) → Ω → Fin K → ℝ)
    (r : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (M : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CM : ℝ) (hCM : 0 ≤ CM)
    (hM : ∀ m (v : Fin p → ℝ), ∑ i, ((M m *ᵥ v) i)^2 ≤ CM^2 * (N m : ℝ) * ∑ j, (v j)^2)
    (BX : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CB : ℝ) (hCB : 0 ≤ CB)
    (hBX : ∀ m (v : Fin p → ℝ), ∑ i, ((BX m *ᵥ v) i)^2 ≤ CB^2 * (N m : ℝ) * ∑ j, (v j)^2)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • d m ω))
    (hγ : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • γ m ω))
    (hu2 : Bounded (fun _ ↦ P) (fun m ω (k : Fin K) ↦ (N m : ℝ)⁻¹ * ∑ i, (u m ω k i)^2))
    (hr : Small (fun _ ↦ P) (fun m ω ↦ Real.sqrt (∑ i, (r m ω i)^2)))
    (s : ℕ → Ω → ℝ) (hs : Bounded (fun _ ↦ P) s)
    (δe : (m : ℕ) → Ω → Fin (N m) → ℝ) (hδe : Bounded (fun _ ↦ P) (fun m ω ↦ l2 (δe m ω)))
    (lam : ℕ → Ω → ℝ) {lam0 : ℝ} (hlam0 : 0 < lam0) (hpos : ∀ m ω, 0 < lam m ω)
    (hlam : Small (fun _ ↦ P) (fun m ω ↦ lam m ω - lam0)) :
    let yhat := fun m ω ↦ y m ω + M m *ᵥ d m ω + ∑ k, γ m ω k • u m ω k + r m ω
    let ehat := fun m ω ↦ s m ω • (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω) + δe m ω
    UnifSmall (fun _ ↦ P) (fun m ω t ↦
      SmoothWeights.process (weight (lam m ω) (hpos m ω)) (yhat m ω) (ehat m ω) t -
      SmoothWeights.process (weight lam0 hlam0) (yhat m ω) (ehat m ω) t) := by
  intro yhat ehat
  set Δ : (m : ℕ) → Ω → Fin (N m) → ℝ :=
    fun m ω ↦ M m *ᵥ d m ω + ∑ k, γ m ω k • u m ω k + r m ω with hΔ
  have hyΔ : ∀ m ω, yhat m ω - y m ω = Δ m ω := by
    intro m ω; simp only [yhat, hΔ]; abel
  set c : (m : ℕ) → Ω → Fin (N m) → ℝ := fun m ω i ↦ (Real.sqrt (N m : ℝ))⁻¹ * ehat m ω i
    with hc
  have hev : ∀ᶠ m in atTop, 0 < N m := hN.eventually (eventually_gt_atTop 0)
  /- Bounded ingredients. -/
  have hdn : Bounded (fun _ ↦ P) (fun m ω ↦ ‖Real.sqrt (N m : ℝ) • d m ω‖) :=
    bounded_norm _ _ hd
  have hγk : ∀ k, Bounded (fun _ ↦ P) (fun m ω ↦ |Real.sqrt (N m : ℝ) * γ m ω k|) := by
    intro k
    apply bounded_of_norm_le _ _ _ hγ
    intro m ω
    rw [Real.norm_eq_abs, abs_abs]
    have := norm_le_pi_norm (Real.sqrt (N m : ℝ) • γ m ω) k
    simpa only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] using this
  have hu2k : ∀ k, Bounded (fun _ ↦ P) (fun m ω ↦ (∑ i, (u m ω k i)^2)/(N m : ℝ)) := by
    intro k
    apply bounded_of_norm_le _ _ _ hu2
    intro m ω
    rw [div_eq_inv_mul]
    exact norm_le_pi_norm (fun k ↦ (N m : ℝ)⁻¹ * ∑ i, (u m ω k i)^2) k
  have hrs : Small (fun _ ↦ P) (fun m ω ↦ l2 (r m ω)) := by simpa only [l2_eq] using hr
  have hΔb : Bounded (fun _ ↦ P) (fun m ω ↦ l2 (Δ m ω)) := by
    apply bounded_of_norm_le_eventually _ _ (fun m ω ↦
      CM * Real.sqrt (p:ℝ) * ‖Real.sqrt (N m : ℝ) • d m ω‖ +
      ∑ k, |Real.sqrt (N m : ℝ) * γ m ω k| * Real.sqrt ((∑ i, (u m ω k i)^2)/(N m : ℝ)) +
      l2 (r m ω))
    · exact bounded_add _ _ _ (bounded_add _ _ _ (bounded_const_mul _ _ hdn _)
        (bounded_sum _ univ _ (fun k _ ↦ bounded_mul _ _ _ (hγk k) (bounded_sqrt _ _ (hu2k k)))))
        (small_bounded _ _ hrs)
    · filter_upwards [hev] with m hm
      intro ω
      have hn : (0:ℝ) < N m := by exact_mod_cast hm
      have hsn0 : Real.sqrt (N m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn).ne'
      rw [Real.norm_eq_abs, abs_of_nonneg (l2_nonneg _), Real.norm_eq_abs]
      refine le_trans ?_ (le_abs_self _)
      have h1 : l2 (M m *ᵥ d m ω) ≤ CM * Real.sqrt (p:ℝ) * ‖Real.sqrt (N m : ℝ) • d m ω‖ :=
        l2_mulVec_le_norm_smul (M m) CM hCM (hM m) (d m ω)
      have h2 : l2 (∑ k, γ m ω k • u m ω k) ≤
          ∑ k, |Real.sqrt (N m : ℝ) * γ m ω k| * Real.sqrt ((∑ i, (u m ω k i)^2)/(N m : ℝ)) := by
        refine (l2_sum_smul_le _ _ _).trans (le_of_eq (sum_congr rfl (fun k _ ↦ ?_)))
        rw [← inv_sqrt_mul_l2, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        calc |γ m ω k| * l2 (u m ω k)
            = (Real.sqrt (N m : ℝ) * (Real.sqrt (N m : ℝ))⁻¹) * (|γ m ω k| * l2 (u m ω k)) := by
              rw [mul_inv_cancel₀ hsn0, one_mul]
          _ = Real.sqrt (N m : ℝ) * |γ m ω k| * ((Real.sqrt (N m : ℝ))⁻¹ * l2 (u m ω k)) := by
              ring
      calc l2 (Δ m ω) = l2 (M m *ᵥ d m ω + ∑ k, γ m ω k • u m ω k + r m ω) := by simp only [hΔ]
        _ ≤ l2 (M m *ᵥ d m ω + ∑ k, γ m ω k • u m ω k) + l2 (r m ω) := l2_add_le _ _
        _ ≤ l2 (M m *ᵥ d m ω) + l2 (∑ k, γ m ω k • u m ω k) + l2 (r m ω) :=
            add_le_add (l2_add_le _ _) le_rfl
        _ ≤ _ := add_le_add (add_le_add h1 h2) le_rfl
  have hBXd : ∀ m ω, l2 (BX m *ᵥ d m ω) ≤ CB * Real.sqrt (p:ℝ) * ‖Real.sqrt (N m : ℝ) • d m ω‖ :=
    fun m ω ↦ l2_mulVec_le_norm_smul (BX m) CB hCB (hBX m) (d m ω)
  have hBXb : Bounded (fun _ ↦ P) (fun m ω ↦ l2 (BX m *ᵥ d m ω)) := by
    apply bounded_of_norm_le _ _ _ (bounded_const_mul _ _ hdn (CB * Real.sqrt (p:ℝ)))
    intro m ω
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (l2_nonneg _)]
    exact (hBXd m ω).trans (le_abs_self _)
  have hS : Bounded (fun _ ↦ P) (fun m ω ↦ (Real.sqrt (N m : ℝ))⁻¹ * l2 (Γ m *ᵥ ξ m ω)) :=
    inv_sqrt_l2_mulVec_bounded P N hN ξ hξm hξ Γ hΓ
  have hsabs : Bounded (fun _ ↦ P) (fun m ω ↦ |s m ω|) := by
    simpa only [Real.norm_eq_abs] using bounded_norm _ _ hs
  -- `l2 c ≤ |s| ((√n)⁻¹ l2(Γξ) + l2(BX d)) + l2 δe`
  have hcl2 : ∀ m ω, l2 (c m ω) ≤
      |s m ω| * ((Real.sqrt (N m : ℝ))⁻¹ * l2 (Γ m *ᵥ ξ m ω) + l2 (BX m *ᵥ d m ω)) +
        l2 (δe m ω) := by
    intro m ω
    have heq : c m ω = ((Real.sqrt (N m : ℝ))⁻¹ * s m ω) • (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω) +
        (Real.sqrt (N m : ℝ))⁻¹ • δe m ω := by
      funext i
      simp only [hc, ehat, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h0 : 0 ≤ (Real.sqrt (N m : ℝ))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have h2 := inv_sqrt_le_one (N m)
    rw [heq]
    refine (l2_add_le _ _).trans ?_
    rw [l2_smul, l2_smul, abs_mul, abs_of_nonneg h0]
    have h1 := l2_sub_le (Γ m *ᵥ ξ m ω) (BX m *ᵥ d m ω)
    have h4 := l2_nonneg (BX m *ᵥ d m ω)
    have h5 := l2_nonneg (δe m ω)
    have hA : (Real.sqrt (N m : ℝ))⁻¹ * |s m ω| * l2 (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω) ≤
        |s m ω| * ((Real.sqrt (N m : ℝ))⁻¹ * l2 (Γ m *ᵥ ξ m ω) + l2 (BX m *ᵥ d m ω)) := by
      calc (Real.sqrt (N m : ℝ))⁻¹ * |s m ω| * l2 (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω)
          ≤ (Real.sqrt (N m : ℝ))⁻¹ * |s m ω| * (l2 (Γ m *ᵥ ξ m ω) + l2 (BX m *ᵥ d m ω)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ |s m ω| * ((Real.sqrt (N m : ℝ))⁻¹ * l2 (Γ m *ᵥ ξ m ω) + l2 (BX m *ᵥ d m ω)) := by
            have : (Real.sqrt (N m : ℝ))⁻¹ * l2 (BX m *ᵥ d m ω) ≤ l2 (BX m *ᵥ d m ω) := by
              nlinarith
            nlinarith [abs_nonneg (s m ω)]
    have hB : (Real.sqrt (N m : ℝ))⁻¹ * l2 (δe m ω) ≤ l2 (δe m ω) := by nlinarith
    linarith
  have hmaxb : Bounded (fun _ ↦ P) (fun m ω ↦ max (lam m ω) lam0) := by
    apply bounded_of_norm_le _ _ _ (bounded_add _ _ _ (small_bounded _ _ hlam)
      (bounded_const _ (2 * lam0)))
    intro m ω
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (lt_max_of_lt_right hlam0)]
    have := hpos m ω
    rcases le_total (lam m ω) lam0 with h | h
    · rw [max_eq_right h]
      have : 0 ≤ lam m ω - lam0 + 2 * lam0 := by linarith
      rw [abs_of_nonneg this]
      linarith
    · rw [max_eq_left h]
      have : 0 ≤ lam m ω - lam0 + 2 * lam0 := by linarith
      rw [abs_of_nonneg this]
      linarith
  /- The scalars of the final bound. -/
  set R : ℕ → Ω → ℝ := fun m ω ↦ C * (|s m ω| * l2 (BX m *ᵥ d m ω) + l2 (δe m ω)) +
    362 * ((|s m ω| * ((Real.sqrt (N m : ℝ))⁻¹ * l2 (Γ m *ᵥ ξ m ω) + l2 (BX m *ᵥ d m ω)) +
        l2 (δe m ω)) * l2 (Δ m ω)) * max (lam m ω) lam0 with hR
  have hRb : Bounded (fun _ ↦ P) R := by
    apply bounded_add _ _ _ (bounded_const_mul _ _ (bounded_add _ _ _
      (bounded_mul _ _ _ hsabs hBXb) hδe) C)
    apply bounded_mul _ _ _ _ hmaxb
    apply bounded_const_mul _ _ _ 362
    exact bounded_mul _ _ _ (bounded_add _ _ _
      (bounded_mul _ _ _ hsabs (bounded_add _ _ _ hS hBXb)) hδe) hΔb
  have hC0 : 0 ≤ C := by rw [C_eq]; positivity
  set a : ℕ → Ω → ℝ := fun m ω ↦ Real.log (lam m ω / lam0) * (C * |s m ω| + 1) with ha
  have hab : Small (fun _ ↦ P) a :=
    small_mul_bounded _ _ _ (log_ratio_small _ lam hlam0 hlam)
      (bounded_add _ _ _ (bounded_const_mul _ _ hsabs C) (bounded_const _ 1))
  have hY := oracle_indicator_bounded P N ξ hξm hξ Γ hΓ y hy
    (fun m ↦ (hind m).comp measurable_fst measurable_id)
  apply unifSmall_of_sup_add (fun _ ↦ P) _ _ a R hab hY hRb
  intro m ω Mv hMv hbound t
  have hind_path : ∀ v, |indicatorPath (c m ω) (y m ω) v| ≤
      |s m ω| * (Mv + l2 (BX m *ᵥ d m ω)) + l2 (δe m ω) := by
    intro v
    have he : indicatorPath (c m ω) (y m ω) v = indicatorProcess (y m ω) (ehat m ω) v :=
      indicatorPath_eq (y m ω) (ehat m ω) v
    rw [he]
    have hsplit : indicatorProcess (y m ω) (ehat m ω) v =
        indicatorProcess (y m ω) (s m ω • (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω)) v +
          indicatorProcess (y m ω) (δe m ω) v := by
      simp only [ehat, indicatorProcess, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [hsplit, indicatorProcess_smul_sub]
    have h1 := hbound v
    have h2 := abs_indicatorProcess_le_l2 (y m ω) (BX m *ᵥ d m ω) v
    have h3 := abs_sub (indicatorProcess (y m ω) (Γ m *ᵥ ξ m ω) v)
      (indicatorProcess (y m ω) (BX m *ᵥ d m ω) v)
    have h4 := abs_indicatorProcess_le_l2 (y m ω) (δe m ω) v
    have h5 := abs_add_le (s m ω * (indicatorProcess (y m ω) (Γ m *ᵥ ξ m ω) v -
      indicatorProcess (y m ω) (BX m *ᵥ d m ω) v)) (indicatorProcess (y m ω) (δe m ω) v)
    rw [abs_mul] at h5
    have h6 : |s m ω| * |indicatorProcess (y m ω) (Γ m *ᵥ ξ m ω) v -
        indicatorProcess (y m ω) (BX m *ᵥ d m ω) v| ≤ |s m ω| * (Mv + l2 (BX m *ᵥ d m ω)) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith
  have hinc := fitted_increment_bound (c m ω) (y m ω) (yhat m ω) (hpos m ω) hlam0 hind_path t
  have hsum : ∑ i, |c m ω i| * |yhat m ω i - y m ω i| ≤ l2 (c m ω) * l2 (Δ m ω) := by
    have := sum_abs_mul_abs_le (c m ω) (Δ m ω)
    calc ∑ i, |c m ω i| * |yhat m ω i - y m ω i| = ∑ i, |c m ω i| * |Δ m ω i| := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← hyΔ m ω]
          rfl
      _ ≤ _ := this
  have hdiff : SmoothWeights.process (weight (lam m ω) (hpos m ω)) (yhat m ω) (ehat m ω) t -
      SmoothWeights.process (weight lam0 hlam0) (yhat m ω) (ehat m ω) t =
      smoothPath (c m ω) (yhat m ω) (lam m ω) t - smoothPath (c m ω) (yhat m ω) lam0 t := by
    rw [process_eq_smoothPath, process_eq_smoothPath]
  rw [hdiff]
  refine hinc.trans ?_
  have hs0 := abs_nonneg (s m ω)
  have hl0 := abs_nonneg (Real.log (lam m ω / lam0))
  have hmax0 : 0 ≤ max (lam m ω) lam0 := le_max_of_le_right hlam0.le
  have hcl := hcl2 m ω
  have hΔ0 := l2_nonneg (Δ m ω)
  have hc0 := l2_nonneg (c m ω)
  have hB0 := l2_nonneg (BX m *ᵥ d m ω)
  have hδ0 := l2_nonneg (δe m ω)
  have hG0 : 0 ≤ (Real.sqrt (N m : ℝ))⁻¹ * l2 (Γ m *ᵥ ξ m ω) :=
    mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (l2_nonneg _)
  have hR0 : 0 ≤ R m ω := by simp only [hR]; positivity
  rw [abs_of_nonneg hR0, show |a m ω| = |Real.log (lam m ω / lam0)| * (C * |s m ω| + 1) by
    simp only [ha]; rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ C * |s m ω| + 1)]]
  have hS1 : 362 * (∑ i, |c m ω i| * |yhat m ω i - y m ω i|) * max (lam m ω) lam0 ≤
      362 * ((|s m ω| * ((Real.sqrt (N m : ℝ))⁻¹ * l2 (Γ m *ᵥ ξ m ω) + l2 (BX m *ᵥ d m ω)) +
        l2 (δe m ω)) * l2 (Δ m ω)) * max (lam m ω) lam0 := by
    apply mul_le_mul_of_nonneg_right _ hmax0
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact hsum.trans (mul_le_mul_of_nonneg_right hcl hΔ0)
  have hkey : C * (|s m ω| * (Mv + l2 (BX m *ᵥ d m ω)) + l2 (δe m ω)) +
      362 * (∑ i, |c m ω i| * |yhat m ω i - y m ω i|) * max (lam m ω) lam0 ≤
      (C * |s m ω| + 1) * (Mv + R m ω) := by
    simp only [hR] at hR0 ⊢
    nlinarith [mul_nonneg hC0 hs0, mul_nonneg hC0 hδ0]
  calc |Real.log (lam m ω / lam0)| * (C * (|s m ω| * (Mv + l2 (BX m *ᵥ d m ω)) + l2 (δe m ω)) +
        362 * (∑ i, |c m ω i| * |yhat m ω i - y m ω i|) * max (lam m ω) lam0)
      ≤ |Real.log (lam m ω / lam0)| * ((C * |s m ω| + 1) * (Mv + R m ω)) :=
        mul_le_mul_of_nonneg_left hkey hl0
    _ = |Real.log (lam m ω / lam0)| * (C * |s m ω| + 1) * (Mv + R m ω) := by ring

/-- **Lemma `lem:relative-scale`, primary conclusion for the `O_S` process**: fitted marks
`ê = (σ/σ̂)(Γξ − B_X d)` (`δe = 0`). -/
theorem fitted_relative_scale_OS (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (p K : ℕ)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (Γ : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (hΓ : ∀ m (x : Fin (N m) → ℝ), ((Γ m).transpose *ᵥ x) ⬝ᵥ ((Γ m).transpose *ᵥ x) ≤ x ⬝ᵥ x)
    (y : (m : ℕ) → Ω → Fin (N m) → ℝ) (hy : ∀ m, Measurable (y m))
    (u : (m : ℕ) → Ω → Fin K → Fin (N m) → ℝ)
    (hind : ∀ m, IndepFun (fun ω ↦ (y m ω, u m ω)) (fun ω ↦ Γ m *ᵥ ξ m ω) P)
    (d : (m : ℕ) → Ω → Fin p → ℝ) (γ : (m : ℕ) → Ω → Fin K → ℝ)
    (r : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (M : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CM : ℝ) (hCM : 0 ≤ CM)
    (hM : ∀ m (v : Fin p → ℝ), ∑ i, ((M m *ᵥ v) i)^2 ≤ CM^2 * (N m : ℝ) * ∑ j, (v j)^2)
    (BX : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CB : ℝ) (hCB : 0 ≤ CB)
    (hBX : ∀ m (v : Fin p → ℝ), ∑ i, ((BX m *ᵥ v) i)^2 ≤ CB^2 * (N m : ℝ) * ∑ j, (v j)^2)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • d m ω))
    (hγ : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • γ m ω))
    (hu2 : Bounded (fun _ ↦ P) (fun m ω (k : Fin K) ↦ (N m : ℝ)⁻¹ * ∑ i, (u m ω k i)^2))
    (hr : Small (fun _ ↦ P) (fun m ω ↦ Real.sqrt (∑ i, (r m ω i)^2)))
    (s : ℕ → Ω → ℝ) (hs : Bounded (fun _ ↦ P) s)
    (lam : ℕ → Ω → ℝ) {lam0 : ℝ} (hlam0 : 0 < lam0) (hpos : ∀ m ω, 0 < lam m ω)
    (hlam : Small (fun _ ↦ P) (fun m ω ↦ lam m ω - lam0)) :
    let yhat := fun m ω ↦ y m ω + M m *ᵥ d m ω + ∑ k, γ m ω k • u m ω k + r m ω
    let ehat := fun m ω ↦ s m ω • (Γ m *ᵥ ξ m ω - BX m *ᵥ d m ω)
    UnifSmall (fun _ ↦ P) (fun m ω t ↦
      SmoothWeights.process (weight (lam m ω) (hpos m ω)) (yhat m ω) (ehat m ω) t -
      SmoothWeights.process (weight lam0 hlam0) (yhat m ω) (ehat m ω) t) := by
  intro yhat ehat
  have h := fitted_relative_scale_general P N hN p K ξ hξm hξ Γ hΓ y hy u hind d γ r M CM hCM hM
    BX CB hCB hBX hd hγ hu2 hr s hs (fun _ _ ↦ 0)
    (by simpa [l2_zero] using bounded_const (fun _ ↦ P) (0 : ℝ)) lam hlam0 hpos hlam
  simpa only [add_zero] using h

/-- `l2 (A x) ≤ C l2 x` from a squared-norm bound. -/
theorem l2_mulVec_le_const {n k : ℕ} (A : Matrix (Fin n) (Fin k) ℝ) (Cc : ℝ) (hC : 0 ≤ Cc)
    (x : Fin k → ℝ) (h : ∑ i, ((A *ᵥ x) i)^2 ≤ Cc^2 * ∑ i, (x i)^2) :
    l2 (A *ᵥ x) ≤ Cc * l2 x := by
  rw [l2_eq, l2_eq, ← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt h

/-- **Lemma `lem:relative-scale`, primary conclusion for the `F` process.**  The oracle
ordering `U` is the design-measurable fitted mean, the fitted ordering is `U + X d`, the
oracle whitening `W = σ⁻¹V^{-1/2}` satisfies `W (σ S) = I` with `S = V^{1/2}` (so the oracle
marks are the standard normal `ξ`), (V3) bounds `n^{-1/2}‖W X‖_op`, and the fitted whitening
has the expansion (eq:whiten-main) `Ŵ = W + ∑_k γ'_k M'_k + R_n` with the bounds of
Theorem `thm:covariance-replacement`(b) (the same hypotheses as
`CovarianceReplacement.covariance_replacement_smooth`).  Then
`sup_t |Ŵ^F_{λ_n}(t) − Ŵ^F_{λ_0}(t)| → 0` in probability. -/
theorem fitted_relative_scale_F (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (p K' : ℕ)
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hξm : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, P.map (ξ m) = standardNormalLaw (Fin (N m)))
    (σ : ℝ) (S : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (Wt : (m : ℕ) → Matrix (Fin (N m)) (Fin (N m)) ℝ) (hWt : ∀ m, Wt m * (σ • S m) = 1)
    (U : (m : ℕ) → Fin (N m) → ℝ)
    (Xd : (m : ℕ) → Matrix (Fin (N m)) (Fin p) ℝ) (CX : ℝ) (hCX : 0 ≤ CX)
    (hXd : ∀ m (v : Fin p → ℝ), ∑ i, ((Xd m *ᵥ v) i)^2 ≤ CX^2 * (N m : ℝ) * ∑ j, (v j)^2)
    (CB : ℝ) (hCB : 0 ≤ CB)
    (hBX : ∀ m (v : Fin p → ℝ), ∑ i, (((Wt m * Xd m) *ᵥ v) i)^2 ≤ CB^2 * (N m : ℝ) * ∑ j, (v j)^2)
    (d : (m : ℕ) → Ω → Fin p → ℝ)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • d m ω))
    (γ' : (m : ℕ) → Ω → Fin K' → ℝ)
    (hγ' : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) • γ' m ω))
    (M' : (m : ℕ) → Fin K' → Matrix (Fin (N m)) (Fin (N m)) ℝ) (C' : ℝ) (hC' : 0 ≤ C')
    (hMS : ∀ m k (x : Fin (N m) → ℝ), ∑ i, (((M' m k * S m) *ᵥ x) i)^2 ≤ C'^2 * ∑ i, (x i)^2)
    (CMX : ℝ) (hCMX : 0 ≤ CMX)
    (hMX : ∀ m k (v : Fin p → ℝ),
      ∑ i, (((M' m k * Xd m) *ᵥ v) i)^2 ≤ CMX^2 * (N m : ℝ) * ∑ j, (v j)^2)
    (Rn : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (N m)) ℝ) (ρ : ℕ → Ω → ℝ)
    (hρ : ∀ m ω (x : Fin (N m) → ℝ),
      ∑ i, (((Rn m ω * S m) *ᵥ x) i)^2 ≤ (ρ m ω)^2 * ∑ i, (x i)^2)
    (hρX : ∀ m ω (v : Fin p → ℝ),
      ∑ i, (((Rn m ω * Xd m) *ᵥ v) i)^2 ≤ (ρ m ω)^2 * (N m : ℝ) * ∑ j, (v j)^2)
    (hρS : Small (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m : ℝ) * ρ m ω))
    (lam : ℕ → Ω → ℝ) {lam0 : ℝ} (hlam0 : 0 < lam0) (hpos : ∀ m ω, 0 < lam m ω)
    (hlam : Small (fun _ ↦ P) (fun m ω ↦ lam m ω - lam0)) :
    let uhat := fun m ω ↦ U m + Xd m *ᵥ d m ω
    let rhat := fun m ω ↦ σ • (S m *ᵥ ξ m ω) - Xd m *ᵥ d m ω
    let What := fun m ω ↦ Wt m + ∑ k, γ' m ω k • M' m k + Rn m ω
    UnifSmall (fun _ ↦ P) (fun m ω t ↦
      SmoothWeights.process (weight (lam m ω) (hpos m ω)) (uhat m ω) (What m ω *ᵥ rhat m ω) t -
      SmoothWeights.process (weight lam0 hlam0) (uhat m ω) (What m ω *ᵥ rhat m ω) t) := by
  intro uhat rhat What
  set δe : (m : ℕ) → Ω → Fin (N m) → ℝ :=
    fun m ω ↦ (∑ k, γ' m ω k • M' m k + Rn m ω) *ᵥ rhat m ω with hδe
  have hmarks : ∀ m ω, What m ω *ᵥ rhat m ω =
      (1 : ℝ) • ((1 : Matrix (Fin (N m)) (Fin (N m)) ℝ) *ᵥ ξ m ω - (Wt m * Xd m) *ᵥ d m ω) +
        δe m ω := by
    intro m ω
    simp only [What, hδe, rhat, one_smul, Matrix.one_mulVec]
    rw [add_assoc, Matrix.add_mulVec]
    congr 1
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : Wt m *ᵥ (S m *ᵥ ξ m ω) = σ⁻¹ • ξ m ω := by
      by_cases hσ : σ = 0
      · have h := hWt m
        rw [hσ, zero_smul, Matrix.mul_zero] at h
        -- `0 = 1` forces the empty sample
        have hN0 : N m = 0 := by
          by_contra hne
          have := congrFun (congrFun h ⟨0, Nat.pos_of_ne_zero hne⟩) ⟨0, Nat.pos_of_ne_zero hne⟩
          simp at this
        funext i
        exact absurd i.2 (by omega)
      · have h := congrArg (fun A ↦ A *ᵥ ξ m ω) (hWt m)
        simp only [Matrix.one_mulVec, Matrix.mul_smul, Matrix.smul_mulVec,
          ← Matrix.mulVec_mulVec] at h
        funext i
        have hi := congrFun h i
        simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
        field_simp
        linarith
    rw [h1, smul_smul]
    by_cases hσ : σ = 0
    · have h := hWt m
      rw [hσ, zero_smul, Matrix.mul_zero] at h
      have hN0 : N m = 0 := by
        by_contra hne
        have := congrFun (congrFun h ⟨0, Nat.pos_of_ne_zero hne⟩) ⟨0, Nat.pos_of_ne_zero hne⟩
        simp at this
      funext i
      exact absurd i.2 (by omega)
    · rw [mul_inv_cancel₀ hσ, one_smul, Matrix.mulVec_mulVec]
  /- The mark perturbation is bounded in Euclidean norm. -/
  have hev : ∀ᶠ m in atTop, 0 < N m := hN.eventually (eventually_gt_atTop 0)
  have hdn : Bounded (fun _ ↦ P) (fun m ω ↦ ‖Real.sqrt (N m : ℝ) • d m ω‖) := bounded_norm _ _ hd
  have hγk : ∀ k, Bounded (fun _ ↦ P) (fun m ω ↦ |Real.sqrt (N m : ℝ) * γ' m ω k|) := by
    intro k
    apply bounded_of_norm_le _ _ _ hγ'
    intro m ω
    rw [Real.norm_eq_abs, abs_abs]
    have := norm_le_pi_norm (Real.sqrt (N m : ℝ) • γ' m ω) k
    simpa only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] using this
  have hξl2 : Bounded (fun _ ↦ P) (fun m ω ↦ (Real.sqrt (N m : ℝ))⁻¹ * l2 (ξ m ω)) := by
    have h := inv_sqrt_l2_mulVec_bounded P N hN ξ hξm hξ (fun m ↦ 1) (fun m x ↦ by simp)
    simpa only [Matrix.one_mulVec] using h
  have hρb : Bounded (fun _ ↦ P) (fun m ω ↦ |Real.sqrt (N m : ℝ) * ρ m ω|) := by
    simpa only [Real.norm_eq_abs] using bounded_norm _ _ (small_bounded _ _ hρS)
  have hδb : Bounded (fun _ ↦ P) (fun m ω ↦ l2 (δe m ω)) := by
    apply bounded_of_norm_le_eventually _ _ (fun m ω ↦
      ∑ k, |Real.sqrt (N m : ℝ) * γ' m ω k| *
        (|σ| * C' * ((Real.sqrt (N m : ℝ))⁻¹ * l2 (ξ m ω)) +
          CMX * Real.sqrt (p:ℝ) * ‖Real.sqrt (N m : ℝ) • d m ω‖) +
      |Real.sqrt (N m : ℝ) * ρ m ω| *
        (|σ| * ((Real.sqrt (N m : ℝ))⁻¹ * l2 (ξ m ω)) +
          Real.sqrt (p:ℝ) * ‖Real.sqrt (N m : ℝ) • d m ω‖))
    · apply bounded_add
      · exact bounded_sum _ univ _ (fun k _ ↦ bounded_mul _ _ _ (hγk k) (bounded_add _ _ _
          (bounded_const_mul _ _ hξl2 _) (bounded_const_mul _ _ hdn _)))
      · exact bounded_mul _ _ _ hρb (bounded_add _ _ _ (bounded_const_mul _ _ hξl2 _)
          (bounded_const_mul _ _ hdn _))
    · filter_upwards [hev] with m hm
      intro ω
      have hn : (0:ℝ) < N m := by exact_mod_cast hm
      have hsq : 0 < Real.sqrt (N m : ℝ) := Real.sqrt_pos.mpr hn
      have hsq1 : 1 ≤ Real.sqrt (N m : ℝ) := by
        rw [Real.one_le_sqrt]; exact_mod_cast hm
      rw [Real.norm_eq_abs, abs_of_nonneg (l2_nonneg _), Real.norm_eq_abs]
      refine le_trans ?_ (le_abs_self _)
      have hsplit : δe m ω = ∑ k, γ' m ω k • (M' m k *ᵥ rhat m ω) + Rn m ω *ᵥ rhat m ω := by
        simp only [hδe, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec]
      rw [hsplit]
      refine (l2_add_le _ _).trans (add_le_add ((l2_sum_smul_le _ _ _).trans ?_) ?_)
      · apply Finset.sum_le_sum
        intro k _
        have hMk : M' m k *ᵥ rhat m ω =
            σ • ((M' m k * S m) *ᵥ ξ m ω) - (M' m k * Xd m) *ᵥ d m ω := by
          simp only [rhat, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        rw [hMk]
        have h1 := l2_sub_le (σ • ((M' m k * S m) *ᵥ ξ m ω)) ((M' m k * Xd m) *ᵥ d m ω)
        rw [l2_smul] at h1
        have h2 := l2_mulVec_le_const (M' m k * S m) C' hC' (ξ m ω) (hMS m k (ξ m ω))
        have h3 := l2_mulVec_le_norm_smul (M' m k * Xd m) CMX hCMX (hMX m k) (d m ω)
        have hγa : |γ' m ω k| = (Real.sqrt (N m : ℝ))⁻¹ * |Real.sqrt (N m : ℝ) * γ' m ω k| := by
          rw [abs_mul, abs_of_pos hsq, ← mul_assoc, inv_mul_cancel₀ hsq.ne', one_mul]
        have hγle : |γ' m ω k| ≤ |Real.sqrt (N m : ℝ) * γ' m ω k| := by
          rw [abs_mul, abs_of_pos hsq]
          nlinarith [abs_nonneg (γ' m ω k)]
        have hξ0 := l2_nonneg (ξ m ω)
        have hd0 : 0 ≤ CMX * Real.sqrt (p:ℝ) * ‖Real.sqrt (N m : ℝ) • d m ω‖ := by positivity
        calc |γ' m ω k| * l2 (σ • ((M' m k * S m) *ᵥ ξ m ω) - (M' m k * Xd m) *ᵥ d m ω)
            ≤ |γ' m ω k| * (|σ| * (C' * l2 (ξ m ω)) +
                CMX * Real.sqrt (p:ℝ) * ‖Real.sqrt (N m : ℝ) • d m ω‖) := by
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              calc l2 (σ • ((M' m k * S m) *ᵥ ξ m ω) - (M' m k * Xd m) *ᵥ d m ω)
                  ≤ |σ| * l2 ((M' m k * S m) *ᵥ ξ m ω) + l2 ((M' m k * Xd m) *ᵥ d m ω) := h1
                _ ≤ |σ| * (C' * l2 (ξ m ω)) +
                    CMX * Real.sqrt (p:ℝ) * ‖Real.sqrt (N m : ℝ) • d m ω‖ :=
                  add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) h3
          _ = |γ' m ω k| * (|σ| * (C' * l2 (ξ m ω))) +
                |γ' m ω k| * (CMX * Real.sqrt (p:ℝ) * ‖Real.sqrt (N m : ℝ) • d m ω‖) := by ring
          _ ≤ |Real.sqrt (N m : ℝ) * γ' m ω k| * (|σ| * C' * ((Real.sqrt (N m : ℝ))⁻¹ * l2 (ξ m ω))) +
                |Real.sqrt (N m : ℝ) * γ' m ω k| *
                  (CMX * Real.sqrt (p:ℝ) * ‖Real.sqrt (N m : ℝ) • d m ω‖) := by
              apply add_le_add
              · rw [hγa]; apply le_of_eq; ring
              · exact mul_le_mul_of_nonneg_right hγle hd0
          _ = _ := by ring
      · have hRr : Rn m ω *ᵥ rhat m ω =
            σ • ((Rn m ω * S m) *ᵥ ξ m ω) - (Rn m ω * Xd m) *ᵥ d m ω := by
          simp only [rhat, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
        rw [hRr]
        have h1 := l2_sub_le (σ • ((Rn m ω * S m) *ᵥ ξ m ω)) ((Rn m ω * Xd m) *ᵥ d m ω)
        rw [l2_smul] at h1
        have h2 := l2_mulVec_le_const (Rn m ω * S m) |ρ m ω| (abs_nonneg _) (ξ m ω)
          (by rw [sq_abs]; exact hρ m ω (ξ m ω))
        have h3 := l2_mulVec_le_norm_smul (Rn m ω * Xd m) |ρ m ω| (abs_nonneg _)
          (fun v ↦ by rw [sq_abs]; exact hρX m ω v) (d m ω)
        have hρa : |ρ m ω| = (Real.sqrt (N m : ℝ))⁻¹ * |Real.sqrt (N m : ℝ) * ρ m ω| := by
          rw [abs_mul, abs_of_pos hsq, ← mul_assoc, inv_mul_cancel₀ hsq.ne', one_mul]
        have hρle : |ρ m ω| ≤ |Real.sqrt (N m : ℝ) * ρ m ω| := by
          rw [abs_mul, abs_of_pos hsq]
          nlinarith [abs_nonneg (ρ m ω)]
        have hξ0 := l2_nonneg (ξ m ω)
        have hd0 : 0 ≤ Real.sqrt (p:ℝ) * ‖Real.sqrt (N m : ℝ) • d m ω‖ := by positivity
        calc l2 (σ • ((Rn m ω * S m) *ᵥ ξ m ω) - (Rn m ω * Xd m) *ᵥ d m ω)
            ≤ |σ| * (|ρ m ω| * l2 (ξ m ω)) +
                |ρ m ω| * Real.sqrt (p:ℝ) * ‖Real.sqrt (N m : ℝ) • d m ω‖ :=
              h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) h3)
          _ ≤ |Real.sqrt (N m : ℝ) * ρ m ω| * (|σ| * ((Real.sqrt (N m : ℝ))⁻¹ * l2 (ξ m ω))) +
                |Real.sqrt (N m : ℝ) * ρ m ω| *
                  (Real.sqrt (p:ℝ) * ‖Real.sqrt (N m : ℝ) • d m ω‖) := by
              apply add_le_add
              · rw [hρa]; apply le_of_eq; ring
              · have := mul_le_mul_of_nonneg_right hρle hd0
                linarith
          _ = _ := by ring
  /- Apply the general theorem with the deterministic oracle ordering. -/
  have hgen := fitted_relative_scale_general P N hN p 0 ξ hξm hξ (fun m ↦ 1) (fun m x ↦ by simp)
    (fun m _ ↦ U m) (fun m ↦ measurable_const) (fun m _ ↦ fun _ ↦ 0)
    (fun m ↦ indepFun_const_left _ _) d (fun m _ ↦ fun _ ↦ 0) (fun m _ ↦ 0)
    Xd CX hCX hXd (fun m ↦ Wt m * Xd m) CB hCB hBX hd
    (bounded_of_norm_le _ _ _ (bounded_const (fun _ ↦ P) (0:ℝ))
      (fun m ω ↦ by rw [Subsingleton.elim (Real.sqrt (N m : ℝ) • fun _ : Fin 0 ↦ (0:ℝ)) 0]; simp))
    (bounded_of_norm_le _ _ _ (bounded_const (fun _ ↦ P) (0:ℝ))
      (fun m ω ↦ by
        rw [Subsingleton.elim (fun k : Fin 0 ↦ (N m : ℝ)⁻¹ * ∑ i, ((fun _ ↦ (0 : Fin (N m) → ℝ)) k i)^2)
          0]; simp))
    (by simpa using OrderingReplacementSmooth.small_zero (E := ℝ) (fun _ ↦ P))
    (fun _ _ ↦ 1) (bounded_const _ 1) δe hδb lam hlam0 hpos hlam
  intro ε hε
  refine (hgen ε hε).congr (fun m ↦ ?_)
  congr 1
  ext ω
  simp only [mem_ofPred_eq]
  have hu : (fun ω ↦ U m + Xd m *ᵥ d m ω + ∑ k : Fin 0, (fun _ ↦ (0:ℝ)) k •
      (fun _ ↦ (0 : Fin (N m) → ℝ)) k + (0 : Fin (N m) → ℝ)) ω = uhat m ω := by
    simp [uhat]
  constructor <;> rintro ⟨t, ht⟩ <;> refine ⟨t, ?_⟩
  · rw [hmarks]; simpa [uhat] using ht
  · rw [hmarks] at ht; simpa [uhat] using ht

/-! ### The secondary process -/

theorem indicatorProcess_sub' {n : ℕ} (y a b : Fin n → ℝ) (v : ℝ) :
    indicatorProcess y (a - b) v = indicatorProcess y a v - indicatorProcess y b v := by
  have h := indicatorProcess_smul_sub y a b 1 v
  rwa [one_smul, one_mul] at h

/-- **Lemma `lem:relative-scale`, secondary conclusion** (conditional form,
`o_{p,#}(1)` in outer probability).  The secondary process keeps the fitted ordering
`û` and the regenerated marks `e# = Γ̂ ξ − c#`, which do not depend on the scale; `ξ` is
standard normal given the data.  Hypotheses: (S0) in the form that on feasible events of
probability tending to one the leading mark matrix `Γ̂` is a contraction (for `O_S` and
`F` its covariance is a projection, respectively the identity); the correction is
bounded by `|κ| τ` with `κ` bounded in probability (`(P0)`:
`σ̂⁻¹ n^{-1/2} ‖B̂ X‖_op = O_p(1)`) and `τ ≥ 0` conditionally tight (`(S1)`:
`τ = ‖√n(β̂# − β̂)‖`); and `λ_n → λ_0 > 0` in probability. -/
theorem secondary_relative_scale (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ)
    (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (Γh : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (Feas : (m : ℕ) → Set Ω) (hfeas : Tendsto (fun m ↦ P (Feas m)ᶜ) atTop (𝓝 0))
    (hΓh : ∀ m ω, ω ∈ Feas m → ∀ x : Fin (N m) → ℝ,
      ((Γh m ω).transpose *ᵥ x) ⬝ᵥ ((Γh m ω).transpose *ᵥ x) ≤ x ⬝ᵥ x)
    (cor : (m : ℕ) → Ω → (Fin (N m) → ℝ) → Fin (N m) → ℝ)
    (κ : ℕ → Ω → ℝ) (hκ : Bounded (fun _ ↦ P) κ)
    (τ : (m : ℕ) → Ω → (Fin (N m) → ℝ) → ℝ) (hτ0 : ∀ m ω ξ, 0 ≤ τ m ω ξ)
    (hτ : ∀ η : ℝ, 0 < η → ∃ R : ℝ, Tendsto (fun m ↦ P {ω | ENNReal.ofReal η <
      standardNormalLaw (Fin (N m)) {ξ | R < τ m ω ξ}}) atTop (𝓝 0))
    (hcor : ∀ m ω, ω ∈ Feas m → ∀ ξ, l2 (cor m ω ξ) ≤ |κ m ω| * τ m ω ξ)
    (lam : ℕ → Ω → ℝ) {lam0 : ℝ} (hlam0 : 0 < lam0) (hpos : ∀ m ω, 0 < lam m ω)
    (hlam : Small (fun _ ↦ P) (fun m ω ↦ lam m ω - lam0)) :
    ∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω | ENNReal.ofReal η <
      standardNormalLaw (Fin (N m)) {ξ | ∃ t,
        ε < |SmoothWeights.process (weight (lam m ω) (hpos m ω)) (uhat m ω)
              (Γh m ω *ᵥ ξ - cor m ω ξ) t -
            SmoothWeights.process (weight lam0 hlam0) (uhat m ω)
              (Γh m ω *ᵥ ξ - cor m ω ξ) t|}}) atTop (𝓝 0) := by
  intro ε η hε hη
  have hlog := log_ratio_small (fun _ ↦ P) lam hlam0 hlam
  have hC0 : 0 ≤ C := by rw [C_eq]; positivity
  apply ENNReal.tendsto_nhds_zero.mpr
  intro b hb
  by_cases htop : b = ∞
  · simp [htop]
  have hbR : 0 < b.toReal := ENNReal.toReal_pos hb.ne' htop
  -- the leading indicator tail
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (1/2 : ℝ)^K < η/120 :=
    exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  set Mg : ℝ := 96 * K + 160 with hMg
  have hMg0 : 0 < Mg := by positivity
  have htailK : ENNReal.ofReal (60 / (2:ℝ)^K) ≤ ENNReal.ofReal (η/2) := by
    apply ENNReal.ofReal_le_ofReal
    rw [_root_.one_div_pow] at hK
    have : (60:ℝ) / 2^K = 60 * (1 / 2^K) := by ring
    rw [this]
    nlinarith
  obtain ⟨R, hR⟩ := hτ (η/2) (by positivity)
  set R' := max R 0 with hR'
  have hR'0 : 0 ≤ R' := le_max_right _ _
  obtain ⟨Kκ, hKκ, hevκ⟩ := hκ (b.toReal/4) (by positivity)
  set D : ℝ := C * (Mg + Kκ * R') with hD
  have hD0 : 0 ≤ D := mul_nonneg hC0 (by positivity)
  set δ : ℝ := ε / (2 * (D + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  have hev1 := hfeas.eventually
    (gt_mem_nhds (by positivity : (0 : ℝ≥0∞) < ENNReal.ofReal (b.toReal/4)))
  have hev2 := (hlog δ hδpos).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ≥0∞) < ENNReal.ofReal (b.toReal/4)))
  have hev3 := hR.eventually
    (gt_mem_nhds (by positivity : (0 : ℝ≥0∞) < ENNReal.ofReal (b.toReal/4)))
  filter_upwards [hev1, hev2, hev3, hevκ] with m h1 h2 h3 h4
  have hsub : {ω | ENNReal.ofReal η < standardNormalLaw (Fin (N m)) {ξ | ∃ t,
        ε < |SmoothWeights.process (weight (lam m ω) (hpos m ω)) (uhat m ω)
              (Γh m ω *ᵥ ξ - cor m ω ξ) t -
            SmoothWeights.process (weight lam0 hlam0) (uhat m ω)
              (Γh m ω *ᵥ ξ - cor m ω ξ) t|}} ⊆
      ((Feas m)ᶜ ∪ {ω | δ < ‖Real.log (lam m ω / lam0)‖}) ∪
        ({ω | ENNReal.ofReal (η/2) < standardNormalLaw (Fin (N m)) {ξ | R < τ m ω ξ}} ∪
          {ω | Kκ < ‖κ m ω‖}) := by
    intro ω hω
    by_contra hcon
    simp only [mem_union, mem_compl_iff, mem_ofPred_eq, not_or, not_not, not_lt,
      Real.norm_eq_abs] at hcon
    obtain ⟨⟨hfω, hlω⟩, hτω, hκω⟩ := hcon
    change ENNReal.ofReal η < _ at hω
    refine absurd hω (not_lt.mpr ?_)
    have hξsub : {ξ : Fin (N m) → ℝ | ∃ t,
        ε < |SmoothWeights.process (weight (lam m ω) (hpos m ω)) (uhat m ω)
              (Γh m ω *ᵥ ξ - cor m ω ξ) t -
            SmoothWeights.process (weight lam0 hlam0) (uhat m ω)
              (Γh m ω *ᵥ ξ - cor m ω ξ) t|} ⊆
        {ξ | ∃ s, Mg < |indicatorProcess (uhat m ω) (Γh m ω *ᵥ ξ) s|} ∪ {ξ | R < τ m ω ξ} := by
      rintro ξ ⟨t, ht⟩
      by_contra hξ
      simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_lt] at hξ
      obtain ⟨hg, hτξ⟩ := hξ
      have hτR : τ m ω ξ ≤ R' := hτξ.trans (le_max_left _ _)
      have hpath : ∀ v, |indicatorPath (fun i ↦ (Real.sqrt (N m : ℝ))⁻¹ *
          (Γh m ω *ᵥ ξ - cor m ω ξ) i) (uhat m ω) v| ≤ Mg + Kκ * R' := by
        intro v
        rw [indicatorPath_eq, indicatorProcess_sub']
        have hc1 := abs_indicatorProcess_le_l2 (uhat m ω) (cor m ω ξ) v
        have hc2 := hcor m ω hfω ξ
        have hc3 : |κ m ω| * τ m ω ξ ≤ Kκ * R' :=
          mul_le_mul hκω hτR (hτ0 m ω ξ) hKκ.le
        have := abs_sub (indicatorProcess (uhat m ω) (Γh m ω *ᵥ ξ) v)
          (indicatorProcess (uhat m ω) (cor m ω ξ) v)
        linarith [hg v]
      have hlip := scale_lipschitz (fun i ↦ (Real.sqrt (N m : ℝ))⁻¹ *
          (Γh m ω *ᵥ ξ - cor m ω ξ) i) (uhat m ω) (hpos m ω) hlam0 hpath t
      rw [← process_eq_smoothPath (lam m ω) (hpos m ω), ← process_eq_smoothPath lam0 hlam0] at hlip
      have hbound : C * |Real.log (lam m ω / lam0)| * (Mg + Kκ * R') ≤ δ * D := by
        have : C * |Real.log (lam m ω / lam0)| * (Mg + Kκ * R') =
            |Real.log (lam m ω / lam0)| * D := by simp only [hD]; ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hlω hD0
      have hδD : δ * D < ε := by
        simp only [hδ]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    calc standardNormalLaw (Fin (N m)) {ξ | ∃ t,
          ε < |SmoothWeights.process (weight (lam m ω) (hpos m ω)) (uhat m ω)
                (Γh m ω *ᵥ ξ - cor m ω ξ) t -
              SmoothWeights.process (weight lam0 hlam0) (uhat m ω)
                (Γh m ω *ᵥ ξ - cor m ω ξ) t|}
        ≤ standardNormalLaw (Fin (N m)) ({ξ | ∃ s, Mg < |indicatorProcess (uhat m ω)
            (Γh m ω *ᵥ ξ) s|} ∪ {ξ | R < τ m ω ξ}) := measure_mono hξsub
      _ ≤ standardNormalLaw (Fin (N m)) {ξ | ∃ s, Mg < |indicatorProcess (uhat m ω)
            (Γh m ω *ᵥ ξ) s|} + standardNormalLaw (Fin (N m)) {ξ | R < τ m ω ξ} :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (η/2) + ENNReal.ofReal (η/2) := by
          apply add_le_add _ hτω
          exact (contraction_indicator_sup_tail (Γh m ω) (uhat m ω) (hΓh m ω hfω) K).trans htailK
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  calc P {ω | ENNReal.ofReal η < standardNormalLaw (Fin (N m)) {ξ | ∃ t,
        ε < |SmoothWeights.process (weight (lam m ω) (hpos m ω)) (uhat m ω)
              (Γh m ω *ᵥ ξ - cor m ω ξ) t -
            SmoothWeights.process (weight lam0 hlam0) (uhat m ω)
              (Γh m ω *ᵥ ξ - cor m ω ξ) t|}}
      ≤ P (((Feas m)ᶜ ∪ {ω | δ < ‖Real.log (lam m ω / lam0)‖}) ∪
        ({ω | ENNReal.ofReal (η/2) < standardNormalLaw (Fin (N m)) {ξ | R < τ m ω ξ}} ∪
          {ω | Kκ < ‖κ m ω‖})) := measure_mono hsub
    _ ≤ (P (Feas m)ᶜ + P {ω | δ < ‖Real.log (lam m ω / lam0)‖}) +
        (P {ω | ENNReal.ofReal (η/2) < standardNormalLaw (Fin (N m)) {ξ | R < τ m ω ξ}} +
          P {ω | Kκ < ‖κ m ω‖}) :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_union_le _ _))
    _ ≤ (ENNReal.ofReal (b.toReal/4) + ENNReal.ofReal (b.toReal/4)) +
        (ENNReal.ofReal (b.toReal/4) + ENNReal.ofReal (b.toReal/4)) :=
        add_le_add (add_le_add h1.le h2.le) (add_le_add h3.le h4.le)
    _ = b := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        have : b.toReal/4 + b.toReal/4 + (b.toReal/4 + b.toReal/4) = b.toReal := by ring
        rw [this, ENNReal.ofReal_toReal htop]

end ScaleConvolutionModel
end ResidualProcesses
