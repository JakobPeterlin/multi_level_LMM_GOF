import Paper0.AssembledProfileSlope

/-! **Theorem `thm:whole-profile`, assembled for the actual fitted test.**

`whole_profile` takes the printed hypotheses: complete profiles of fixed size
`d` with a non-constant covariate (`x i ≠ x j`), arbitrary group intercept
columns constant within profiles and arbitrary realised group intercepts,
errors `u_g` independent across profiles, centred, with uniformly bounded
fourth moments and `m⁻¹ Σ_g Ω_g → Ω̄` (`V`), a positive true slope, a GLS fit
at any random-intercept working covariance, the fitted grid of the
fixed-prediction ordering with indicator or relative-scale columns, iid
centred variance-one profile multipliers, and statistic columns that are
continuous, positively homogeneous and have continuous limiting marginals.
It concludes (i) the fixed-`B` rank bounds and growing-`B` level of the
actual test, (ii) consistency of the empirical covariance of the fitted
profile scores (without `1/σ̃`) for `K = C Ω̄ Cᵀ/d`, (iii) the conditional
multiplier limit `N(0,K)` in bounded-Lipschitz distance and (iv), given
measurability of the fitted coefficients and of the smooth weights, the
primary limit `N(0,K)` of the fitted grid vector without `1/σ̃`.
`positive semidefiniteness of Ω̄` is derived from the covariance limit.
`whole_profile_ks_cvm` specialises to KS and root CvM columns on the
fitted grid, which covers the KS, root CvM and minimum-`p` tests. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped ENNReal
namespace P0.AssembledProfileTheorem
open ResidualProcesses ProfileScores ProfileValidity ProfileMultiplier ProfileRanks WholeProfile
  WeakRankContinuity FiniteGaussianLaws AssembledProfile AssembledProfileSlope
  AssembledProfilePercentile
open LikelihoodPrediction (Converges)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
variable {Col : Type*} [Fintype Col] [DecidableEq Col]
variable {L : ℕ → Type*} [∀ n, Fintype (L n)] [∀ n, DecidableEq (L n)]

/-- The limit `Ω̄` of average covariances is positive semidefinite. -/
theorem covariance_psd (U : Rows Ω (Fin d)) (h2 : ∀ n g h, MemLp (fun ω ↦ U n g ω h) 2 P)
    (V : Matrix (Fin d) (Fin d) ℝ)
    (cov : ∀ k l, Tendsto (fun n : ℕ ↦ (∑ g, ∫ ω, U n g ω k * U n g ω l ∂P)/(n:ℝ))
      atTop (𝓝 (V k l))) : V.PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨Matrix.IsHermitian.ext fun k l ↦ ?_, fun t ↦ ?_⟩
  · rw [star_trivial]
    refine tendsto_nhds_unique (cov l k) ((cov k l).congr fun n ↦ ?_)
    congr 1; apply Finset.sum_congr rfl; intro g _; congr 1; funext ω; ring
  · let Cr : Matrix Unit (Fin d) ℝ := fun _ k ↦ t k
    have lim := ProfileDesign.projected_covariance Cr U h2 V cov () ()
    have hnn : 0 ≤ (Cr * V * Cr.transpose) () () := ge_of_tendsto' lim fun n ↦
      div_nonneg (Finset.sum_nonneg fun g _ ↦ integral_nonneg fun ω ↦ mul_self_nonneg _)
        (Nat.cast_nonneg n)
    have e : (Cr * V * Cr.transpose) () () = star t ⬝ᵥ (V *ᵥ t) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
        star_trivial, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro l _
      simp only [Cr]; ring
    rwa [e] at hnn

omit [IsProbabilityMeasure P] in
/-- Convergence to zero in outer probability survives a change on a set of
outer probability tending to zero. -/
theorem outer_transfer (A B bad : ℕ → Set Ω) (hA : Tendsto (fun n ↦ P (A n)) atTop (𝓝 0))
    (hbad : Tendsto (fun n ↦ P (bad n)) atTop (𝓝 0)) (h : ∀ᶠ n in atTop, B n ⊆ A n ∪ bad n) :
    Tendsto (fun n ↦ P (B n)) atTop (𝓝 0) := by
  have hs := hA.add hbad
  rw [add_zero] at hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (Eventually.of_forall fun _ ↦ zero_le)
    (h.mono fun n hn ↦ (measure_mono hn).trans (measure_union_le _ _))

/-- Convergence in law survives a change on a set of probability tending to zero. -/
theorem law_transfer {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (X Y : ℕ → Ω → E) (hX : ∀ n, Measurable (X n))
    (hY : ∀ n, Measurable (Y n)) (Q : Measure E) (hYQ : LawConverges (fun _ ↦ P) Y Q)
    (bad : ℕ → Set Ω) (hbad : Tendsto (fun n ↦ P.real (bad n)) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ ω, ω ∉ bad n → X n ω = Y n ω) : LawConverges (fun _ ↦ P) X Q := by
  intro f
  have integ (Z : Ω → E) (hZ : Measurable Z) : Integrable (fun ω ↦ f (Z ω)) P :=
    (integrable_const ‖f‖).mono' (f.continuous.measurable.comp hZ).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ f.norm_coe_le_norm _)
  have key : Tendsto (fun n ↦ ∫ ω, f (X n ω) ∂P - ∫ ω, f (Y n ω) ∂P) atTop (𝓝 0) := by
    have hb := hbad.const_mul (2 * ‖f‖)
    rw [mul_zero] at hb
    apply squeeze_zero_norm' _ hb
    filter_upwards [h] with n hn
    rw [← integral_sub (integ _ (hX n)) (integ _ (hY n))]
    let A := toMeasurable P (bad n)
    have hA : MeasurableSet A := measurableSet_toMeasurable _ _
    calc ‖∫ ω, (f (X n ω) - f (Y n ω)) ∂P‖ ≤ ∫ ω, ‖f (X n ω) - f (Y n ω)‖ ∂P :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω, A.indicator (fun _ ↦ 2 * ‖f‖) ω ∂P := by
          apply integral_mono ((integ _ (hX n)).sub (integ _ (hY n))).norm
            ((integrable_const _).indicator hA)
          intro ω
          by_cases hω : ω ∈ A
          · rw [Set.indicator_of_mem hω]
            calc ‖f (X n ω) - f (Y n ω)‖ ≤ ‖f (X n ω)‖ + ‖f (Y n ω)‖ := norm_sub_le _ _
              _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
              _ = 2 * ‖f‖ := by ring
          · rw [Set.indicator_of_notMem hω]
            have e := hn ω (fun hb ↦ hω (subset_toMeasurable _ _ hb))
            show ‖f (X n ω) - f (Y n ω)‖ ≤ 0
            rw [e, sub_self, norm_zero]
      _ = 2 * ‖f‖ * P.real (bad n) := by
          rw [integral_indicator_const _ hA, smul_eq_mul, mul_comm]
          simp [A, Measure.real, measure_toMeasurable]
  simpa using key.add (hYQ f)

theorem quantile_measurable {N : ℕ} (l : ℕ) :
    Measurable (fun y : Fin N → ℝ ↦ ProfilePercentiles.quantile l y) := by
  have hnth (k : ℕ) : Measurable (fun y : Fin N → ℝ ↦ ProfilePercentiles.nth y k) := by
    unfold ProfilePercentiles.nth
    by_cases h : k < N
    · simp only [h, ↓reduceDIte]; exact QuantileMeasurability.sorted_value_measurable _
    · simp only [h, ↓reduceDIte]; exact measurable_const
  unfold ProfilePercentiles.quantile
  exact (measurable_const.mul (hnth _)).add (measurable_const.mul (hnth _))

/-- The fitted primary vector (without `1/σ̃`) is measurable when the fitted
coefficients and the smooth weights are. -/
theorem primary_measurable (x : Fin d → ℝ) (load : ∀ n, Fin n → L n → ℝ) (β₀ β₁ : ℝ)
    (c : ∀ n, Ω → L n → ℝ) (U : Rows Ω (Fin d)) (hm : ∀ n g, Measurable (U n g))
    (obs : ∀ n, Fin (d*n) ≃ Fin n × Fin d) (col : Col → ProfileGrid.Column)
    (hsmooth : ∀ k a s, col k = ProfileGrid.Column.relative a s → Measurable s)
    (bhat : ℕ → Ω → Bool → ℝ) (hbm : ∀ n, Measurable (bhat n)) (n : ℕ) :
    Measurable (fun ω ↦ primaryRaw x (load n) (obs n) col (bhat n ω)
      (response x load β₀ β₁ c U n ω)) := by
  have hres ω : GeneralProjection.residualMatrix (RepeatedLayout.design x (load n)) *ᵥ
      response x load β₀ β₁ c U n ω = GeneralProjection.residualMatrix
      (RepeatedLayout.design x (load n)) *ᵥ fun p ↦ U n p.1 ω p.2 := by
    simp only [response, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      GeneralProjection.residual_matrix_annihilates, Matrix.zero_mulVec, zero_add]
  have hRu : Measurable (fun ω ↦ GeneralProjection.residualMatrix
      (RepeatedLayout.design x (load n)) *ᵥ fun p : Fin n × Fin d ↦ U n p.1 ω p.2) :=
    Measurable.of_eval fun p ↦ Finset.measurable_sum _ fun q _ ↦
      ((measurable_pi_apply q.2).comp (hm n q.1)).const_mul _
  have hpred h : Measurable (fun ω ↦ prediction x (bhat n ω) h) :=
    ((measurable_pi_apply false).comp (hbm n)).add
      (((measurable_pi_apply true).comp (hbm n)).mul_const _)
  have hvec : Measurable (fun ω ↦ fun j ↦ prediction x (bhat n ω) (obs n j).2) :=
    Measurable.of_eval fun j ↦ hpred _
  have hrange : Measurable (fun ω ↦ centralRange (fun j ↦ prediction x (bhat n ω) (obs n j).2)) :=
    ((quantile_measurable 19).comp hvec).sub ((quantile_measurable 1).comp hvec)
  have hw i p : Measurable (fun ω ↦ fittedWeight x (obs n) col (bhat n ω) i p) := by
    unfold fittedWeight
    cases hcol : col i.1 with
    | indicator =>
        simp only [ProfileGrid.weight]
        exact Measurable.ite (measurableSet_le (hpred _) (hpred _)) measurable_const
          measurable_const
    | relative a s =>
        simp only [ProfileGrid.weight]
        exact (hsmooth _ _ _ hcol).comp ((measurable_const.div hrange).mul
          ((hpred _).sub (hpred _)))
  apply Measurable.of_eval
  intro i
  simp only [primaryRaw]
  simp_rw [hres]
  exact measurable_const.mul (Finset.measurable_sum _ fun p _ ↦
    (hw i p).mul ((measurable_pi_apply p).comp hRu))

/-- **Theorem `thm:whole-profile`** for the actual fitted test, from the
printed hypotheses.  `K = C Ω̄ Cᵀ` with `C = gridMatrix x col` (rows
`(P_d f)ᵀ/√d`).  Conclusions: (i) fixed-`B` rank bounds and growing-`B`
level; (ii) empirical covariance of the fitted profile scores without
`1/σ̃`; (iii) conditional multiplier limit; (iv) primary limit without
`1/σ̃`, under measurability of the fit and of the smooth weights. -/
theorem whole_profile {S : Type*} [Fintype S] [Nonempty S] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (U : Rows Ω (Fin d)) (hm : ∀ n g, Measurable (U n g))
    (hi : ∀ n, iIndepFun (U n) P) (hc : ∀ n g h, (∫ ω, U n g ω h ∂P) = 0)
    (moments : ∀ t : Fin d → ℝ, ∃ M : ℝ, ∀ n g,
      Integrable (fun ω ↦ |contrast t (U n g ω)|^4) P ∧ (∫ ω, |contrast t (U n g ω)|^4 ∂P) ≤ M)
    (V : Matrix (Fin d) (Fin d) ℝ)
    (cov : ∀ k l, Tendsto (fun n : ℕ ↦ (∑ g, ∫ ω, U n g ω k * U n g ω l ∂P)/(n:ℝ))
      atTop (𝓝 (V k l)))
    (x : Fin d → ℝ) {i j : Fin d} (hx : x i ≠ x j) (load : ∀ n, Fin n → L n → ℝ)
    (β₀ β₁ : ℝ) (hβ : 0 < β₁) (c : ∀ n, Ω → L n → ℝ)
    (v : ℕ → Ω → ℝ) (D : ∀ n, Ω → Matrix (L n) (L n) ℝ) (bhat : ℕ → Ω → Bool → ℝ)
    (fit : ∀ n ω, IsGLS x (load n) (response x load β₀ β₁ c U n ω) (v n ω) (D n ω) (bhat n ω))
    (obs : ∀ n, Fin (d*n) ≃ Fin n × Fin d) (col : Col → ProfileGrid.Column)
    (hμ0 : ∫ s, s ∂μ = 0) (hμ2 : ∫ s, s^2 ∂μ = 1)
    (T : (Col × Fin d → ℝ) → (S → ℝ)) (hT : Continuous T)
    (hom : ∀ a : ℝ, 0 < a → ∀ w, T (a • w) = a • T w)
    (ha : ∀ s, NullSingletonClass ((centeredLaw (gridMatrix x col * V *
      (gridMatrix x col).transpose)).map (fun w ↦ T w s))) :
    Calibration μ P (Fintype.card S) (rejection x load β₀ β₁ c U obs col bhat T) ∧
    (∀ k l, Converges (fun _ ↦ P) (fun n ω ↦ ∑ g,
      score x (load n) (obs n) col (bhat n ω) (response x load β₀ β₁ c U n ω) g k *
      score x (load n) (obs n) col (bhat n ω) (response x load β₀ β₁ c U n ω) g l)
      ((gridMatrix x col * V * (gridMatrix x col).transpose) k l)) ∧
    ConditionalBL (fun _ ↦ P) (fun n ω ↦ multiplierLaw μ
      (score x (load n) (obs n) col (bhat n ω) (response x load β₀ β₁ c U n ω)))
      (centeredLaw (gridMatrix x col * V * (gridMatrix x col).transpose)) ∧
    ((∀ n, Measurable (bhat n)) →
      (∀ k a s, col k = ProfileGrid.Column.relative a s → Measurable s) →
      LawConverges (fun _ ↦ P) (fun n ω ↦ primaryRaw x (load n) (obs n) col (bhat n ω)
        (response x load β₀ β₁ c U n ω))
        (centeredLaw (gridMatrix x col * V * (gridMatrix x col).transpose))) := by
  have hd : 0 < d := i.pos
  set C := gridMatrix x col
  set Y : Rows Ω (Col × Fin d) := fun n g ω ↦ C *ᵥ U n g ω
  have hmY := grid_measurable C U hm
  obtain ⟨_, hi', hc', h2, moments'⟩ := ProfileDesign.projected_inputs C U hm hi hc moments
  have hV := covariance_psd U h2 V cov
  have hK : (C*V*C.transpose).PosSemidef := by simpa using hV.mul_mul_conjTranspose_same C
  obtain ⟨hp, hcov, hbl⟩ := calibration Y hmY hi' hc' moments' _ hK
    (ProfileDesign.projected_covariance C U h2 V cov) μ hμ0 hμ2
  have hs := slope_positive U hm hi hc moments x hx load β₀ β₁ hβ c v D bhat fit
  have hbad : Tendsto (fun n ↦ P {ω | bhat n ω true ≤ 0}) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal hs
    rw [ENNReal.ofReal_zero] at h
    exact h.congr fun n ↦ ENNReal.ofReal_toReal (measure_ne_top _ _)
  have good : ∀ n, 20 ≤ n → ∀ ω, 0 < bhat n ω true →
      score x (load n) (obs n) col (bhat n ω) (response x load β₀ β₁ c U n ω) =
        fun g ↦ normalized Y n g ω :=
    fun n hn ω hb ↦ funext fun g ↦ score_eq x (load n) (obs n) col (bhat n ω) hb
      (coefficients β₀ β₁ (c n ω)) (fun p ↦ U n p.1 ω p.2) hd hn g
  refine ⟨fitted_calibration μ U hm hi hc moments V hV cov hμ0 hμ2 x hd load β₀ β₁ c obs col
    bhat T hT hom ha hs, ?_, ?_, ?_⟩
  · intro k l ε hε
    refine outer_transfer _ _ _ (hcov k l ε hε) hbad ?_
    filter_upwards [eventually_ge_atTop 20] with n hn ω hω
    by_cases hb : bhat n ω true ≤ 0
    · exact Or.inr hb
    · left
      have hω' := hω
      simp only [Set.mem_setOf_eq] at hω'
      rw [good n hn ω (lt_of_not_ge hb)] at hω'
      exact hω'
  · intro ε hε
    refine outer_transfer _ _ _ (hbl ε hε) hbad ?_
    filter_upwards [eventually_ge_atTop 20] with n hn ω hω
    by_cases hb : bhat n ω true ≤ 0
    · exact Or.inr hb
    · left
      have hω' := hω
      simp only [Set.mem_setOf_eq] at hω'
      rw [good n hn ω (lt_of_not_ge hb)] at hω'
      exact hω'
  · intro hbm hsmooth
    have hm' n : Measurable (primary Y n) := Measurable.of_eval (fun k ↦ Finset.measurable_sum _
      (fun g _ ↦ ((measurable_pi_apply k).comp (hmY n g)).const_mul _))
    have hl : LawConverges (fun _ ↦ P) (primary Y) (centeredLaw (C*V*C.transpose)) :=
      (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
        (fun n ↦ (hm' n).aemeasurable) measurable_id.aemeasurable).mp hp
    refine law_transfer _ (primary Y) (primary_measurable x load β₀ β₁ c U hm obs col hsmooth
      bhat hbm) hm' _ hl (fun n ↦ {ω | bhat n ω true ≤ 0}) hs ?_
    filter_upwards [eventually_ge_atTop 20] with n hn ω hω
    have hb : 0 < bhat n ω true := lt_of_not_ge (fun h ↦ hω h)
    show primaryRaw x (load n) (obs n) col (bhat n ω) (response x load β₀ β₁ c U n ω) =
      primary Y n ω
    rw [primary_sum, good n hn ω hb]
    funext k
    simp only [Finset.sum_apply]
    rfl

/-- Kind of a statistic column on the fitted grid. -/
inductive Kind
  | ks
  | cvm

/-- KS (`max_k |W(ŷ_k)|`) and root CvM (`(d⁻¹ Σ_k W(ŷ_k)²)^{1/2}`) columns of
the grid vector, column `(sel s).1` of the process. -/
noncomputable def gridStatistic {S : Type*} (sel : S → Col × Kind) (w : Col × Fin d → ℝ)
    (s : S) : ℝ :=
  match (sel s).2 with
  | .ks => ‖fun k : Fin d ↦ w ((sel s).1, k)‖
  | .cvm => √((d:ℝ)⁻¹ * ∑ k, w ((sel s).1, k)^2)

/-- The root CvM average over all observations of the complete layout equals
the average over the `d` grid points. -/
theorem cvm_observations {n : ℕ} (hn : 0 < n) (w : Fin d → ℝ) :
    ((n:ℝ)*d)⁻¹ * ∑ p : Fin n × Fin d, w p.2 ^ 2 = (d:ℝ)⁻¹ * ∑ k, w k ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (n:ℝ) ≠ 0 := by positivity
  rw [mul_inv, mul_comm ((n:ℝ))⁻¹, mul_assoc, inv_mul_cancel_left₀ this]

theorem gridStatistic_continuous {S : Type*} (sel : S → Col × Kind) :
    Continuous (gridStatistic (d := d) sel) := by
  apply continuous_pi; intro s
  unfold gridStatistic
  cases (sel s).2 with
  | ks => exact (continuous_pi fun k ↦ continuous_apply _).norm
  | cvm => exact Real.continuous_sqrt.comp (continuous_const.mul
      (continuous_finset_sum _ fun k _ ↦ (continuous_apply _).pow 2))

theorem gridStatistic_hom {S : Type*} (sel : S → Col × Kind) (a : ℝ) (ha : 0 < a)
    (w : Col × Fin d → ℝ) : gridStatistic sel (a • w) = a • gridStatistic sel w := by
  funext s
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold gridStatistic
  cases (sel s).2 with
  | ks =>
      show ‖a • fun k : Fin d ↦ w ((sel s).1, k)‖ = _
      rw [norm_smul, Real.norm_of_nonneg ha.le]
  | cvm =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [mul_left_comm, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]

/-- **The KS, root CvM and minimum-`p` tests on the fitted grid** (any
nonempty finite family of KS and root CvM columns; a single column gives the
KS or root CvM test): fixed-`B` rank bounds and growing-`B` level. -/
theorem whole_profile_tests {S : Type*} [Fintype S] [Nonempty S] (μ : Measure ℝ)
    [IsProbabilityMeasure μ]
    (U : Rows Ω (Fin d)) (hm : ∀ n g, Measurable (U n g))
    (hi : ∀ n, iIndepFun (U n) P) (hc : ∀ n g h, (∫ ω, U n g ω h ∂P) = 0)
    (moments : ∀ t : Fin d → ℝ, ∃ M : ℝ, ∀ n g,
      Integrable (fun ω ↦ |contrast t (U n g ω)|^4) P ∧ (∫ ω, |contrast t (U n g ω)|^4 ∂P) ≤ M)
    (V : Matrix (Fin d) (Fin d) ℝ)
    (cov : ∀ k l, Tendsto (fun n : ℕ ↦ (∑ g, ∫ ω, U n g ω k * U n g ω l ∂P)/(n:ℝ))
      atTop (𝓝 (V k l)))
    (x : Fin d → ℝ) {i j : Fin d} (hx : x i ≠ x j) (load : ∀ n, Fin n → L n → ℝ)
    (β₀ β₁ : ℝ) (hβ : 0 < β₁) (c : ∀ n, Ω → L n → ℝ)
    (v : ℕ → Ω → ℝ) (D : ∀ n, Ω → Matrix (L n) (L n) ℝ) (bhat : ℕ → Ω → Bool → ℝ)
    (fit : ∀ n ω, IsGLS x (load n) (response x load β₀ β₁ c U n ω) (v n ω) (D n ω) (bhat n ω))
    (obs : ∀ n, Fin (d*n) ≃ Fin n × Fin d) (col : Col → ProfileGrid.Column)
    (hμ0 : ∫ s, s ∂μ = 0) (hμ2 : ∫ s, s^2 ∂μ = 1) (sel : S → Col × Kind)
    (ha : ∀ s, NullSingletonClass ((centeredLaw (gridMatrix x col * V *
      (gridMatrix x col).transpose)).map (fun w ↦ gridStatistic sel w s))) :
    Calibration μ P (Fintype.card S) (rejection x load β₀ β₁ c U obs col bhat (gridStatistic sel)) :=
  (whole_profile μ U hm hi hc moments V cov x hx load β₀ β₁ hβ c v D bhat fit obs col hμ0 hμ2
    (gridStatistic sel) (gridStatistic_continuous sel) (gridStatistic_hom sel) ha).1

end P0.AssembledProfileTheorem
