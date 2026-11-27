import ResidualProcesses.NonGaussianOracleFdd
import ResidualProcesses.RadialGeneralFdd
import ResidualProcesses.WeakRankContinuity
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Conditional multiplier CLT on a fixed finite grid. The bounded-Lipschitz
comparison and the finite-product construction adapt the companion development
(FGNormalizedUniform, FCSignFlip) to every centred unit-variance multiplier law. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix Set Metric
open scoped BigOperators ENNReal NNReal BoundedContinuousFunction
namespace P0.ProfileMultiplier
open ResidualProcesses StochasticBounds LikelihoodPrediction WeakRankContinuity
  FiniteGaussianLaws RadialGeneral
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
section BLLP
variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

theorem blDistance_comm (μ ν : Measure E) : blDistance μ ν = blDistance ν μ := by
  unfold blDistance
  simp_rw [abs_sub_comm (∫ x, _ ∂μ)]

/-- One side of the comparison: for a unit bounded-Lipschitz test function and
Lévy-Prokhorov distance below ε, the integrals differ by at most 3ε. -/
theorem bl_integral_le_of_lp (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε)
    (hlp : levyProkhorovEDist μ ν < ENNReal.ofReal ε)
    (h : E → ℝ) (hlip : LipschitzWith 1 h) (hb : ∀ x, |h x| ≤ 1) :
    ∫ x, h x ∂μ ≤ (∫ x, h x ∂ν)+3*ε := by
  have hcont : Continuous h := hlip.continuous
  have hlo : ∀ x, -1 ≤ h x := fun x ↦ (abs_le.1 (hb x)).1
  have hhi : ∀ x, h x ≤ 1 := fun x ↦ (abs_le.1 (hb x)).2
  let f : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ h x+1)
    (hcont.add continuous_const) 2 (fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hlo x, hhi x])
  let g : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ h x+1+ε)
    ((hcont.add continuous_const).add continuous_const) (2+ε) (fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hlo x, hhi x])
  have hf : ∀ x, f x=h x+1 := fun _ ↦ rfl
  have hg : ∀ x, g x=h x+1+ε := fun _ ↦ rfl
  have hfnn : 0 ≤ᵐ[μ] f := Eventually.of_forall (fun x ↦ by
    show (0 : ℝ) ≤ f x; rw [hf]; linarith [hlo x])
  have hgnn : 0 ≤ᵐ[ν] g := Eventually.of_forall (fun x ↦ by
    show (0 : ℝ) ≤ g x; rw [hg]; linarith [hlo x])
  have key := BoundedContinuousFunction.integral_le_of_levyProkhorovEDist_lt μ ν hε hlp f hfnn
  have hfnorm : ‖f‖ ≤ 2 := (BoundedContinuousFunction.norm_le (by norm_num)).2 (fun x ↦ by
    rw [hf, Real.norm_eq_abs, abs_le]; constructor <;> linarith [hlo x, hhi x])
  have hfg : ‖f‖ ≤ ‖g‖ := (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 (fun x ↦ by
    have h1 : ‖f x‖ ≤ ‖g x‖ := by
      rw [hf, hg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hlo x]),
        abs_of_nonneg (by linarith [hlo x])]
      linarith
    exact h1.trans (g.norm_coe_le_norm x))
  have hsub : ∀ t, thickening ε {a | t ≤ f a} ⊆ {a | t ≤ g a} := by
    intro t x hx
    rw [mem_thickening_iff] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    have hl : |h y-h x| ≤ dist y x := by
      have := hlip.dist_le_mul y x
      simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using this
    rw [dist_comm] at hxy
    have hy' : t ≤ h y+1 := hy
    show t ≤ h x+1+ε
    have := (abs_le.1 hl).2
    linarith
  have hanti1 : Antitone (fun t : ℝ ↦ ν.real (thickening ε {a | t ≤ f a})) := by
    intro s t hst
    exact measureReal_mono (thickening_subset_of_subset ε (fun x hx ↦ hst.trans hx))
  have hanti2 : Antitone (fun t : ℝ ↦ ν.real {a | t ≤ g a}) := by
    intro s t hst
    exact measureReal_mono (fun x hx ↦ hst.trans hx)
  have hint1 : IntegrableOn (fun t : ℝ ↦ ν.real (thickening ε {a | t ≤ f a})) (Ioc 0 ‖f‖) :=
    ((hanti1.antitoneOn _).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hint2 : IntegrableOn (fun t : ℝ ↦ ν.real {a | t ≤ g a}) (Ioc 0 ‖g‖) :=
    ((hanti2.antitoneOn _).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hstep1 : (∫ t in Ioc 0 ‖f‖, ν.real (thickening ε {a | t ≤ f a})) ≤
      ∫ t in Ioc 0 ‖f‖, ν.real {a | t ≤ g a} :=
    setIntegral_mono hint1 (hint2.mono_set (Ioc_subset_Ioc_right hfg))
      (fun t ↦ measureReal_mono (hsub t))
  have hstep2 : (∫ t in Ioc 0 ‖f‖, ν.real {a | t ≤ g a}) ≤
      ∫ t in Ioc 0 ‖g‖, ν.real {a | t ≤ g a} :=
    setIntegral_mono_set hint2 (Eventually.of_forall (fun _ ↦ measureReal_nonneg))
      (Eventually.of_forall (Ioc_subset_Ioc_right hfg))
  have hlayer := BoundedContinuousFunction.integral_eq_integral_meas_le g ν hgnn
  have hint_h : ∀ m : Measure E, IsProbabilityMeasure m → Integrable h m := fun m _ ↦
    Integrable.of_bound hcont.measurable.aestronglyMeasurable 1
      (Eventually.of_forall (fun x ↦ by simpa only [Real.norm_eq_abs] using hb x))
  have hfint : ∫ x, f x ∂μ=(∫ x, h x ∂μ)+1 := by
    simp only [hf]
    rw [integral_add (hint_h μ inferInstance) (integrable_const 1)]
    simp
  have hgint : ∫ x, g x ∂ν=(∫ x, h x ∂ν)+1+ε := by
    simp only [hg]
    have hi1 : Integrable (fun x ↦ h x+1) ν := (hint_h ν inferInstance).add (integrable_const 1)
    rw [integral_add hi1 (integrable_const ε),
      integral_add (hint_h ν inferInstance) (integrable_const 1)]
    simp
  have hεf : ε*‖f‖ ≤ 2*ε := by nlinarith [norm_nonneg f]
  linarith

/-- The bounded-Lipschitz distance is at most three times any bound for the
Lévy-Prokhorov distance. -/
theorem bl_le_of_levyProkhorov (μ ν : Measure E) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε)
    (hlp : levyProkhorovEDist μ ν < ENNReal.ofReal ε) :
    blDistance μ ν ≤ 3*ε := by
  have := blClass_nonempty (E := E)
  apply ciSup_le
  rintro ⟨h, hlip, hb⟩
  have h1 := bl_integral_le_of_lp μ ν hε hlp h hlip hb
  have h2 := bl_integral_le_of_lp ν μ hε (by rwa [levyProkhorovEDist_comm]) h hlip hb
  rw [abs_le]
  constructor <;> linarith

variable [TopologicalSpace.SeparableSpace E]

/-- Weak convergence of probability measures on a separable metric space
implies convergence in bounded-Lipschitz distance. -/
theorem bl_tendsto_of_weak (μs : ℕ → ProbabilityMeasure E) (μ : ProbabilityMeasure E)
    (h : Tendsto μs atTop (𝓝 μ)) :
    Tendsto (fun n ↦ blDistance (μs n : Measure E) (μ : Measure E)) atTop (𝓝 0) := by
  have hlp : Tendsto (fun n ↦ LevyProkhorov.ofMeasure (μs n)) atTop
      (𝓝 (LevyProkhorov.ofMeasure μ)) :=
    (LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto μ).comp h
  rw [tendsto_iff_dist_tendsto_zero] at hlp
  rw [Metric.tendsto_nhds]
  intro γ hγ
  filter_upwards [(Metric.tendsto_nhds.1 hlp) (γ/4) (by positivity)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, LevyProkhorov.dist_probabilityMeasure_def,
    levyProkhorovDist] at hn
  have hlt : levyProkhorovEDist (μs n : Measure E) (μ : Measure E) < ENNReal.ofReal (γ/4) := by
    rw [← ENNReal.ofReal_toReal (levyProkhorovEDist_ne_top _ _)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hn
  have hb := bl_le_of_levyProkhorov (μs n : Measure E) (μ : Measure E) (by positivity) hlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (blDistance_nonneg _ _)]
  linarith

end BLLP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- The map from multipliers to the multiplier sum ∑_g s_g a_g. -/
def multiplierSum {m : ℕ} (a : Fin m → ι → ℝ) (s : Fin m → ℝ) : ι → ℝ := fun i ↦ ∑ g, a g i * s g

theorem multiplierSum_measurable {m : ℕ} (a : Fin m → ι → ℝ) : Measurable (multiplierSum a) :=
  Measurable.of_eval (fun _ ↦ Finset.measurable_sum _
    (fun g _ ↦ (measurable_pi_apply g).const_mul _))

/-- The law of the multiplier sum ∑_g ε_g a_g with independent multipliers ε_g. -/
noncomputable def multiplierLaw {m : ℕ} (a : Fin m → ι → ℝ) : Measure (ι → ℝ) :=
  (Measure.pi fun _ : Fin m ↦ μ).map (multiplierSum a)

instance multiplierLaw_isProbability {m : ℕ} (a : Fin m → ι → ℝ) : IsProbabilityMeasure (multiplierLaw μ a) := by
  unfold multiplierLaw; infer_instance

/-! ### A fixed probability space carrying independent multipliers of every length -/

/-- Extension of a finite multiplier vector by zeros. -/
def pad (m : ℕ) (s : Fin m → ℝ) : ℕ → ℝ := fun k ↦ if h : k < m then s ⟨k, h⟩ else 0

theorem pad_measurable (m : ℕ) : Measurable (pad m) := by
  refine Measurable.of_eval (fun k ↦ ?_)
  by_cases h : k < m
  · simp only [pad, h, dite_true]; exact measurable_pi_apply _
  · simp only [pad, h, dite_false]; exact measurable_const

theorem pad_val (m : ℕ) (s : Fin m → ℝ) (g : Fin m) : pad m s g.val = s g := by
  simp [pad, g.isLt]

/-- m independent multipliers, as coordinates 0, …, m-1 of a sequence. -/
noncomputable def padLaw (m : ℕ) : Measure (ℕ → ℝ) := (Measure.pi fun _ : Fin m ↦ μ).map (pad m)

instance padLaw_isProbability (m : ℕ) : IsProbabilityMeasure (padLaw μ m) := by
  unfold padLaw; infer_instance

theorem padLaw_coord (m : ℕ) (g : Fin m) : (padLaw μ m).map (fun ω ↦ ω g.val) = μ := by
  rw [padLaw, Measure.map_map (measurable_pi_apply _) (pad_measurable m)]
  have : (fun ω : ℕ → ℝ ↦ ω g.val) ∘ pad m = fun s ↦ s g := by
    funext s; simp [pad_val]
  rw [this]
  exact (measurePreserving_eval (fun _ : Fin m ↦ μ) g).map_eq

theorem padLaw_indep (m : ℕ) : iIndepFun (fun (g : Fin m) (ω : ℕ → ℝ) ↦ ω g.val) (padLaw μ m) := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun g ↦ (measurable_pi_apply _).aemeasurable)]
  simp_rw [padLaw_coord μ]
  rw [padLaw, Measure.map_map (Measurable.of_eval (fun g ↦ measurable_pi_apply _))
    (pad_measurable m)]
  have : (fun ω : ℕ → ℝ ↦ fun g : Fin m ↦ ω g.val) ∘ pad m = id := by
    funext s g; simp [pad_val]
  rw [this, Measure.map_id]

theorem padLaw_multiplierLaw {m : ℕ} (a : Fin m → ι → ℝ) :
    (padLaw μ m).map (fun ω i ↦ ∑ g : Fin m, a g i * ω g.val) = multiplierLaw μ a := by
  rw [padLaw, Measure.map_map _ (pad_measurable m)]
  · congr 1
    funext s i
    simp [multiplierSum, pad_val]
  · exact Measurable.of_eval (fun i ↦ Finset.measurable_sum _
      (fun g _ ↦ (measurable_pi_apply _).const_mul _))

/-! ### Central limit theorem for multiplier sums -/

variable (hmean : ∫ x, x ∂μ = 0) (hsecond : ∫ x, x ^ 2 ∂μ = 1)
include hmean hsecond

/-- Joint finite-dimensional convergence for the actual product of fresh
draws, with changing sample sizes and arbitrary singular limit covariance. -/
theorem fresh_finite (K : Matrix ι ι ℝ) (hK : K.PosSemidef) (N : ℕ → ℕ)
    (A : (k : ℕ) → Fin (N k) → ι → ℝ)
    (hcov : ∀ i j, Tendsto (fun k ↦ ∑ g, A k g i * A k g j) atTop (𝓝 (K i j)))
    (hmax : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ g, |A k g i| ≤ ε) :
    TendstoInDistribution (fun k ↦ multiplierSum (A k)) atTop id
      (fun k ↦ Measure.pi fun _ : Fin (N k) ↦ μ) (centeredLaw K) := by
  have hY : ∀ t : EuclideanSpace ℝ ι, HasLaw
      (fun z : ι → ℝ ↦ inner ℝ (WithLp.toLp 2 z : EuclideanSpace ℝ ι) t)
      (gaussianReal 0 (∑ k, ∑ l, t k * K k l * t l).toNNReal) (centeredLaw K) :=
    fun t ↦ NonGaussianOracle.centered_law_inner K hK t
  have hE := NonGaussianCLT.tendstoInDistribution_weighted_sum_euclidean (Ω := ℕ → ℝ) (K := ι)
    (fun k ↦ padLaw μ (N k)) (P' := centeredLaw K) (fun k ω g ↦ ω g.val) μ
    (fun k i g ↦ A k g i) K (fun k g ↦ (measurable_pi_apply _).aemeasurable)
    (fun k ↦ padLaw_indep μ (N k)) (fun k g ↦ padLaw_coord μ (N k) g) hmean hsecond
    hcov hmax (Y := fun z ↦ (WithLp.toLp 2 z : EuclideanSpace ℝ ι))
    (WithLp.measurable_toLp 2 _).aemeasurable hY
  have hc := hE.continuous_comp (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ))
  refine ⟨fun k ↦ (multiplierSum_measurable _).aemeasurable,measurable_id.aemeasurable,?_⟩
  apply hc.tendsto.congr
  intro k; apply Subtype.ext
  exact padLaw_multiplierLaw μ (A k)

/-- Multiplier sums along a sequence of families with converging Gram matrices and
vanishing largest entry converge to N(0,K) in bounded-Lipschitz distance. -/
theorem multiplier_clt_seq (K : Matrix ι ι ℝ) (hK : K.PosSemidef) (N : ℕ → ℕ)
    (A : (k : ℕ) → Fin (N k) → ι → ℝ)
    (hcov : ∀ i j, Tendsto (fun k ↦ ∑ g, A k g i * A k g j) atTop (𝓝 (K i j)))
    (hmax : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ g, |A k g i| ≤ ε) :
    Tendsto (fun k ↦ blDistance (multiplierLaw μ (A k)) (centeredLaw K)) atTop (𝓝 0) := by
  have h := fresh_finite μ hmean hsecond K hK N A hcov hmax
  have b := bl_tendsto_of_weak _ _ h.tendsto
  simpa only [ProbabilityMeasure.coe_mk,Measure.map_id,multiplierLaw] using b

/-- Uniform form of the central limit theorem for multiplier sums: for every ε > 0
there is δ > 0 such that every family whose Gram matrix is within δ of K, entrywise,
and whose entries are all below δ in absolute value has a multiplier-sum law within
bounded-Lipschitz distance ε of N(0,K), whatever the number of vectors. -/
theorem multiplier_bl_uniform (K : Matrix ι ι ℝ) (hK : K.PosSemidef) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (m : ℕ) (a : Fin m → ι → ℝ),
      (∀ i j, |∑ g, a g i * a g j - K i j| < δ) → (∀ g i, |a g i| < δ) →
      blDistance (multiplierLaw μ a) (centeredLaw K) < ε := by
  by_contra hcon
  push Not at hcon
  choose N A hA1 hA2 hA3 using fun k : ℕ ↦ hcon (1 / ((k : ℝ) + 1)) (by positivity)
  have hδ : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := multiplier_clt_seq μ hmean hsecond K hK N A (fun i j ↦ ?_) (fun i ε' hε' ↦ ?_)
  · obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    exact absurd (hA3 k) (not_le.mpr hk)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hδ
    rw [Real.norm_eq_abs]
    exact (hA1 k i j).le
  · filter_upwards [hδ.eventually (ge_mem_nhds hε')] with k hk g
    exact (hA2 k g i).le.trans hk

/-- For data-dependent families a_n(ω) whose Gram matrices converge
in probability to K and whose largest entry tends to zero in probability, the
conditional law of the multiplier sum converges to N(0,K) in bounded-Lipschitz
distance, in probability. K may be singular. -/
theorem multiplier_conditionalBL {Ω : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω)
    (K : Matrix ι ι ℝ) (hK : K.PosSemidef) (a : (n : ℕ) → Ω → Fin n → ι → ℝ)
    (hcov : ∀ i j, Converges P (fun n ω ↦ ∑ g, a n ω g i * a n ω g j) (K i j))
    (hmax : ∀ i, ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P n {ω | ∃ g, δ ≤ |a n ω g i|}) atTop (𝓝 0)) :
    ConditionalBL P (fun n ω ↦ multiplierLaw μ (a n ω)) (centeredLaw K) := by
  intro ε hε
  obtain ⟨δ, hδ, hU⟩ := multiplier_bl_uniform μ hmean hsecond K hK ε hε
  have hsum : Tendsto (fun n ↦ (∑ i, ∑ j, P n {ω | δ/2 <
      ‖(∑ g, a n ω g i * a n ω g j) - K i j‖}) + ∑ i, P n {ω | ∃ g, δ ≤ |a n ω g i|})
      atTop (𝓝 0) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ ↦
      tendsto_finsetSum (Finset.univ : Finset ι) (fun j _ ↦ hcov i j (δ/2) (by positivity)))
    have h2 := tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ ↦ hmax i δ hδ)
    simpa only [Finset.sum_const_zero, add_zero] using h1.add h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
  intro n
  calc
    _ ≤ P n ((⋃ i, ⋃ j, {ω | δ/2 < ‖(∑ g, a n ω g i * a n ω g j) - K i j‖}) ∪
          ⋃ i, {ω | ∃ g, δ ≤ |a n ω g i|}) := by
      apply measure_mono
      rintro ω ⟨f, hfL, hfB, hf⟩
      by_contra hno
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_lt,
        not_le, Real.norm_eq_abs] at hno
      have hclose : ∀ i j, |∑ g, a n ω g i * a n ω g j - K i j| < δ :=
        fun i j ↦ by linarith [hno.1 i j]
      have hsmall : ∀ g i, |a n ω g i| < δ := fun g i ↦ hno.2 i g
      have hb := le_blDistance (multiplierLaw μ (a n ω)) (centeredLaw K) ⟨f, hfL, hfB⟩
      exact (not_lt_of_ge ((hU n (a n ω) hclose hsmall).le.trans' hb)) hf
    _ ≤ P n (⋃ i, ⋃ j, {ω | δ/2 < ‖(∑ g, a n ω g i * a n ω g j) - K i j‖}) +
          P n (⋃ i, {ω | ∃ g, δ ≤ |a n ω g i|}) := measure_union_le _ _
    _ ≤ _ := add_le_add ((measure_iUnion_fintype_le _ _).trans
          (Finset.sum_le_sum (fun i _ ↦ measure_iUnion_fintype_le _ _)))
        (measure_iUnion_fintype_le _ _)

end P0.ProfileMultiplier
