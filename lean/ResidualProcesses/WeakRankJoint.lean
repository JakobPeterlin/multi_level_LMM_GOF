import ResidualProcesses.WeakRankContinuity

/-! The joint law of the primary and secondary statistic vectors in the
data-driven scale corollary (`cor:data-driven-minp`(b)).

Setting.  For sample size `n` the data `ω` have law `P n`; the primary statistic
vector across the `m = |J|` scales is `X n ω ∈ ℝ^J`; given the data, `B`
secondary statistic vectors are drawn independently from the conditional law
`L n ω` (a Markov kernel, so the secondary outcome is shared by all scales of a
row).  The actual experiment is `P n ⊗ₘ rows (L n) B` (`VectorReferenceKernel`).

We prove that the joint law of the `N = B + 1` vectors converges weakly to the
law of `N` independent copies of the limit `T ∼ Q`, using only convergence on
`Q`-continuity sets: a π-system of products of continuity sets that contains
arbitrarily small neighbourhoods determines weak convergence (Mathlib's
`IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem`).  On a product of
continuity sets the joint probability is the integral of a product of
conditional probabilities, which converge in probability.

The rejection set of the symmetric minimum-`p` rule is locally constant off
within-column ties, so its frontier lies in the tie set, which is null under
`Q^{⊗N}` when every marginal of `Q` is atomless.  The portmanteau theorem then
gives the fixed-`B` limit of the rejection probability, and the exact
exchangeable rank interval (`ScaleRankReference.product_reference_bounds`)
bounds it. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace ResidualProcesses
namespace WeakRankJoint

open WeakRankContinuity DataDrivenRanks FiniteRankCalibration ScaleRankStability

section Experiment

variable {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J]

/-- The actual experiment for sample size `n`: data `ω ∼ P n`, then `B`
secondary statistic vectors drawn independently from `L n ω` given the data. -/
noncomputable def experiment (P : ℕ → Measure Ω) (L : ℕ → Kernel Ω (J → ℝ)) (B n : ℕ) :
    Measure (Ω × (Fin B → J → ℝ)) :=
  P n ⊗ₘ VectorReferenceKernel.rows (L n) B

instance experiment_prob (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)] (B n : ℕ) :
    IsProbabilityMeasure (experiment P L B n) := by
  unfold experiment; infer_instance

/-- The joint law of the `N = B + 1` statistic vectors, the primary first. -/
noncomputable def jointLaw (P : ℕ → Measure Ω) (X : ℕ → Ω → J → ℝ)
    (L : ℕ → Kernel Ω (J → ℝ)) (B n : ℕ) : Measure ((J → ℝ) × (Fin B → J → ℝ)) :=
  (experiment P L B n).map (fun z ↦ (X n z.1, z.2))

instance jointLaw_prob (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → J → ℝ) (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)] (B n : ℕ) :
    IsProbabilityMeasure (jointLaw P X L B n) := by
  unfold jointLaw; infer_instance

/-- The joint law as a probability measure. -/
noncomputable def jointProb (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → J → ℝ) (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)] (B n : ℕ) :
    ProbabilityMeasure ((J → ℝ) × (Fin B → J → ℝ)) :=
  ⟨jointLaw P X L B n, inferInstance⟩

omit [Fintype J] in
theorem pair_measurable (X : Ω → J → ℝ) (hX : Measurable X) (B : ℕ) :
    Measurable (fun z : Ω × (Fin B → J → ℝ) ↦ (X z.1, z.2)) :=
  (hX.comp measurable_fst).prodMk measurable_snd

omit [Fintype J] in
/-- Probabilities of events of the actual experiment that depend on the
statistic vectors only are probabilities under the joint law. -/
theorem jointLaw_real (P : ℕ → Measure Ω) (X : ℕ → Ω → J → ℝ) (hX : ∀ n, Measurable (X n))
    (L : ℕ → Kernel Ω (J → ℝ)) (B n : ℕ) {S : Set ((J → ℝ) × (Fin B → J → ℝ))}
    (hS : MeasurableSet S) :
    (jointLaw P X L B n).real S = (experiment P L B n).real {z | (X n z.1, z.2) ∈ S} := by
  rw [jointLaw, Measure.real, Measure.map_apply (pair_measurable (X n) (hX n) B) hS]
  rfl

/-- On a product set the joint probability integrates the product of the
conditional probabilities over the primary event. -/
theorem jointLaw_rect (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → J → ℝ) (hX : ∀ n, Measurable (X n))
    (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)] (B n : ℕ)
    {A0 : Set (J → ℝ)} {A : Fin B → Set (J → ℝ)} (hA0 : MeasurableSet A0)
    (hA : ∀ b, MeasurableSet (A b)) :
    jointLaw P X L B n (A0 ×ˢ univ.pi A) = ∫⁻ ω in X n ⁻¹' A0, ∏ b, L n ω (A b) ∂P n := by
  rw [jointLaw, Measure.map_apply (pair_measurable (X n) (hX n) B)
    (hA0.prod (MeasurableSet.univ_pi hA))]
  have hpre : (fun z : Ω × (Fin B → J → ℝ) ↦ (X n z.1, z.2)) ⁻¹' (A0 ×ˢ univ.pi A) =
      (X n ⁻¹' A0) ×ˢ univ.pi A := by
    ext z; simp
  rw [hpre, experiment, Measure.compProd_apply_prod ((hX n) hA0) (MeasurableSet.univ_pi hA)]
  apply lintegral_congr
  intro ω
  rw [VectorReferenceKernel.rows_apply, Measure.pi_pi]

omit [Fintype J] in
theorem kernel_real_measurable (L : Kernel Ω (J → ℝ)) {A : Set (J → ℝ)} (hA : MeasurableSet A) :
    Measurable (fun ω ↦ (L ω).real A) :=
  (L.measurable_coe hA).ennreal_toReal

theorem jointLaw_rect_real (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → J → ℝ) (hX : ∀ n, Measurable (X n))
    (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)] (B n : ℕ)
    {A0 : Set (J → ℝ)} {A : Fin B → Set (J → ℝ)} (hA0 : MeasurableSet A0)
    (hA : ∀ b, MeasurableSet (A b)) :
    (jointLaw P X L B n).real (A0 ×ˢ univ.pi A) =
      ∫ ω, (X n ⁻¹' A0).indicator (fun ω ↦ ∏ b, (L n ω).real (A b)) ω ∂P n := by
  have hm : Measurable (fun ω ↦ ∏ b, (L n ω).real (A b)) :=
    Finset.measurable_prod _ (fun b _ ↦ kernel_real_measurable (L n) (hA b))
  rw [integral_indicator ((hX n) hA0), integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (fun ω ↦ Finset.prod_nonneg (fun b _ ↦ measureReal_nonneg)))
    hm.aestronglyMeasurable, Measure.real, jointLaw_rect P X hX L B n hA0 hA]
  congr 1
  apply lintegral_congr
  intro ω
  rw [ENNReal.ofReal_prod_of_nonneg (fun b _ ↦ measureReal_nonneg)]
  apply Finset.prod_congr rfl
  intro b _
  rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]

end Experiment

section Elementary

/-- Products of numbers in `[0,1]` are `1`-Lipschitz in each factor. -/
theorem abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a c : ι → ℝ)
    (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, c i| ≤ ∑ i ∈ s, |a i - c i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
      have hpa0 : 0 ≤ ∏ j ∈ s, a j := Finset.prod_nonneg (fun j _ ↦ ha0 j)
      have hpa1 : ∏ j ∈ s, a j ≤ 1 := Finset.prod_le_one₀ (fun j _ ↦ ha0 j) (fun j _ ↦ ha1 j)
      have heq : a i * ∏ j ∈ s, a j - c i * ∏ j ∈ s, c j =
          (a i - c i) * ∏ j ∈ s, a j + c i * (∏ j ∈ s, a j - ∏ j ∈ s, c j) := by ring
      rw [heq]
      calc |(a i - c i) * ∏ j ∈ s, a j + c i * (∏ j ∈ s, a j - ∏ j ∈ s, c j)|
          ≤ |(a i - c i) * ∏ j ∈ s, a j| + |c i * (∏ j ∈ s, a j - ∏ j ∈ s, c j)| :=
            abs_add_le _ _
        _ = |a i - c i| * ∏ j ∈ s, a j + c i * |∏ j ∈ s, a j - ∏ j ∈ s, c j| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hpa0, abs_of_nonneg (hc0 i)]
        _ ≤ |a i - c i| * 1 + 1 * ∑ j ∈ s, |a j - c j| := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left hpa1 (abs_nonneg _)
            · exact mul_le_mul (hc1 i) ih (abs_nonneg _) zero_le_one
        _ = |a i - c i| + ∑ j ∈ s, |a j - c j| := by ring

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Bounded random variables tending to zero in probability have vanishing
expectations, even when the probability measure changes with `n`. -/
theorem integral_tendsto_zero (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (h : ℕ → Ω → ℝ) (hm : ∀ n, Measurable (h n)) (h0 : ∀ n ω, 0 ≤ h n ω)
    (h1 : ∀ n ω, h n ω ≤ 1)
    (hp : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω | ε < h n ω}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ ω, h n ω ∂P n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := (hp (ε/2) (by positivity)).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ≥0∞) < ENNReal.ofReal (ε/2)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  have hset : MeasurableSet {ω | ε/2 < h n ω} := measurableSet_lt measurable_const (hm n)
  have hbound : ∀ ω, h n ω ≤ ε/2 + {ω | ε/2 < h n ω}.indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    by_cases hω : ε/2 < h n ω
    · rw [indicator_of_mem (show ω ∈ {ω | ε/2 < h n ω} from hω)]
      linarith [h1 n ω]
    · rw [indicator_of_notMem (show ω ∉ {ω | ε/2 < h n ω} from hω)]
      linarith [le_of_not_gt hω]
  have hint : (∫ ω, h n ω ∂P n) ≤ ε/2 + (P n).real {ω | ε/2 < h n ω} := by
    calc (∫ ω, h n ω ∂P n) ≤ ∫ ω, (ε/2 + {ω | ε/2 < h n ω}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂P n :=
          integral_mono (Integrable.of_bound (hm n).aestronglyMeasurable 1
            (Eventually.of_forall (fun ω ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (h0 n ω)]; exact h1 n ω)))
            ((integrable_const _).add ((integrable_const _).indicator hset)) hbound
      _ = ε/2 + (P n).real {ω | ε/2 < h n ω} := by
          rw [integral_add (integrable_const _) ((integrable_const _).indicator hset),
            integral_const, integral_indicator_const _ hset]
          simp
  have hsmall : (P n).real {ω | ε/2 < h n ω} < ε/2 := by
    have := hN n hn
    rw [Measure.real]
    exact (ENNReal.toReal_lt_of_lt_ofReal this)
  have hnonneg : 0 ≤ ∫ ω, h n ω ∂P n := integral_nonneg (h0 n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

end Elementary

section Convergence

variable {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J]

/-- Convergence of the joint law on products of continuity sets. -/
theorem rect_tendsto (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → J → ℝ) (hX : ∀ n, Measurable (X n))
    (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q]
    (hprim : ContinuitySetConverges P X Q) (hsec : ConditionalContinuity P (fun n ω ↦ L n ω) Q)
    (B : ℕ) {A0 : Set (J → ℝ)} {A : Fin B → Set (J → ℝ)} (hA0 : MeasurableSet A0)
    (hA : ∀ b, MeasurableSet (A b)) (hf0 : Q (frontier A0) = 0)
    (hf : ∀ b, Q (frontier (A b)) = 0) :
    Tendsto (fun n ↦ (jointLaw P X L B n).real (A0 ×ˢ univ.pi A)) atTop
      (𝓝 (Q.real A0 * ∏ b, Q.real (A b))) := by
  set c := ∏ b, Q.real (A b) with hc
  have hgm : ∀ n, Measurable (fun ω ↦ ∏ b, (L n ω).real (A b)) := fun n ↦
    Finset.measurable_prod _ (fun b _ ↦ kernel_real_measurable (L n) (hA b))
  -- the error term
  set err : ℕ → ℝ := fun n ↦
    ∫ ω, (X n ⁻¹' A0).indicator (fun ω ↦ ∏ b, (L n ω).real (A b) - c) ω ∂P n with herr
  have hsplit : ∀ n, (jointLaw P X L B n).real (A0 ×ˢ univ.pi A) =
      err n + c * (P n).real (X n ⁻¹' A0) := by
    intro n
    rw [jointLaw_rect_real P X hX L B n hA0 hA]
    have hS := (hX n) hA0
    have hint1 : Integrable (fun ω ↦ ∏ b, (L n ω).real (A b)) (P n) :=
      Integrable.of_bound (hgm n).aestronglyMeasurable 1 (Eventually.of_forall (fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg (fun b _ ↦ measureReal_nonneg))]
        exact Finset.prod_le_one₀ (fun b _ ↦ measureReal_nonneg) (fun b _ ↦ measureReal_le_one)))
    have he : ∀ ω, (X n ⁻¹' A0).indicator (fun ω ↦ ∏ b, (L n ω).real (A b)) ω =
        (X n ⁻¹' A0).indicator (fun ω ↦ ∏ b, (L n ω).real (A b) - c) ω +
          (X n ⁻¹' A0).indicator (fun _ ↦ c) ω := by
      intro ω
      by_cases hω : ω ∈ X n ⁻¹' A0
      · simp [indicator_of_mem hω]
      · simp [indicator_of_notMem hω]
    have hint2 : Integrable (fun ω ↦ ∏ b, (L n ω).real (A b) - c) (P n) :=
      hint1.sub (integrable_const c)
    rw [integral_congr_ae (Eventually.of_forall he), integral_add (hint2.indicator hS)
      ((integrable_const c).indicator hS), integral_indicator_const _ hS, smul_eq_mul, mul_comm]
  -- the error vanishes
  have herr0 : Tendsto err atTop (𝓝 0) := by
    have hdom : ∀ n, |err n| ≤ ∑ b, ∫ ω, |(L n ω).real (A b) - Q.real (A b)| ∂P n := by
      intro n
      have hint : ∀ b, Integrable (fun ω ↦ |(L n ω).real (A b) - Q.real (A b)|) (P n) := by
        intro b
        exact Integrable.of_bound
          ((kernel_real_measurable (L n) (hA b)).sub measurable_const).abs.aestronglyMeasurable 1
          (Eventually.of_forall (fun ω ↦ by
            rw [Real.norm_eq_abs, abs_abs]
            have h1 := (measureReal_nonneg (μ := L n ω) (s := A b))
            have h2 := (measureReal_le_one (μ := L n ω) (s := A b))
            have h3 := (measureReal_nonneg (μ := Q) (s := A b))
            have h4 := (measureReal_le_one (μ := Q) (s := A b))
            rw [abs_le]; constructor <;> linarith))
      rw [← integral_finsetSum _ (fun b _ ↦ hint b)]
      refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
        (Eventually.of_forall (fun ω ↦ abs_nonneg _))
        (integrable_finsetSum _ (fun b _ ↦ hint b)) (Eventually.of_forall (fun ω ↦ ?_)))
      by_cases hω : ω ∈ X n ⁻¹' A0
      · simp only [indicator_of_mem hω]
        exact abs_prod_sub_prod_le Finset.univ _ _ (fun b ↦ measureReal_nonneg)
          (fun b ↦ measureReal_le_one) (fun b ↦ measureReal_nonneg) (fun b ↦ measureReal_le_one)
      · simp only [indicator_of_notMem hω, abs_zero]
        exact Finset.sum_nonneg (fun b _ ↦ abs_nonneg _)
    have hterms : ∀ b, Tendsto (fun n ↦ ∫ ω, |(L n ω).real (A b) - Q.real (A b)| ∂P n)
        atTop (𝓝 0) := by
      intro b
      apply integral_tendsto_zero P (fun n ω ↦ |(L n ω).real (A b) - Q.real (A b)|)
        (fun n ↦ ((kernel_real_measurable (L n) (hA b)).sub measurable_const).abs)
        (fun n ω ↦ abs_nonneg _)
      · intro n ω
        have h1 := (measureReal_nonneg (μ := L n ω) (s := A b))
        have h2 := (measureReal_le_one (μ := L n ω) (s := A b))
        have h3 := (measureReal_nonneg (μ := Q) (s := A b))
        have h4 := (measureReal_le_one (μ := Q) (s := A b))
        rw [abs_le]; constructor <;> linarith
      · exact fun ε hε ↦ hsec (A b) (hA b) (hf b) ε hε
    have hsum : Tendsto (fun n ↦ ∑ b, ∫ ω, |(L n ω).real (A b) - Q.real (A b)| ∂P n)
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (Finset.univ : Finset (Fin B)) (fun b _ ↦ hterms b)
    exact squeeze_zero_norm (fun n ↦ by rw [Real.norm_eq_abs]; exact hdom n) hsum
  have hprob := hprim A0 hA0 hf0
  have hlim := herr0.add (hprob.const_mul c)
  simp only [zero_add] at hlim
  simp only [hsplit]
  rw [mul_comm]
  exact hlim

/-- The limit law of the `N` statistic vectors: `N` independent copies of `T ∼ Q`. -/
noncomputable def productLaw (Q : Measure (J → ℝ)) (B : ℕ) :
    Measure ((J → ℝ) × (Fin B → J → ℝ)) :=
  Q.prod (Measure.pi (fun _ : Fin B ↦ Q))

instance productLaw_prob (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q] (B : ℕ) :
    IsProbabilityMeasure (productLaw Q B) := by
  unfold productLaw; infer_instance

theorem productLaw_rect (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q] (B : ℕ)
    (A0 : Set (J → ℝ)) (A : Fin B → Set (J → ℝ)) :
    (productLaw Q B).real (A0 ×ˢ univ.pi A) = Q.real A0 * ∏ b, Q.real (A b) := by
  rw [productLaw, Measure.real, Measure.prod_prod, Measure.pi_pi, ENNReal.toReal_mul,
    ENNReal.toReal_prod]
  rfl

/-- The products of continuity sets used to determine weak convergence. -/
def rectangles (Q : Measure (J → ℝ)) (B : ℕ) : Set (Set ((J → ℝ) × (Fin B → J → ℝ))) :=
  {s | ∃ (A0 : Set (J → ℝ)) (A : Fin B → Set (J → ℝ)), s = A0 ×ˢ univ.pi A ∧
    MeasurableSet A0 ∧ (∀ b, MeasurableSet (A b)) ∧ Q (frontier A0) = 0 ∧
      ∀ b, Q (frontier (A b)) = 0}

omit [Fintype J] in
theorem rectangles_isPiSystem (Q : Measure (J → ℝ)) (B : ℕ) : IsPiSystem (rectangles Q B) := by
  rintro s ⟨A0, A, rfl, hA0, hA, hf0, hf⟩ t ⟨C0, C, rfl, hC0, hC, hg0, hg⟩ _
  refine ⟨A0 ∩ C0, fun b ↦ A b ∩ C b, ?_, hA0.inter hC0, fun b ↦ (hA b).inter (hC b),
    null_frontier_inter hf0 hg0, fun b ↦ null_frontier_inter (hf b) (hg b)⟩
  rw [prod_inter_prod, pi_inter_distrib]

omit [Fintype J] in
theorem rectangles_measurable (Q : Measure (J → ℝ)) (B : ℕ) :
    ∀ s ∈ rectangles Q B, MeasurableSet s := by
  rintro s ⟨A0, A, rfl, hA0, hA, -, -⟩
  exact hA0.prod (MeasurableSet.univ_pi hA)

theorem rectangles_nhds (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q] (B : ℕ) :
    ∀ u : Set ((J → ℝ) × (Fin B → J → ℝ)), IsOpen u → ∀ x ∈ u,
      ∃ s ∈ rectangles Q B, s ∈ 𝓝 x ∧ s ⊆ u := by
  intro u hu x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hu x hx
  obtain ⟨r0, hr0, hn0⟩ := exists_null_frontier_thickening Q {x.1} hε
  have hex : ∀ b : Fin B, ∃ r ∈ Ioo 0 ε, Q (frontier (Metric.thickening r {x.2 b})) = 0 :=
    fun b ↦ exists_null_frontier_thickening Q {x.2 b} hε
  choose r hr hn using hex
  refine ⟨Metric.ball x.1 r0 ×ˢ univ.pi (fun b ↦ Metric.ball (x.2 b) (r b)),
    ⟨Metric.ball x.1 r0, fun b ↦ Metric.ball (x.2 b) (r b), rfl, measurableSet_ball,
      fun b ↦ measurableSet_ball, by simpa [Metric.thickening_singleton] using hn0,
      fun b ↦ by simpa [Metric.thickening_singleton] using hn b⟩, ?_, ?_⟩
  · apply IsOpen.mem_nhds
    · exact Metric.isOpen_ball.prod (isOpen_set_pi finite_univ (fun b _ ↦ Metric.isOpen_ball))
    · refine ⟨Metric.mem_ball_self hr0.1, ?_⟩
      simp only [Set.mem_pi, mem_univ, forall_const]
      exact fun b ↦ Metric.mem_ball_self (hr b).1
  · intro y hy
    apply hball
    obtain ⟨hy1, hy2⟩ := hy
    simp only [Set.mem_pi, mem_univ, forall_const, Metric.mem_ball] at hy2
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨(Metric.mem_ball.mp hy1).trans hr0.2, ?_⟩
    rw [dist_pi_lt_iff hε]
    exact fun b ↦ (hy2 b).trans (hr b).2

/-- **Joint weak convergence.**  The joint law of the primary and the `B`
conditionally independent secondary statistic vectors converges weakly to the
law of `B + 1` independent copies of `T ∼ Q`. -/
theorem joint_tendsto (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → J → ℝ) (hX : ∀ n, Measurable (X n))
    (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q]
    (hprim : ContinuitySetConverges P X Q) (hsec : ConditionalContinuity P (fun n ω ↦ L n ω) Q)
    (B : ℕ) :
    Tendsto (fun n ↦ jointProb P X L B n) atTop (𝓝 (limitProb (productLaw Q B))) := by
  apply (rectangles_isPiSystem Q B).tendsto_probabilityMeasure_of_tendsto_of_mem
    (rectangles_measurable Q B) (rectangles_nhds Q B)
  rintro s ⟨A0, A, rfl, hA0, hA, hf0, hf⟩
  have h := rect_tendsto P X hX L Q hprim hsec B hA0 hA hf0 hf
  rw [← productLaw_rect Q B A0 A] at h
  have h' := (continuous_real_toNNReal.tendsto _).comp h
  simp only [Function.comp_def] at h'
  convert h' using 1
  · funext n
    exact (ProbabilityMeasure.toNNReal_measureReal_eq_coeFn _ _).symm
  · congr 1
    exact (ProbabilityMeasure.toNNReal_measureReal_eq_coeFn _ _).symm

end Convergence

section Ties

variable {J : Type*} [Fintype J]

omit [Fintype J] in
theorem array_continuous (B : ℕ) :
    Continuous (fun z : (J → ℝ) × (Fin B → J → ℝ) ↦ array B z.1 z.2) := by
  apply continuous_pi
  intro a
  refine Fin.cases ?_ (fun b ↦ ?_) a
  · have he : (fun z : (J → ℝ) × (Fin B → J → ℝ) ↦ array B z.1 z.2 0) = fun z ↦ z.1 := by
      funext z; simp [array]
    rw [he]; exact continuous_fst
  · have he : (fun z : (J → ℝ) × (Fin B → J → ℝ) ↦ array B z.1 z.2 b.succ) = fun z ↦ z.2 b := by
      funext z; simp [array]
    rw [he]; exact (continuous_apply b).comp continuous_snd

omit [Fintype J] in
theorem array_entry_continuous (B : ℕ) (a : Fin (B+1)) (j : J) :
    Continuous (fun z : (J → ℝ) × (Fin B → J → ℝ) ↦ array B z.1 z.2 a j) :=
  (continuous_apply j).comp ((continuous_apply a).comp (array_continuous B))

/-- Statistic arrays with a tie inside some column. -/
def tieSet (B : ℕ) : Set ((J → ℝ) × (Fin B → J → ℝ)) :=
  {z | ∃ j a b, a ≠ b ∧ array B z.1 z.2 a j = array B z.1 z.2 b j}

/-- Off the tie set every within-column comparison is locally constant. -/
theorem comparisons_eventually (B : ℕ) (z : (J → ℝ) × (Fin B → J → ℝ)) (hz : z ∉ tieSet B) :
    ∀ᶠ y in 𝓝 z, ∀ a b j, (array B y.1 y.2 a j ≤ array B y.1 y.2 b j ↔
      array B z.1 z.2 a j ≤ array B z.1 z.2 b j) := by
  apply eventually_all.2
  intro a
  apply eventually_all.2
  intro b
  apply eventually_all.2
  intro j
  by_cases hab : a = b
  · subst hab
    exact Eventually.of_forall (fun y ↦ by simp)
  have hne : array B z.1 z.2 a j ≠ array B z.1 z.2 b j := fun h ↦ hz ⟨j, a, b, hab, h⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hopen := isOpen_lt (array_entry_continuous B a j) (array_entry_continuous B b j)
    filter_upwards [hopen.mem_nhds hlt] with y hy
    exact ⟨fun _ ↦ hlt.le, fun _ ↦ hy.le⟩
  · have hopen := isOpen_lt (array_entry_continuous B b j) (array_entry_continuous B a j)
    filter_upwards [hopen.mem_nhds hgt] with y hy
    exact ⟨fun h ↦ absurd h (not_le.mpr hy), fun h ↦ absurd h (not_le.mpr hgt)⟩

/-- **The frontier of the rejection region lies in the tie set.**  The final
rank depends on the array only through the within-column comparisons. -/
theorem frontier_rejection_subset [Nonempty J] (B k : ℕ) :
    frontier (ScaleRankLaw.rejection (J := J) B k) ⊆ tieSet B := by
  intro z hz
  by_contra hnot
  have hev := comparisons_eventually B z hnot
  have hmem : ∀ᶠ y in 𝓝 z, (y ∈ ScaleRankLaw.rejection (J := J) B k ↔
      z ∈ ScaleRankLaw.rejection (J := J) B k) := by
    filter_upwards [hev] with y hy
    have hs : scaleScore (array B y.1 y.2) = scaleScore (array B z.1 z.2) :=
      score_eq_of_comparisons _ _ hy
    simp only [ScaleRankLaw.rejection, mem_ofPred_eq, hs]
  rw [frontier, Set.mem_sdiff] at hz
  by_cases hzS : z ∈ ScaleRankLaw.rejection (J := J) B k
  · apply hz.2
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hmem] with y hy
    exact hy.2 hzS
  · have hc := hz.1
    rw [mem_closure_iff_nhds] at hc
    have hcomp : (ScaleRankLaw.rejection (J := J) B k)ᶜ ∈ 𝓝 z := by
      filter_upwards [hmem] with y hy
      exact fun h ↦ hzS (hy.1 h)
    obtain ⟨y, hy1, hy2⟩ := hc _ hcomp
    exact hy1 hy2

theorem tieSet_measurable (B : ℕ) : MeasurableSet (tieSet (J := J) B) := by
  have he : tieSet (J := J) B = ⋃ j : J, ⋃ a : Fin (B+1), ⋃ b : Fin (B+1),
      ({z | a ≠ b} ∩ {z : (J → ℝ) × (Fin B → J → ℝ) |
        array B z.1 z.2 a j = array B z.1 z.2 b j}) := by
    ext z
    simp [tieSet]
  rw [he]
  refine MeasurableSet.iUnion (fun j ↦ MeasurableSet.iUnion (fun a ↦ MeasurableSet.iUnion
    (fun b ↦ ?_)))
  apply MeasurableSet.inter (MeasurableSet.const _)
  exact measurableSet_eq_fun (array_entry_continuous B a j).measurable
    (array_entry_continuous B b j).measurable

/-- A continuous distribution function has no atoms. -/
theorem nullSingleton_of_cdf_continuous (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hc : Continuous (PValues.cdfReal ρ)) : NullSingletonClass ρ := by
  constructor
  intro x
  have h1 := PValues.cdfReal_Iio ρ hc x
  have hsplit : Iic x = Iio x ∪ {x} := by
    ext y; simp [le_iff_lt_or_eq]
  have hreal : ρ.real (Iic x) = ρ.real (Iio x) + ρ.real {x} := by
    rw [hsplit, measureReal_union (by simp) (measurableSet_singleton x)]
  have h0 : ρ.real {x} = 0 := by
    unfold PValues.cdfReal at h1
    linarith
  rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h0
  exact h0.resolve_right (measure_ne_top _ _)

/-- **No within-column ties for independent copies.**  If every marginal of
`Q` is atomless, the tie set is null for `N` independent copies of `T ∼ Q`,
whatever the dependence across scales. -/
theorem tieSet_null (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q]
    (hatom : ∀ j, NullSingletonClass (Q.map (fun x ↦ x j))) (B : ℕ) :
    productLaw Q B (tieSet B) = 0 := by
  have hs := (measurePreserving_piFinSuccAbove (fun _ : Fin (B+1) ↦ Q) 0)
  have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (B+1) ↦ J → ℝ) 0) ⁻¹' (tieSet B) =
      {z : Fin (B+1) → J → ℝ | ∃ j a b, a ≠ b ∧ z a j = z b j} := by
    ext z
    have harr : array B (z 0) (fun b ↦ z b.succ) = z := by
      funext a
      refine Fin.cases ?_ (fun b ↦ ?_) a <;> rfl
    simp only [tieSet, mem_preimage, mem_ofPred_eq, MeasurableEquiv.piFinSuccAbove_apply,
      Fin.insertNthEquiv_symm_apply, Fin.removeNth_zero]
    change (∃ j a b, a ≠ b ∧ array B (z 0) (fun b ↦ z b.succ) a j =
      array B (z 0) (fun b ↦ z b.succ) b j) ↔ _
    rw [harr]
  have hnull : (Measure.pi (fun _ : Fin (B+1) ↦ Q))
      {z : Fin (B+1) → J → ℝ | ∃ j a b, a ≠ b ∧ z a j = z b j} = 0 := by
    have hinj : ∀ᵐ z ∂Measure.pi (fun _ : Fin (B+1) ↦ Q),
        ∀ j, Function.Injective (fun b ↦ z b j) := by
      apply ae_all_iff.mpr
      intro j
      have := hatom j
      exact iid_statistic_injective Q (fun x : J → ℝ ↦ x j) (measurable_pi_apply j)
    apply measure_mono_null _ (ae_iff.mp hinj)
    intro z hz
    obtain ⟨j, a, b, hab, he⟩ := hz
    simp only [mem_ofPred_eq, not_forall]
    exact ⟨j, fun h ↦ hab (h he)⟩
  rw [productLaw, ← hs.measure_preimage (tieSet_measurable B).nullMeasurableSet, hpre]
  exact hnull

end Ties

section FixedReference

variable {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J] [Nonempty J]

/-- **Fixed-`B` limit of the rejection probability.**  For every fixed number
`B` of secondary vectors and integer cutoff `k`, the probability that the
symmetric minimum-`p` rank of the primary vector is at most `k` converges to the
same probability for `B + 1` independent copies of `T ∼ Q`. -/
theorem fixed_rejection_tendsto (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → J → ℝ) (hX : ∀ n, Measurable (X n))
    (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q]
    (hprim : ContinuitySetConverges P X Q) (hsec : ConditionalContinuity P (fun n ω ↦ L n ω) Q)
    (hatom : ∀ j, NullSingletonClass (Q.map (fun x ↦ x j))) (B k : ℕ) :
    Tendsto (fun n ↦ (experiment P L B n).real
        {z | (X n z.1, z.2) ∈ ScaleRankLaw.rejection B k}) atTop
      (𝓝 ((productLaw Q B).real (ScaleRankLaw.rejection B k))) := by
  have hj := joint_tendsto P X hX L Q hprim hsec B
  have hfr : (productLaw Q B) (frontier (ScaleRankLaw.rejection (J := J) B k)) = 0 :=
    measure_mono_null (frontier_rejection_subset B k) (tieSet_null Q hatom B)
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hj
    (E := ScaleRankLaw.rejection B k) hfr
  have h' := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  simp only [Function.comp_def] at h'
  have he : ∀ n, (experiment P L B n).real {z | (X n z.1, z.2) ∈ ScaleRankLaw.rejection B k} =
      ((jointLaw P X L B n) (ScaleRankLaw.rejection B k)).toReal := by
    intro n
    rw [← Measure.real, jointLaw_real P X hX L B n (ScaleRankLaw.rejection_measurable B k)]
  simp only [he]
  exact h'

/-- The limit of the fixed-`B` rejection probability lies in the exact
exchangeable rank interval, including ties caused by minimisation. -/
theorem product_bounds (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q]
    (hatom : ∀ j, NullSingletonClass (Q.map (fun x ↦ x j))) (B k : ℕ) (hk : k ≤ B+1) :
    (k : ℝ) + 1 ≤ (B+1 : ℕ) * (productLaw Q B).real (ScaleRankLaw.rejection B k) +
        Fintype.card J ∧
      (B+1 : ℕ) * (productLaw Q B).real (ScaleRankLaw.rejection B k) ≤ k := by
  have h := ScaleRankReference.product_reference_bounds Q (fun x : J → ℝ ↦ x) measurable_id
    hatom B k hk
  simpa [productLaw, ScaleRankLaw.rejection] using h

end FixedReference

end WeakRankJoint
end ResidualProcesses
