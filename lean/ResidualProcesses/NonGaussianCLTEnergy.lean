import Mathlib
import ResidualProcesses.StochasticBounds

/-! Weak law for quadratic forms in independent non-Gaussian errors.

For i.i.d. coordinates with mean zero, variance `σ2` and finite fourth moment,
and symmetric idempotent matrices `R n` whose traces diverge,
`eᵀ R e / tr R → σ2` in probability. The proof is a Chebyshev bound: the
centred form has second moment at most `4 (μ₄ + σ2²) ∑ R_ij² = 4 (μ₄ + σ2²) tr R`;
the mixed fourth moments vanish by independence and the mean-zero property. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ResidualProcesses
namespace NonGaussianCLT

section Chebyshev

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Stage A (single measure): Chebyshev bound for a normalised quadratic form. -/
theorem energy_chebyshev (P : Measure Ω) [IsProbabilityMeasure P] (Q : Ω → ℝ)
    (σ2 r C ε : ℝ) (hr : 0 < r) (hε : 0 < ε)
    (hint : Integrable (fun ω ↦ (Q ω - σ2 * r) ^ 2) P)
    (hbound : ∫ ω, (Q ω - σ2 * r) ^ 2 ∂P ≤ C * r) :
    P {ω | ε < |Q ω / r - σ2|} ≤ ENNReal.ofReal (C / (ε ^ 2 * r)) := by
  have hsub : {ω | ε < |Q ω / r - σ2|} ⊆ {ω | (ε * r) ^ 2 ≤ (Q ω - σ2 * r) ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h1 : Q ω / r - σ2 = (Q ω - σ2 * r) / r := by field_simp
    rw [h1, abs_div, abs_of_pos hr, lt_div_iff₀ hr] at hω
    have h2 : 0 ≤ ε * r := by positivity
    rw [← sq_abs (Q ω - σ2 * r)]
    exact pow_le_pow_left₀ h2 hω.le 2
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun ω ↦ sq_nonneg (Q ω - σ2 * r))) hint ((ε * r) ^ 2)
  have hreal : P.real {ω | (ε * r) ^ 2 ≤ (Q ω - σ2 * r) ^ 2} ≤ C / (ε ^ 2 * r) := by
    rw [le_div_iff₀ (by positivity)]
    have h3 : P.real {ω | (ε * r) ^ 2 ≤ (Q ω - σ2 * r) ^ 2} * (ε ^ 2 * r) * r ≤ C * r := by
      calc _ = (ε * r) ^ 2 * P.real {ω | (ε * r) ^ 2 ≤ (Q ω - σ2 * r) ^ 2} := by ring
        _ ≤ C * r := hmk.trans hbound
    exact le_of_mul_le_mul_right h3 hr
  calc P {ω | ε < |Q ω / r - σ2|} ≤ P {ω | (ε * r) ^ 2 ≤ (Q ω - σ2 * r) ^ 2} :=
        measure_mono hsub
    _ = ENNReal.ofReal (P.real {ω | (ε * r) ^ 2 ≤ (Q ω - σ2 * r) ^ 2}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (C / (ε ^ 2 * r)) := ENNReal.ofReal_le_ofReal hreal

/-- Stage A (sequence): a variance bound `C * r n` with `r n → ∞` gives
convergence in probability of `Q n / r n` to `σ2`. -/
theorem energy_chebyshev_seq (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Q : ℕ → Ω → ℝ) (r : ℕ → ℝ) (σ2 C : ℝ)
    (hr : Tendsto r atTop atTop)
    (hint : ∀ n, Integrable (fun ω ↦ (Q n ω - σ2 * r n) ^ 2) (P n))
    (hbound : ∀ n, ∫ ω, (Q n ω - σ2 * r n) ^ 2 ∂(P n) ≤ C * r n) :
    ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ε < |Q n ω / r n - σ2|}) atTop (𝓝 0) := by
  intro ε hε
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal (C / (ε ^ 2 * r n))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ C / (ε ^ 2 * r n)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by positivity) hr)
    simpa using (ENNReal.tendsto_ofReal h1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · exact Eventually.of_forall (fun n ↦ zero_le)
  · filter_upwards [hr.eventually_gt_atTop 0] with n hn
    exact energy_chebyshev (P n) (Q n) σ2 (r n) C ε hn hε (hint n) (hbound n)

end Chebyshev

/-- Stage B: for a symmetric idempotent matrix the squared Frobenius norm is the trace. -/
theorem energy_sum_sq_eq_trace {ι : Type*} [Fintype ι] (R : Matrix ι ι ℝ)
    (hS : R.transpose = R) (hI : R * R = R) :
    ∑ i, ∑ j, (R i j) ^ 2 = R.trace := by
  conv_rhs => rw [← hI]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have h : R j i = R i j := by
    have := congrFun (congrFun hS i) j
    simpa [Matrix.transpose_apply] using this
  rw [h, sq]

section Moments

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {X : ι → Ω → ℝ}

/-- A function of one coordinate is uncorrelated with any function that ignores it. -/
theorem energy_single_factor (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (m : ι) (f : ℝ → ℝ) (hf : Measurable f) (G : (ι → ℝ) → ℝ) (hG : Measurable G)
    (hGm : ∀ x t, G (Function.update x m t) = G x) :
    ∫ ω, f (X m ω) * G (fun k ↦ X k ω) ∂P =
      (∫ ω, f (X m ω) ∂P) * ∫ ω, G (fun k ↦ X k ω) ∂P := by
  have hdisj : Disjoint ({m} : Finset ι) (Finset.univ.erase m) := by
    simp
  have hI := hind.indepFun_finset {m} (Finset.univ.erase m) hdisj hX
  let φ : (({m} : Finset ι) → ℝ) → ℝ := fun y ↦ f (y ⟨m, Finset.mem_singleton_self m⟩)
  let ψ : (↥(Finset.univ.erase m) → ℝ) → ℝ :=
    fun z ↦ G (fun k ↦ if h : k ∈ Finset.univ.erase m then z ⟨k, h⟩ else 0)
  have hφ : Measurable φ := hf.comp (measurable_pi_apply _)
  have hψ : Measurable ψ := by
    apply hG.comp
    apply measurable_pi_iff.mpr
    intro k
    by_cases h : k ∈ Finset.univ.erase m
    · simp only [h, ↓reduceDIte]
      exact measurable_pi_apply _
    · simp only [h, ↓reduceDIte]
      exact measurable_const
  have h2 := hI.comp hφ hψ
  have key : ∀ ω, ψ (fun i : ↥(Finset.univ.erase m) ↦ X i ω) =
      G (fun k ↦ X k ω) := by
    intro ω
    simp only [ψ]
    have : (fun k ↦ if h : k ∈ Finset.univ.erase m then X k ω else 0) =
        Function.update (fun k ↦ X k ω) m 0 := by
      funext k
      by_cases hk : k = m
      · subst hk
        simp
      · simp [hk, Function.update_of_ne hk]
    rw [this, hGm]
  have e1 : (φ ∘ fun a (i : ({m} : Finset ι)) ↦ X i a) = fun ω ↦ f (X m ω) := rfl
  have e2 : (ψ ∘ fun a (i : ↥(Finset.univ.erase m)) ↦ X i a) =
      fun ω ↦ G (fun k ↦ X k ω) := funext key
  rw [e1, e2] at h2
  exact h2.integral_fun_mul_eq_mul_integral (hf.comp (hX m)).aestronglyMeasurable
    (hG.comp (measurable_pi_iff.mpr (fun k ↦ hX k))).aestronglyMeasurable

/-- Centred products of coordinates. -/
noncomputable def energyCentredProduct (σ2 : ℝ) (X : ι → Ω → ℝ) (i j : ι) (ω : Ω) : ℝ :=
  X i ω * X j ω - if i = j then σ2 else 0

omit [DecidableEq ι] in
theorem energy_sq_integrable (hX : ∀ i, Measurable (X i))
    (h4 : ∀ i, Integrable (fun ω ↦ X i ω ^ 4) P) (i : ι) :
    Integrable (fun ω ↦ X i ω ^ 2) P := by
  refine Integrable.mono' ((h4 i).add (integrable_const 1))
    ((hX i).pow_const 2).aestronglyMeasurable ?_
  refine Eventually.of_forall (fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (X i ω ^ 2 - 1), sq_nonneg (X i ω)]

omit [IsProbabilityMeasure P] in
theorem energy_cprod_pointwise (σ2 : ℝ) (i j : ι) (ω : Ω) :
    energyCentredProduct σ2 X i j ω * energyCentredProduct σ2 X i j ω ≤
      X i ω ^ 4 + X j ω ^ 4 + 2 * σ2 ^ 2 := by
  unfold energyCentredProduct
  have hc : (if i = j then σ2 else 0) ^ 2 ≤ σ2 ^ 2 := by
    split_ifs
    · exact le_rfl
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact sq_nonneg _
  generalize (if i = j then σ2 else 0) = c at hc ⊢
  nlinarith [sq_nonneg (X i ω * X j ω + c), sq_nonneg (X i ω ^ 2 - X j ω ^ 2)]

theorem energy_cprod_memLp (σ2 : ℝ) (hX : ∀ i, Measurable (X i))
    (h4 : ∀ i, Integrable (fun ω ↦ X i ω ^ 4) P) (i j : ι) :
    MemLp (energyCentredProduct σ2 X i j) 2 P := by
  have hm : Measurable (energyCentredProduct σ2 X i j) := by
    unfold energyCentredProduct
    exact ((hX i).mul (hX j)).sub measurable_const
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
  refine Integrable.mono' (((h4 i).add (h4 j)).add (integrable_const (2 * σ2 ^ 2)))
    (hm.pow_const 2).aestronglyMeasurable ?_
  refine Eventually.of_forall (fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (sq_nonneg _), sq]
  exact energy_cprod_pointwise σ2 i j ω

/-- The vanishing of mixed centred-product moments. -/
theorem energy_cross_vanish (σ2 : ℝ) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (h4 : ∀ i, Integrable (fun ω ↦ X i ω ^ 4) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hvar : ∀ i, ∫ ω, X i ω ^ 2 ∂P = σ2)
    (i j k l : ι) (h1 : ¬ (k = i ∧ l = j)) (h2 : ¬ (k = j ∧ l = i)) :
    ∫ ω, energyCentredProduct σ2 X i j ω * energyCentredProduct σ2 X k l ω ∂P = 0 := by
  have hid : ∀ m (G : (ι → ℝ) → ℝ), Measurable G →
      (∀ x t, G (Function.update x m t) = G x) →
      ∫ ω, X m ω * G (fun k ↦ X k ω) ∂P = 0 := by
    intro m G hG hGm
    have := energy_single_factor hX hind m id measurable_id G hG hGm
    simpa [hmean m] using this
  have hsq : ∀ m (G : (ι → ℝ) → ℝ), Measurable G →
      (∀ x t, G (Function.update x m t) = G x) →
      ∫ ω, (X m ω ^ 2 - σ2) * G (fun k ↦ X k ω) ∂P = 0 := by
    intro m G hG hGm
    have := energy_single_factor hX hind m (fun x ↦ x ^ 2 - σ2) (by fun_prop) G hG hGm
    rw [this, integral_sub (energy_sq_integrable hX h4 m) (integrable_const _), hvar m]
    simp
  unfold energyCentredProduct
  by_cases hij : i = j
  · subst hij
    by_cases hkl : k = l
    · subst hkl
      have hik : k ≠ i := fun h ↦ h1 ⟨h, h⟩
      have := hsq i (fun x ↦ x k ^ 2 - σ2) (by fun_prop)
        (by intro x t; simp [Function.update_apply, hik])
      beta_reduce at this
      refine Eq.trans ?_ this
      congr 1
      funext ω
      simp only [eq_self, ↓reduceIte]
      ring
    · by_cases hki : k = i
      · have hli : l ≠ i := fun h ↦ hkl (hki.trans h.symm)
        have := hid l (fun x ↦ (x i ^ 2 - σ2) * x k) (by fun_prop)
          (by intro x t; simp [Function.update_apply, hli.symm, hki, hli])
        beta_reduce at this
        refine Eq.trans ?_ this
        congr 1
        funext ω
        simp only [eq_self, hkl, ↓reduceIte]
        ring
      · have := hid k (fun x ↦ (x i ^ 2 - σ2) * x l) (by fun_prop)
          (by intro x t; simp [Function.update_apply, Ne.symm hki, Ne.symm hkl])
        beta_reduce at this
        refine Eq.trans ?_ this
        congr 1
        funext ω
        simp only [eq_self, hkl, ↓reduceIte]
        ring
  · by_cases hkl : k = l
    · subst hkl
      by_cases hki : k = i
      · have hji : j ≠ k := fun h ↦ hij (hki.symm.trans h.symm)
        have := hid j (fun x ↦ x i * (x k ^ 2 - σ2)) (by fun_prop)
          (by intro x t; simp [Function.update_apply, hji.symm, hki, hij, Ne.symm hij])
        beta_reduce at this
        refine Eq.trans ?_ this
        congr 1
        funext ω
        simp only [eq_self, hij, ↓reduceIte]
        ring
      · have := hid i (fun x ↦ x j * (x k ^ 2 - σ2)) (by fun_prop)
          (by intro x t; simp [Function.update_apply, hki, Ne.symm hij])
        beta_reduce at this
        refine Eq.trans ?_ this
        congr 1
        funext ω
        simp only [eq_self, hij, ↓reduceIte]
        ring
    · by_cases hik : i = k
      · have hlj : l ≠ j := fun h ↦ h1 ⟨hik.symm, h⟩
        have := hid j (fun x ↦ x i * x k * x l) (by fun_prop)
          (by intro x t; simp [Function.update_apply, hij, hlj, hik ▸ hij])
        beta_reduce at this
        refine Eq.trans ?_ this
        congr 1
        funext ω
        simp only [hij, hkl, ↓reduceIte]
        ring
      · by_cases hil : i = l
        · have hkj : k ≠ j := fun h ↦ h2 ⟨h, hil.symm⟩
          have := hid j (fun x ↦ x i * x k * x l) (by fun_prop)
            (by intro x t; simp [Function.update_apply, hij, hkj, hil ▸ hij])
          beta_reduce at this
          refine Eq.trans ?_ this
          congr 1
          funext ω
          simp only [hij, hkl, ↓reduceIte]
          ring
        · have := hid i (fun x ↦ x j * x k * x l) (by fun_prop)
            (by intro x t; simp [Function.update_apply, Ne.symm hij, Ne.symm hik, Ne.symm hil])
          beta_reduce at this
          refine Eq.trans ?_ this
          congr 1
          funext ω
          simp only [hij, hkl, ↓reduceIte]
          ring

theorem energy_quad_decomp (σ2 : ℝ) (A : Matrix ι ι ℝ) (ω : Ω) :
    ∑ i, ∑ j, X i ω * A i j * X j ω - σ2 * A.trace =
      ∑ p : ι × ι, A p.1 p.2 * energyCentredProduct σ2 X p.1 p.2 ω := by
  rw [Fintype.sum_prod_type]
  simp only [energyCentredProduct, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.trace, Matrix.diag, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

theorem energy_quad_sq_integrable (σ2 : ℝ) (hX : ∀ i, Measurable (X i))
    (h4 : ∀ i, Integrable (fun ω ↦ X i ω ^ 4) P) (A : Matrix ι ι ℝ) :
    Integrable (fun ω ↦ (∑ i, ∑ j, X i ω * A i j * X j ω - σ2 * A.trace) ^ 2) P := by
  have hm : MemLp (fun ω ↦ ∑ p : ι × ι, A p.1 p.2 * energyCentredProduct σ2 X p.1 p.2 ω) 2 P :=
    memLp_finsetSum _ (fun p _ ↦ (energy_cprod_memLp σ2 hX h4 p.1 p.2).const_mul (A p.1 p.2))
  have := hm.integrable_sq
  simpa only [energy_quad_decomp] using this

/-- Stage C: second-moment bound for a centred quadratic form in independent
coordinates with finite fourth moment (symmetric matrix). -/
theorem energy_quad_variance_bound (σ2 m4 : ℝ) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P)
    (h4 : ∀ i, Integrable (fun ω ↦ X i ω ^ 4) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hvar : ∀ i, ∫ ω, X i ω ^ 2 ∂P = σ2)
    (hm4 : ∀ i, ∫ ω, X i ω ^ 4 ∂P ≤ m4)
    (A : Matrix ι ι ℝ) (hA : A.transpose = A) :
    ∫ ω, (∑ i, ∑ j, X i ω * A i j * X j ω - σ2 * A.trace) ^ 2 ∂P ≤
      4 * (m4 + σ2 ^ 2) * ∑ i, ∑ j, (A i j) ^ 2 := by
  have hZ2 : ∀ i j, MemLp (energyCentredProduct σ2 X i j) 2 P :=
    fun i j ↦ energy_cprod_memLp σ2 hX h4 i j
  have hint : ∀ p q : ι × ι, Integrable (fun ω ↦ energyCentredProduct σ2 X p.1 p.2 ω *
      energyCentredProduct σ2 X q.1 q.2 ω) P :=
    fun p q ↦ (hZ2 p.1 p.2).integrable_mul (hZ2 q.1 q.2)
  have hpt : ∀ ω, (∑ i, ∑ j, X i ω * A i j * X j ω - σ2 * A.trace) ^ 2 =
      ∑ p : ι × ι, ∑ q : ι × ι, A p.1 p.2 * A q.1 q.2 *
        (energyCentredProduct σ2 X p.1 p.2 ω * energyCentredProduct σ2 X q.1 q.2 ω) := by
    intro ω
    rw [energy_quad_decomp, sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  have hexp : ∫ ω, (∑ i, ∑ j, X i ω * A i j * X j ω - σ2 * A.trace) ^ 2 ∂P =
      ∑ p : ι × ι, ∑ q : ι × ι, A p.1 p.2 * A q.1 q.2 *
        ∫ ω, energyCentredProduct σ2 X p.1 p.2 ω * energyCentredProduct σ2 X q.1 q.2 ω ∂P := by
    rw [integral_congr_ae (Eventually.of_forall hpt)]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro p _
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro q _
        rw [integral_const_mul]
      · intro q _
        exact (hint p q).const_mul _
    · intro p _
      exact integrable_finsetSum _ (fun q _ ↦ (hint p q).const_mul _)
  rw [hexp]
  have hsym : ∀ i j, A j i = A i j := fun i j ↦ by
    have := congrFun (congrFun hA i) j
    simpa [Matrix.transpose_apply] using this
  have hZsym : ∀ i j, energyCentredProduct σ2 X j i = energyCentredProduct σ2 X i j := by
    intro i j
    funext ω
    unfold energyCentredProduct
    by_cases h : i = j
    · subst h
      rfl
    · simp only [h, Ne.symm h, ↓reduceIte]
      ring
  have hv : ∀ i j, ∫ ω, energyCentredProduct σ2 X i j ω * energyCentredProduct σ2 X i j ω ∂P ≤
      2 * m4 + 2 * σ2 ^ 2 := by
    intro i j
    have hI1 : Integrable (fun ω ↦ X i ω ^ 4 + X j ω ^ 4) P := (h4 i).add (h4 j)
    calc _ ≤ ∫ ω, (X i ω ^ 4 + X j ω ^ 4 + 2 * σ2 ^ 2) ∂P :=
          integral_mono (hint (i, j) (i, j)) (hI1.add (integrable_const _))
            (fun ω ↦ energy_cprod_pointwise σ2 i j ω)
      _ = (∫ ω, X i ω ^ 4 ∂P) + (∫ ω, X j ω ^ 4 ∂P) + 2 * σ2 ^ 2 := by
          rw [integral_add hI1 (integrable_const _), integral_add (h4 i) (h4 j)]
          simp
      _ ≤ 2 * m4 + 2 * σ2 ^ 2 := by linarith [hm4 i, hm4 j]
  have hv0 : ∀ i j, 0 ≤ ∫ ω, energyCentredProduct σ2 X i j ω *
      energyCentredProduct σ2 X i j ω ∂P :=
    fun i j ↦ integral_nonneg (fun ω ↦ mul_self_nonneg _)
  have hinner : ∀ p : ι × ι, ∑ q : ι × ι, A p.1 p.2 * A q.1 q.2 *
      ∫ ω, energyCentredProduct σ2 X p.1 p.2 ω * energyCentredProduct σ2 X q.1 q.2 ω ∂P ≤
      2 * (2 * m4 + 2 * σ2 ^ 2) * (A p.1 p.2) ^ 2 := by
    intro p
    have hK0 : 0 ≤ 2 * m4 + 2 * σ2 ^ 2 := (hv0 p.1 p.2).trans (hv p.1 p.2)
    have hterm : ∀ q : ι × ι, A p.1 p.2 * A q.1 q.2 *
        ∫ ω, energyCentredProduct σ2 X p.1 p.2 ω * energyCentredProduct σ2 X q.1 q.2 ω ∂P ≤
        (if q = p then (2 * m4 + 2 * σ2 ^ 2) * (A p.1 p.2) ^ 2 else 0) +
          (if q = p.swap then (2 * m4 + 2 * σ2 ^ 2) * (A p.1 p.2) ^ 2 else 0) := by
      intro q
      by_cases h1 : q = p
      · rw [h1, ite_eq_left (rfl : p = p)]
        have hsec : 0 ≤ (if p = p.swap then (2 * m4 + 2 * σ2 ^ 2) * (A p.1 p.2) ^ 2 else 0) := by
          split_ifs <;> positivity
        have := mul_le_mul_of_nonneg_left (hv p.1 p.2) (sq_nonneg (A p.1 p.2))
        nlinarith
      · by_cases h2 : q = p.swap
        · have h1' : p.swap ≠ p := fun h ↦ h1 (h2.trans h)
          rw [h2, ite_eq_right h1', ite_eq_left (rfl : p.swap = p.swap), zero_add]
          simp only [Prod.fst_swap, Prod.snd_swap]
          rw [hsym p.1 p.2, hZsym p.1 p.2]
          have := mul_le_mul_of_nonneg_left (hv p.1 p.2) (sq_nonneg (A p.1 p.2))
          nlinarith
        · rw [energy_cross_vanish σ2 hX hind h4 hmean hvar p.1 p.2 q.1 q.2
            (fun h ↦ h1 (Prod.ext h.1 h.2)) (fun h ↦ h2 (Prod.ext h.1 h.2)),
            ite_eq_right h1, ite_eq_right h2]
          simp
    calc _ ≤ ∑ q : ι × ι, ((if q = p then (2 * m4 + 2 * σ2 ^ 2) * (A p.1 p.2) ^ 2 else 0) +
          (if q = p.swap then (2 * m4 + 2 * σ2 ^ 2) * (A p.1 p.2) ^ 2 else 0)) :=
          Finset.sum_le_sum (fun q _ ↦ hterm q)
      _ = 2 * (2 * m4 + 2 * σ2 ^ 2) * (A p.1 p.2) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ↓reduceIte]
          ring
  calc _ ≤ ∑ p : ι × ι, 2 * (2 * m4 + 2 * σ2 ^ 2) * (A p.1 p.2) ^ 2 :=
        Finset.sum_le_sum (fun p _ ↦ hinner p)
    _ = 4 * (m4 + σ2 ^ 2) * ∑ i, ∑ j, (A i j) ^ 2 := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
        dsimp only
        ring

/-- Stage C for an arbitrary (not necessarily symmetric) matrix, by symmetrisation. -/
theorem energy_quad_variance_bound_general (σ2 m4 : ℝ) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X P)
    (h4 : ∀ i, Integrable (fun ω ↦ X i ω ^ 4) P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hvar : ∀ i, ∫ ω, X i ω ^ 2 ∂P = σ2)
    (hm4 : ∀ i, ∫ ω, X i ω ^ 4 ∂P ≤ m4) (A : Matrix ι ι ℝ) :
    ∫ ω, (∑ i, ∑ j, X i ω * A i j * X j ω - σ2 * A.trace) ^ 2 ∂P ≤
      4 * (m4 + σ2 ^ 2) * ∑ i, ∑ j, (A i j) ^ 2 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Matrix.trace]
  obtain ⟨S, hSdef⟩ : ∃ S : Matrix ι ι ℝ, S = Matrix.of (fun i j ↦ (A i j + A j i) / 2) :=
    ⟨_, rfl⟩
  have hS : S.transpose = S := by
    ext i j
    simp only [hSdef, Matrix.transpose_apply, Matrix.of_apply]
    ring
  have hq : ∀ ω, ∑ i, ∑ j, X i ω * S i j * X j ω = ∑ i, ∑ j, X i ω * A i j * X j ω := by
    intro ω
    simp only [hSdef, Matrix.of_apply]
    have h1 : ∑ i, ∑ j, X i ω * A j i * X j ω = ∑ i, ∑ j, X i ω * A i j * X j ω := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    have h2 : ∑ i, ∑ j, X i ω * ((A i j + A j i) / 2) * X j ω =
        (∑ i, ∑ j, X i ω * A i j * X j ω + ∑ i, ∑ j, X i ω * A j i * X j ω) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [h2, h1]
    ring
  have htr : S.trace = A.trace := by
    simp only [Matrix.trace, Matrix.diag, hSdef, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hfro : ∑ i, ∑ j, (S i j) ^ 2 ≤ ∑ i, ∑ j, (A i j) ^ 2 := by
    simp only [hSdef, Matrix.of_apply]
    have h1 : ∑ i, ∑ j, (A j i) ^ 2 = ∑ i, ∑ j, (A i j) ^ 2 := Finset.sum_comm
    calc ∑ i, ∑ j, ((A i j + A j i) / 2) ^ 2 ≤ ∑ i, ∑ j, ((A i j) ^ 2 + (A j i) ^ 2) / 2 := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          nlinarith [sq_nonneg (A i j - A j i)]
      _ = (∑ i, ∑ j, (A i j) ^ 2 + ∑ i, ∑ j, (A j i) ^ 2) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_add_distrib, Finset.sum_div]
      _ = ∑ i, ∑ j, (A i j) ^ 2 := by
          rw [h1]
          ring
  have hmain := energy_quad_variance_bound σ2 m4 hX hind h4 hmean hvar hm4 S hS
  simp only [hq, htr] at hmain
  obtain ⟨i0⟩ := hι
  have hC : 0 ≤ 4 * (m4 + σ2 ^ 2) := by
    have h0 : 0 ≤ ∫ ω, X i0 ω ^ 4 ∂P := integral_nonneg (fun ω ↦ by positivity)
    nlinarith [hm4 i0, sq_nonneg σ2]
  calc _ ≤ 4 * (m4 + σ2 ^ 2) * ∑ i, ∑ j, (S i j) ^ 2 := hmain
    _ ≤ 4 * (m4 + σ2 ^ 2) * ∑ i, ∑ j, (A i j) ^ 2 := mul_le_mul_of_nonneg_left hfro hC

end Moments


/-- Stage D: weak law for quadratic forms in i.i.d. non-Gaussian errors with
finite fourth moment, for symmetric idempotent matrices of diverging trace. -/
theorem energy_quadratic_form_lln {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)] (N : ℕ → ℕ)
    (e : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (hmeas : ∀ n i, Measurable (fun ω ↦ e n ω i))
    (hind : ∀ n, iIndepFun (fun i ω ↦ e n ω i) (P n))
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hlaw : ∀ n i, (P n).map (fun ω ↦ e n ω i) = μ)
    (h4 : MemLp id 4 μ) (hmean : ∫ x, x ∂μ = 0) (σ2 : ℝ) (hvar : ∫ x, x ^ 2 ∂μ = σ2)
    (R : (n : ℕ) → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (hS : ∀ n, (R n).transpose = R n) (hI : ∀ n, R n * R n = R n)
    (htr : Tendsto (fun n ↦ (R n).trace) atTop atTop) :
    ∀ ε > 0, Tendsto (fun n ↦ P n {ω | ε <
      |(∑ i, ∑ j, e n ω i * R n i j * e n ω j) / (R n).trace - σ2|}) atTop (𝓝 0) := by
  have h4' : MemLp id ((4 : ℕ) : ℝ≥0∞) μ := by simpa using h4
  have hμ4 : Integrable (fun x : ℝ ↦ x ^ 4) μ := by
    have := h4'.integrable_norm_pow (by norm_num)
    refine this.congr (Eventually.of_forall (fun x ↦ ?_))
    simp only [id, Real.norm_eq_abs]
    exact Even.pow_abs (by decide) x
  have hmap : ∀ n i (g : ℝ → ℝ), Measurable g →
      ∫ ω, g (e n ω i) ∂(P n) = ∫ x, g x ∂μ := by
    intro n i g hg
    have h := integral_map (μ := P n) (hmeas n i).aemeasurable (f := g) hg.aestronglyMeasurable
    rw [hlaw n i] at h
    exact h.symm
  have h4n : ∀ n i, Integrable (fun ω ↦ (e n ω i) ^ 4) (P n) := by
    intro n i
    have hg : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 4) ((P n).map (fun ω ↦ e n ω i)) :=
      (measurable_id.pow_const 4).aestronglyMeasurable
    have := (integrable_map_measure hg (hmeas n i).aemeasurable).mp (by rw [hlaw n i]; exact hμ4)
    exact this
  have hm1 : ∀ n i, ∫ ω, e n ω i ∂(P n) = 0 := by
    intro n i
    rw [hmap n i (fun x ↦ x) measurable_id, hmean]
  have hm2 : ∀ n i, ∫ ω, (e n ω i) ^ 2 ∂(P n) = σ2 := by
    intro n i
    rw [hmap n i (fun x ↦ x ^ 2) (measurable_id.pow_const 2), hvar]
  have hm4 : ∀ n i, ∫ ω, (e n ω i) ^ 4 ∂(P n) ≤ ∫ x, x ^ 4 ∂μ := by
    intro n i
    rw [hmap n i (fun x ↦ x ^ 4) (measurable_id.pow_const 4)]
  apply energy_chebyshev_seq P (fun n ω ↦ ∑ i, ∑ j, e n ω i * R n i j * e n ω j)
    (fun n ↦ (R n).trace) σ2 (4 * ((∫ x, x ^ 4 ∂μ) + σ2 ^ 2)) htr
  · intro n
    exact energy_quad_sq_integrable (P := P n) (X := fun i ω ↦ e n ω i) σ2 (hmeas n)
      (h4n n) (R n)
  · intro n
    have h := energy_quad_variance_bound (P := P n) (X := fun i ω ↦ e n ω i) σ2
      (∫ x, x ^ 4 ∂μ) (hmeas n) (hind n) (h4n n) (hm1 n) (hm2 n) (hm4 n) (R n) (hS n)
    rw [energy_sum_sq_eq_trace (R n) (hS n) (hI n)] at h
    exact h

/-- Stage D in the project's `StochasticBounds.Small` convention. -/
theorem energy_quadratic_form_small {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)] (N : ℕ → ℕ)
    (e : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (hmeas : ∀ n i, Measurable (fun ω ↦ e n ω i))
    (hind : ∀ n, iIndepFun (fun i ω ↦ e n ω i) (P n))
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hlaw : ∀ n i, (P n).map (fun ω ↦ e n ω i) = μ)
    (h4 : MemLp id 4 μ) (hmean : ∫ x, x ∂μ = 0) (σ2 : ℝ) (hvar : ∫ x, x ^ 2 ∂μ = σ2)
    (R : (n : ℕ) → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (hS : ∀ n, (R n).transpose = R n) (hI : ∀ n, R n * R n = R n)
    (htr : Tendsto (fun n ↦ (R n).trace) atTop atTop) :
    StochasticBounds.Small P
      (fun n ω ↦ (∑ i, ∑ j, e n ω i * R n i j * e n ω j) / (R n).trace - σ2) := by
  intro ε hε
  simpa only [Real.norm_eq_abs] using
    energy_quadratic_form_lln P N e hmeas hind μ hlaw h4 hmean σ2 hvar R hS hI htr ε hε

end NonGaussianCLT
end ResidualProcesses
