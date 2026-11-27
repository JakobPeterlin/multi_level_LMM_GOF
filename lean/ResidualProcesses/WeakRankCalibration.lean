import ResidualProcesses.WeakRankGrowing

/-! **Corollary `cor:data-driven-minp`** (supplement, Section "Calibration for
data-selected smoothing scales"; main-text `cor:scale-main`), parts (b) and (c),
in abstract form.

Setting (one process, one statistic, `m = |J|` finite positive scales).  The
data `ω` of sample size `n` have law `P n`; `X n ω ∈ ℝ^J` is the primary vector
of statistics `T_{n,0}`; given the data, the `B` secondary vectors
`T_{n,1}, …, T_{n,B}` are independent with common conditional law `L n ω` (a
Markov kernel: one secondary outcome per row, shared by all scales).  The
actual experiment is `P n ⊗ₘ rows (L n) B`.  The symmetric minimum-`p` value of
(eq:minp-symmetric) is `ScaleRankLaw.pvalue`:
`p_{b,j} = N⁻¹ #{r : T_{r,j} ≥ T_{b,j}}`, `M_b = min_j p_{b,j}`,
`p̂ = N⁻¹ #{r : M_r ≤ M_0}`, with `N = B + 1` (`scaleScore` is `N · M`).

Hypotheses, exactly those of the corollary's stated limits:
* `hprim`: `T_{n,0}` converges in law to `T ∼ Q` (bounded continuous tests);
* `hsec`: the conditional law of a secondary vector converges to the same
  deterministic `Q`, in probability, in bounded-Lipschitz distance (the paper's
  `BL₁` formulation, as in `PValues.ks_conditional`);
* `hcdf`: every limiting marginal distribution function `Φ_j` is continuous.

Conclusions:
* `minp_fixed`: for fixed `B` and `0 < α < 1`, `P(p̂ ≤ α)` converges, and its
  limit `π` (the same probability for `N` independent copies of `T`) satisfies
  `max{0, k+1−m}/N ≤ π ≤ k/N`, `k = ⌊αN⌋`;  `minp_fixed_limsup_liminf` states the
  paper's limsup/liminf form;
* `minp_exchangeable`: the finite-sample bounds for exchangeable inputs;
* `minp_atomless`, `minp_uniform`: `M = min_j{1 − Φ_j(T_j)}` has an atomless
  law and `H(M)` is uniform;
* `minp_growing`: for every `B_n → ∞`, `P(p̂ ≤ α) → α` for all `0 < α < 1`;
* `minp_rankValid`: the project's unconditional `RankValid` conclusion
  (`ScaleUnconditionalCalibration.RankValid`) follows. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ResidualProcesses
namespace WeakRankCalibration

open WeakRankContinuity WeakRankJoint WeakRankGrowing DataDrivenRanks FiniteRankCalibration
  ScaleRankStability

variable {J : Type*} [Fintype J] [Nonempty J]

/-- The p-value event at level `α ≥ 0` is the rank event with cutoff `⌊α N⌋`. -/
theorem pvalue_le_iff (B : ℕ) {α : ℝ} (hα : 0 ≤ α) (z : (J → ℝ) × (Fin B → J → ℝ)) :
    ScaleRankLaw.pvalue B z ≤ α ↔ z ∈ ScaleRankLaw.rejection B ⌊α * (B+1 : ℕ)⌋₊ := by
  have hN : (0 : ℝ) < (B+1 : ℕ) := by positivity
  simp only [ScaleRankLaw.pvalue, ScaleRankLaw.rejection, mem_ofPred_eq]
  rw [div_le_iff₀ hN, Nat.le_floor_iff (by positivity)]

theorem pvalue_set_eq (B : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    {z : (J → ℝ) × (Fin B → J → ℝ) | ScaleRankLaw.pvalue B z ≤ α} =
      ScaleRankLaw.rejection B ⌊α * (B+1 : ℕ)⌋₊ := by
  ext z
  exact pvalue_le_iff B hα z

theorem floor_le_card (B : ℕ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ⌊α * (B+1 : ℕ)⌋₊ ≤ B+1 := by
  apply Nat.le_of_lt_succ
  apply (Nat.floor_lt (by positivity)).mpr
  push_cast
  nlinarith

section Hypotheses

variable {Ω : Type*} [MeasurableSpace Ω]

omit [Nonempty J] in
/-- The paper's hypotheses imply convergence on continuity sets, for the primary
and the conditional secondary law. -/
theorem hypotheses_continuity (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → J → ℝ) (hX : ∀ n, Measurable (X n))
    (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q]
    (hprim : ∀ f : (J → ℝ) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ ω, f (X n ω) ∂P n) atTop (𝓝 (∫ x, f x ∂Q)))
    (hsec : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω |
      ∃ h : (J → ℝ) →ᵇ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ y, h y ∂(L n ω)) - ∫ y, h y ∂Q|}) atTop (𝓝 0)) :
    ContinuitySetConverges P X Q ∧ ConditionalContinuity P (fun n ω ↦ L n ω) Q :=
  ⟨primary_of_law P X hX Q hprim, conditional_of_bl P (fun n ω ↦ L n ω) Q hsec⟩

end Hypotheses

section Fixed

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Corollary `cor:data-driven-minp`(b), fixed `B`.**  Under the corollary's
limits, the rejection probability of the symmetric minimum-`p` rule converges,
and its limit `π` lies between `max{0, k+1−m}/N` and `k/N` with `k = ⌊αN⌋`.
The limit is the same probability for `N` independent copies of `T ∼ Q`; ties
between the minima are retained in the inclusive rank. -/
theorem minp_fixed (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → J → ℝ) (hX : ∀ n, Measurable (X n))
    (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q]
    (hprim : ∀ f : (J → ℝ) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ ω, f (X n ω) ∂P n) atTop (𝓝 (∫ x, f x ∂Q)))
    (hsec : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω |
      ∃ h : (J → ℝ) →ᵇ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ y, h y ∂(L n ω)) - ∫ y, h y ∂Q|}) atTop (𝓝 0))
    (hcdf : ∀ j, Continuous (PValues.cdfReal (Q.map (fun x ↦ x j))))
    (B : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (L n) B).real
        {z | ScaleRankLaw.pvalue B (X n z.1, z.2) ≤ α}) atTop
      (𝓝 ((Q.prod (Measure.pi (fun _ : Fin B ↦ Q))).real
        {z | ScaleRankLaw.pvalue B z ≤ α})) ∧
    max 0 ((⌊α * (B+1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card J) / (B+1 : ℕ) ≤
      (Q.prod (Measure.pi (fun _ : Fin B ↦ Q))).real {z | ScaleRankLaw.pvalue B z ≤ α} ∧
    (Q.prod (Measure.pi (fun _ : Fin B ↦ Q))).real {z | ScaleRankLaw.pvalue B z ≤ α} ≤
      (⌊α * (B+1 : ℕ)⌋₊ : ℝ) / (B+1 : ℕ) := by
  obtain ⟨hp, hs⟩ := hypotheses_continuity P X hX L Q hprim hsec
  have hatom : ∀ j, NullSingletonClass (Q.map (fun x ↦ x j)) :=
    fun j ↦ nullSingleton_of_cdf_continuous _ (hcdf j)
  set k := ⌊α * (B+1 : ℕ)⌋₊ with hk
  have hkN := floor_le_card B hα0.le hα1
  have hlim := fixed_rejection_tendsto P X hX L Q hp hs hatom B k
  have hb := product_bounds Q hatom B k hkN
  have hN : (0 : ℝ) < (B+1 : ℕ) := by positivity
  rw [pvalue_set_eq B hα0.le]
  refine ⟨?_, ?_, ?_⟩
  · refine hlim.congr (fun n ↦ ?_)
    simp only [experiment]
    congr 1
    ext z
    simp only [mem_ofPred_eq]
    exact (pvalue_le_iff B hα0.le _).symm
  · rw [div_le_iff₀ hN]
    apply max_le
    · exact mul_nonneg measureReal_nonneg hN.le
    · simp only [productLaw] at hb
      linarith [hb.1]
  · rw [le_div_iff₀ hN]
    simp only [productLaw] at hb
    linarith [hb.2]

/-- The paper's limsup/liminf form of part (b). -/
theorem minp_fixed_limsup_liminf (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → J → ℝ) (hX : ∀ n, Measurable (X n))
    (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q]
    (hprim : ∀ f : (J → ℝ) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ ω, f (X n ω) ∂P n) atTop (𝓝 (∫ x, f x ∂Q)))
    (hsec : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω |
      ∃ h : (J → ℝ) →ᵇ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ y, h y ∂(L n ω)) - ∫ y, h y ∂Q|}) atTop (𝓝 0))
    (hcdf : ∀ j, Continuous (PValues.cdfReal (Q.map (fun x ↦ x j))))
    (B : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    limsup (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (L n) B).real
        {z | ScaleRankLaw.pvalue B (X n z.1, z.2) ≤ α}) atTop ≤
      (⌊α * (B+1 : ℕ)⌋₊ : ℝ) / (B+1 : ℕ) ∧
    max 0 ((⌊α * (B+1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card J) / (B+1 : ℕ) ≤
      liminf (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (L n) B).real
        {z | ScaleRankLaw.pvalue B (X n z.1, z.2) ≤ α}) atTop := by
  obtain ⟨hlim, hlo, hhi⟩ := minp_fixed P X hX L Q hprim hsec hcdf B hα0 hα1
  rw [hlim.limsup_eq, hlim.liminf_eq]
  exact ⟨hhi, hlo⟩

end Fixed

section Exchangeable

/-- **Corollary `cor:data-driven-minp`(b), finite-sample part.**  If the law of
the `N` input vectors is invariant under permutations of the rows, the symmetric
minimum-`p` value satisfies `P(p̂ ≤ α) ≤ ⌊αN⌋/N`; if moreover there are almost
surely no within-scale ties, `P(p̂ ≤ α) ≥ max{0, k+1−m}/N`. -/
theorem minp_exchangeable (B : ℕ) (μ : Measure (Fin (B+1) → J → ℝ)) [IsProbabilityMeasure μ]
    (hex : ∀ σ : Equiv.Perm (Fin (B+1)), μ.map (fun V ↦ V ∘ σ) = μ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    μ.real {V | (rank (scaleScore V) 0 : ℝ) / (B+1 : ℕ) ≤ α} ≤
        (⌊α * (B+1 : ℕ)⌋₊ : ℝ) / (B+1 : ℕ) ∧
      ((∀ᵐ V ∂μ, ∀ j, Function.Injective (fun b ↦ V b j)) →
        max 0 ((⌊α * (B+1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card J) / (B+1 : ℕ) ≤
          μ.real {V | (rank (scaleScore V) 0 : ℝ) / (B+1 : ℕ) ≤ α}) := by
  set k := ⌊α * (B+1 : ℕ)⌋₊ with hk
  have hkN : k ≤ B+1 := floor_le_card B hα0 hα1
  have hN : (0 : ℝ) < (B+1 : ℕ) := by positivity
  have hset : {V : Fin (B+1) → J → ℝ | (rank (scaleScore V) 0 : ℝ) / (B+1 : ℕ) ≤ α} =
      scaleScore ⁻¹' {M | rank M 0 ≤ k} := by
    ext V
    simp only [mem_ofPred_eq, mem_preimage]
    rw [div_le_iff₀ hN, hk, Nat.le_floor_iff (by positivity)]
  have hm : Measurable (scaleScore (r := Fin (B+1)) (c := J)) := scale_score_measurable
  set ν := μ.map scaleScore with hν
  have : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  have hexν : ∀ σ : Equiv.Perm (Fin (B+1)), ν.map (fun M ↦ M ∘ σ) = ν := by
    intro σ
    have hp : Measurable (fun V : Fin (B+1) → J → ℝ ↦ V ∘ σ) := by fun_prop
    have hpr : Measurable (fun M : Fin (B+1) → ℝ ↦ M ∘ σ) := by fun_prop
    rw [hν, Measure.map_map hpr hm]
    have hf : (fun M : Fin (B+1) → ℝ ↦ M ∘ σ) ∘ scaleScore =
        scaleScore ∘ (fun V : Fin (B+1) → J → ℝ ↦ V ∘ σ) := by
      funext V
      exact (scale_score_equivariant V σ).symm
    rw [hf, ← Measure.map_map hm hp, hex σ]
  have hνset : ν {M | rank M 0 ≤ k} = μ {V | (rank (scaleScore V) 0 : ℝ) / (B+1 : ℕ) ≤ α} := by
    rw [hν, Measure.map_apply hm (measurableSet_lowRank 0 k), hset]
  have hbounds := exchangeable_rank_bounds ν hexν 0 k (Fintype.card (Fin (B+1)))
    (by simpa using hkN) (Eventually.of_forall (fun M v ↦ Finset.card_le_univ _))
  rw [hνset, Fintype.card_fin] at hbounds
  constructor
  · have h2 := ENNReal.toReal_mono (by finiteness) hbounds.2
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at h2
    rw [le_div_iff₀ hN, mul_comm]
    exact h2
  · intro hinj
    have hties : ∀ᵐ M ∂ν, ∀ v, (tieClass M v).card ≤ Fintype.card J := by
      rw [hν]
      apply (ae_map_iff hm.aemeasurable (measurableSet_tie_bound _)).mpr
      exact hinj.mono (fun V hV v ↦ scale_score_ties V hV v)
    have hb := exchangeable_rank_bounds ν hexν 0 k (Fintype.card J) (by simpa using hkN) hties
    rw [hνset, Fintype.card_fin] at hb
    have h1 := ENNReal.toReal_mono (by finiteness) hb.1
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness)
      (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, ENNReal.toReal_one] at h1
    rw [div_le_iff₀ hN]
    apply max_le
    · exact mul_nonneg measureReal_nonneg hN.le
    · rw [Measure.real]
      linarith

end Exchangeable

section Ideal

/-- **Corollary `cor:data-driven-minp`(c), first part.**  The law of
`M = min_j{1 − Φ_j(T_j)}` is atomless, whatever the dependence across scales. -/
theorem minp_atomless (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q]
    (hcdf : ∀ j, Continuous (PValues.cdfReal (Q.map (fun x ↦ x j)))) (s : ℝ) :
    Q {x | minTail Q x = s} = 0 := by
  have h := (minTail_atomless Q hcdf).measure_singleton s
  rw [Measure.map_apply (minTail_continuous Q hcdf).measurable (measurableSet_singleton s)] at h
  exact h

/-- **Corollary `cor:data-driven-minp`(c), second part.**  With `H` the
distribution function of `M`, `H(M)` is uniform on `[0,1]`. -/
theorem minp_uniform (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q]
    (hcdf : ∀ j, Continuous (PValues.cdfReal (Q.map (fun x ↦ x j)))) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    Q.real {x | minCdf Q (minTail Q x) ≤ u} = u :=
  (minCdf_uniform Q hcdf hu).1

end Ideal

section Growing

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Corollary `cor:data-driven-minp`(c), growing `B`.**  For every
`B_n → ∞` (at any rate relative to `n`), `P(p̂_{n,min} ≤ α) → α` for every
`0 < α < 1`, i.e. `p̂_{n,min} ⇝ Unif(0,1)`. -/
theorem minp_growing (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → J → ℝ) (hX : ∀ n, Measurable (X n))
    (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q]
    (hprim : ∀ f : (J → ℝ) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ ω, f (X n ω) ∂P n) atTop (𝓝 (∫ x, f x ∂Q)))
    (hsec : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω |
      ∃ h : (J → ℝ) →ᵇ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ y, h y ∂(L n ω)) - ∫ y, h y ∂Q|}) atTop (𝓝 0))
    (hcdf : ∀ j, Continuous (PValues.cdfReal (Q.map (fun x ↦ x j))))
    (B : ℕ → ℕ) (hB : Tendsto B atTop atTop) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (L n) (B n)).real
      {z | ScaleRankLaw.pvalue (B n) (X n z.1, z.2) ≤ α}) atTop (𝓝 α) := by
  obtain ⟨hp, hs⟩ := hypotheses_continuity P X hX L Q hprim hsec
  exact growing_pvalue_tendsto P X hX L Q hp hs hcdf B hB hα0 hα1

end Growing

section RankValidBridge

variable {Ω : Type*} [MeasurableSpace Ω]

omit [Nonempty J] in
/-- The experiment with a deterministic primary row is the project's
independent-reference vector experiment (`VectorReferenceKernel`). -/
theorem experiment_eq_reference (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → J → ℝ) (hX : ∀ n, Measurable (X n))
    (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)] (B n : ℕ)
    {S : Set ((J → ℝ) × (Fin B → J → ℝ))} (hS : MeasurableSet S) :
    ((P n).map id ⊗ₘ VectorReferenceKernel.experiment (Kernel.deterministic (X n) (hX n))
        (L n) B).real {z | z.2 ∈ S} =
      (experiment P L B n).real {z | (X n z.1, z.2) ∈ S} := by
  rw [Measure.map_id, VectorReferenceKernel.unconditional_event _ _ _ _ _ hS]
  have hT : MeasurableSet {z : Ω × (Fin B → J → ℝ) | (X n z.1, z.2) ∈ S} :=
    (pair_measurable (X n) (hX n) B) hS
  have hint : Integrable ({z : Ω × (Fin B → J → ℝ) | (X n z.1, z.2) ∈ S}.indicator
      (fun _ ↦ (1 : ℝ))) (experiment P L B n) := (integrable_const 1).indicator hT
  rw [← integral_indicator_one hT]
  change _ = ∫ z, {z : Ω × (Fin B → J → ℝ) | (X n z.1, z.2) ∈ S}.indicator (fun _ ↦ (1 : ℝ)) z
    ∂(P n ⊗ₘ VectorReferenceKernel.rows (L n) B)
  rw [Measure.integral_compProd hint]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  simp only [Kernel.deterministic_apply, Measure.dirac_prod]
  rw [Measure.real, Measure.map_apply measurable_prodMk_left hS,
    VectorReferenceKernel.rows_apply]
  have hsec : MeasurableSet (Prod.mk (X n ω) ⁻¹' S) := measurable_prodMk_left hS
  have hpt : ∀ b : Fin B → J → ℝ,
      {z : Ω × (Fin B → J → ℝ) | (X n z.1, z.2) ∈ S}.indicator (fun _ ↦ (1 : ℝ)) (ω, b) =
        (Prod.mk (X n ω) ⁻¹' S).indicator (fun _ ↦ (1 : ℝ)) b := fun b ↦ rfl
  simp_rw [hpt]
  rw [integral_indicator_const _ hsec, smul_eq_mul, mul_one, Measure.real]

/-- **The project's unconditional scale-calibration conclusion**
(`ScaleUnconditionalCalibration.RankValid`) follows from the corollary's weak
limits, for the actual vector experiment with the deterministic primary row. -/
theorem minp_rankValid (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → J → ℝ) (hX : ∀ n, Measurable (X n))
    (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q]
    (hprim : ∀ f : (J → ℝ) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ ω, f (X n ω) ∂P n) atTop (𝓝 (∫ x, f x ∂Q)))
    (hsec : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω |
      ∃ h : (J → ℝ) →ᵇ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ y, h y ∂(L n ω)) - ∫ y, h y ∂Q|}) atTop (𝓝 0))
    (hcdf : ∀ j, Continuous (PValues.cdfReal (Q.map (fun x ↦ x j)))) :
    ScaleUnconditionalCalibration.RankValid P (fun _ ↦ Ω) (fun _ ↦ id)
      (fun n ↦ Kernel.deterministic (X n) (hX n)) L := by
  obtain ⟨hp, hs⟩ := hypotheses_continuity P X hX L Q hprim hsec
  have hatom : ∀ j, NullSingletonClass (Q.map (fun x ↦ x j)) :=
    fun j ↦ nullSingleton_of_cdf_continuous _ (hcdf j)
  constructor
  · intro B k hk γ hγ
    have hlim := fixed_rejection_tendsto P X hX L Q hp hs hatom B k
    have hb := product_bounds Q hatom B k hk
    have hN : (0 : ℝ) < (B+1 : ℕ) := by positivity
    have hev := Metric.tendsto_atTop.mp hlim (γ / (B+1 : ℕ)) (div_pos hγ hN)
    obtain ⟨N0, hN0⟩ := hev
    filter_upwards [eventually_ge_atTop N0] with n hn
    have hd := hN0 n hn
    rw [Real.dist_eq, abs_lt] at hd
    rw [experiment_eq_reference P X hX L B n (ScaleRankLaw.rejection_measurable B k)]
    have hγN : ((B+1 : ℕ) : ℝ) * (γ / (B+1 : ℕ)) = γ := by field_simp
    obtain ⟨hd1, hd2⟩ := hd
    have hm1 := mul_lt_mul_of_pos_left hd1 hN
    have hm2 := mul_lt_mul_of_pos_left hd2 hN
    constructor <;> nlinarith [hb.1, hb.2]
  · intro B hB α hα0 hα1
    have h := growing_pvalue_tendsto P X hX L Q hp hs hcdf B hB hα0 hα1
    refine h.congr (fun n ↦ ?_)
    have he := experiment_eq_reference P X hX L (B n) n
      (S := {w | ScaleRankLaw.pvalue (B n) w ≤ α})
      (measurableSet_le (ScaleRankLaw.pvalue_measurable (B n)) measurable_const)
    exact he.symm

end RankValidBridge

end WeakRankCalibration
end ResidualProcesses
