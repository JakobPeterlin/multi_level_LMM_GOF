import ResidualProcesses.WeakRankTransfer

/-! **Proposition `prop:finite-grid-extension`** (supplement, Section "Worked
finite-scale extensions", subsection "Finite sets of ordering values").

Paths are evaluated at a fixed finite set of `q` fitted ordering values (the
index type `Gd`), at each of finitely many smoothing scales `S`; the value vector
`Y n ω ∈ ℝ^{S × Gd}` collects them.  The empirical masses `W n ω ∈ ℝ^{Gd}` of
the grid points converge in probability to `π` with `π_g > 0`.  The limit of the
value vectors is a centred Gaussian vector `Z = A ξ`, `ξ` standard normal and `A`
an arbitrary real matrix (every centred Gaussian vector has this form, including
singular covariances: `centeredLaw_eq_factorLaw`).  The scale-`s` block of `Z`
is not almost surely zero iff some entry `A (s,g) k` is nonzero
(`factor_block_null_iff`).

Statistics at scale `s`: the maximum absolute value `max_g |y_{s,g}|`
(`ksStat`) and the mass-weighted root square `(∑_g w_g y_{s,g}²)^{1/2}`
(`cvmStat`), computed with the same data-measurable masses for the primary and
the secondary vectors.

`stat_calibration` is the general assembly: continuous statistics of the value
vector with atomless limiting marginals inherit the primary and conditional
limits (continuous mapping and conditional Slutsky for the masses), and the
symmetric rank rule is then calibrated by `WeakRankJoint`/`WeakRankGrowing`.
`finite_grid_ks`, `finite_grid_cvm` instantiate it, deriving the atomless
limits from `GaussianSeminorm`; `finite_grid_ks_single`, `finite_grid_cvm_single`
give the single-scale Monte Carlo calibration `⌊α(B+1)⌋/(B+1)`. -/

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal BoundedContinuousFunction MatrixOrder

namespace ResidualProcesses
namespace WeakRankFiniteGrid

open WeakRankContinuity WeakRankJoint WeakRankGrowing WeakRankTransfer

section Experiments

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Probabilities in a composition with a Markov kernel are averages of
conditional probabilities. -/
theorem compProd_real {β : Type*} [MeasurableSpace β] (P : Measure Ω) [IsProbabilityMeasure P]
    (κ : Kernel Ω β) [IsMarkovKernel κ] {T : Set (Ω × β)} (hT : MeasurableSet T) :
    (P ⊗ₘ κ).real T = ∫ ω, (κ ω).real (Prod.mk ω ⁻¹' T) ∂P := by
  have hint : Integrable (T.indicator (fun _ ↦ (1 : ℝ))) (P ⊗ₘ κ) :=
    (integrable_const 1).indicator hT
  rw [← integral_indicator_one hT]
  change (∫ z, T.indicator (fun _ ↦ (1 : ℝ)) z ∂(P ⊗ₘ κ)) = _
  rw [Measure.integral_compProd hint]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  have hsec : MeasurableSet (Prod.mk ω ⁻¹' T) := measurable_prodMk_left hT
  have hpt : ∀ b : β, T.indicator (fun _ ↦ (1 : ℝ)) (ω, b) =
      (Prod.mk ω ⁻¹' T).indicator (fun _ ↦ (1 : ℝ)) b := fun b ↦ rfl
  simp_rw [hpt]
  rw [integral_indicator_const _ hsec, smul_eq_mul, mul_one]

variable {ι S M : Type*} [Fintype ι] [Fintype S] [Fintype M]

/-- The conditional law of the secondary statistic vector: the conditional law
of the secondary value vector pushed through the statistic map, with the
data-measurable masses. -/
noncomputable def statKernel (W : Ω → M → ℝ) (hW : Measurable W) (L : Kernel Ω (ι → ℝ))
    (Ψ : (M → ℝ) × (ι → ℝ) → (S → ℝ)) : Kernel Ω (S → ℝ) :=
  ((Kernel.deterministic W hW) ×ₖ L).map Ψ

omit [Fintype ι] [Fintype S] [Fintype M] in
theorem statKernel_markov (W : Ω → M → ℝ) (hW : Measurable W) (L : Kernel Ω (ι → ℝ))
    [IsMarkovKernel L] (Ψ : (M → ℝ) × (ι → ℝ) → (S → ℝ)) (hΨ : Measurable Ψ) :
    IsMarkovKernel (statKernel W hW L Ψ) := by
  unfold statKernel
  exact Kernel.IsMarkovKernel.map _ hΨ

omit [Fintype ι] [Fintype S] [Fintype M] in
theorem statKernel_apply (W : Ω → M → ℝ) (hW : Measurable W) (L : Kernel Ω (ι → ℝ))
    [IsMarkovKernel L] (Ψ : (M → ℝ) × (ι → ℝ) → (S → ℝ)) (hΨ : Measurable Ψ) (ω : Ω) :
    statKernel W hW L Ψ ω = ((Measure.dirac (W ω)).prod (L ω)).map Ψ := by
  rw [statKernel, Kernel.map_apply _ hΨ, Kernel.prod_apply, Kernel.deterministic_apply]

omit [Fintype ι] [Fintype S] [Fintype M] in
theorem statKernel_apply' (W : Ω → M → ℝ) (hW : Measurable W) (L : Kernel Ω (ι → ℝ))
    [IsMarkovKernel L] (Ψ : (M → ℝ) × (ι → ℝ) → (S → ℝ)) (hΨ : Measurable Ψ) (ω : Ω) :
    statKernel W hW L Ψ ω = (L ω).map (fun y ↦ Ψ (W ω, y)) := by
  rw [statKernel_apply W hW L Ψ hΨ, Measure.dirac_prod, Measure.map_map hΨ measurable_prodMk_left]
  rfl

omit [Fintype ι] [Fintype M] in
/-- **The statistic-level experiment is the actual Monte Carlo experiment**: drawing
`B` secondary statistic vectors from the statistic kernel is the same as drawing
`B` secondary value vectors and computing their statistics with the data's masses. -/
theorem experiment_stat_eq (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → M → ℝ) (hW : Measurable W) (L : Kernel Ω (ι → ℝ)) [IsMarkovKernel L]
    (Ψ : (M → ℝ) × (ι → ℝ) → (S → ℝ)) (hΨ : Measurable Ψ)
    (X : Ω → S → ℝ) (hX : Measurable X) (B : ℕ) {E : Set ((S → ℝ) × (Fin B → S → ℝ))}
    (hE : MeasurableSet E) :
    (P ⊗ₘ VectorReferenceKernel.rows (statKernel W hW L Ψ) B).real {z | (X z.1, z.2) ∈ E} =
      (P ⊗ₘ VectorReferenceKernel.rows L B).real
        {z | (X z.1, fun b ↦ Ψ (W z.1, z.2 b)) ∈ E} := by
  have := statKernel_markov W hW L Ψ hΨ
  have hΨW : Measurable (fun z : Ω × (Fin B → ι → ℝ) ↦ fun b ↦ Ψ (W z.1, z.2 b)) := by
    apply Measurable.of_eval
    intro b
    exact hΨ.comp ((hW.comp measurable_fst).prodMk ((measurable_pi_apply b).comp measurable_snd))
  have hT1 : MeasurableSet {z : Ω × (Fin B → S → ℝ) | (X z.1, z.2) ∈ E} :=
    ((hX.comp measurable_fst).prodMk measurable_snd) hE
  have hT2 : MeasurableSet {z : Ω × (Fin B → ι → ℝ) | (X z.1, fun b ↦ Ψ (W z.1, z.2 b)) ∈ E} :=
    ((hX.comp measurable_fst).prodMk hΨW) hE
  rw [compProd_real P _ hT1, compProd_real P _ hT2]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  have hfω : Measurable (fun y : ι → ℝ ↦ Ψ (W ω, y)) := hΨ.comp measurable_prodMk_left
  simp only [VectorReferenceKernel.rows_apply, statKernel_apply' W hW L Ψ hΨ ω]
  rw [← Measure.pi_map_pi (fun _ ↦ hfω.aemeasurable)]
  have hm' : Measurable (fun x : Fin B → ι → ℝ ↦ fun i ↦ Ψ (W ω, x i)) :=
    Measurable.of_eval (fun i ↦ hfω.comp (measurable_pi_apply i))
  rw [Measure.real, Measure.real, Measure.map_apply hm' (measurable_prodMk_left hT1)]
  rfl

end Experiments

section Gaussian

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The law of the centred Gaussian vector `Z = A ξ`, `ξ` standard normal in `ℝ^κ`. -/
noncomputable def factorLaw (A : Matrix ι κ ℝ) : Measure (ι → ℝ) :=
  (stdGaussian (EuclideanSpace ℝ κ)).map (fun ξ ↦ A *ᵥ ξ.ofLp)

instance factorLaw_prob (A : Matrix ι κ ℝ) : IsProbabilityMeasure (factorLaw A) := by
  unfold factorLaw; infer_instance

theorem factor_measurable (A : Matrix ι κ ℝ) :
    Measurable (fun ξ : EuclideanSpace ℝ κ ↦ A *ᵥ ξ.ofLp) :=
  (A.mulVecLin.toContinuousLinearMap.continuous.comp (PiLp.continuous_ofLp 2 _)).measurable

/-- Every centred Gaussian law `centeredLaw Σ` (any positive semidefinite,
possibly singular, covariance) is a factor law, with factor `√Σ`. -/
theorem centeredLaw_eq_factorLaw [DecidableEq ι] (Sig : Matrix ι ι ℝ) :
    FiniteGaussianLaws.centeredLaw Sig = factorLaw (CFC.sqrt Sig) := by
  rw [FiniteGaussianLaws.centeredLaw, factorLaw, RandomLMMKernels.standardNormalLaw,
    ← map_pi_eq_stdGaussian, Measure.map_map (factor_measurable _) (by fun_prop)]
  rfl

/-- A positive variance `Σ_ii > 0` gives a nonzero row of the factor `√Σ`, so the
factor-law nondegeneracy condition is met by any coordinate with positive variance. -/
theorem sqrt_row_ne_zero [DecidableEq ι] (Sig : Matrix ι ι ℝ) (hS : Sig.PosSemidef) (i : ι)
    (hi : Sig i i ≠ 0) : ∃ k, CFC.sqrt Sig i k ≠ 0 := by
  by_contra h
  push Not at h
  have hg := congrFun (congrFun (GaussianMatrixLaws.sqrt_gram Sig hS) i) i
  rw [Matrix.mul_apply] at hg
  simp only [Matrix.transpose_apply, h, mul_zero, Finset.sum_const_zero] at hg
  exact hi hg.symm

/-- Nondegeneracy: the block of `Z = A ξ` indexed by `I` is almost surely zero iff
the corresponding rows of `A` vanish.  Hence "the scale-`s` block is not almost
surely zero" is exactly `∃ g k, A (s,g) k ≠ 0`. -/
theorem factor_block_null_iff [DecidableEq κ] [Nonempty κ] (A : Matrix ι κ ℝ) (I : Set ι) :
    factorLaw A {y | ∀ i ∈ I, y i = 0} = 1 ↔ ∀ i ∈ I, ∀ k, A i k = 0 := by
  constructor
  · intro h i hi
    by_contra hne
    push Not at hne
    obtain ⟨k, hk⟩ := hne
    -- the coordinate `Z_i` is a nonzero Gaussian linear functional of `ξ`
    let Lf : StrongDual ℝ (EuclideanSpace ℝ κ) :=
      (ContinuousLinearMap.proj i).comp
        (A.mulVecLin.toContinuousLinearMap.comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : κ ↦ ℝ)).toContinuousLinearMap)
    have hLf : Lf ≠ 0 := by
      intro h0
      have he := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ κ) ↦
        L (WithLp.toLp 2 (Pi.single k 1))) h0
      change (A *ᵥ Pi.single k 1) i = 0 at he
      rw [Matrix.mulVec_single_one] at he
      exact hk he
    have hnull := GaussianSeminorm.linear_zero_null Lf hLf
    have hsub : (fun ξ : EuclideanSpace ℝ κ ↦ A *ᵥ ξ.ofLp) ⁻¹' {y | ∀ i ∈ I, y i = 0} ⊆
        {z | Lf z = 0} := by
      intro ξ hξ
      exact hξ i hi
    have hmeas : MeasurableSet {y : ι → ℝ | ∀ i ∈ I, y i = 0} := by
      have : {y : ι → ℝ | ∀ i ∈ I, y i = 0} = ⋂ i ∈ I, {y | y i = 0} := by ext; simp
      rw [this]
      exact MeasurableSet.biInter (to_countable I)
        (fun i _ ↦ measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
    rw [factorLaw, Measure.map_apply (factor_measurable A) hmeas] at h
    have h0 := measure_mono_null hsub hnull
    rw [h] at h0
    exact one_ne_zero h0
  · intro h
    have hall : ∀ ξ : EuclideanSpace ℝ κ, A *ᵥ ξ.ofLp ∈ {y : ι → ℝ | ∀ i ∈ I, y i = 0} := by
      intro ξ i hi
      simp [Matrix.mulVec, dotProduct, h i hi]
    have hmeas : MeasurableSet {y : ι → ℝ | ∀ i ∈ I, y i = 0} := by
      have : {y : ι → ℝ | ∀ i ∈ I, y i = 0} = ⋂ i ∈ I, {y | y i = 0} := by ext; simp
      rw [this]
      exact MeasurableSet.biInter (to_countable I)
        (fun i _ ↦ measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
    rw [factorLaw, Measure.map_apply (factor_measurable A) hmeas]
    have : (fun ξ : EuclideanSpace ℝ κ ↦ A *ᵥ ξ.ofLp) ⁻¹' {y | ∀ i ∈ I, y i = 0} = univ := by
      ext ξ; simp only [mem_preimage, mem_univ, iff_true]; exact hall ξ
    rw [this, measure_univ]

end Gaussian

section Statistics

variable {S Gd : Type*} [Fintype S] [Fintype Gd]

/-- The maximum absolute value of the scale-`s` grid values. -/
noncomputable def ksStat (s : S) (y : S × Gd → ℝ) : ℝ := ‖fun g ↦ y (s, g)‖

/-- The mass-weighted root square of the scale-`s` grid values. -/
noncomputable def cvmStat (w : Gd → ℝ) (s : S) (y : S × Gd → ℝ) : ℝ :=
  Real.sqrt (∑ g, w g * y (s, g)^2)

/-- The KS statistic vector across scales (it does not use the masses). -/
noncomputable def ksMap (p : (Gd → ℝ) × (S × Gd → ℝ)) : S → ℝ := fun s ↦ ksStat s p.2

/-- The root-CvM statistic vector across scales, with the given masses. -/
noncomputable def cvmMap (p : (Gd → ℝ) × (S × Gd → ℝ)) : S → ℝ := fun s ↦ cvmStat p.1 s p.2

omit [Fintype S] in
theorem ksStat_eq (s : S) (y : S × Gd → ℝ) : ksStat s y = ‖fun g ↦ y (s, g)‖ := rfl

omit [Fintype S] in
theorem ksMap_continuous : Continuous (ksMap (S := S) (Gd := Gd)) := by
  apply continuous_pi
  intro s
  unfold ksMap ksStat
  exact (continuous_pi (fun g ↦ (continuous_apply (s, g)).comp continuous_snd)).norm

omit [Fintype S] in
theorem cvmMap_continuous : Continuous (cvmMap (S := S) (Gd := Gd)) := by
  apply continuous_pi
  intro s
  unfold cvmMap cvmStat
  apply Real.continuous_sqrt.comp
  apply continuous_finsetSum
  intro g _
  exact ((continuous_apply g).comp continuous_fst).mul
    (((continuous_apply (s, g)).comp continuous_snd).pow 2)

variable {κ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ]

/-- The scale-`s` block of the factor matrix. -/
def block (A : Matrix (S × Gd) κ ℝ) (s : S) : Matrix Gd κ ℝ := fun g k ↦ A (s, g) k

omit [Fintype S] [Fintype Gd] [Nonempty κ] [DecidableEq κ] in
theorem mulVec_block (A : Matrix (S × Gd) κ ℝ) (s : S) (x : κ → ℝ) (g : Gd) :
    (A *ᵥ x) (s, g) = (block A s *ᵥ x) g := rfl

/-- **The limiting KS statistic has an atomless law** when the scale block of
the Gaussian limit is not almost surely zero; singular covariance is allowed. -/
theorem ks_limit_atomless (A : Matrix (S × Gd) κ ℝ) (s : S) (g : Gd) (k : κ)
    (hA : A (s, g) k ≠ 0) : NullSingletonClass ((factorLaw A).map (ksStat s)) := by
  have hks : Measurable (ksStat (Gd := Gd) s) := by
    unfold ksStat
    exact (continuous_pi (fun g ↦ continuous_apply (s, g))).norm.measurable
  rw [factorLaw, Measure.map_map hks (factor_measurable A)]
  have he : (ksStat s ∘ fun ξ : EuclideanSpace ℝ κ ↦ A *ᵥ ξ.ofLp) =
      fun ξ ↦ ‖block A s *ᵥ ξ.ofLp‖ := by
    funext ξ
    simp only [Function.comp_apply, ksStat_eq]
    rfl
  rw [he]
  exact GaussianSeminorm.matrix_ks_atomless (block A s) g k hA

/-- **The limiting mass-weighted root-square statistic has an atomless law**
when the masses are positive and the scale block is not almost surely zero. -/
theorem cvm_limit_atomless (A : Matrix (S × Gd) κ ℝ) (π : Gd → ℝ) (hπ : ∀ g, 0 < π g)
    (s : S) (g : Gd) (k : κ) (hA : A (s, g) k ≠ 0) :
    NullSingletonClass ((factorLaw A).map (cvmStat π s)) := by
  have hcv : Measurable (cvmStat (S := S) π s) := by
    unfold cvmStat
    apply Real.continuous_sqrt.measurable.comp
    apply Finset.measurable_sum
    intro g _
    exact measurable_const.mul ((measurable_pi_apply (s, g)).pow_const 2)
  rw [factorLaw, Measure.map_map hcv (factor_measurable A)]
  set D : Matrix Gd κ ℝ := fun g k ↦ Real.sqrt (π g) * A (s, g) k with hD
  have he : (cvmStat π s ∘ fun ξ : EuclideanSpace ℝ κ ↦ A *ᵥ ξ.ofLp) =
      fun ξ ↦ ‖WithLp.toLp 2 (D *ᵥ ξ.ofLp)‖ := by
    funext ξ
    simp only [Function.comp_apply, cvmStat, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    have hDv : (D *ᵥ ξ.ofLp) g = Real.sqrt (π g) * (A *ᵥ ξ.ofLp) (s, g) := by
      simp only [Matrix.mulVec, dotProduct, hD, mul_assoc, Finset.mul_sum]
    rw [WithLp.ofLp_toLp, hDv, mul_pow, Real.sq_sqrt (hπ g).le]
  rw [he]
  apply GaussianSeminorm.matrix_cvm_atomless D g k
  simp only [hD]
  exact mul_ne_zero (Real.sqrt_pos.mpr (hπ g)).ne' hA

end Statistics


section Calibration

variable {Ω : Type*} [MeasurableSpace Ω] {ι S M : Type*} [Fintype ι] [Fintype S] [Nonempty S]
  [Fintype M]

/-- **General finite-grid calibration.**  Continuous statistics of the grid value
vector (computed with data-measurable parameters `W_n → π`, e.g. the empirical
masses) inherit the primary limit in law and the conditional limit on continuity
sets; when the limiting statistic has atomless marginals, the symmetric
minimum-`p` rule over the statistic columns has the fixed-`B` interval and the
growing-`B` exact level.  The rejection events are those of the actual Monte
Carlo experiment: secondary value vectors are drawn and their statistics are
computed with the same parameters as the primary statistic. -/
theorem stat_calibration (Ψ : (M → ℝ) × (ι → ℝ) → (S → ℝ)) (hΨ : Continuous Ψ)
    (G : Measure (ι → ℝ)) [IsProbabilityMeasure G] (π : M → ℝ)
    (hatom : ∀ s, NullSingletonClass (G.map (fun y ↦ Ψ (π, y) s)))
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Y : ℕ → Ω → ι → ℝ) (hY : ∀ n, Measurable (Y n))
    (W : ℕ → Ω → M → ℝ) (hW : ∀ n, Measurable (W n))
    (hWπ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω | ε < dist (W n ω) π}) atTop (𝓝 0))
    (L : ℕ → Kernel Ω (ι → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (hprim : LawConverges P Y G) (hsec : ConditionalBL P (fun n ω ↦ L n ω) G) :
    LawConverges P (fun n ω ↦ Ψ (W n ω, Y n ω)) (G.map (fun y ↦ Ψ (π, y))) ∧
    ConditionalContinuity P (fun n ω ↦ (L n ω).map (fun y ↦ Ψ (W n ω, y)))
      (G.map (fun y ↦ Ψ (π, y))) ∧
    (∀ (B : ℕ) (α : ℝ), 0 < α → α < 1 →
      Tendsto (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (L n) B).real
          {z | ScaleRankLaw.pvalue B (Ψ (W n z.1, Y n z.1), fun b ↦ Ψ (W n z.1, z.2 b)) ≤ α})
        atTop (𝓝 ((productLaw (G.map (fun y ↦ Ψ (π, y))) B).real
          {z | ScaleRankLaw.pvalue B z ≤ α})) ∧
      max 0 ((⌊α * (B+1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card S) / (B+1 : ℕ) ≤
        (productLaw (G.map (fun y ↦ Ψ (π, y))) B).real {z | ScaleRankLaw.pvalue B z ≤ α} ∧
      (productLaw (G.map (fun y ↦ Ψ (π, y))) B).real {z | ScaleRankLaw.pvalue B z ≤ α} ≤
        (⌊α * (B+1 : ℕ)⌋₊ : ℝ) / (B+1 : ℕ)) ∧
    (∀ B : ℕ → ℕ, Tendsto B atTop atTop → ∀ α : ℝ, 0 < α → α < 1 →
      Tendsto (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (L n) (B n)).real
          {z | ScaleRankLaw.pvalue (B n) (Ψ (W n z.1, Y n z.1), fun b ↦ Ψ (W n z.1, z.2 b)) ≤ α})
        atTop (𝓝 α)) := by
  set Q' := G.map (fun y ↦ Ψ (π, y)) with hQ'def
  have hΨm : Measurable Ψ := hΨ.measurable
  have hQ' : ((Measure.dirac π).prod G).map Ψ = Q' := by
    rw [Measure.dirac_prod, Measure.map_map hΨm measurable_prodMk_left]
    rfl
  -- primary limit of the statistic
  have hpair := slutsky_law P W hW π hWπ Y hY G hprim
  have hpairc := primary_of_law P (fun n ω ↦ (W n ω, Y n ω)) (fun n ↦ (hW n).prodMk (hY n))
    ((Measure.dirac π).prod G) hpair
  have hX := continuitySet_map P (fun n ω ↦ (W n ω, Y n ω)) ((Measure.dirac π).prod G) hpairc Ψ hΨ
  rw [hQ'] at hX
  have hXm : ∀ n, Measurable (fun ω ↦ Ψ (W n ω, Y n ω)) :=
    fun n ↦ hΨm.comp ((hW n).prodMk (hY n))
  -- conditional limit of the statistic
  have hcBL := slutsky_conditional P W π hWπ (fun n ω ↦ L n ω) G hsec
  have hcc := conditional_of_bl P _ _ hcBL
  have hcs := conditional_map P _ _ hcc Ψ hΨ
  rw [hQ'] at hcs
  have hcs' : ConditionalContinuity P (fun n ω ↦ (L n ω).map (fun y ↦ Ψ (W n ω, y))) Q' := by
    intro A hA hfr ε hε
    refine (hcs A hA hfr ε hε).congr (fun n ↦ ?_)
    congr 1
    ext ω
    simp only [mem_ofPred_eq]
    rw [Measure.dirac_prod, Measure.map_map hΨm measurable_prodMk_left]
    rfl
  -- the statistic kernel
  let L' : ℕ → Kernel Ω (S → ℝ) := fun n ↦ statKernel (W n) (hW n) (L n) Ψ
  have : ∀ n, IsMarkovKernel (L' n) := fun n ↦ statKernel_markov (W n) (hW n) (L n) Ψ hΨm
  have hL' : ConditionalContinuity P (fun n ω ↦ L' n ω) Q' := by
    intro A hA hfr ε hε
    refine (hcs' A hA hfr ε hε).congr (fun n ↦ ?_)
    congr 1
    ext ω
    simp only [mem_ofPred_eq, L', statKernel_apply' (W n) (hW n) (L n) Ψ hΨm ω]
  have hatom' : ∀ s, NullSingletonClass (Q'.map (fun x ↦ x s)) := by
    intro s
    rw [hQ'def, Measure.map_map (measurable_pi_apply s)
      (show Measurable (fun y ↦ Ψ (π, y)) from hΨm.comp measurable_prodMk_left)]
    exact hatom s
  have hcdf : ∀ s, Continuous (margCdf Q' s) := by
    intro s
    have := hatom' s
    exact GaussianSeminorm.atomless_cdf_continuous _
  refine ⟨law_of_primary P _ hXm Q' hX, hcs', ?_, ?_⟩
  · intro B α hα0 hα1
    set k := ⌊α * (B+1 : ℕ)⌋₊ with hk
    have hkN := WeakRankCalibration.floor_le_card B hα0.le hα1
    have hlim := fixed_rejection_tendsto P (fun n ω ↦ Ψ (W n ω, Y n ω)) hXm L' Q' hX hL' hatom' B k
    have hb := product_bounds Q' hatom' B k hkN
    have hN : (0 : ℝ) < (B+1 : ℕ) := by positivity
    rw [WeakRankCalibration.pvalue_set_eq B hα0.le]
    refine ⟨?_, ?_, ?_⟩
    · refine hlim.congr (fun n ↦ ?_)
      rw [experiment, experiment_stat_eq (P n) (W n) (hW n) (L n) Ψ hΨm _ (hXm n) B
        (ScaleRankLaw.rejection_measurable B k)]
      congr 1
      ext z
      simp only [mem_ofPred_eq]
      exact (WeakRankCalibration.pvalue_le_iff B hα0.le _).symm
    · rw [div_le_iff₀ hN]
      apply max_le
      · exact mul_nonneg measureReal_nonneg hN.le
      · linarith [hb.1]
    · rw [le_div_iff₀ hN]
      linarith [hb.2]
  · intro B hB α hα0 hα1
    have h := growing_pvalue_tendsto P (fun n ω ↦ Ψ (W n ω, Y n ω)) hXm L' Q' hX hL' hcdf B hB
      hα0 hα1
    refine h.congr (fun n ↦ ?_)
    have he := experiment_stat_eq (P n) (W n) (hW n) (L n) Ψ hΨm _ (hXm n) (B n)
      (E := {w | ScaleRankLaw.pvalue (B n) w ≤ α})
      (measurableSet_le (ScaleRankLaw.pvalue_measurable (B n)) measurable_const)
    exact he

end Calibration

section Instances

variable {Ω : Type*} [MeasurableSpace Ω] {S Gd κ : Type*} [Fintype S] [Nonempty S] [Fintype Gd]
  [Fintype κ] [Nonempty κ] [DecidableEq κ]

/-- The KS statistic vector of a grid value vector. -/
noncomputable def ksVec (y : S × Gd → ℝ) : S → ℝ := fun s ↦ ksStat s y

/-- The root-CvM statistic vector of a grid value vector, with masses `w`. -/
noncomputable def cvmVec (w : Gd → ℝ) (y : S × Gd → ℝ) : S → ℝ := fun s ↦ cvmStat w s y

/-- **Proposition `prop:finite-grid-extension`, maximum absolute value.**  If the
grid value vector converges in law to the centred Gaussian `Z = Aξ` whose scale
blocks are not almost surely zero, and the conditional law of the secondary value
vector converges to the same law (bounded-Lipschitz, in probability), then: each
limiting KS statistic has an atomless law; the primary KS vector converges in law;
the conditional law of the secondary KS vector converges on continuity sets in
probability; and the symmetric minimum-`p` rule over the scales has the fixed-`B`
interval and the growing-`B` exact level. -/
theorem finite_grid_ks (A : Matrix (S × Gd) κ ℝ) (hA : ∀ s, ∃ g k, A (s, g) k ≠ 0)
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Y : ℕ → Ω → S × Gd → ℝ) (hY : ∀ n, Measurable (Y n))
    (L : ℕ → Kernel Ω (S × Gd → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (hprim : LawConverges P Y (factorLaw A))
    (hsec : ConditionalBL P (fun n ω ↦ L n ω) (factorLaw A)) :
    (∀ s, NullSingletonClass ((factorLaw A).map (ksStat s))) ∧
    LawConverges P (fun n ω ↦ ksVec (Y n ω)) ((factorLaw A).map ksVec) ∧
    ConditionalContinuity P (fun n ω ↦ (L n ω).map ksVec) ((factorLaw A).map ksVec) ∧
    (∀ (B : ℕ) (α : ℝ), 0 < α → α < 1 →
      Tendsto (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (L n) B).real
          {z | ScaleRankLaw.pvalue B (ksVec (Y n z.1), fun b ↦ ksVec (z.2 b)) ≤ α})
        atTop (𝓝 ((productLaw ((factorLaw A).map ksVec) B).real
          {z | ScaleRankLaw.pvalue B z ≤ α})) ∧
      max 0 ((⌊α * (B+1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card S) / (B+1 : ℕ) ≤
        (productLaw ((factorLaw A).map ksVec) B).real {z | ScaleRankLaw.pvalue B z ≤ α} ∧
      (productLaw ((factorLaw A).map ksVec) B).real {z | ScaleRankLaw.pvalue B z ≤ α} ≤
        (⌊α * (B+1 : ℕ)⌋₊ : ℝ) / (B+1 : ℕ)) ∧
    (∀ B : ℕ → ℕ, Tendsto B atTop atTop → ∀ α : ℝ, 0 < α → α < 1 →
      Tendsto (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (L n) (B n)).real
          {z | ScaleRankLaw.pvalue (B n) (ksVec (Y n z.1), fun b ↦ ksVec (z.2 b)) ≤ α})
        atTop (𝓝 α)) := by
  have hatom : ∀ s, NullSingletonClass ((factorLaw A).map (ksStat s)) := by
    intro s
    obtain ⟨g, k, hgk⟩ := hA s
    exact ks_limit_atomless A s g k hgk
  have h := stat_calibration (M := Gd) ksMap ksMap_continuous (factorLaw A) 0 hatom P Y hY
    (fun _ _ ↦ 0) (fun _ ↦ measurable_const) (fun ε hε ↦ by simp [hε.not_gt]) L hprim hsec
  exact ⟨hatom, h⟩

/-- **Proposition `prop:finite-grid-extension`, mass-weighted root square.**  The
same conclusions for `(∑_g w_g y_{s,g}²)^{1/2}` with the empirical masses
`W_n → π` (in probability, `π_g > 0`) used for both primary and secondary
statistics (conditional Slutsky for the masses). -/
theorem finite_grid_cvm (A : Matrix (S × Gd) κ ℝ) (hA : ∀ s, ∃ g k, A (s, g) k ≠ 0)
    (π : Gd → ℝ) (hπ : ∀ g, 0 < π g)
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Y : ℕ → Ω → S × Gd → ℝ) (hY : ∀ n, Measurable (Y n))
    (W : ℕ → Ω → Gd → ℝ) (hW : ∀ n, Measurable (W n))
    (hWπ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω | ε < dist (W n ω) π}) atTop (𝓝 0))
    (L : ℕ → Kernel Ω (S × Gd → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (hprim : LawConverges P Y (factorLaw A))
    (hsec : ConditionalBL P (fun n ω ↦ L n ω) (factorLaw A)) :
    (∀ s, NullSingletonClass ((factorLaw A).map (cvmStat π s))) ∧
    LawConverges P (fun n ω ↦ cvmVec (W n ω) (Y n ω)) ((factorLaw A).map (cvmVec π)) ∧
    ConditionalContinuity P (fun n ω ↦ (L n ω).map (cvmVec (W n ω)))
      ((factorLaw A).map (cvmVec π)) ∧
    (∀ (B : ℕ) (α : ℝ), 0 < α → α < 1 →
      Tendsto (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (L n) B).real
          {z | ScaleRankLaw.pvalue B (cvmVec (W n z.1) (Y n z.1),
            fun b ↦ cvmVec (W n z.1) (z.2 b)) ≤ α})
        atTop (𝓝 ((productLaw ((factorLaw A).map (cvmVec π)) B).real
          {z | ScaleRankLaw.pvalue B z ≤ α})) ∧
      max 0 ((⌊α * (B+1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card S) / (B+1 : ℕ) ≤
        (productLaw ((factorLaw A).map (cvmVec π)) B).real {z | ScaleRankLaw.pvalue B z ≤ α} ∧
      (productLaw ((factorLaw A).map (cvmVec π)) B).real {z | ScaleRankLaw.pvalue B z ≤ α} ≤
        (⌊α * (B+1 : ℕ)⌋₊ : ℝ) / (B+1 : ℕ)) ∧
    (∀ B : ℕ → ℕ, Tendsto B atTop atTop → ∀ α : ℝ, 0 < α → α < 1 →
      Tendsto (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (L n) (B n)).real
          {z | ScaleRankLaw.pvalue (B n) (cvmVec (W n z.1) (Y n z.1),
            fun b ↦ cvmVec (W n z.1) (z.2 b)) ≤ α})
        atTop (𝓝 α)) := by
  have hatom : ∀ s, NullSingletonClass ((factorLaw A).map (cvmStat π s)) := by
    intro s
    obtain ⟨g, k, hgk⟩ := hA s
    exact cvm_limit_atomless A π hπ s g k hgk
  have h := stat_calibration (M := Gd) cvmMap cvmMap_continuous (factorLaw A) π hatom P Y hY
    W hW hWπ L hprim hsec
  exact ⟨hatom, h⟩

end Instances

section SingleScale

variable {Ω : Type*} [MeasurableSpace Ω] {Gd κ : Type*} [Fintype Gd]
  [Fintype κ] [Nonempty κ] [DecidableEq κ]

/-- With one scale the symmetric minimum-`p` rule is the ordinary plus-one
Monte Carlo rank test, and the fixed-`B` interval collapses to the exact
`⌊α(B+1)⌋/(B+1)`. -/
theorem single_scale_exact (Q : Measure (Unit → ℝ)) [IsProbabilityMeasure Q] (B : ℕ)
    {α : ℝ} (hlo : max 0 ((⌊α * (B+1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card Unit) / (B+1 : ℕ) ≤
      (productLaw Q B).real {z | ScaleRankLaw.pvalue B z ≤ α})
    (hhi : (productLaw Q B).real {z | ScaleRankLaw.pvalue B z ≤ α} ≤
      (⌊α * (B+1 : ℕ)⌋₊ : ℝ) / (B+1 : ℕ)) :
    (productLaw Q B).real {z | ScaleRankLaw.pvalue B z ≤ α} =
      (⌊α * (B+1 : ℕ)⌋₊ : ℝ) / (B+1 : ℕ) := by
  apply le_antisymm hhi
  refine le_trans ?_ hlo
  rw [Fintype.card_unit, Nat.cast_one, add_sub_cancel_right]
  exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Single-scale Monte Carlo calibration, maximum absolute value**: the
fixed-`B` limiting rejection probability is exactly `⌊α(B+1)⌋/(B+1)`. -/
theorem finite_grid_ks_single (A : Matrix (Unit × Gd) κ ℝ) (hA : ∃ g k, A ((), g) k ≠ 0)
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Y : ℕ → Ω → Unit × Gd → ℝ) (hY : ∀ n, Measurable (Y n))
    (L : ℕ → Kernel Ω (Unit × Gd → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (hprim : LawConverges P Y (factorLaw A))
    (hsec : ConditionalBL P (fun n ω ↦ L n ω) (factorLaw A)) (B : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (L n) B).real
        {z | ScaleRankLaw.pvalue B (ksVec (Y n z.1), fun b ↦ ksVec (z.2 b)) ≤ α})
      atTop (𝓝 ((⌊α * (B+1 : ℕ)⌋₊ : ℝ) / (B+1 : ℕ))) := by
  obtain ⟨-, -, -, hfix, -⟩ := finite_grid_ks A (fun _ ↦ hA) P Y hY L hprim hsec
  obtain ⟨hlim, hlo, hhi⟩ := hfix B α hα0 hα1
  rwa [single_scale_exact _ B hlo hhi] at hlim

/-- **Single-scale Monte Carlo calibration, mass-weighted root square.** -/
theorem finite_grid_cvm_single (A : Matrix (Unit × Gd) κ ℝ) (hA : ∃ g k, A ((), g) k ≠ 0)
    (π : Gd → ℝ) (hπ : ∀ g, 0 < π g)
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Y : ℕ → Ω → Unit × Gd → ℝ) (hY : ∀ n, Measurable (Y n))
    (W : ℕ → Ω → Gd → ℝ) (hW : ∀ n, Measurable (W n))
    (hWπ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω | ε < dist (W n ω) π}) atTop (𝓝 0))
    (L : ℕ → Kernel Ω (Unit × Gd → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (hprim : LawConverges P Y (factorLaw A))
    (hsec : ConditionalBL P (fun n ω ↦ L n ω) (factorLaw A)) (B : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (L n) B).real
        {z | ScaleRankLaw.pvalue B (cvmVec (W n z.1) (Y n z.1),
          fun b ↦ cvmVec (W n z.1) (z.2 b)) ≤ α})
      atTop (𝓝 ((⌊α * (B+1 : ℕ)⌋₊ : ℝ) / (B+1 : ℕ))) := by
  obtain ⟨-, -, -, hfix, -⟩ := finite_grid_cvm A (fun _ ↦ hA) π hπ P Y hY W hW hWπ L hprim hsec
  obtain ⟨hlim, hlo, hhi⟩ := hfix B α hα0 hα1
  rwa [single_scale_exact _ B hlo hhi] at hlim

end SingleScale

section Centered

variable {Ω : Type*} [MeasurableSpace Ω] {S Gd : Type*} [Fintype S] [Nonempty S] [Fintype Gd]
  [DecidableEq S] [DecidableEq Gd] [Nonempty Gd]

/-- **Proposition `prop:finite-grid-extension`, maximum absolute value, covariance form.**
The limit is the centred Gaussian vector with covariance `Σ` (positive semidefinite, possibly
singular); nondegeneracy of each scale is a positive variance at some grid point. -/
theorem finite_grid_ks_centered (Sig : Matrix (S × Gd) (S × Gd) ℝ) (hSig : Sig.PosSemidef)
    (hvar : ∀ s, ∃ g, Sig (s, g) (s, g) ≠ 0)
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Y : ℕ → Ω → S × Gd → ℝ) (hY : ∀ n, Measurable (Y n))
    (L : ℕ → Kernel Ω (S × Gd → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (hprim : LawConverges P Y (FiniteGaussianLaws.centeredLaw Sig))
    (hsec : ConditionalBL P (fun n ω ↦ L n ω) (FiniteGaussianLaws.centeredLaw Sig)) :
    (∀ s, NullSingletonClass ((FiniteGaussianLaws.centeredLaw Sig).map (ksStat s))) ∧
    LawConverges P (fun n ω ↦ ksVec (Y n ω)) ((FiniteGaussianLaws.centeredLaw Sig).map ksVec) ∧
    ConditionalContinuity P (fun n ω ↦ (L n ω).map ksVec)
      ((FiniteGaussianLaws.centeredLaw Sig).map ksVec) ∧
    (∀ (B : ℕ) (α : ℝ), 0 < α → α < 1 →
      Tendsto (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (L n) B).real
          {z | ScaleRankLaw.pvalue B (ksVec (Y n z.1), fun b ↦ ksVec (z.2 b)) ≤ α})
        atTop (𝓝 ((productLaw ((FiniteGaussianLaws.centeredLaw Sig).map ksVec) B).real
          {z | ScaleRankLaw.pvalue B z ≤ α})) ∧
      max 0 ((⌊α * (B+1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card S) / (B+1 : ℕ) ≤
        (productLaw ((FiniteGaussianLaws.centeredLaw Sig).map ksVec) B).real
          {z | ScaleRankLaw.pvalue B z ≤ α} ∧
      (productLaw ((FiniteGaussianLaws.centeredLaw Sig).map ksVec) B).real
          {z | ScaleRankLaw.pvalue B z ≤ α} ≤ (⌊α * (B+1 : ℕ)⌋₊ : ℝ) / (B+1 : ℕ)) ∧
    (∀ B : ℕ → ℕ, Tendsto B atTop atTop → ∀ α : ℝ, 0 < α → α < 1 →
      Tendsto (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (L n) (B n)).real
          {z | ScaleRankLaw.pvalue (B n) (ksVec (Y n z.1), fun b ↦ ksVec (z.2 b)) ≤ α})
        atTop (𝓝 α)) := by
  rw [centeredLaw_eq_factorLaw] at hprim hsec ⊢
  apply finite_grid_ks (CFC.sqrt Sig) _ P Y hY L hprim hsec
  intro s
  obtain ⟨g, hg⟩ := hvar s
  obtain ⟨k, hk⟩ := sqrt_row_ne_zero Sig hSig (s, g) hg
  exact ⟨g, k, hk⟩

/-- **Proposition `prop:finite-grid-extension`, mass-weighted root square, covariance
form.** -/
theorem finite_grid_cvm_centered (Sig : Matrix (S × Gd) (S × Gd) ℝ) (hSig : Sig.PosSemidef)
    (hvar : ∀ s, ∃ g, Sig (s, g) (s, g) ≠ 0) (π : Gd → ℝ) (hπ : ∀ g, 0 < π g)
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Y : ℕ → Ω → S × Gd → ℝ) (hY : ∀ n, Measurable (Y n))
    (W : ℕ → Ω → Gd → ℝ) (hW : ∀ n, Measurable (W n))
    (hWπ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω | ε < dist (W n ω) π}) atTop (𝓝 0))
    (L : ℕ → Kernel Ω (S × Gd → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (hprim : LawConverges P Y (FiniteGaussianLaws.centeredLaw Sig))
    (hsec : ConditionalBL P (fun n ω ↦ L n ω) (FiniteGaussianLaws.centeredLaw Sig)) :
    (∀ s, NullSingletonClass ((FiniteGaussianLaws.centeredLaw Sig).map (cvmStat π s))) ∧
    LawConverges P (fun n ω ↦ cvmVec (W n ω) (Y n ω))
      ((FiniteGaussianLaws.centeredLaw Sig).map (cvmVec π)) ∧
    ConditionalContinuity P (fun n ω ↦ (L n ω).map (cvmVec (W n ω)))
      ((FiniteGaussianLaws.centeredLaw Sig).map (cvmVec π)) ∧
    (∀ (B : ℕ) (α : ℝ), 0 < α → α < 1 →
      Tendsto (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (L n) B).real
          {z | ScaleRankLaw.pvalue B (cvmVec (W n z.1) (Y n z.1),
            fun b ↦ cvmVec (W n z.1) (z.2 b)) ≤ α})
        atTop (𝓝 ((productLaw ((FiniteGaussianLaws.centeredLaw Sig).map (cvmVec π)) B).real
          {z | ScaleRankLaw.pvalue B z ≤ α})) ∧
      max 0 ((⌊α * (B+1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card S) / (B+1 : ℕ) ≤
        (productLaw ((FiniteGaussianLaws.centeredLaw Sig).map (cvmVec π)) B).real
          {z | ScaleRankLaw.pvalue B z ≤ α} ∧
      (productLaw ((FiniteGaussianLaws.centeredLaw Sig).map (cvmVec π)) B).real
          {z | ScaleRankLaw.pvalue B z ≤ α} ≤ (⌊α * (B+1 : ℕ)⌋₊ : ℝ) / (B+1 : ℕ)) ∧
    (∀ B : ℕ → ℕ, Tendsto B atTop atTop → ∀ α : ℝ, 0 < α → α < 1 →
      Tendsto (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (L n) (B n)).real
          {z | ScaleRankLaw.pvalue (B n) (cvmVec (W n z.1) (Y n z.1),
            fun b ↦ cvmVec (W n z.1) (z.2 b)) ≤ α})
        atTop (𝓝 α)) := by
  rw [centeredLaw_eq_factorLaw] at hprim hsec ⊢
  apply finite_grid_cvm (CFC.sqrt Sig) _ π hπ P Y hY W hW hWπ L hprim hsec
  intro s
  obtain ⟨g, hg⟩ := hvar s
  obtain ⟨k, hk⟩ := sqrt_row_ne_zero Sig hSig (s, g) hg
  exact ⟨g, k, hk⟩

end Centered

section Lipschitz

variable {Gd : Type*} [Fintype Gd]

/-- Part (a) of `cor:data-driven-minp`, statistic transfer: the maximum absolute value on a
fitted grid is 1-Lipschitz in the sup norm. -/
theorem grid_max_lipschitz (w v : Gd → ℝ) : |‖w‖ - ‖v‖| ≤ ‖w - v‖ :=
  abs_norm_sub_norm_le w v

/-- Part (a) of `cor:data-driven-minp`, statistic transfer: the root empirical second moment
`(∑_g π_g w_g²)^{1/2}` with probability weights `π` is 1-Lipschitz in the sup norm (reverse
triangle inequality in `L²(π)`). -/
theorem grid_rms_lipschitz (π : Gd → ℝ) (hπ0 : ∀ g, 0 ≤ π g) (hπ1 : ∑ g, π g = 1)
    (w v : Gd → ℝ) :
    |Real.sqrt (∑ g, π g * w g^2) - Real.sqrt (∑ g, π g * v g^2)| ≤ ‖w - v‖ := by
  let e : (Gd → ℝ) → EuclideanSpace ℝ Gd := fun x ↦ WithLp.toLp 2 (fun g ↦ Real.sqrt (π g) * x g)
  have hnorm : ∀ x : Gd → ℝ, ‖e x‖ = Real.sqrt (∑ g, π g * x g^2) := by
    intro x
    rw [EuclideanSpace.norm_eq]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    simp only [e, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hπ0 g)]
  have hsub : e w - e v = e (w - v) := by
    ext g
    simp only [e, PiLp.sub_apply, Pi.sub_apply, mul_sub]
  have h1 := abs_norm_sub_norm_le (e w) (e v)
  rw [hnorm, hnorm, hsub, hnorm] at h1
  refine h1.trans ?_
  rw [Real.sqrt_le_left (norm_nonneg _)]
  calc ∑ g, π g * (w - v) g ^ 2 ≤ ∑ g, π g * ‖w - v‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro g _
        apply mul_le_mul_of_nonneg_left _ (hπ0 g)
        have := norm_le_pi_norm (w - v) g
        rw [Real.norm_eq_abs] at this
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
    _ = ‖w - v‖ ^ 2 := by rw [← Finset.sum_mul, hπ1, one_mul]

end Lipschitz

end WeakRankFiniteGrid
end ResidualProcesses
