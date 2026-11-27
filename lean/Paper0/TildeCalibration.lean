import ResidualProcesses.DimensionRadialCalibration
import Paper0.RMarks

/-! **Proposition `prop:gaussian-O-main` (iii): the size statements with the marks `R y/σ̃`.**

Since 17 November 2026 the primary marks of the projected (`O`-type) processes of paper 0 are
`R y/σ̃` with `σ̃ = ‖R y‖/√r`, `r = rank R`, and the secondary marks are the Gaussian marks `R ξ_b`.
This module derives part (iii) of the proposition (fixed `B`: the tie interval of the minimum-`p`
rule, which for one column is the level `⌊α(B+1)⌋/(B+1)`; `B_n → ∞`: asymptotic uniformity;
conditionally on `𝓗`, in probability, and unconditionally) from the base-library theorem
`DimensionRadialCalibration.general_scale_calibration_dim` (whose corollary for the fitted `O`
diagnostic is `contained_O_calibration_consistent`), applied with

* the marks matrix `A = R` and the secondary matrix `D = R`;
* the scale `t = σ̃² = ‖R y‖²/r`, a measurable function of the summary `(Πy, ‖R y‖²)`
  (`tildeVar`; on the null event `R y = 0` it takes the value `1`, which leaves the marks `0`);
* the noise hypothesis `σ̃² → σ²` in probability discharged by `tilde_noise_converges`
  (Chebyshev: `σ̃²/σ² = ‖R ε‖²/r` has the law of `χ²_r/r`, mean `1`, variance `2/r`;
  `tilde_noise_tail` is the explicit bound).

**The fixed `p`.** The base theorem has a fixed number `p` of fixed-effect columns. Here it is
applied with `p = 0` and the whole design `W = [X, Z]` (any number `k_n` of columns, any rank) in
the role of its random-effect design, with the coefficient vector `(β, b)` in the role of its
random effects (of arbitrary law, independent of `ε`). The projection is then
`R = I − W W⁺ = I − [X, Z][X, Z]⁺` (`combined_noiseProjection`), and nothing restricts the
numbers of fixed or random-effect columns: the generalisation from fixed `p` to `p_n` is free.
`combined_design` shows that the model `y = Xβ + Zb + σε` is of this form.

The hypotheses are the printed ones: `r ≥ 1` and `r → ∞`, Gaussian errors independent of the
coefficients, orderings and scales measurable in the summary (`w`, weights in `[0, 1]` and ordered
in the threshold, which covers indicator and quintic weights), and (PN) in the form of the base
library (for each column and `γ > 0` some `a > 0` bounds the probability of `v̂_j < a` by `γ`
eventually). No consistency of a fitted variance and no rank condition on `Z` enter.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal MatrixOrder

namespace P0
namespace TildeCalibration

open ResidualProcesses ProjectedLikelihood LikelihoodSummaries GaussianSubspaces PredictionMatrices
  LikelihoodPrediction ProjectedStatisticKernel FiniteGridStatistics MLPrediction RandomLMMKernels
  GeneralProjection

set_option linter.unusedSectionVars false

/-- The empty fixed-effect design: the whole design `W = [X, Z]` plays the role of the
random-effect design of the base library. -/
abbrev noFixed (N : ℕ) : Matrix (Fin N) (Fin 0) ℝ := 0

/-- `σ̃² = ‖R y‖²/r` as a function of the summary `(Πy, ‖R y‖²)`; the value `1` on the null event
`‖R y‖ = 0` keeps it positive and leaves the marks equal to `0` there. -/
noncomputable def tildeVar {N k : ℕ} (W : Matrix (Fin N) (Fin k) ℝ) (v : (Fin N → ℝ) × ℝ) : ℝ :=
  if 0 < v.2 then v.2/(noiseDimension W (noFixed N) : ℝ) else 1

theorem tildeVar_measurable {N k : ℕ} (W : Matrix (Fin N) (Fin k) ℝ) :
    Measurable (tildeVar W) := by
  unfold tildeVar
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (measurable_snd.div_const _) measurable_const

theorem tildeVar_pos {N k : ℕ} (W : Matrix (Fin N) (Fin k) ℝ)
    (hr : 0 < noiseDimension W (noFixed N)) (v : (Fin N → ℝ) × ℝ) : 0 < tildeVar W v := by
  unfold tildeVar
  split_ifs with h
  · exact div_pos h (by exact_mod_cast hr)
  · exact one_pos

theorem sqNorm_eq_zero_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) : sqNorm x = 0 ↔ x = 0 := by
  unfold sqNorm
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (x i))]
  constructor
  · intro h
    funext i
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (h i (Finset.mem_univ i))
  · intro h i _
    simp [h]

/-- The primary marks of the formal statement are exactly `R y/σ̃` with
`σ̃ = ‖R y‖/√r` (`‖R y‖ = √(sqNorm (R y))`, Euclidean norm), for every `y`. -/
theorem tilde_marks {N k : ℕ} (W : Matrix (Fin N) (Fin k) ℝ) (y : Fin N → ℝ) :
    (Real.sqrt (tildeVar W (summary W (noFixed N) y)))⁻¹ • (noiseProjection W (noFixed N) *ᵥ y) =
      (Real.sqrt (sqNorm (noiseProjection W (noFixed N) *ᵥ y))/
        Real.sqrt (noiseDimension W (noFixed N) : ℝ))⁻¹ • (noiseProjection W (noFixed N) *ᵥ y) := by
  unfold tildeVar summary
  dsimp only
  split_ifs with h
  · rw [Real.sqrt_div (sqNorm_nonneg _)]
  · have h0 : sqNorm (noiseProjection W (noFixed N) *ᵥ y) = 0 :=
      le_antisymm (not_lt.mp h) (sqNorm_nonneg _)
    rw [(sqNorm_eq_zero_iff _).mp h0, smul_zero, smul_zero]

/-- `R(Wb + σε) = σ Rε`: the coefficients drop out of the projected residual. -/
theorem projected_combined {N k : ℕ} (W : Matrix (Fin N) (Fin k) ℝ) (b : Fin k → ℝ)
    (ε : Fin N → ℝ) (σ : ℝ) :
    noiseProjection W (noFixed N) *ᵥ (W *ᵥ b+σ • ε) = σ • (noiseProjection W (noFixed N) *ᵥ ε) := by
  have h := projected_sample W (noFixed N) 0 (W *ᵥ b) ε σ ⟨b,rfl⟩
  rwa [Matrix.mulVec_zero,zero_add] at h

/-- Chebyshev bound for `σ̃²/σ² = ‖R ε‖²/r` (law `χ²_r/r`): the variance of a squared standard
normal is `normalSquareVariance` (`= 2`), so the bound is `2/(r a²)`. -/
theorem tilde_noise_tail {N k : ℕ} (W : Matrix (Fin N) (Fin k) ℝ)
    (hr : 0 < noiseDimension W (noFixed N)) (a : ℝ) (ha : 0 < a) :
    (standardNormalLaw (Fin N)).real {z | a < |sqNorm (noiseProjection W (noFixed N) *ᵥ z)/
      (noiseDimension W (noFixed N) : ℝ)-1|} ≤
      ProjectedMoments.normalSquareVariance/((noiseDimension W (noFixed N) : ℝ)*a^2) :=
  DimensionRadialCalibration.noise_energy_tail_dim W (noFixed N) hr a ha

/-- `σ̃² → σ²` in probability as soon as `r → ∞`, whatever the law of the coefficients. -/
theorem tilde_noise_converges {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (N k : ℕ → ℕ) (W : (n : ℕ) → Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hR : ∀ n, 0 < noiseDimension (W n) (noFixed (N n)))
    (hrlim : Tendsto (fun n ↦ (noiseDimension (W n) (noFixed (N n)) : ℝ)) atTop atTop)
    (σ : ℝ) (hσ : σ ≠ 0) (b : (n : ℕ) → Ω → Fin (k n) → ℝ) (ε : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (hlaw : ∀ n, IdentDistrib (ε n) id (P n) (standardNormalLaw (Fin (N n)))) :
    Converges P (fun n ω ↦ tildeVar (W n)
      (summary (W n) (noFixed (N n)) (W n *ᵥ b n ω+σ • ε n ω))) (σ^2) := by
  have hE := DimensionRadialCalibration.noise_energy_converges_dim P N k 0 W
    (fun n ↦ noFixed (N n)) hR hrlim ε hlaw
  let g : ℝ → ℝ := fun x ↦ if 0 < x then σ^2*x else 1
  have hg : ContinuousAt g 1 := by
    have h1 : (fun x : ℝ ↦ σ^2*x) =ᶠ[𝓝 1] g := by
      filter_upwards [lt_mem_nhds one_pos] with x hx
      simp only [g,hx,↓reduceIte]
    exact (continuous_const.mul continuous_id).continuousAt.congr h1
  have ht := continuous_transfer P _ 1 hE g hg
  have hg1 : g 1 = σ^2 := by simp only [g,one_pos,↓reduceIte,mul_one]
  rw [hg1] at ht
  convert ht using 2 with n
  funext ω
  have hr : (0 : ℝ) < noiseDimension (W n) (noFixed (N n)) := by exact_mod_cast hR n
  have hs : 0 < σ^2 := by positivity
  unfold tildeVar summary
  dsimp only [g]
  rw [projected_combined,sqNorm_smul]
  by_cases hS : 0 < sqNorm (noiseProjection (W n) (noFixed (N n)) *ᵥ ε n ω)
  · simp only [mul_pos hs hS,div_pos hS hr,↓reduceIte]
    ring
  · have h0 : sqNorm (noiseProjection (W n) (noFixed (N n)) *ᵥ ε n ω) = 0 :=
      le_antisymm (not_lt.mp hS) (sqNorm_nonneg _)
    rw [h0]
    simp

/-- `R Rᵀ ≤ 1` for the orthogonal projection `R`. -/
theorem noise_projection_le_one {N k : ℕ} (W : Matrix (Fin N) (Fin k) ℝ) :
    noiseProjection W (noFixed N)*(noiseProjection W (noFixed N)).transpose ≤ 1 := by
  rw [Matrix.le_iff]
  have hS := residual_matrix_symmetric (Matrix.fromCols W (noFixed N))
  have hI := residual_matrix_idempotent (Matrix.fromCols W (noFixed N))
  have he : 1-noiseProjection W (noFixed N)*(noiseProjection W (noFixed N)).transpose =
      (1-noiseProjection W (noFixed N)).conjTranspose*(1-noiseProjection W (noFixed N)) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_sub,Matrix.transpose_one]
    simp only [noiseProjection] at *
    rw [hS,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
      Matrix.one_mul,hI]
    abel
  rw [he]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- **Proposition `prop:gaussian-O-main` (iii), formal.** Marks `R y/σ̃`, Gaussian secondary marks
`R ξ_b`; model `y = W b + σ ε` with `W = [X, Z]` of any size (`combined_design`), coefficients
`b = (β, b_Z)` of arbitrary law independent of `ε ~ N(0, I)`; orderings and scales `w` measurable in
the summary `(Πy, ‖R y‖²)`; `r ≥ 1`, `r → ∞`, (PN). Conclusions: the conditional law of the
primary statistic vector given the summary is the kernel `μ` (marks `R y/σ̃`, by `tilde_marks`);
the rank-validity predicates `ScaleRankLaw.RankValid` (conditionally on `𝓗`, in probability) and
`ScaleUnconditionalCalibration.RankValid` (unconditionally): for fixed `B` and every `k ≤ B + 1`,
`k + 1 − J ≤ (B+1)·P(rank ≤ k) ≤ k` up to any `γ > 0` eventually, and for `B_n → ∞` the
minimum-`p` value is asymptotically uniform. -/
theorem gaussian_O_size {Ω J : Type*} [Fintype J] [Nonempty J] [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (N k : ℕ → ℕ) (hN : ∀ n, 0 < N n)
    (W : (n : ℕ) → Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (hR : ∀ n, 0 < noiseDimension (W n) (noFixed (N n)))
    (hrlim : Tendsto (fun n ↦ (noiseDimension (W n) (noFixed (N n)) : ℝ)) atTop atTop)
    (σ : ℝ) (hσ : 0 < σ)
    (b : (n : ℕ) → Ω → Fin (k n) → ℝ) (ε : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (hmb : ∀ n, Measurable (b n)) (hmε : ∀ n, Measurable (ε n))
    (hε : ∀ n, HasLaw (ε n) (standardNormalLaw (Fin (N n))) (P n))
    (hbε : ∀ n, IndepFun (b n) (ε n) (P n))
    (w : (n : ℕ) → ((Fin (N n) → ℝ) × ℝ) → J → Fin (N n) → Fin (N n) → ℝ)
    (hw : ∀ n, Measurable (w n))
    (hw01 : ∀ n v c j i, 0 ≤ w n v c j i ∧ w n v c j i ≤ 1)
    (ho : ∀ n v c j l, (∀ i, w n v c j i ≤ w n v c l i) ∨ (∀ i, w n v c l i ≤ w n v c j i))
    (useCvM : Bool) :
    let y := fun n ω ↦ W n *ᵥ b n ω+σ • ε n ω
    let R := fun n ↦ noiseProjection (W n) (noFixed (N n))
    let Q := fun n ω ↦ summary (W n) (noFixed (N n)) (y n ω)
    let μ := fun n ↦ GeneralScaleKernel.primaryKernel useCvM (W n) (noFixed (N n)) (tildeVar (W n))
      (tildeVar_measurable (W n)) (fun _ ↦ R n) measurable_const (w n) (hw n)
    let ρ := fun n ↦ GeneralScaleKernel.referenceKernel useCvM (fun _ ↦ R n) measurable_const
      (w n) (hw n)
    (∀ c γ, 0 < γ → ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop,
      P n {ω | ¬Nondegenerate useCvM (Matrix.fromCols (W n) (noFixed (N n))) (w n (Q n ω) c) a} <
        ENNReal.ofReal γ) →
    (∀ n, (P n |>.map (fun ω ↦ (Q n ω,fun c ↦ statistic useCvM (w n (Q n ω) c)
      ((Real.sqrt (tildeVar (W n) (Q n ω)))⁻¹ • (R n *ᵥ y n ω))))).IsCondKernel (μ n)) ∧
    ScaleRankLaw.RankValid P (fun n ω ↦ μ n (Q n ω)) (fun n ω ↦ ρ n (Q n ω)) ∧
    ScaleUnconditionalCalibration.RankValid P (fun n ↦ (Fin (N n) → ℝ) × ℝ) Q μ ρ := by
  intro y R Q μ ρ hPN
  have hAR : ∀ n (v : (Fin (N n) → ℝ) × ℝ),
      noiseProjection (W n) (noFixed (N n))*noiseProjection (W n) (noFixed (N n)) =
        noiseProjection (W n) (noFixed (N n)) :=
    fun n _ ↦ residual_matrix_idempotent _
  have hgen := DimensionRadialCalibration.general_scale_calibration_dim P N k 0 hN W
    (fun n ↦ noFixed (N n)) hR hrlim (fun _ ↦ 0) σ hσ b ε hmb hmε hε hbε
    (fun n ↦ tildeVar (W n)) (fun n ↦ tildeVar_measurable (W n))
    (fun n _ ↦ noiseProjection (W n) (noFixed (N n)))
    (fun n _ ↦ noiseProjection (W n) (noFixed (N n)))
    (fun _ ↦ measurable_const) (fun _ ↦ measurable_const)
    hAR hAR (fun n _ ↦ noise_projection_le_one (W n)) w hw hw01 ho useCvM
  simp only [Matrix.mulVec_zero,zero_add] at hgen
  have htcons := tilde_noise_converges P N k W hR hrlim σ hσ.ne' b ε
    (fun n ↦ (hε n).identDistrib HasLaw.id)
  have hoff : ∀ c : J, ∀ r : ℝ, 0 < r → Tendsto (fun n ↦ P n {ω | r < ‖fun l ↦
      (Real.sqrt (N n : ℝ))⁻¹*(w n (Q n ω) c l ⬝ᵥ GeneralScaleKernel.offset (tildeVar (W n))
        (fun _ ↦ noiseProjection (W n) (noFixed (N n))) (Q n ω))‖}) atTop (𝓝 0) := by
    intro c r hr
    have hz n ω : GeneralScaleKernel.offset (tildeVar (W n))
        (fun _ ↦ noiseProjection (W n) (noFixed (N n))) (Q n ω) = 0 := by
      rw [GeneralScaleKernel.offset]
      change (Real.sqrt (tildeVar (W n) (Q n ω)))⁻¹ • (noiseProjection (W n) (noFixed (N n)) *ᵥ
        (meanProjection (W n) (noFixed (N n)) *ᵥ y n ω)) = 0
      rw [Matrix.mulVec_mulVec,meanProjection,Matrix.mul_sub,Matrix.mul_one,noiseProjection,
        residual_matrix_idempotent,sub_self,Matrix.zero_mulVec,smul_zero]
    have he n : {ω | r < ‖fun l ↦ (Real.sqrt (N n : ℝ))⁻¹*(w n (Q n ω) c l ⬝ᵥ
        GeneralScaleKernel.offset (tildeVar (W n))
          (fun _ ↦ noiseProjection (W n) (noFixed (N n))) (Q n ω))‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false,not_lt]
      rw [hz n ω]
      simp only [dotProduct_zero,mul_zero]
      have h0 : (fun _ : Fin (N n) ↦ (0 : ℝ)) = 0 := rfl
      rw [h0,norm_zero]
      exact hr.le
    simp only [he,measure_empty,tendsto_const_nhds]
  have hvar : ∀ c : J, ∀ a : ℝ, 0 < a → Tendsto (fun n ↦ P n {ω | ∃ l,
      a < (w n (Q n ω) c l ⬝ᵥ ((noiseProjection (W n) (noFixed (N n))*
        (noiseProjection (W n) (noFixed (N n))).transpose-noiseProjection (W n) (noFixed (N n)))
        *ᵥ w n (Q n ω) c l))/(N n : ℝ)}) atTop (𝓝 0) := by
    intro c a ha
    have hzero n : noiseProjection (W n) (noFixed (N n))*
        (noiseProjection (W n) (noFixed (N n))).transpose-noiseProjection (W n) (noFixed (N n)) = 0 := by
      rw [noiseProjection,residual_matrix_symmetric,residual_matrix_idempotent,sub_self]
    have he n : {ω | ∃ l, a < (w n (Q n ω) c l ⬝ᵥ ((noiseProjection (W n) (noFixed (N n))*
        (noiseProjection (W n) (noFixed (N n))).transpose-noiseProjection (W n) (noFixed (N n)))
        *ᵥ w n (Q n ω) c l))/(N n : ℝ)} = ∅ := by
      ext ω
      simp only [hzero,Matrix.zero_mulVec,dotProduct_zero,zero_div,Set.mem_ofPred_eq,
        Set.mem_empty_iff_false,iff_false,not_exists,not_lt]
      exact fun _ ↦ ha.le
    simp only [he,measure_empty,tendsto_const_nhds]
  exact hgen htcons hoff hvar hPN

/-! ### The paper's model is of the combined form -/

variable {N p q : ℕ}

/-- The combined design `W = [X, Z]` with columns `Fin (p + q)`. -/
noncomputable def combined (X : Matrix (Fin N) (Fin p) ℝ) (Z : Matrix (Fin N) (Fin q) ℝ) :
    Matrix (Fin N) (Fin (p+q)) ℝ :=
  (Matrix.fromCols X Z).submatrix id finSumFinEquiv.symm

/-- `W (β, b) = X β + Z b`: the paper's model `y = Xβ + Zb + σε` is `y = W c + σε` with
`c = (β, b)`. -/
theorem combined_design (X : Matrix (Fin N) (Fin p) ℝ) (Z : Matrix (Fin N) (Fin q) ℝ)
    (β : Fin p → ℝ) (b : Fin q → ℝ) :
    combined X Z *ᵥ (Fin.append β b) = X *ᵥ β+Z *ᵥ b := by
  have h : combined X Z *ᵥ (Fin.append β b) = Matrix.fromCols X Z *ᵥ Sum.elim β b := by
    ext i
    simp only [combined,Matrix.mulVec,dotProduct,Matrix.submatrix_apply,id_eq]
    rw [← (finSumFinEquiv (m := p) (n := q)).sum_comp]
    apply Finset.sum_congr rfl
    intro j _
    rw [Equiv.symm_apply_apply]
    rcases j with j | j <;> simp [Fin.append_left,Fin.append_right]
  rw [h,Matrix.fromCols_mulVec,Sum.elim_comp_inl,Sum.elim_comp_inr]

/-- The projection of the formal statement is the paper's `R = I − [X, Z][X, Z]⁺`. -/
theorem combined_noiseProjection (X : Matrix (Fin N) (Fin p) ℝ) (Z : Matrix (Fin N) (Fin q) ℝ) :
    noiseProjection (combined X Z) (noFixed N) = residualMatrix (Matrix.fromCols X Z) := by
  have he : Matrix.fromCols (combined X Z) (noFixed N) =
      (Matrix.fromCols X Z).submatrix id
        ((Equiv.sumEmpty (Fin (p+q)) (Fin 0)).trans finSumFinEquiv.symm) := by
    ext i j
    rcases j with j | j
    · rfl
    · exact j.elim0
  rw [noiseProjection,he,RMarks.residualMatrix_reindex]

end TildeCalibration
end P0
