import Paper0.ProfileFittedRanks
import Paper0.AssembledProfilePercentile

/-! **Theorem `thm:whole-profile` for the actual fitted test.**

The actual test of the printed theorem on the complete profile layout
`Fin n × Fin d` (`n` profiles of size `d`, arbitrary group intercept columns
`load`, constant within each profile):

* the response is `y = β₀ + β₁ x + Σ_l Z_l c_l + u` with arbitrary realised
  group intercepts `c` (`response`);
* the fixed-prediction ordering is `bhat₀ + bhat₁ x` at the fitted coefficients
  (`prediction`); the relative scales use the type 7 central 90% range of the
  fitted values of all observations (`fittedWeight`); the grid is the set of
  fitted values of the `d` profile positions;
* `R` is the residual projection of `[X, Z]`, `σ̃ = ‖R y‖/√r` with `r` the
  residual rank (`residualScale`);
* the primary grid vector is `n_obs^{-1/2} σᵀ R y / σ̃` (`primaryRaw` before
  the factor `1/σ̃`), the profile scores are `n_obs^{-1/2} ĉ_gᵀ (R y)_g / σ̃`
  with projected weights `ĉ = R σ` (`score` before the factor);
* secondary row `b` is `Σ_g ξ_{bg} ψ̂_g` for multipliers `ξ`; the experiment
  is the data law times iid multipliers (`experiment`), and `pvalue` is the
  minimum-`p` value over the statistic columns `T`.

On the event `σ̃ ≠ 0`, `bhat₁ > 0`, with at least twenty profiles, the actual
`p`-value equals the one of the ideal rows `C u_g` (`pvalue_eq`), where `C`
stacks `(P_d f)ᵀ/√d` (`gridMatrix`).  This gives `agree` for
`P0.ProfileFittedRanks.transfer`. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped ENNReal
namespace P0.AssembledProfile
open ResidualProcesses GeneralProjection ProfileScores ProfileValidity ProfileMultiplier
  ProfileRanks WholeProfile WeakRankContinuity FiniteGaussianLaws AssembledProfilePercentile
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {d : ℕ} {Col : Type*} [Fintype Col] [DecidableEq Col]

section Stage
variable {n : ℕ} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- True coefficients: intercept `β₀`, slope `β₁`, realised group intercepts `c`. -/
def coefficients (β₀ β₁ : ℝ) (c : Λ → ℝ) : Bool ⊕ Λ → ℝ :=
  Sum.elim (fun j ↦ if j then β₁ else β₀) c

/-- Fixed prediction `bhat₀ + bhat₁ x` at profile position `h`. -/
def prediction (x : Fin d → ℝ) (β : Bool → ℝ) (h : Fin d) : ℝ := β false + β true * x h

/-- Fitted weight of column `i.1` at the grid threshold of profile position `i.2`;
the relative scale uses the central range of the fitted values of all
observations, listed by `obs`. -/
noncomputable def fittedWeight (x : Fin d → ℝ) (obs : Fin (d*n) ≃ Fin n × Fin d)
    (col : Col → ProfileGrid.Column) (β : Bool → ℝ) (i : Col × Fin d) (p : Fin n × Fin d) : ℝ :=
  ProfileGrid.weight (col i.1) (centralRange (fun j ↦ prediction x β (obs j).2))
    (prediction x β p.2) (prediction x β i.2)

/-- Residual standard deviation `‖R y‖/√r`, `r` the residual rank. -/
noncomputable def residualScale {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I]
    [DecidableEq K] (A : Matrix I K ℝ) (y : I → ℝ) : ℝ :=
  √(((residualMatrix A *ᵥ y) ⬝ᵥ (residualMatrix A *ᵥ y)) / ((residualMatrix A).rank : ℝ))

/-- Score of profile `g` before division by `σ̃`. -/
noncomputable def score (x : Fin d → ℝ) (load : Fin n → Λ → ℝ) (obs : Fin (d*n) ≃ Fin n × Fin d)
    (col : Col → ProfileGrid.Column) (β : Bool → ℝ) (y : Fin n × Fin d → ℝ)
    (g : Fin n) (i : Col × Fin d) : ℝ :=
  (√((n:ℝ)*d))⁻¹ * ∑ h, (residualMatrix (RepeatedLayout.design x load) *ᵥ
    fittedWeight x obs col β i) (g,h) * (residualMatrix (RepeatedLayout.design x load) *ᵥ y) (g,h)

/-- Primary grid vector before division by `σ̃`. -/
noncomputable def primaryRaw (x : Fin d → ℝ) (load : Fin n → Λ → ℝ)
    (obs : Fin (d*n) ≃ Fin n × Fin d) (col : Col → ProfileGrid.Column) (β : Bool → ℝ)
    (y : Fin n × Fin d → ℝ) (i : Col × Fin d) : ℝ :=
  (√((n:ℝ)*d))⁻¹ * ∑ p, fittedWeight x obs col β i p *
    (residualMatrix (RepeatedLayout.design x load) *ᵥ y) p

/-- The minimum-`p` value of the actual test, from multipliers `ξ`. -/
noncomputable def pvalue {S : Type*} [Fintype S] [Nonempty S] (x : Fin d → ℝ)
    (load : Fin n → Λ → ℝ) (obs : Fin (d*n) ≃ Fin n × Fin d) (col : Col → ProfileGrid.Column)
    (β : Bool → ℝ) (y : Fin n × Fin d → ℝ) (T : (Col × Fin d → ℝ) → (S → ℝ)) {B : ℕ}
    (ξ : Fin B → Fin n → ℝ) : ℝ :=
  let s := residualScale (RepeatedLayout.design x load) y
  ScaleRankLaw.pvalue B (T (s⁻¹ • primaryRaw x load obs col β y),
    fun b ↦ T (multiplierSum (fun g ↦ s⁻¹ • score x load obs col β y g) (ξ b)))

/-- The deterministic profile weight `f` of column `i.1` at position `i.2`. -/
noncomputable def profileWeight (x : Fin d → ℝ) (col : Col → ProfileGrid.Column)
    (i : Col × Fin d) (h : Fin d) : ℝ :=
  ProfileGrid.weight (col i.1) (profileRange x) (x h) (x i.2)

/-- `C`: the rows `(P_d f)ᵀ/√d`. -/
noncomputable def gridMatrix (x : Fin d → ℝ) (col : Col → ProfileGrid.Column) :
    Matrix (Col × Fin d) (Fin d) ℝ :=
  fun i h ↦ (√(d:ℝ))⁻¹ * RepeatedLayout.contrast x (profileWeight x col i) h

theorem rank_zero {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℝ) (h : M.rank = 0) :
    M = 0 := by
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
  ext i j
  have := congrFun (congrArg (fun f ↦ f (Pi.single j 1)) h) i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using this

/-- A zero residual standard deviation means a zero residual. -/
theorem residual_zero {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
    (A : Matrix I K ℝ) (y : I → ℝ) (h : residualScale A y = 0) : residualMatrix A *ᵥ y = 0 := by
  set v := residualMatrix A *ᵥ y
  have hq : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg (fun i _ ↦ mul_self_nonneg (v i))
  rcases Nat.eq_zero_or_pos (residualMatrix A).rank with hr | hr
  · simp [v, rank_zero _ hr]
  · have hle := Real.sqrt_eq_zero'.mp h
    have hpos : (0:ℝ) < (residualMatrix A).rank := by exact_mod_cast hr
    have h0 : v ⬝ᵥ v = 0 := le_antisymm (by
      have := (div_le_iff₀ hpos).mp hle; simpa using this) hq
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (v i))).mp h0 i
      (Finset.mem_univ _)
    simpa using this

/-- The scores sum to the primary vector, because `R` is a symmetric projection. -/
theorem primary_sum (x : Fin d → ℝ) (load : Fin n → Λ → ℝ) (obs : Fin (d*n) ≃ Fin n × Fin d)
    (col : Col → ProfileGrid.Column) (β : Bool → ℝ) (y : Fin n × Fin d → ℝ) :
    primaryRaw x load obs col β y = ∑ g, score x load obs col β y g := by
  funext i
  set R := residualMatrix (RepeatedLayout.design x load)
  set w := fittedWeight x obs col β i
  have proj : w ⬝ᵥ (R *ᵥ y) = (R *ᵥ w) ⬝ᵥ (R *ᵥ y) := by
    calc w ⬝ᵥ (R *ᵥ y) = w ⬝ᵥ (R *ᵥ (R *ᵥ y)) := by
            rw [Matrix.mulVec_mulVec, residual_matrix_idempotent]
      _ = (w ᵥ* R) ⬝ᵥ (R *ᵥ y) := Matrix.dotProduct_mulVec _ _ _
      _ = (R *ᵥ w) ⬝ᵥ (R *ᵥ y) := by
            rw [← Matrix.mulVec_transpose, residual_matrix_symmetric]
  simp only [primaryRaw, score, Finset.sum_apply]
  rw [← Finset.mul_sum, ← Fintype.sum_prod_type']
  exact congrArg _ proj

/-- **Fitted score identity.** With at least twenty profiles and a positive
fitted slope, each fitted profile score is the ideal score `C u_g/√n`. -/
theorem score_eq (x : Fin d → ℝ) (load : Fin n → Λ → ℝ) (obs : Fin (d*n) ≃ Fin n × Fin d)
    (col : Col → ProfileGrid.Column) (β : Bool → ℝ) (hβ : 0 < β true) (coef : Bool ⊕ Λ → ℝ)
    (u : Fin n × Fin d → ℝ) (hd : 0 < d) (hn : 20 ≤ n) (g : Fin n) :
    score x load obs col β (RepeatedLayout.design x load *ᵥ coef + u) g =
      fun i ↦ (√(n:ℝ))⁻¹ * (gridMatrix x col *ᵥ fun h ↦ u (g,h)) i := by
  funext i
  have key := ProfileGrid.fitted_score (fun j ↦ (obs j).2) (type7 1 _ (lower_index hd hn))
    (type7 19 _ (upper_index hd hn)) x load (β false) (β true) hβ coef u (col i.1) i.2 g
  dsimp only at key
  have hr : centralRange (fun j ↦ prediction x β (obs j).2) =
      ProfileGrid.span (type7 1 _ (lower_index hd hn)) (type7 19 _ (upper_index hd hn))
        ((fun h ↦ β false + β true * x h) ∘ fun j ↦ (obs j).2) := range_span hd hn _
  have hx : ProfileGrid.span (type7 1 _ (lower_index hd hn)) (type7 19 _ (upper_index hd hn))
      (x ∘ fun j ↦ (obs j).2) = profileRange x :=
    (range_span hd hn _).symm.trans (range_stable x obs hd hn)
  rw [hx] at key
  have hsum : (∑ h, (residualMatrix (RepeatedLayout.design x load) *ᵥ
      fittedWeight x obs col β i) (g,h) * (residualMatrix (RepeatedLayout.design x load) *ᵥ
      (RepeatedLayout.design x load *ᵥ coef + u)) (g,h)) =
      ∑ h, RepeatedLayout.contrast x (profileWeight x col i) h * u (g,h) := by
    unfold fittedWeight; rw [hr]; exact key
  simp only [score]
  rw [hsum, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv, mul_assoc]
  congr 1
  simp only [Matrix.mulVec, dotProduct, gridMatrix, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro h _; ring

/-- If `σ̃ = 0` every ideal profile score vanishes (no slope condition). -/
theorem ideal_zero (x : Fin d → ℝ) (load : Fin n → Λ → ℝ) (col : Col → ProfileGrid.Column)
    (coef : Bool ⊕ Λ → ℝ) (u : Fin n × Fin d → ℝ)
    (h : residualScale (RepeatedLayout.design x load) (RepeatedLayout.design x load *ᵥ coef + u) = 0)
    (g : Fin n) : gridMatrix x col *ᵥ (fun h ↦ u (g,h)) = 0 := by
  have hz := residual_zero _ _ h
  funext i
  have key := RepeatedLayout.observed x (profileWeight x col i) load coef u g
  dsimp only at key
  rw [hz] at key
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at key
  simp only [Matrix.mulVec, dotProduct, gridMatrix, Pi.zero_apply, mul_assoc, ← Finset.mul_sum,
    ← key, mul_zero]

/-- **Agreement of the actual and ideal `p`-values** on `σ̃ ≠ 0`, `bhat₁ > 0`,
`n ≥ 20`, for every positively homogeneous statistic vector. -/
theorem pvalue_eq {S : Type*} [Fintype S] [Nonempty S] (x : Fin d → ℝ) (load : Fin n → Λ → ℝ)
    (obs : Fin (d*n) ≃ Fin n × Fin d) (col : Col → ProfileGrid.Column) (β : Bool → ℝ)
    (hβ : 0 < β true) (coef : Bool ⊕ Λ → ℝ) (u : Fin n × Fin d → ℝ) (hd : 0 < d) (hn : 20 ≤ n)
    (hs : residualScale (RepeatedLayout.design x load) (RepeatedLayout.design x load *ᵥ coef + u) ≠ 0)
    (T : (Col × Fin d → ℝ) → (S → ℝ)) (hom : ∀ a : ℝ, 0 < a → ∀ v, T (a • v) = a • T v)
    {B : ℕ} (ξ : Fin B → Fin n → ℝ) :
    pvalue x load obs col β (RepeatedLayout.design x load *ᵥ coef + u) T ξ =
      ScaleRankLaw.pvalue B (T (fun i ↦ ∑ g, (√(n:ℝ))⁻¹ * (gridMatrix x col *ᵥ fun h ↦ u (g,h)) i),
        fun b ↦ T (multiplierSum (fun g i ↦ (√(n:ℝ))⁻¹ * (gridMatrix x col *ᵥ fun h ↦ u (g,h)) i)
          (ξ b))) := by
  set s := residualScale (RepeatedLayout.design x load) (RepeatedLayout.design x load *ᵥ coef + u)
  have hpos : 0 < s⁻¹ := inv_pos.mpr (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs))
  have hsc := score_eq x load obs col β hβ coef u hd hn
  have hprim : s⁻¹ • primaryRaw x load obs col β (RepeatedLayout.design x load *ᵥ coef + u) =
      s⁻¹ • fun i ↦ ∑ g, (√(n:ℝ))⁻¹ * (gridMatrix x col *ᵥ fun h ↦ u (g,h)) i := by
    rw [primary_sum]; congr 1; funext i; simp only [Finset.sum_apply, hsc]
  have hsec b : multiplierSum (fun g ↦ s⁻¹ • score x load obs col β
      (RepeatedLayout.design x load *ᵥ coef + u) g) (ξ b) = s⁻¹ • multiplierSum
      (fun g i ↦ (√(n:ℝ))⁻¹ * (gridMatrix x col *ᵥ fun h ↦ u (g,h)) i) (ξ b) := by
    funext i; simp only [multiplierSum, hsc, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro g _; ring
  have e1 : T (s⁻¹ • primaryRaw x load obs col β (RepeatedLayout.design x load *ᵥ coef + u)) =
      fun j ↦ s⁻¹ * T (fun i ↦ ∑ g, (√(n:ℝ))⁻¹ * (gridMatrix x col *ᵥ fun h ↦ u (g,h)) i) j := by
    rw [hprim, hom _ hpos]; rfl
  have e2 : (fun b ↦ T (multiplierSum (fun g ↦ s⁻¹ • score x load obs col β
      (RepeatedLayout.design x load *ᵥ coef + u) g) (ξ b))) = fun b j ↦ s⁻¹ * T (multiplierSum
      (fun g i ↦ (√(n:ℝ))⁻¹ * (gridMatrix x col *ᵥ fun h ↦ u (g,h)) i) (ξ b)) j := by
    funext b; rw [hsec, hom _ hpos]; rfl
  show ScaleRankLaw.pvalue B (T (s⁻¹ • primaryRaw x load obs col β
    (RepeatedLayout.design x load *ᵥ coef + u)), fun b ↦ T (multiplierSum (fun g ↦ s⁻¹ • score x
    load obs col β (RepeatedLayout.design x load *ᵥ coef + u) g) (ξ b))) = _
  rw [e1, e2]
  exact ProfileGrid.scaled_pvalue B _ _ _ hpos
end Stage

section Sequence
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℕ → Type*} [∀ n, Fintype (L n)] [∀ n, DecidableEq (L n)]
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- The response `β₀ + β₁ x + Σ_l Z_l c_l + u` of the layout at stage `n`; the
realised group intercepts `c` are arbitrary. -/
noncomputable def response (x : Fin d → ℝ) (load : ∀ n, Fin n → L n → ℝ) (β₀ β₁ : ℝ)
    (c : ∀ n, Ω → L n → ℝ) (U : Rows Ω (Fin d)) (n : ℕ) (ω : Ω) : Fin n × Fin d → ℝ :=
  RepeatedLayout.design x (load n) *ᵥ coefficients β₀ β₁ (c n ω) + fun p ↦ U n p.1 ω p.2

/-- `B` independent rows of `n` iid multipliers with law `μ`. -/
noncomputable def draws (B n : ℕ) : Measure (Fin B → Fin n → ℝ) :=
  Measure.pi fun _ : Fin B ↦ Measure.pi fun _ : Fin n ↦ μ

instance draws_prob (B n : ℕ) : IsProbabilityMeasure (draws μ B n) := by
  unfold draws; infer_instance

/-- The actual Monte Carlo experiment: the data and independent multipliers. -/
noncomputable def experiment (P : Measure Ω) (B n : ℕ) : Measure (Ω × (Fin B → Fin n → ℝ)) :=
  P.prod (draws μ B n)

instance experiment_prob (P : Measure Ω) [IsProbabilityMeasure P] (B n : ℕ) :
    IsProbabilityMeasure (experiment μ P B n) := by
  unfold experiment; infer_instance

theorem experiment_fst (P : Measure Ω) [IsProbabilityMeasure P] (B n : ℕ) :
    (experiment μ P B n).map Prod.fst = P := by
  simp [experiment, Measure.map_fst_prod]

/-- The rejection event of the actual test at level `α`. -/
def rejection {S : Type*} [Fintype S] [Nonempty S] (x : Fin d → ℝ) (load : ∀ n, Fin n → L n → ℝ)
    (β₀ β₁ : ℝ) (c : ∀ n, Ω → L n → ℝ) (U : Rows Ω (Fin d))
    (obs : ∀ n, Fin (d*n) ≃ Fin n × Fin d) (col : Col → ProfileGrid.Column)
    (bhat : ℕ → Ω → Bool → ℝ) (T : (Col × Fin d → ℝ) → (S → ℝ)) (n B : ℕ) (α : ℝ) :
    Set (Ω × (Fin B → Fin n → ℝ)) :=
  {z | pvalue x (load n) (obs n) col (bhat n z.1) (response x load β₀ β₁ c U n z.1) T z.2 ≤ α}

/-- The multiplier experiment has the law of the data with conditionally iid
rows from the multiplier kernel. -/
theorem draws_law {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (a : Ω → Fin n → ι → ℝ) (ha : ∀ g i, Measurable (fun ω ↦ a ω g i))
    (B : ℕ) (S : Set (Ω × (Fin B → ι → ℝ))) (hS : MeasurableSet S) :
    (experiment μ P B n).real {z | (z.1, fun b ↦ multiplierSum (a z.1) (z.2 b)) ∈ S} =
      (P ⊗ₘ VectorReferenceKernel.rows (multiplierKernel μ a ha) B).real S := by
  let F : Ω × (Fin B → Fin n → ℝ) → Ω × (Fin B → ι → ℝ) :=
    fun z ↦ (z.1, fun b ↦ multiplierSum (a z.1) (z.2 b))
  have hF : Measurable F := by
    refine measurable_fst.prodMk (Measurable.of_eval fun b ↦ ?_)
    have h := (multiplierSum_joint_measurable a ha).comp (((measurable_pi_apply b).comp
      measurable_snd).prodMk (measurable_fst (α := Ω) (β := Fin B → Fin n → ℝ)))
    exact h
  have hG (ω : Ω) : Measurable (fun ξ : Fin B → Fin n → ℝ ↦ fun b ↦ multiplierSum (a ω) (ξ b)) :=
    Measurable.of_eval fun b ↦ (multiplierSum_measurable (a ω)).comp (measurable_pi_apply b)
  change (experiment μ P B n).real (F ⁻¹' S) = _
  simp only [Measure.real, experiment]
  congr 1
  rw [Measure.prod_apply (hF hS), Measure.compProd_apply hS]
  apply lintegral_congr; intro ω
  rw [VectorReferenceKernel.rows_apply, multiplierKernel_apply, multiplierLaw,
    show Measure.pi (fun _ : Fin B ↦ (Measure.pi fun _ : Fin n ↦ μ).map (multiplierSum (a ω))) =
      (draws μ B n).map (fun ξ b ↦ multiplierSum (a ω) (ξ b)) from
      (Measure.pi_map_pi (fun _ ↦ (multiplierSum_measurable (a ω)).aemeasurable)).symm,
    Measure.map_apply (hG ω) (measurable_prodMk_left hS)]
  rfl

/-- **Instance of `P0.ProfileFittedRanks.transfer`.** For any number of draws
`Bs n`, a limit `p` of the ideal rejection probability (as supplied by
`P0.ProfileRanks.projected_ranks`) is the limit of the rejection probability
of the actual fitted test.  `hz` comes from `zero_radius`, `agree` from
`pvalue_eq`; the probability `hs` of a nonpositive fitted slope is an input. -/
theorem fitted_tendsto {S : Type*} [Fintype S] [Nonempty S]
    (U : Rows Ω (Fin d)) (hm : ∀ n g, Measurable (U n g))
    (hi : ∀ n, iIndepFun (U n) P) (hc : ∀ n g h, (∫ ω, U n g ω h ∂P) = 0)
    (moments : ∀ t : Fin d → ℝ, ∃ M : ℝ, ∀ n g,
      Integrable (fun ω ↦ |contrast t (U n g ω)|^4) P ∧ (∫ ω, |contrast t (U n g ω)|^4 ∂P) ≤ M)
    (V : Matrix (Fin d) (Fin d) ℝ) (hV : V.PosSemidef)
    (cov : ∀ k l, Tendsto (fun n : ℕ ↦ (∑ g, ∫ ω, U n g ω k * U n g ω l ∂P)/(n:ℝ))
      atTop (𝓝 (V k l)))
    (hμ0 : ∫ s, s ∂μ = 0) (hμ2 : ∫ s, s^2 ∂μ = 1)
    (x : Fin d → ℝ) (hd : 0 < d) (load : ∀ n, Fin n → L n → ℝ) (β₀ β₁ : ℝ)
    (c : ∀ n, Ω → L n → ℝ) (obs : ∀ n, Fin (d*n) ≃ Fin n × Fin d)
    (col : Col → ProfileGrid.Column) (bhat : ℕ → Ω → Bool → ℝ)
    (T : (Col × Fin d → ℝ) → (S → ℝ)) (hT : Continuous T)
    (hom : ∀ a : ℝ, 0 < a → ∀ v, T (a • v) = a • T v)
    (ha : ∀ s, NullSingletonClass ((centeredLaw (gridMatrix x col * V *
      (gridMatrix x col).transpose)).map (fun v ↦ T v s)))
    (hs : Tendsto (fun n ↦ P.real {ω | bhat n ω true ≤ 0}) atTop (𝓝 0))
    (Bs : ℕ → ℕ) (α p : ℝ)
    (lim : Tendsto (fun n ↦ (P ⊗ₘ VectorReferenceKernel.rows
      (reference μ (fun n g ω ↦ gridMatrix x col *ᵥ U n g ω) (grid_measurable _ U hm) n) (Bs n)).real
      {z | ScaleRankLaw.pvalue (Bs n) (T (primary (fun n g ω ↦ gridMatrix x col *ᵥ U n g ω) n z.1),
        fun b ↦ T (z.2 b)) ≤ α}) atTop (𝓝 p)) :
    Tendsto (fun n ↦ (experiment μ P (Bs n) n).real
      (rejection x load β₀ β₁ c U obs col bhat T n (Bs n) α)) atTop (𝓝 p) := by
  set C := gridMatrix x col
  set Y : Rows Ω (Col × Fin d) := fun n g ω ↦ C *ᵥ U n g ω
  have hmY := grid_measurable C U hm
  obtain ⟨_, hi', hc', h2, moments'⟩ := ProfileDesign.projected_inputs C U hm hi hc moments
  have hK : (C*V*C.transpose).PosSemidef := by simpa using hV.mul_mul_conjTranspose_same C
  obtain ⟨hp, -, -⟩ := calibration Y hmY hi' hc' moments' _ hK
    (ProfileDesign.projected_covariance C U h2 V cov) μ hμ0 hμ2
  have hm' n : Measurable (primary Y n) := Measurable.of_eval (fun i ↦ Finset.measurable_sum _
    (fun g _ ↦ ((measurable_pi_apply i).comp (hmY n g)).const_mul _))
  have hl : LawConverges (fun _ ↦ P) (primary Y) (centeredLaw (C*V*C.transpose)) :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun n ↦ (hm' n).aemeasurable) measurable_id.aemeasurable).mp hp
  let s₀ : S := Classical.arbitrary S
  let σ : ℕ → Ω → ℝ := fun n ω ↦
    residualScale (RepeatedLayout.design x (load n)) (response x load β₀ β₁ c U n ω)
  have hz := ProfileFittedRanks.zero_radius P (primary Y) hm' _ hl (fun v ↦ T v s₀)
    ((continuous_apply s₀).comp hT).measurable (ha s₀) σ (fun n ω h0 ↦ by
      funext i
      have e g := congrFun (ideal_zero x (load n) col (coefficients β₀ β₁ (c n ω))
        (fun p ↦ U n p.1 ω p.2) h0 g) i
      simp only [primary, normalized, Pi.zero_apply]
      exact Finset.sum_eq_zero fun g _ ↦ by simp only [Y]; rw [e g, Pi.zero_apply, mul_zero])
  let fit : (n : ℕ) → Set (Ω × (Fin (Bs n) → Fin n → ℝ)) :=
    fun n ↦ rejection x load β₀ β₁ c U obs col bhat T n (Bs n) α
  let SS : (n : ℕ) → Set (Ω × (Fin (Bs n) → (Col × Fin d) → ℝ)) := fun n ↦
    {w | ScaleRankLaw.pvalue (Bs n) (T (primary Y n w.1), fun b ↦ T (w.2 b)) ≤ α}
  have hS n : MeasurableSet (SS n) :=
    measurableSet_le ((ScaleRankLaw.pvalue_measurable _).comp
      ((hT.measurable.comp ((hm' n).comp measurable_fst)).prodMk
        (Measurable.of_eval fun b ↦ hT.measurable.comp
          ((measurable_pi_apply b).comp measurable_snd)))) measurable_const
  let ideal : (n : ℕ) → Set (Ω × (Fin (Bs n) → Fin n → ℝ)) := fun n ↦
    {z | (z.1, fun b ↦ multiplierSum (fun g ↦ normalized Y n g z.1) (z.2 b)) ∈ SS n}
  let ideal' : (n : ℕ) → Set (Ω × (Fin (Bs n) → Fin n → ℝ)) := fun n ↦
    if 20 ≤ n then ideal n else fit n
  have lim' : Tendsto (fun n ↦ (experiment μ P (Bs n) n).real (ideal' n)) atTop (𝓝 p) := by
    refine lim.congr' ?_
    filter_upwards [eventually_ge_atTop 20] with n hn
    rw [show ideal' n = ideal n from if_pos hn]
    exact (draws_law μ P (fun ω g ↦ normalized Y n g ω)
      (fun g i ↦ ((measurable_pi_apply i).comp (hmY n g)).const_mul _) (Bs n) _ (hS n)).symm
  have agree : ∀ n z, σ n z.1 ≠ 0 → 0 < bhat n z.1 true → (z ∈ fit n ↔ z ∈ ideal' n) := by
    intro n z hσ hβ
    by_cases hn : 20 ≤ n
    · rw [show ideal' n = ideal n from if_pos hn]
      have e : pvalue x (load n) (obs n) col (bhat n z.1) (response x load β₀ β₁ c U n z.1) T z.2 =
          ScaleRankLaw.pvalue (Bs n) (T (fun i ↦ ∑ g, (√(n:ℝ))⁻¹ *
            (gridMatrix x col *ᵥ fun h ↦ U n g z.1 h) i),
          fun b ↦ T (multiplierSum (fun g i ↦ (√(n:ℝ))⁻¹ *
            (gridMatrix x col *ᵥ fun h ↦ U n g z.1 h) i) (z.2 b))) :=
        pvalue_eq x (load n) (obs n) col (bhat n z.1) hβ (coefficients β₀ β₁ (c n z.1))
          (fun p ↦ U n p.1 z.1 p.2) hd hn hσ T hom z.2
      exact iff_of_eq (congrArg (· ≤ α) e)
    · rw [show ideal' n = fit n from if_neg hn]
  exact ProfileFittedRanks.transfer P (A := fun n ↦ Fin (Bs n) → Fin n → ℝ)
    (fun n ↦ experiment μ P (Bs n) n) (fun n ↦ experiment_fst μ P (Bs n) n) σ
    (fun n ω ↦ bhat n ω true) hz hs fit ideal' agree lim'

/-- Fixed-`B` rank bounds (with `k` statistic columns) and growing-`B` level of
the rejection events `rej n B α` of the multiplier experiment. -/
def Calibration (μ : Measure ℝ) (P : Measure Ω) (k : ℕ)
    (rej : (n B : ℕ) → ℝ → Set (Ω × (Fin B → Fin n → ℝ))) : Prop :=
  (∀ (B : ℕ) (α : ℝ), 0 < α → α < 1 → ∃ p : ℝ,
      max 0 ((⌊α * (B+1 : ℕ)⌋₊ : ℝ) + 1 - k) / (B+1 : ℕ) ≤ p ∧
      p ≤ (⌊α * (B+1 : ℕ)⌋₊ : ℝ) / (B+1 : ℕ) ∧
      Tendsto (fun n ↦ (experiment μ P B n).real (rej n B α)) atTop (𝓝 p)) ∧
  (∀ Bs : ℕ → ℕ, Tendsto Bs atTop atTop → ∀ α : ℝ, 0 < α → α < 1 →
      Tendsto (fun n ↦ (experiment μ P (Bs n) n).real (rej n (Bs n) α)) atTop (𝓝 α))

/-- **Task 1: rank conclusions of the actual fitted test, given `hs`.**
`lim` is `P0.ProfileRanks.projected_ranks`, `hz` is
`P0.ProfileFittedRanks.zero_radius`, `agree` is `pvalue_eq`; they are combined
by `P0.ProfileFittedRanks.transfer`. -/
theorem fitted_calibration {S : Type*} [Fintype S] [Nonempty S]
    (U : Rows Ω (Fin d)) (hm : ∀ n g, Measurable (U n g))
    (hi : ∀ n, iIndepFun (U n) P) (hc : ∀ n g h, (∫ ω, U n g ω h ∂P) = 0)
    (moments : ∀ t : Fin d → ℝ, ∃ M : ℝ, ∀ n g,
      Integrable (fun ω ↦ |contrast t (U n g ω)|^4) P ∧ (∫ ω, |contrast t (U n g ω)|^4 ∂P) ≤ M)
    (V : Matrix (Fin d) (Fin d) ℝ) (hV : V.PosSemidef)
    (cov : ∀ k l, Tendsto (fun n : ℕ ↦ (∑ g, ∫ ω, U n g ω k * U n g ω l ∂P)/(n:ℝ))
      atTop (𝓝 (V k l)))
    (hμ0 : ∫ s, s ∂μ = 0) (hμ2 : ∫ s, s^2 ∂μ = 1)
    (x : Fin d → ℝ) (hd : 0 < d) (load : ∀ n, Fin n → L n → ℝ) (β₀ β₁ : ℝ)
    (c : ∀ n, Ω → L n → ℝ) (obs : ∀ n, Fin (d*n) ≃ Fin n × Fin d)
    (col : Col → ProfileGrid.Column) (bhat : ℕ → Ω → Bool → ℝ)
    (T : (Col × Fin d → ℝ) → (S → ℝ)) (hT : Continuous T)
    (hom : ∀ a : ℝ, 0 < a → ∀ v, T (a • v) = a • T v)
    (ha : ∀ s, NullSingletonClass ((centeredLaw (gridMatrix x col * V *
      (gridMatrix x col).transpose)).map (fun v ↦ T v s)))
    (hs : Tendsto (fun n ↦ P.real {ω | bhat n ω true ≤ 0}) atTop (𝓝 0)) :
    Calibration μ P (Fintype.card S) (rejection x load β₀ β₁ c U obs col bhat T) := by
  have cal := projected_ranks μ (gridMatrix x col) U hm hi hc moments V hV cov hμ0 hμ2 T hT ha
  refine ⟨fun B α h0 h1 ↦ ?_, fun Bs hB α h0 h1 ↦ ?_⟩
  · obtain ⟨p, lo, up, lim⟩ := cal.1 B α h0 h1
    exact ⟨p, lo, up, fitted_tendsto μ U hm hi hc moments V hV cov hμ0 hμ2 x hd load β₀ β₁ c obs
      col bhat T hT hom ha hs (fun _ ↦ B) α p lim⟩
  · exact fitted_tendsto μ U hm hi hc moments V hV cov hμ0 hμ2 x hd load β₀ β₁ c obs
      col bhat T hT hom ha hs Bs α α (cal.2 Bs hB α h0 h1)

end Sequence

end P0.AssembledProfile
