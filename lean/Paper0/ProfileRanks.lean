import Paper0.ProfileDesign

/-! Monte Carlo ranks for the actual product-law multiplier experiment on
independent whole-profile scores. A single continuous vector can contain KS
and root CvM columns together. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped BigOperators Real ENNReal
namespace P0.ProfileRanks
open ResidualProcesses WeakRankFiniteGrid WeakRankContinuity FiniteGaussianLaws
open ProfileMultiplier ProfileValidity ProfileScores WholeProfile
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

theorem multiplierSum_joint_measurable {m : ℕ} (a : Ω → Fin m → ι → ℝ)
    (ha : ∀ g i, Measurable (fun ω ↦ a ω g i)) :
    Measurable (fun z : (Fin m → ℝ) × Ω ↦ multiplierSum (a z.2) z.1) :=
  Measurable.of_eval (fun i ↦ Finset.measurable_sum _ (fun g _ ↦
    ((ha g i).comp measurable_snd).mul ((measurable_pi_apply g).comp measurable_fst)))

/-- The conditional law of the multiplier reference ∑_g ε_g a_g(ω) given the data ω. -/
noncomputable def multiplierKernel {m : ℕ} (a : Ω → Fin m → ι → ℝ)
    (_ha : ∀ g i, Measurable (fun ω ↦ a ω g i)) : Kernel Ω (ι → ℝ) :=
  Kernel.map (Kernel.const Ω (Measure.pi fun _ : Fin m ↦ μ) ×ₖ Kernel.deterministic id measurable_id)
    (fun z : (Fin m → ℝ) × Ω ↦ multiplierSum (a z.2) z.1)

instance multiplierKernel_markov {m : ℕ} (a : Ω → Fin m → ι → ℝ)
    (ha : ∀ g i, Measurable (fun ω ↦ a ω g i)) : IsMarkovKernel (multiplierKernel μ a ha) :=
  Kernel.IsMarkovKernel.map _ (multiplierSum_joint_measurable a ha)

/-- The kernel is the law of the weighted sum at the data. -/
theorem multiplierKernel_apply {m : ℕ} (a : Ω → Fin m → ι → ℝ)
    (ha : ∀ g i, Measurable (fun ω ↦ a ω g i)) (ω : Ω) :
    multiplierKernel μ a ha ω = multiplierLaw μ (a ω) := by
  rw [multiplierKernel, Kernel.map_apply _ (multiplierSum_joint_measurable a ha), Kernel.prod_apply,
    Kernel.const_apply, Kernel.deterministic_apply, Measure.prod_dirac,
    Measure.map_map (multiplierSum_joint_measurable a ha) measurable_prodMk_right]
  rfl


noncomputable def reference (Y : Rows Ω ι) (hm : ∀ n g, Measurable (Y n g)) (n : ℕ) :
    Kernel Ω (ι → ℝ) :=
  multiplierKernel μ (fun ω g ↦ normalized Y n g ω)
    (fun g i ↦ ((measurable_pi_apply i).comp (hm n g)).const_mul _)

instance reference_markov (Y : Rows Ω ι) (hm : ∀ n g, Measurable (Y n g)) (n : ℕ) :
    IsMarkovKernel (reference μ Y hm n) :=
  multiplierKernel_markov μ (fun ω g ↦ normalized Y n g ω) _

noncomputable def primary (Y : Rows Ω ι) (n : ℕ) (ω : Ω) (i : ι) : ℝ :=
  ∑ g, normalized Y n g ω i

variable {P : Measure Ω} [IsProbabilityMeasure P] {S : Type*} [Fintype S] [Nonempty S]

/-- Level of the minimum-p test in the actual Monte Carlo experiment. -/
def Calibrated (P : Measure Ω) (w : ℕ → Ω → ι → ℝ) (L : ℕ → Kernel Ω (ι → ℝ))
    (T : (ι → ℝ) → (S → ℝ)) : Prop :=
    (∀ (B : ℕ) (α : ℝ), 0 < α → α < 1 → ∃ p : ℝ,
      max 0 ((⌊α * (B+1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card S) / (B+1 : ℕ) ≤ p ∧
      p ≤ (⌊α * (B+1 : ℕ)⌋₊ : ℝ) / (B+1 : ℕ) ∧
      Tendsto (fun n ↦ (P ⊗ₘ VectorReferenceKernel.rows (L n) B).real
        {z | ScaleRankLaw.pvalue B (T (w n z.1), fun b ↦ T (z.2 b)) ≤ α})
        atTop (𝓝 p)) ∧
    (∀ B : ℕ → ℕ, Tendsto B atTop atTop → ∀ α : ℝ, 0 < α → α < 1 →
      Tendsto (fun n ↦ (P ⊗ₘ VectorReferenceKernel.rows (L n) (B n)).real
        {z | ScaleRankLaw.pvalue (B n) (T (w n z.1), fun b ↦ T (z.2 b)) ≤ α})
        atTop (𝓝 α))

/-- Whole-profile moments imply the fixed-draw min-p bounds and exact
asymptotic size for growing draws, for any prespecified statistic columns
whose limiting marginals have no atoms. -/
theorem rank_calibration (Y : Rows Ω ι) (hm : ∀ n g, Measurable (Y n g))
    (hi : ∀ n, iIndepFun (Y n) P) (hc : ∀ n g i, (∫ ω, Y n g ω i ∂P) = 0)
    (moments : ∀ t : ι → ℝ, ∃ M : ℝ, ∀ n g, Integrable (fun ω ↦ |contrast t (Y n g ω)|^4) P ∧
      (∫ ω, |contrast t (Y n g ω)|^4 ∂P) ≤ M)
    (K : Matrix ι ι ℝ) (hK : K.PosSemidef)
    (cov : ∀ i j, Tendsto (fun n : ℕ ↦ (∑ g, ∫ ω, Y n g ω i * Y n g ω j ∂P)/(n:ℝ))
      atTop (𝓝 (K i j)))
    (hμ0 : ∫ s, s ∂μ = 0) (hμ2 : ∫ s, s^2 ∂μ = 1)
    (T : (ι → ℝ) → (S → ℝ)) (hT : Continuous T)
    (ha : ∀ s, NullSingletonClass ((centeredLaw K).map (fun x ↦ T x s))) :
    Calibrated P (primary Y) (reference μ Y hm) T := by
  obtain ⟨hp, _, hs⟩ := calibration Y hm hi hc moments K hK cov μ hμ0 hμ2
  have hm' n : Measurable (primary Y n) := Measurable.of_eval (fun i ↦ Finset.measurable_sum _
    (fun g _ ↦ ((measurable_pi_apply i).comp (hm n g)).const_mul _))
  have hl : LawConverges (fun _ ↦ P) (primary Y) (centeredLaw K) :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun n ↦ (hm' n).aemeasurable) measurable_id.aemeasurable).mp hp
  have hk : ConditionalBL (fun _ ↦ P) (fun n ω ↦ reference μ Y hm n ω) (centeredLaw K) := by
    have eq n ω : reference μ Y hm n ω = multiplierLaw μ (fun g ↦ normalized Y n g ω) :=
      multiplierKernel_apply μ (fun ω g ↦ normalized Y n g ω) _ ω
    simpa only [eq] using hs
  let weights : Unit → ℝ := 0
  have hw : ∀ ε : ℝ, 0 < ε → Tendsto (fun _n : ℕ ↦ P {ω : Ω | ε < dist weights weights}) atTop (𝓝 0) := by
    intro ε hε
    simp [not_lt_of_ge hε.le]
  obtain ⟨_, _, fixed, growing⟩ := stat_calibration
    (fun z : (Unit → ℝ) × (ι → ℝ) ↦ T z.2) (hT.comp continuous_snd)
    (centeredLaw K) weights ha (fun _ ↦ P) (primary Y) hm' (fun _ _ ↦ weights)
    (fun _ ↦ measurable_const) hw (reference μ Y hm) hl hk
  refine ⟨?_, growing⟩
  intro B α hα hα'
  obtain ⟨hlim,hlo,hup⟩ := fixed B α hα hα'
  exact ⟨_,hlo,hup,hlim⟩
/-- Measurability of each raw profile after multiplication by the fixed grid
matrix. -/
theorem grid_measurable {D : Type*} [Fintype D] (C : Matrix ι D ℝ) (U : Rows Ω D)
    (hm : ∀ n g, Measurable (U n g)) (n) (g : Fin n) :
    Measurable (fun ω ↦ C *ᵥ U n g ω) := Measurable.of_eval (fun i ↦
    Finset.measurable_sum _ (fun k _ ↦ ((measurable_pi_apply k).comp (hm n g)).const_mul (C i k)))

/-- The repeated-profile test from the raw error vectors. Taking C to be
the repeated profile grid contrasts divided by sqrt(d) gives the covariance
printed in the paper. No Gaussian or empirical-covariance hypothesis. -/
theorem projected_ranks {D : Type*} [Fintype D] [DecidableEq D]
    (C : Matrix ι D ℝ) (U : Rows Ω D) (hm : ∀ n g, Measurable (U n g))
    (hi : ∀ n, iIndepFun (U n) P) (hc : ∀ n g h, (∫ ω, U n g ω h ∂P) = 0)
    (moments : ∀ t : D → ℝ, ∃ M : ℝ, ∀ n g, Integrable (fun ω ↦ |contrast t (U n g ω)|^4) P ∧
      (∫ ω, |contrast t (U n g ω)|^4 ∂P) ≤ M)
    (V : Matrix D D ℝ) (hV : V.PosSemidef)
    (cov : ∀ k l, Tendsto (fun n : ℕ ↦ (∑ g, ∫ ω, U n g ω k * U n g ω l ∂P)/(n:ℝ))
      atTop (𝓝 (V k l)))
    (hμ0 : ∫ s, s ∂μ = 0) (hμ2 : ∫ s, s^2 ∂μ = 1)
    (T : (ι → ℝ) → (S → ℝ)) (hT : Continuous T)
    (ha : ∀ s, NullSingletonClass ((centeredLaw (C*V*C.transpose)).map (fun x ↦ T x s))) :
    Calibrated P (primary (fun n g ω ↦ C *ᵥ U n g ω))
      (reference μ (fun n g ω ↦ C *ᵥ U n g ω) (grid_measurable C U hm)) T := by
  obtain ⟨_, hi', hc', h2, moments'⟩ := ProfileDesign.projected_inputs C U hm hi hc moments
  have hK : (C*V*C.transpose).PosSemidef := by simpa using hV.mul_mul_conjTranspose_same C
  exact rank_calibration μ _ (grid_measurable C U hm) hi' hc' moments' _ hK
    (ProfileDesign.projected_covariance C U h2 V cov) hμ0 hμ2 T hT ha
end P0.ProfileRanks
