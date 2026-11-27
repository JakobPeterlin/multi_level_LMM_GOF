import ResidualProcesses.GeneralScaleKernel
import ResidualProcesses.GeneralDiagnosticCoupling
import ResidualProcesses.GaussianContractionContinuity
import ResidualProcesses.ScaleUnconditionalCalibration

/-! General fitted-diagnostic calibration from the manuscript's explicit
small-offset/small-extra-variance condition and core nondegeneracy. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal MatrixOrder

namespace ResidualProcesses
namespace GeneralScaleCalibration

open ProjectedLikelihood LikelihoodSummaries GaussianSubspaces MLPrediction
  ProjectedStatisticKernel RandomLMMKernels ProjectedRadialProcess FiniteGridStatistics

set_option maxHeartbeats 1200000

/-- The actual primary/secondary joint scale experiment is calibrated
under (GC)/(PN), Gaussian errors, rank and noise consistency. Conditional
laws and all coupling/continuity/atomlessness conclusions are derived.
This theorem does not assert that a particular fitted design satisfies (GC). -/
theorem general_scale_calibration {Ω J : Type*} [Fintype J] [Nonempty J] [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (N q : ℕ → ℕ) (p : ℕ) (hN : ∀ n, 0 < N n) (hNlim : Tendsto N atTop atTop)
    (Z : (n : ℕ) → Matrix (Fin (N n)) (Fin (q n)) ℝ)
    (X : (n : ℕ) → Matrix (Fin (N n)) (Fin p) ℝ)
    (hR : ∀ n, 0 < noiseDimension (Z n) (X n))
    (hq : Tendsto (fun n ↦ ((Z n).rank : ℝ)/(N n : ℝ)) atTop (𝓝 0))
    (β : ℕ → Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (b : (n : ℕ) → Ω → Fin (q n) → ℝ) (ε : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (hmb : ∀ n, Measurable (b n)) (hmε : ∀ n, Measurable (ε n))
    (hε : ∀ n, HasLaw (ε n) (standardNormalLaw (Fin (N n))) (P n))
    (hbε : ∀ n, IndepFun (b n) (ε n) (P n))
    (t : (n : ℕ) → ((Fin (N n) → ℝ) × ℝ) → ℝ) (ht : ∀ n, Measurable (t n))
    (A D : (n : ℕ) → ((Fin (N n) → ℝ) × ℝ) → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (hmA : ∀ n, Measurable (A n)) (hmD : ∀ n, Measurable (D n))
    (hAR : ∀ n v, A n v*noiseProjection (Z n) (X n)=noiseProjection (Z n) (X n))
    (hDR : ∀ n v, D n v*noiseProjection (Z n) (X n)=noiseProjection (Z n) (X n))
    (hDD : ∀ n v, D n v*(D n v).transpose ≤ 1)
    (w : (n : ℕ) → ((Fin (N n) → ℝ) × ℝ) → J → Fin (N n) → Fin (N n) → ℝ)
    (hw : ∀ n, Measurable (w n))
    (hw01 : ∀ n v c j i, 0 ≤ w n v c j i ∧ w n v c j i ≤ 1)
    (ho : ∀ n v c j l, (∀ i, w n v c j i ≤ w n v c l i) ∨ (∀ i, w n v c l i ≤ w n v c j i))
    (useCvM : Bool) :
    let y := fun n ω ↦ X n *ᵥ β n+Z n *ᵥ b n ω+σ • ε n ω
    let Q := fun n ω ↦ summary (Z n) (X n) (y n ω)
    let μ := fun n ↦ GeneralScaleKernel.primaryKernel useCvM (Z n) (X n) (t n) (ht n) (A n) (hmA n) (w n) (hw n)
    let ρ := fun n ↦ GeneralScaleKernel.referenceKernel useCvM (D n) (hmD n) (w n) (hw n)
    LikelihoodPrediction.Converges P (fun n ω ↦ t n (Q n ω)) (σ^2) →
    (∀ c : J, ∀ r : ℝ, 0 < r → Tendsto (fun n ↦ P n {ω | r < ‖fun l ↦
      (Real.sqrt (N n : ℝ))⁻¹*(w n (Q n ω) c l ⬝ᵥ GeneralScaleKernel.offset (t n) (A n) (Q n ω))‖}) atTop (𝓝 0)) →
    (∀ c : J, ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P n {ω | ∃ l,
      δ < (w n (Q n ω) c l ⬝ᵥ ((D n (Q n ω)*(D n (Q n ω)).transpose-noiseProjection (Z n) (X n))
        *ᵥ w n (Q n ω) c l))/(N n : ℝ)}) atTop (𝓝 0)) →
    (∀ c γ, 0 < γ → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      P n {ω | ¬Nondegenerate useCvM (Matrix.fromCols (Z n) (X n)) (w n (Q n ω) c) δ}<ENNReal.ofReal γ) →
    (∀ n, (P n |>.map (fun ω ↦ (Q n ω,fun c ↦ statistic useCvM (w n (Q n ω) c)
      ((Real.sqrt (t n (Q n ω)))⁻¹ • (A n (Q n ω) *ᵥ y n ω))))).IsCondKernel (μ n)) ∧
    ScaleRankLaw.RankValid P (fun n ω ↦ μ n (Q n ω)) (fun n ω ↦ ρ n (Q n ω)) ∧
    ScaleUnconditionalCalibration.RankValid P (fun n ↦ (Fin (N n) → ℝ) × ℝ) Q μ ρ := by
  intro y Q μ ρ htcons hoff hvar hPN
  have hy n : Measurable (y n) := by dsimp [y]; fun_prop
  have hQ n : Measurable (Q n) := (summary_measurable (Z n) (X n)).comp (hy n)
  let W := fun c n ω ↦ w n (Q n ω) c
  let V := fun c n ω l ↦ (Real.sqrt (N n : ℝ))⁻¹*
    (W c n ω l ⬝ᵥ GeneralScaleKernel.offset (t n) (A n) (Q n ω))
  let U := fun n ω z ↦ GeneralScaleKernel.radialStatistic useCvM (Z n) (X n) (t n) (A n) (w n) (y n ω) z
  let B := fun n ω z c ↦ gridStatistic useCvM (radialDraw (Z n) (X n) (W c n ω) (y n ω) (t n (Q n ω)) z)
  let C := fun n ω z c ↦ gridStatistic useCvM (process (Z n) (X n) (W c n ω) z)
  let T := fun n ω z c ↦ statistic useCvM (W c n ω) (D n (Q n ω) *ᵥ z)
  have hU n ω : Measurable (U n ω) := by
    apply Measurable.of_eval
    intro c
    exact (FiniteGridStatistics.statistic_measurable _ useCvM).comp
      (measurable_const.add (ProjectedCalibration.radial_draw_measurable (Z n) (X n) (W c n ω) (y n ω) (t n (Q n ω))))
  have hT n ω : Measurable (T n ω) := Measurable.of_eval (fun c ↦
    (fixed_statistic_measurable useCvM (W c n ω)).comp (by fun_prop))
  have hUB c := GeneralDiagnosticCoupling.offset_replacement P N hN useCvM (V c)
    (fun n ω ↦ radialDraw (Z n) (X n) (W c n ω) (y n ω) (t n (Q n ω))) (hoff c)
  have hBC c r γ (hr : 0 < r) (hγ : 0 < γ) : Tendsto (fun n ↦ P n {ω |
      γ < (standardNormalLaw (Fin (N n))).real {z | r < |B n ω z c-C n ω z c|}}) atTop (𝓝 0) := by
    have hh := projected_radial_replacement P N q p hN hNlim Z X hq β σ hσ
      (fun n ω ↦ Z n *ᵥ b n ω) ε (fun n ω ↦ ⟨b n ω,rfl⟩)
      (fun n ↦ (hε n).identDistrib HasLaw.id) (fun n ω ↦ t n (Q n ω)) htcons
      (W c) (fun n ω ↦ hw01 n (Q n ω) c) (fun n ω ↦ ho n (Q n ω) c) r γ hr hγ
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ ↦ bot_le)
    intro n
    apply measure_mono
    intro ω hω
    exact lt_of_lt_of_le hω (measureReal_mono (μ := standardNormalLaw (Fin (N n)))
      (statistic_error_subset (hN n) useCvM _ _ r) (measure_ne_top _ _))
  have hTC c := GeneralDiagnosticCoupling.secondary_replacement P N q (fun _ ↦ p) hN useCvM Z X
    (fun n ω ↦ D n (Q n ω)) (fun n ω ↦ hDR n (Q n ω)) (fun n ω ↦ hDD n (Q n ω)) (W c)
    (fun n ω ↦ hw01 n (Q n ω) c) (fun n ω ↦ ho n (Q n ω) c) (hvar c)
  have herr c := ConditionalReferenceTransfer.conditional_coupling_transitive P (fun n ↦ Fin (N n) → ℝ)
    (fun n _ ↦ standardNormalLaw (Fin (N n))) (fun n ω z ↦ U n ω z c)
    (fun n ω z ↦ C n ω z c) (fun n ω z ↦ T n ω z c)
    (ConditionalReferenceTransfer.conditional_coupling_transitive P (fun n ↦ Fin (N n) → ℝ)
      (fun n _ ↦ standardNormalLaw (Fin (N n))) (fun n ω z ↦ U n ω z c)
      (fun n ω z ↦ B n ω z c) (fun n ω z ↦ C n ω z c) (hUB c) (hBC c))
    (by
      change ∀ r γ : ℝ, 0 < r → 0 < γ → Tendsto (fun n ↦ P n {ω |
        γ < (standardNormalLaw (Fin (N n))).real {z | r < |statistic useCvM (W c n ω)
          (noiseProjection (Z n) (X n) *ᵥ z)-statistic useCvM (W c n ω) (D n (Q n ω) *ᵥ z)|}}) atTop (𝓝 0)
      simpa only [abs_sub_comm] using hTC c)
  have hcont c := GaussianContractionContinuity.random_secondary_continuity P N hN useCvM
    (fun n ↦ Fin (q n) ⊕ Fin p) (fun n _ ↦ Matrix.fromCols (Z n) (X n))
    (fun n ω ↦ D n (Q n ω)) (fun n ω ↦ hDD n (Q n ω))
    (fun n ω ↦ (DiagnosticCovariance.extra_covariance (Z n) (X n) _ (hDR n (Q n ω)) (hDD n (Q n ω))).2.1)
    (W c) (fun n ω ↦ hw01 n (Q n ω) c) (fun n ω ↦ ho n (Q n ω) c) (hPN c)
  have hatom : Tendsto (fun n ↦ P n {ω | ∃ c, ¬NullSingletonClass
      ((standardNormalLaw (Fin (N n))).map (fun z ↦ T n ω z c))}) atTop (𝓝 0) := by
    have hs := tendsto_finsetSum Finset.univ (fun c _ ↦ (hcont c).2)
    simp only [Finset.sum_const_zero] at hs
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ ↦ bot_le)
    intro n
    have he : {ω | ∃ c, ¬NullSingletonClass ((standardNormalLaw (Fin (N n))).map (fun z ↦ T n ω z c))}=
        ⋃ c, {ω | ¬NullSingletonClass ((standardNormalLaw (Fin (N n))).map (fun z ↦ T n ω z c))} := by ext ω; simp
    dsimp only at ⊢
    rw [he]
    exact measure_iUnion_fintype_le (P n) _
  have hc := ScaleRankLaw.draw_calibration P (fun n ↦ Fin (N n) → ℝ)
    (fun n _ ↦ standardNormalLaw (Fin (N n))) U T hU hT herr (fun c ↦ (hcont c).1) hatom
  have hμ n ω : μ n (Q n ω)=(standardNormalLaw (Fin (N n))).map (U n ω) :=
    GeneralScaleKernel.primary_kernel_radial (hN n) useCvM (Z n) (X n) (hR n) (t n) (ht n)
      (A n) (hmA n) (w n) (hw n) (y n ω)
  have hρ n ω : ρ n (Q n ω)=(standardNormalLaw (Fin (N n))).map (T n ω) :=
    GeneralScaleKernel.reference_kernel_apply useCvM (D n) (hmD n) (w n) (hw n) (Q n ω)
  have hc' : ScaleRankLaw.RankValid P (fun n ω ↦ μ n (Q n ω)) (fun n ω ↦ ρ n (Q n ω)) := by
    simpa only [hμ,hρ] using hc
  haveI (n : ℕ) : Nonempty (Fin (noiseDimension (Z n) (X n))) := ⟨⟨0,hR n⟩⟩
  refine ⟨?_,hc',?_⟩
  · intro n
    exact GeneralScaleKernel.actual_primary_kernel (P n) useCvM (Z n) (X n) (hR n) (β n) σ hσ.le
      (b n) (ε n) (hmb n) (hmε n) (hε n) (hbε n) (t n) (ht n) (A n) (hmA n) (hAR n) (w n) (hw n)
  · exact ScaleUnconditionalCalibration.rank_valid_unconditional P _ Q hQ μ ρ hc'

end GeneralScaleCalibration
end ResidualProcesses
