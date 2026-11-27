import ResidualProcesses.ProjectedPrimaryStatistic
import ResidualProcesses.ProjectedRadialStatistic
import ResidualProcesses.ProjectedKernelAtoms
import ResidualProcesses.RankRounding

/-! Original-sample projected calibration with observable likelihood summaries.
Gaussian direction laws, radial replacement, uniform anti-concentration and
finite-reference ranks are assembled here. Noise consistency and the explicit
grid variance condition remain the two substantive premises to be discharged
by the ML/REML fitted-grid theorem. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace ProjectedCalibration

open ProjectedLikelihood LikelihoodSummaries GaussianSubspaces MLPrediction
  ProjectedPrimaryStatistic ProjectedStatisticKernel RandomLMMKernels
  ProjectedRadialProcess FiniteGridStatistics

/-- Fixed and arbitrarily growing reference counts for the actual plus-one
single-column p-value, expressed as conditional rejection probabilities. -/
def RankValid {Ω : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω)
    (μ ρ : ℕ → Ω → Measure ℝ) : Prop :=
  (∀ (B : ℕ) (α : ℝ), 0 ≤ α → α < 1 → ∀ a : ℝ, 0 < a →
    Tendsto (fun n ↦ P n {ω | a < |((μ n ω).prod (Measure.pi (fun _ : Fin B ↦ ρ n ω))).real
      (SingleRankReplacement.rejection B ⌊α*(B+1 : ℕ)⌋₊)-(⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ)|}) atTop (𝓝 0)) ∧
  (∀ B : ℕ → ℕ, Tendsto B atTop atTop → ∀ α : ℝ, 0 < α → α < 1 → ∀ a : ℝ, 0 < a →
    Tendsto (fun n ↦ P n {ω | a < |((μ n ω).prod (Measure.pi (fun _ : Fin (B n) ↦ ρ n ω))).real
      (SingleRankReplacement.rejection (B n) ⌊α*(B n+1 : ℕ)⌋₊)-α|}) atTop (𝓝 0))

/-- The reference kernel evaluated at the observed summary equals the
kernel constructed directly on the sample space from those same weights. -/
theorem reference_kernel_comp {E H : Type*} [MeasurableSpace E] [MeasurableSpace H]
    {n q p : ℕ} (useCvM : Bool) (Z : Matrix (Fin n) (Fin q) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (w : H → Fin n → Fin n → ℝ) (hw : Measurable w) (Q : E → H) (hQ : Measurable Q) (e : E) :
    statisticKernel useCvM (fun _ : H ↦ Matrix.fromCols Z X) measurable_const w hw (Q e)=
      statisticKernel useCvM (fun _ : E ↦ Matrix.fromCols Z X) measurable_const
        (fun e ↦ w (Q e)) (hw.comp hQ) e := by
  rw [statistic_kernel_apply,statistic_kernel_apply]

/-- Measurability is checked before substituting the large fitted-model expressions. -/
theorem radial_draw_measurable {n q p : ℕ} (Z : Matrix (Fin n) (Fin q) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (w : Fin n → Fin n → ℝ) (y : Fin n → ℝ) (t : ℝ) :
    Measurable (radialDraw Z X w y t) := by
  have hR : Measurable (fun z : Fin n → ℝ ↦ noiseProjection Z X *ᵥ z) :=
    MatrixMeasurability.measurable_mulVec _ id measurable_const measurable_id
  have hE : Measurable (fun z : Fin n → ℝ ↦ PredictionMatrices.sqNorm (noiseProjection Z X *ᵥ z)) := by
    apply Finset.measurable_sum
    intro i hi
    exact ((measurable_pi_apply i).comp hR).pow_const 2
  have hfac : Measurable (fun z : Fin n → ℝ ↦ observedFactor Z X y t/
      Real.sqrt (PredictionMatrices.sqNorm (noiseProjection Z X *ᵥ z)/(n : ℝ))) :=
    measurable_const.div (Real.continuous_sqrt.measurable.comp (hE.div_const _))
  have hp : Measurable (process Z X w) := by
    apply Measurable.of_eval
    intro j
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro i hi
    exact ((measurable_pi_apply i).comp hR).const_mul (w j i)
  exact hfac.smul hp

set_option maxHeartbeats 400000 in
/-- Actual sampling-to-calibration assembly for one projected diagnostic
and one statistic. B may be fixed or vary arbitrarily. The result supplies
the original conditional primary law and the conditional rank approximation,
not only a statement about an invented spherical sample. -/
theorem actual_projected_calibration {Ω : Type*} [MeasurableSpace Ω]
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
    (w : (n : ℕ) → ((Fin (N n) → ℝ) × ℝ) → Fin (N n) → Fin (N n) → ℝ)
    (hw : ∀ n, Measurable (w n))
    (hw01 : ∀ n v j i, 0 ≤ w n v j i ∧ w n v j i ≤ 1)
    (ho : ∀ n v j l, (∀ i, w n v j i ≤ w n v l i) ∨ (∀ i, w n v l i ≤ w n v j i))
    (useCvM : Bool) :
    let y := fun n ω ↦ X n *ᵥ β n+Z n *ᵥ b n ω+σ • ε n ω
    let Q := fun n ω ↦ summary (Z n) (X n) (y n ω)
    let μ := fun n ↦ primaryKernel useCvM (Z n) (X n) (t n) (ht n) (w n) (hw n)
    let ρ := fun n ↦ statisticKernel useCvM (fun _ : (Fin (N n) → ℝ) × ℝ ↦ Matrix.fromCols (Z n) (X n))
      measurable_const (w n) (hw n)
    LikelihoodPrediction.Converges P (fun n ω ↦ t n (Q n ω)) (σ^2) →
    (∀ γ : ℝ, 0 < γ → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      P n {ω | ¬Nondegenerate useCvM (Matrix.fromCols (Z n) (X n)) (w n (Q n ω)) δ}<ENNReal.ofReal γ) →
    (∀ n, (P n |>.map (fun ω ↦ (Q n ω,statistic useCvM (w n (Q n ω))
      ((Real.sqrt (t n (Q n ω)))⁻¹ • (noiseProjection (Z n) (X n) *ᵥ y n ω))))).IsCondKernel (μ n)) ∧
    (∀ a : ℝ, 0 < a → Tendsto (fun n ↦ P n {ω | ∃ x : ℝ,
      a < |(μ n (Q n ω)).real {v | v ≤ x}-(ρ n (Q n ω)).real {v | v ≤ x}|}) atTop (𝓝 0)) ∧
    RankValid P (fun n ω ↦ μ n (Q n ω)) (fun n ω ↦ ρ n (Q n ω)) := by
  intro y Q μ ρ htcons hPN
  letI (n : ℕ) : Nonempty (Fin (noiseDimension (Z n) (X n))) := ⟨⟨0,hR n⟩⟩
  haveI (n : ℕ) : IsMarkovKernel (ProjectedConditional.markKernel (Z n) (X n)
      (fun v ↦ Real.sqrt (t n v)) (Real.continuous_sqrt.measurable.comp (ht n))) := by
    unfold ProjectedConditional.markKernel
    infer_instance
  haveI (n : ℕ) : IsMarkovKernel (primaryKernel useCvM (Z n) (X n) (t n) (ht n) (w n) (hw n)) := by
    unfold primaryKernel
    infer_instance
  haveI (n : ℕ) (v : (Fin (N n) → ℝ) × ℝ) : IsProbabilityMeasure (μ n v) := inferInstance
  haveI (n : ℕ) (v : (Fin (N n) → ℝ) × ℝ) : IsProbabilityMeasure (ρ n v) := inferInstance
  have hy n : Measurable (y n) := by dsimp [y]; fun_prop
  have hQ n : Measurable (Q n) := (summary_measurable (Z n) (X n)).comp (hy n)
  let W := fun n ω ↦ w n (Q n ω)
  have hW n : Measurable (W n) := (hw n).comp (hQ n)
  have hW01 n ω := hw01 n (Q n ω)
  have hWo n ω := ho n (Q n ω)
  have hac := random_grid_localisation useCvM P N hN (fun n ↦ Fin (q n) ⊕ Fin p)
    (fun n _ ↦ Matrix.fromCols (Z n) (X n)) (fun _ ↦ measurable_const) W hW hW01 hWo hPN
  have hc := ProjectedRadialStatistic.projected_radial_cdf_replacement P N q p hN hNlim Z X hq β σ hσ
    (fun n ω ↦ Z n *ᵥ b n ω) ε (fun n ω ↦ ⟨b n ω,rfl⟩)
    (fun n ↦ (hε n).identDistrib HasLaw.id) (fun n ω ↦ t n (Q n ω)) htcons W hW hW01 hWo useCvM hac
  have hr n ω : ρ n (Q n ω)=statisticKernel useCvM
      (fun _ : Ω ↦ Matrix.fromCols (Z n) (X n)) measurable_const (W n) (hW n) ω :=
    reference_kernel_comp useCvM (Z n) (X n) (w n) (hw n) (Q n) (hQ n) ω
  have hprimary n ω : HasLaw (fun z ↦ gridStatistic useCvM (radialDraw (Z n) (X n) (W n ω)
      (y n ω) (t n (Q n ω)) z)) (μ n (Q n ω)) (standardNormalLaw (Fin (N n))) := by
    have hm : Measurable (radialDraw (Z n) (X n) (W n ω) (y n ω) (t n (Q n ω))) :=
      radial_draw_measurable (Z n) (X n) (W n ω) (y n ω) (t n (Q n ω))
    refine ⟨((FiniteGridStatistics.statistic_measurable _ useCvM).comp hm).aemeasurable,?_⟩
    exact (primary_kernel_radial (hN n) useCvM (Z n) (X n) (hR n) (t n) (ht n) (w n) (hw n) (y n ω)).symm
  have he n ω x := (hprimary n ω).measureReal_eq (p := fun v : ℝ ↦ v ≤ x) (by measurability)
  dsimp only [y] at he
  have hcdf : ∀ a : ℝ, 0 < a → Tendsto (fun n ↦ P n {ω | ∃ x : ℝ,
      a < |(μ n (Q n ω)).real {v | v ≤ x}-(ρ n (Q n ω)).real {v | v ≤ x}|}) atTop (𝓝 0) := by
    simpa only [he,← hr] using hc
  have ha := ProjectedKernelAtoms.atom_exception_vanishes P N hN useCvM (fun n ↦ Fin (q n) ⊕ Fin p)
    (fun n _ ↦ Matrix.fromCols (Z n) (X n)) (fun _ ↦ measurable_const) W hW hW01 hWo hPN
  have hatom : Tendsto (fun n ↦ P n {ω | ¬NullSingletonClass (ρ n (Q n ω))}) atTop (𝓝 0) := by
    simpa only [← hr] using ha
  refine ⟨?_,hcdf,?_⟩
  · intro n
    exact actual_primary_statistic_kernel (P n) useCvM (Z n) (X n) (hR n) (β n) σ hσ.le
      (b n) (ε n) (hmb n) (hmε n) (hε n) (hbε n) (t n) (ht n) (w n) (hw n)
  · constructor
    · intro B α hα hα1
      exact RankRounding.fixed_rank_calibration P (fun n ω ↦ μ n (Q n ω))
        (fun n ω ↦ ρ n (Q n ω)) B α hα hα1 hatom hcdf
    · intro B hB α hα hα1
      exact RankRounding.growing_rank_calibration P (fun n ω ↦ μ n (Q n ω))
        (fun n ω ↦ ρ n (Q n ω)) B hB α hα hα1 hatom hcdf

end ProjectedCalibration
end ResidualProcesses
