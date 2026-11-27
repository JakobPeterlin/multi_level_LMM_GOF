import ResidualProcesses.ProjectedRadialProcess
import ResidualProcesses.FiniteGridStatistics
import ResidualProcesses.ConditionalStatisticReplacement

/-! The actual projected radial draw and Gaussian reference have uniformly
close conditional statistic cdfs. The radial error is derived from sampling;
reference nondegeneracy enters only through the explicitly stated kernel bound. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace ProjectedRadialStatistic

open ProjectedRadialProcess FiniteGridStatistics ProjectedStatisticKernel
  RandomLMMKernels ProjectedLikelihood LikelihoodPrediction

/-- Exact law of the Gaussian process statistic, with its fitted weights. -/
theorem gaussian_statistic_law {E : Type*} [MeasurableSpace E] {n q p : ℕ}
    (useCvM : Bool) (Z : Matrix (Fin n) (Fin q) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (w : E → Fin n → Fin n → ℝ) (hw : Measurable w) (e : E) :
    HasLaw (fun z ↦ gridStatistic useCvM (process Z X (w e) z))
      (statisticKernel useCvM (fun _ : E ↦ Matrix.fromCols Z X) measurable_const w hw e)
      (standardNormalLaw (Fin n)) := by
  have hm : Measurable (process Z X (w e)) := by unfold process; fun_prop
  refine ⟨((statistic_measurable n useCvM).comp hm).aemeasurable,?_⟩
  rw [statistic_kernel_apply]
  rfl

/-- Conditional radial-to-Gaussian cdf replacement for both grid statistics.
The only continuity premise is a bound for the actual fitted reference kernel. -/
theorem projected_radial_cdf_replacement {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ k, IsProbabilityMeasure (P k)]
    (N q : ℕ → ℕ) (p : ℕ) (hN : ∀ k, 0 < N k) (hNlim : Tendsto N atTop atTop)
    (Z : (k : ℕ) → Matrix (Fin (N k)) (Fin (q k)) ℝ)
    (X : (k : ℕ) → Matrix (Fin (N k)) (Fin p) ℝ)
    (hq : Tendsto (fun k ↦ ((Z k).rank : ℝ)/(N k : ℝ)) atTop (𝓝 0))
    (β : ℕ → Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (u ε : (k : ℕ) → Ω → Fin (N k) → ℝ)
    (huspace : ∀ k ω, u k ω ∈ LinearMap.range (Z k).mulVecLin)
    (hlaw : ∀ k, IdentDistrib (ε k) id (P k) (standardNormalLaw (Fin (N k))))
    (t : ℕ → Ω → ℝ) (ht : Converges P t (σ^2))
    (w : (k : ℕ) → Ω → Fin (N k) → Fin (N k) → ℝ) (hmw : ∀ k, Measurable (w k))
    (hw : ∀ k ω j i, 0 ≤ w k ω j i ∧ w k ω j i ≤ 1)
    (horder : ∀ k ω j l, (∀ i, w k ω j i ≤ w k ω l i) ∨ (∀ i, w k ω l i ≤ w k ω j i))
    (useCvM : Bool)
    (hac : ∀ η γ : ℝ, 0 < η → 0 < γ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ k in atTop,
      P k {ω | ∃ x : ℝ, η ≤ (statisticKernel useCvM
        (fun _ : Ω ↦ Matrix.fromCols (Z k) (X k)) measurable_const (w k) (hmw k) ω).real
          {v | |v-x| ≤ r}}<ENNReal.ofReal γ) :
    ∀ a : ℝ, 0 < a → Tendsto (fun k ↦ P k {ω | ∃ x : ℝ,
      a < |(standardNormalLaw (Fin (N k))).real {z |
        gridStatistic useCvM (radialDraw (Z k) (X k) (w k ω)
          (X k *ᵥ β k+u k ω+σ • ε k ω) (t k ω) z) ≤ x}-
        (statisticKernel useCvM (fun _ : Ω ↦ Matrix.fromCols (Z k) (X k)) measurable_const
          (w k) (hmw k) ω).real {v | v ≤ x}|}) atTop (𝓝 0) := by
  let A := fun k ω z ↦ gridStatistic useCvM (radialDraw (Z k) (X k) (w k ω)
    (X k *ᵥ β k+u k ω+σ • ε k ω) (t k ω) z)
  let B := fun k ω z ↦ gridStatistic useCvM (process (Z k) (X k) (w k ω) z)
  have herr := projected_radial_replacement P N q p hN hNlim Z X hq β σ hσ u ε huspace hlaw t ht w hw horder
  have hB k ω := gaussian_statistic_law useCvM (Z k) (X k) (w k) (hmw k) ω
  have hstat : ∀ r γ : ℝ, 0 < r → 0 < γ → Tendsto (fun k ↦ P k {ω |
      γ < (standardNormalLaw (Fin (N k))).real {z | r < |A k ω z-B k ω z|}}) atTop (𝓝 0) := by
    intro r γ hr hγ
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (herr r γ hr hγ)
      (Eventually.of_forall (fun _ ↦ zero_le))
    apply Eventually.of_forall
    intro k
    apply measure_mono
    intro ω hω
    exact lt_of_lt_of_le hω (measureReal_mono (μ := standardNormalLaw (Fin (N k)))
      (statistic_error_subset (hN k) useCvM _ _ r) (measure_ne_top _ _))
  have hband : ∀ η γ : ℝ, 0 < η → 0 < γ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ k in atTop,
      P k {ω | ∃ x : ℝ, η ≤ (standardNormalLaw (Fin (N k))).real
        {z | |B k ω z-x| ≤ r}}<ENNReal.ofReal γ := by
    intro η γ hη hγ
    obtain ⟨r,hr,hgood⟩ := hac η γ hη hγ
    refine ⟨r,hr,?_⟩
    filter_upwards [hgood] with k hk
    have he ω x := (hB k ω).measureReal_eq (p := fun v : ℝ ↦ |v-x| ≤ r) (by measurability)
    simpa only [B,he] using hk
  have hh := ConditionalStatisticReplacement.uniform_cdf_replacement P (fun k ↦ Fin (N k) → ℝ)
    (fun k _ ↦ standardNormalLaw (Fin (N k))) A B hstat hband
  have he k ω x := (hB k ω).measureReal_eq (p := fun v : ℝ ↦ v ≤ x) (by measurability)
  simpa only [A,B,he] using hh

end ProjectedRadialStatistic
end ResidualProcesses
