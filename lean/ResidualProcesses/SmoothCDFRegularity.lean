import ResidualProcesses.ContinuousCDFLocalization
import ResidualProcesses.SmoothWeights
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! (O1) for finite λ supplies almost-sure continuity of the random limiting
cdf (Proposition `prop:O3-sufficient` part (d)).
The shrinking subsequence is obtained from convergence in probability;
continuity and localization are conclusions, not extra assumptions. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace SmoothCDFRegularity

theorem uniform_limit_continuous_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F : ℕ → Ω → ℝ → ℝ) (G : Ω → ℝ → ℝ)
    (hF : ∀ n ω t, 0 ≤ F n ω t ∧ F n ω t ≤ 1)
    (hG : ∀ ω t, 0 ≤ G ω t ∧ G ω t ≤ 1)
    (hc : ∀ n ω, Continuous (F n ω))
    (hΔ : StochasticBounds.Small (fun _ ↦ P) (fun n ω ↦ UniformCDFError.error (F n ω) (G ω))) :
    ∀ᵐ ω ∂P, Continuous (G ω) := by
  have hm : TendstoInMeasure P (fun n ω ↦ UniformCDFError.error (F n ω) (G ω))
      atTop (fun _ ↦ 0) := by
    apply tendstoInMeasure_iff_dist.mpr
    intro ε hε
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hΔ (ε/2) (by positivity)) (fun _ ↦ bot_le)
    intro n
    apply measure_mono
    intro ω hω
    change ε ≤ dist (UniformCDFError.error (F n ω) (G ω)) 0 at hω
    rw [dist_zero_right] at hω
    exact (show ε/2 < ε by linarith).trans_le hω
  obtain ⟨ns,_,hae⟩ := hm.exists_seq_tendsto_ae
  filter_upwards [hae] with ω hω
  have hu : TendstoUniformly (fun n ↦ F (ns n) ω) (G ω) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [hω.eventually (gt_mem_nhds hε)] with n hn
    intro t
    simpa only [Real.dist_eq,abs_sub_comm] using
      ((UniformCDFError.error_bounds _ _ (hF (ns n) ω) (hG ω)).2 t).trans_lt hn
  exact hu.continuous (Eventually.of_forall (fun n ↦ hc (ns n) ω)).frequently

theorem smooth_ordering_implies_localization
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (w : SmoothWeights.Weight) (N : ℕ → ℕ) (u : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (hu : ∀ n, Measurable (u n)) (G : Ω → StieltjesFunction ℝ)
    (hG : ∀ ω t, 0 ≤ G ω t ∧ G ω t ≤ 1)
    (hmG : ∀ t, Measurable (fun ω ↦ G ω t))
    (hbot : ∀ ω, Tendsto (fun t ↦ G ω t) atBot (𝓝 0))
    (htop : ∀ ω, Tendsto (fun t ↦ G ω t) atTop (𝓝 1))
    (hΔ : StochasticBounds.Small (fun _ ↦ P)
      (fun n ω ↦ UniformCDFError.error (SmoothWeights.mean w (u n ω)) (G ω)))
    (ρ : ℕ → Ω → ℝ → ℝ → ℝ)
    (hρ : ∀ n ω s t, (ρ n ω s t)^2 ≤
      |SmoothWeights.mean w (u n ω) s-SmoothWeights.mean w (u n ω) t|) :
    OrderingLocalization.LocalizedDomination (fun _ ↦ P) ρ := by
  apply ContinuousCDFLocalization.continuous_random_limit_localization P
    (fun n ω ↦ SmoothWeights.stieltjes w (u n ω)) G
    (fun n ω ↦ SmoothWeights.mean_bounds w (u n ω)) hG
    (fun n ↦ SmoothWeights.mean_measurable w (u n) (hu n)) hmG ?_ hbot htop hΔ ρ hρ
  exact uniform_limit_continuous_ae P (fun n ω ↦ SmoothWeights.mean w (u n ω))
    (fun ω t ↦ G ω t) (fun n ω ↦ SmoothWeights.mean_bounds w (u n ω)) hG
    (fun n ω ↦ SmoothWeights.mean_continuous w (u n ω)) hΔ

end SmoothCDFRegularity
end ResidualProcesses
