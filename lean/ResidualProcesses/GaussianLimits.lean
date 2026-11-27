import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Identification of Gaussian laws under almost-sure limits.
Continuity of the Gaussian parameters is proved through characteristic
functions; convergence of moments is not assumed. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace ResidualProcesses
namespace GaussianLimits

/-- An almost-sure limit of real Gaussian variables has the limiting
Gaussian law when their means and variances converge. This includes
singular (zero-variance) limits. -/
theorem hasLaw_of_ae_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {m : ℕ → ℝ} {v : ℕ → ℝ≥0}
    {m₀ : ℝ} {v₀ : ℝ≥0}
    (hX : ∀ n, HasLaw (X n) (gaussianReal (m n) (v n)) P)
    (hY : AEMeasurable Y P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω)))
    (hm : Tendsto m atTop (𝓝 m₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    HasLaw Y (gaussianReal m₀ v₀) P := by
  have hd := tendstoInDistribution_of_ae_tendsto (fun n ↦ (hX n).aemeasurable) hY hlim
  refine ⟨hY,Measure.ext_of_charFun ?_⟩
  funext t
  have hp : Tendsto (fun n ↦ (m n,(v n:ℝ))) atTop (𝓝 (m₀,(v₀:ℝ))) :=
    hm.prodMk_nhds ((NNReal.continuous_coe.tendsto v₀).comp hv)
  have hc : Continuous (fun p : ℝ × ℝ ↦
      Complex.exp ((t:ℂ)*(p.1:ℂ)*Complex.I-(p.2:ℂ)*(t:ℂ)^2/2)) := by fun_prop
  have hl := (hc.tendsto (m₀,(v₀:ℝ))).comp hp
  have hg := hd.tendsto_charFun t
  simp_rw [(hX _).map_eq,charFun_gaussianReal] at hg
  rw [charFun_gaussianReal]
  exact tendsto_nhds_unique hg hl

end GaussianLimits
end ResidualProcesses
