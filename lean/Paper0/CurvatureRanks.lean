import Paper0.CurvatureScale
import Paper0.ProfileMultiplier
import ResidualProcesses.ScalarFLimits

/-! The 5% two-sided Monte Carlo test in the equal-variance curvature
example. The primary absolute statistic only needs to converge weakly.
The number of fresh Gaussian draws can grow at any rate. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace P0.CurvatureRanks
open ResidualProcesses RadialGeneral ScalarFLimits SingleRankReplacement

noncomputable def primary : ProbabilityMeasure ℝ := ⟨(gaussianReal 0 2).map abs,inferInstance⟩

theorem growing (p : ℕ → ProbabilityMeasure ℝ) (hp : Tendsto p atTop (𝓝 primary))
    (B : ℕ → ℕ) (hB : Tendsto B atTop atTop) (q : ℝ) (hq : 0<q)
    (quantile : cdf (gaussianReal 0 1) q = 0.975) :
    Tendsto (fun n ↦ ((p n:Measure ℝ).prod (Measure.pi (fun _ : Fin (B n) ↦ refLaw))).real
      (rejection (B n) ⌊(0.05:ℝ)*(B n+1:ℕ)⌋₊)) atTop
      (𝓝 (2*(1-cdf (gaussianReal 0 1) (q/Real.sqrt 2)))) := by
  let : NullSingletonClass (primary:Measure ℝ) := GaussianRankVariance.absolute_atomless 2 (by norm_num)
  have hc := GaussianSeminorm.atomless_cdf_continuous (primary:Measure ℝ)
  have cv := ProfileMultiplier.bl_tendsto_of_weak p primary hp
  apply ratio_growing (fun n ↦ (p n:Measure ℝ)) 2 (by norm_num) _ B hB 0.05 q (by norm_num) (by norm_num) hq (by rw [quantile]; norm_num)
  intro η hη
  obtain ⟨δ,hd,bound⟩ := PValues.cdf_close_of_bl_close (primary:Measure ℝ) hc hη
  filter_upwards [cv.eventually (gt_mem_nhds hd)] with n hn x
  exact (bound _ inferInstance (fun f l b ↦ (le_blDistance _ _ ⟨f,l,b⟩).trans hn.le) x).1
end P0.CurvatureRanks
