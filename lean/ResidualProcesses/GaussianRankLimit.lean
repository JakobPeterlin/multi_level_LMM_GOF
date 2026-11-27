import ResidualProcesses.BinomialRankLimit
import ResidualProcesses.GaussianAbsoluteTail
import ResidualProcesses.RankRounding

/-! Growing-reference power for the exact plus-one scalar Gaussian rank
experiment, including its normal-quantile evaluation. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
set_option autoImplicit false
namespace ResidualProcesses
namespace GaussianRankLimit

/-- The growing-B Gaussian rank experiment converges to the normal-tail
formula. The cutoff is the actual floor of alpha(B+1). -/
theorem growing (v : ℝ≥0) (hv : v≠0)
    (B : ℕ → ℕ) (hB : Tendsto B atTop atTop)
    (α q : ℝ) (hα : 0 < α) (hα1 : α < 1) (hq0 : 0 < q)
    (hq : cdf (gaussianReal 0 1) q=1-α/2) :
    Tendsto (fun n ↦ (((gaussianReal 0 v).map abs).prod
      (Measure.pi (fun _ : Fin (B n) ↦ (gaussianReal 0 1).map abs))).real
      (SingleRankReplacement.rejection (B n) ⌊α*(B n+1 : ℕ)⌋₊))
      atTop (𝓝 (2*(1-cdf (gaussianReal 0 1) (q/Real.sqrt v)))) := by
  let μ := (gaussianReal 0 v).map abs
  let ν := (gaussianReal 0 1).map abs
  have hh := BinomialRankLimit.integrated_limit μ ν B hB α hα.le hα1
    (GaussianAbsoluteTail.boundary_null v hv α hα hα1)
  dsimp only [μ,ν] at hh
  rw [GaussianAbsoluteTail.ideal_probability v α q hα1 hq0 hq,
    GaussianAbsoluteTail.standardized_cdf v hv q] at hh
  apply hh.congr'
  filter_upwards [RankRounding.eventually_interior B hB α hα hα1] with n hn
  rw [GaussianRankVariance.binomial_probability _ _ _ _ hn.1 hn.2]
  norm_cast

/-- A primary Gaussian variance at most the reference variance yields a
limiting rejection probability no greater than alpha. -/
theorem conservative (v : ℝ≥0) (hv : v≠0) (hv1 : v ≤ 1)
    (α q : ℝ) (hq0 : 0 < q) (hq : cdf (gaussianReal 0 1) q=1-α/2) :
    2*(1-cdf (gaussianReal 0 1) (q/Real.sqrt v)) ≤ α := by
  have hp : (0 : ℝ)<v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hp
  have hs1 : Real.sqrt v ≤ 1 := (Real.sqrt_le_one).mpr (by exact_mod_cast hv1)
  have hqle : q ≤ q/Real.sqrt v := (le_div_iff₀ hs).mpr (by nlinarith)
  have hh := (GaussianCDF.strictMono_gaussian_cdf 0 1 one_ne_zero).monotone hqle
  linarith
end GaussianRankLimit
end ResidualProcesses
