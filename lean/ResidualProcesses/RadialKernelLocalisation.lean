import ResidualProcesses.GaussianRadialCoupling

/-! Conditional radial process replacement in outer probability from
actual Gaussian concentration, rank geometry and the observed radial factor. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace RadialKernelLocalisation

open GaussianRadialCoupling GaussianLinear PredictionMatrices ProjectedMoments RandomLMMKernels

/-- The explicit finite coupling bound yields a vanishing conditional
process error. Dimensions, fitted coefficients and orderings may change;
no limiting covariance or ordering law is required. -/
theorem conditional_radial_replacement {E : Type*} [MeasurableSpace E]
    (P : ℕ → Measure E) [∀ k, IsProbabilityMeasure (P k)]
    (N : ℕ → ℕ) (hN : ∀ k, 0 < N k) (hNlim : Tendsto N atTop atTop)
    (T : ℕ → Type*) [∀ k, Fintype (T k)] [∀ k, Nonempty (T k)]
    (S : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ)
    (hS : ∀ k, (S k).transpose=S k) (hi : ∀ k, S k*S k=S k)
    (hrank : Tendsto (fun k ↦ ((S k).rank : ℝ)/(N k : ℝ)) atTop (𝓝 0))
    (a : (k : ℕ) → E → T k → EuclideanSpace ℝ (Fin (N k))) (F : (k : ℕ) → E → T k → ℝ)
    (h0 : ∀ k e t, 0 ≤ F k e t) (h1 : ∀ k e t, F k e t ≤ 1)
    (hdom : ∀ k e s t, (dist (a k e s) (a k e t))^2 ≤ |F k e s-F k e t|)
    (ha : ∀ k e t, ‖a k e t‖ ≤ 1)
    (d : ℕ → E → ℝ) (hd : LikelihoodPrediction.Converges P d 1) :
    ∀ ε γ : ℝ, 0 < ε → 0 < γ →
      Tendsto (fun k ↦ P k {e | γ < (standardNormalLaw (Fin (N k))).real {z |
        ε < ‖(d k e/Real.sqrt (sqNorm ((1-S k) *ᵥ z)/(N k : ℝ))) •
          (fun t ↦ linearProcess (a k e) (fun i z ↦ z i) t z)-
          (fun t ↦ linearProcess (a k e) (fun i z ↦ z i) t z)‖}}) atTop (𝓝 0) := by
  intro ε γ hε hγ
  obtain ⟨δ,hδ,hδ1,hbound⟩ := uniform_radial_process_bound ε (γ/3) hε (by positivity)
  have hnormal : Tendsto (fun k ↦ normalSquareVariance/(N k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hNlim)
  let b := fun k ↦ normalSquareVariance/((N k : ℝ)*(δ/2)^2)+((S k).rank : ℝ)/((N k : ℝ)*(δ/2))
  have hb : Tendsto b atTop (𝓝 0) := by
    have hh := (hnormal.div_const ((δ/2)^2)).add (hrank.div_const (δ/2))
    simpa only [b,div_div,zero_div,zero_add] using hh
  have hsmall := hb.eventually (gt_mem_nhds (by positivity : 0 < γ/3))
  have hdsmall : Tendsto (fun k ↦ P k {e | δ < |d k e-1|}) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using hd δ hδ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdsmall
    (Eventually.of_forall (fun _ ↦ zero_le))
  filter_upwards [hsmall] with k hk
  apply measure_mono
  intro e he
  change δ < |d k e-1|
  by_contra hh
  have hd' : |d k e-1| ≤ δ := le_of_not_gt hh
  have hval := hbound (N k) (hN k) (S k) (hS k) (hi k)
    (a k e) (F k e) (h0 k e) (h1 k e) (hdom k e) (ha k e) (d k e) hd'
  change γ < (standardNormalLaw (Fin (N k))).real {z |
        ε < ‖(d k e/Real.sqrt (sqNorm ((1-S k) *ᵥ z)/(N k : ℝ))) •
          (fun t ↦ linearProcess (a k e) (fun i z ↦ z i) t z)-
          (fun t ↦ linearProcess (a k e) (fun i z ↦ z i) t z)‖} at he
  have hb' : normalSquareVariance/((N k : ℝ)*(δ/2)^2)+((S k).rank : ℝ)/((N k : ℝ)*(δ/2))<γ/3 := hk
  linarith

end RadialKernelLocalisation
end ResidualProcesses
