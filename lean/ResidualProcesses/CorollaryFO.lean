import ResidualProcesses.SecondarySmooth

/-! **Corollary `cor:FO`.** For the `F` process the oracle kernel is
`K_n^F(s,t) = F_n^F(s ∧ t)`; for every nonempty `S` the standardized
residual covariance of `O_S` is the same projection `Q`, independently of
`S`, of the random-effect covariance, and of the number of groups; and the
universal covariance modulus holds for all of these processes, indicator
and smooth. The oracle theorems (`original_global_indicator_limit`,
`original_localized_indicator_limit`, their `F` and smooth versions) are
stated for arbitrary design dimensions `J m`, with no lower bound on the
number of groups at any level: this is the formal content of the
corollary's "no lower bound on the number of groups". -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped MatrixOrder

namespace ResidualProcesses
namespace CorollaryFO

open GaussianLinear LMMFiniteIndicators LMMIndicatorOracle LMMWhitenedIndicators
open LMMOracle GeneralProjection LMMWhitening SmoothWeights

theorem threshold_mul_threshold (x s t : ℝ) :
    threshold x s*threshold x t = threshold x (min s t) := by
  unfold threshold
  by_cases hs : x ≤ s <;> by_cases ht : x ≤ t <;> simp [hs,ht,le_min_iff]

/-- `K_n^F(s,t) = F_n^F(s ∧ t)`. -/
theorem whitened_kernel_eq_cdf_min {n : ℕ} {τ : Type*} (u : Fin n → ℝ) (tt : τ → ℝ)
    (j k : τ) :
    (indicatorWeights u tt*(indicatorWeights u tt).transpose) j k =
      indicatorCdf u (min (tt j) (tt k)) := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,indicatorWeights,indicatorCdf]
  have hn : (Real.sqrt (n:ℝ))⁻¹*(Real.sqrt (n:ℝ))⁻¹ = (n:ℝ)⁻¹ := by
    rw [← mul_inv,Real.mul_self_sqrt (Nat.cast_nonneg n)]
  calc
    _ = ∑ i, (Real.sqrt (n:ℝ))⁻¹*(Real.sqrt (n:ℝ))⁻¹*
        (threshold (u i) (tt j)*threshold (u i) (tt k)) :=
      Finset.sum_congr rfl (fun i _ ↦ by ring)
    _ = _ := by
      rw [hn,← Finset.mul_sum,div_eq_inv_mul]
      simp only [threshold_mul_threshold]

/-- **Corollary `cor:FO`.** -/
theorem corollary_FO {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] :
    (∀ (u : Fin n → ℝ) {τ : Type*} (tt : τ → ℝ) (j k : τ),
      (indicatorWeights u tt*(indicatorWeights u tt).transpose) j k =
        indicatorCdf u (min (tt j) (tt k))) ∧
    (∀ (G : Matrix (Fin n) κ ℝ) (Λ : Matrix κ κ ℝ) (σ : ℝ), σ ≠ 0 →
      (σ⁻¹ • residualMatrix G)*(σ^2 • relativeCovariance G Λ)*
        (σ⁻¹ • residualMatrix G).transpose = residualMatrix G) ∧
    (∀ (G : Matrix (Fin n) κ ℝ) (Λ : Matrix κ κ ℝ) (σ : ℝ), Λ.PosSemidef → σ ≠ 0 →
      (σ⁻¹ • whitening G Λ)*(σ^2 • relativeCovariance G Λ)*
        (σ⁻¹ • whitening G Λ).transpose = 1) ∧
    (∀ (G : Matrix (Fin n) κ ℝ) (u : Fin n → ℝ) (s t : ℝ),
      (canonicalMetric G u s t)^2 ≤ |indicatorCdf u s-indicatorCdf u t|) ∧
    (∀ (u : Fin n → ℝ) (s t : ℝ),
      (whitenedMetric u s t)^2 ≤ |indicatorCdf u s-indicatorCdf u t|) ∧
    (∀ (w : Weight) (G : Matrix (Fin n) κ ℝ) (u : Fin n → ℝ) (s t : ℝ),
      (SmoothMatrices.canonicalMetric w G u s t)^2 ≤ |mean w u s-mean w u t|) ∧
    (∀ (w : Weight) (u : Fin n → ℝ) (s t : ℝ),
      (SmoothWhitening.metric w u s t)^2 ≤ |mean w u s-mean w u t|) := by
  refine ⟨fun u _ tt j k ↦ whitened_kernel_eq_cdf_min u tt j k,?_,?_,?_,?_,?_,?_⟩
  · intro G Λ σ hσ
    have hc : σ⁻¹*σ^2*σ⁻¹ = (1:ℝ) := by field_simp
    have hQ := residual_relative_covariance G Λ
    calc
      _ = (σ⁻¹*σ^2*σ⁻¹) • (residualMatrix G*relativeCovariance G Λ*
          (residualMatrix G).transpose) := by
        simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
        module
      _ = residualMatrix G := by
        rw [hc,one_smul]
        simpa only [relativeCovariance,contribution] using hQ
  · exact fun G Λ σ hΛ hσ ↦ standardized_whitening_covariance G Λ hΛ σ hσ
  · exact fun G u s t ↦ LMMIndicatorOracle.canonical_metric_domination G u s t
  · intro u s t
    exact projected_indicator_domination u (ContinuousLinearMap.id ℝ _) (fun _ ↦ rfl)
      (fun _ _ ↦ rfl) s t
  · exact fun w G u s t ↦ SmoothMatrices.canonical_metric_domination w G u s t
  · exact fun w u s t ↦ SmoothWhitening.metric_domination w u s t

end CorollaryFO
end ResidualProcesses
