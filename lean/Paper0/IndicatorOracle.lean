import ResidualProcesses.GaussianLinear
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Oracle indicator equicontinuity on a compact threshold set. The inequality
uses the empirical ordering CDF and independent sub-Gaussian errors. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped BigOperators NNReal ENNReal
namespace P0.IndicatorOracle
open ResidualProcesses GaussianLinear GaussianChaining

private theorem increment {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] (Z : ι → Ω → ℝ) (ind : iIndepFun Z P)
    (mgf : ∀ i, HasSubgaussianMGF (Z i) 1 P)
    (a : ℝ → EuclideanSpace ℝ ι) (s t : ℝ) :
    HasSubgaussianMGF (fun ω ↦ linearProcess a Z s ω-linearProcess a Z t ω)
      (Real.toNNReal ((dist (a s) (a t))^2)) P := by
  classical
  let b (i : ι) := a s i-a t i
  have hi := ind.comp (fun i (x:ℝ) ↦ b i*x) (fun i ↦ measurable_const.mul measurable_id)
  let v (i : ι) : ℝ≥0 := ⟨(b i)^2,sq_nonneg _⟩
  have h := HasSubgaussianMGF.sum_of_iIndepFun hi (s:=univ) (c:=v)
    (fun i _ ↦ (by
      have hh := (mgf i).const_mul (b i)
      change HasSubgaussianMGF ((fun x ↦ b i*x) ∘ Z i) (v i*1) P at hh
      rwa [mul_one] at hh))
  have he : (dist (a s) (a t))^2 = ∑ i, (b i)^2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]; rfl
  have hv : Real.toNNReal ((dist (a s) (a t))^2) = ∑ i, v i := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (sq_nonneg _),he,NNReal.coe_sum]; rfl
  rw [hv]
  apply h.congr
  exact ae_of_all _ (fun ω ↦ by simp [linearProcess,b,sub_mul,sum_sub_distrib])

/-- The same deterministic dyadic choice works for all designs. A common
positive standard-deviation proxy `M` scales the threshold for increments. -/
theorem modulus {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (u : Fin n → ℝ) (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (idem : ∀ x, Q (Q x) = Q x) (symm : ∀ x y, inner ℝ (Q x) y = inner ℝ x (Q y))
    (Z : Fin n → Ω → ℝ) (ind : iIndepFun Z P) (M : ℝ) (hM : 0 < M)
    (mgf : ∀ i, HasSubgaussianMGF (Z i) (⟨M^2,sq_nonneg _⟩ : ℝ≥0) P) (K : ℕ) :
    P {ω | ∃ s t : ℝ, |indicatorCdf u s-indicatorCdf u t| ≤ (dyadicRadius K)^2 ∧
        M*(2*chainBudget K+2*dyadicBudget K) <
          |linearProcess (projectedCoefficient u Q) Z s ω -
           linearProcess (projectedCoefficient u Q) Z t ω|} ≤
      chainFailure K+ENNReal.ofReal (20*(1/2:ℝ)^K) := by
  let Y (i : Fin n) (ω : Ω) := M⁻¹*Z i ω
  have hi := ind.comp (fun _ (x:ℝ) ↦ M⁻¹*x) (fun _ ↦ measurable_const.mul measurable_id)
  have hy (i : Fin n) : HasSubgaussianMGF (Y i) 1 P := by
    have h := (mgf i).const_mul M⁻¹
    have he : (⟨(M⁻¹)^2,sq_nonneg _⟩ : ℝ≥0)*⟨M^2,sq_nonneg _⟩ = 1 := by
      apply NNReal.coe_injective; change (M⁻¹)^2*M^2 = 1; field_simp
    change HasSubgaussianMGF (Y i)
      ((⟨(M⁻¹)^2,sq_nonneg _⟩ : ℝ≥0) * (⟨M^2,sq_nonneg _⟩ : ℝ≥0)) P at h
    rwa [he] at h
  let a := projectedCoefficient u Q
  have hlabel (s t : ℝ) (he : (fun i ↦ decide (u i ≤ s)) = (fun i ↦ decide (u i ≤ t))) :
      dist (a s) (a t) = 0 ∧ ∀ ω, linearProcess a Y s ω = linearProcess a Y t ω := by
    have h : a s = a t := projected_indicator_pattern u Q s t he
    exact ⟨by simp [h], fun ω ↦ by simp [linearProcess,h]⟩
  have h := finite_pattern_gaussian_modulus (fun t i ↦ decide (u i ≤ t)) (indicatorCdf u)
    (fun t ↦ (indicator_cdf_bounds u t).1) (fun t ↦ (indicator_cdf_bounds u t).2)
    (fun s t ↦ dist (a s) (a t)) (fun _ _ ↦ dist_nonneg) (fun _ _ ↦ dist_comm _ _)
    (fun _ _ _ ↦ dist_triangle _ _ _) (projected_indicator_domination u Q idem symm)
    (linearProcess a Y) hlabel (increment Y hi hy a) K
  have factor (t : ℝ) (ω : Ω) : linearProcess a Z t ω = M*linearProcess a Y t ω := by
    simp only [linearProcess, Y, mul_sum]
    apply sum_congr rfl; intro i _; field_simp
  refine (measure_mono ?_).trans h
  rintro ω ⟨s,t,hcdf,hinc⟩
  have hd := (projected_indicator_domination u Q idem symm s t).trans hcdf
  have hr := dyadic_radius_pos K
  refine ⟨s,t,by dsimp [a] at *; nlinarith,?_⟩
  change M*_ < |linearProcess a Z s ω-linearProcess a Z t ω| at hinc
  rwa [factor s ω,factor t ω,← mul_sub,abs_mul,abs_of_pos hM,mul_lt_mul_iff_right₀ hM] at hinc

/-- Uniform convergence of the ordering CDF to a continuous limit gives
stochastic equicontinuity in threshold distance under the printed assumptions. -/
theorem equicontinuity {N : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (u : ∀ n, Fin (N n) → ℝ)
    (Q : ∀ n, EuclideanSpace ℝ (Fin (N n)) →L[ℝ] EuclideanSpace ℝ (Fin (N n)))
    (idem : ∀ n x, Q n (Q n x) = Q n x)
    (symm : ∀ n x y, inner ℝ (Q n x) y = inner ℝ x (Q n y))
    (Z : ∀ n, Fin (N n) → Ω n → ℝ) (ind : ∀ n, iIndepFun (Z n) (P n))
    (M : ℝ) (hM : 0 < M)
    (mgf : ∀ n i, HasSubgaussianMGF (Z n i) (⟨M^2,sq_nonneg _⟩ : ℝ≥0) (P n))
    (T : Set ℝ) (hc : IsCompact T) (F : ℝ → ℝ) (hF : ContinuousOn F T)
    (cdf : TendstoUniformlyOn (fun n ↦ indicatorCdf (u n)) F atTop T)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n in atTop, P n {ω | ∃ s ∈ T, ∃ t ∈ T, dist s t < δ ∧
         ε < |linearProcess (projectedCoefficient (u n) (Q n)) (Z n) s ω -
              linearProcess (projectedCoefficient (u n) (Q n)) (Z n) t ω|} < ENNReal.ofReal η := by
  obtain ⟨K,hbudget,hprob⟩ := exists_modulus_scale (div_pos hε hM) hη
  let r := (dyadicRadius K)^2/3
  have hr : 0 < r := by dsimp [r]; positivity [dyadic_radius_pos K]
  obtain ⟨δ,hδ,hcont⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hF) r hr
  refine ⟨δ,hδ,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp cdf r hr] with n hn
  refine lt_of_le_of_lt ((measure_mono ?_).trans
    (modulus (u n) (Q n) (idem n) (symm n) (Z n) (ind n) M hM (mgf n) K)) hprob
  rintro ω ⟨s,hs,t,ht,hd,hinc⟩
  have hdist := dist_triangle4 (indicatorCdf (u n) s) (F s) (F t) (indicatorCdf (u n) t)
  have hsmall := hcont s hs t ht hd
  have hs' := hn s hs
  rw [dist_comm] at hs'
  refine ⟨s,t,?_,(le_of_lt ?_).trans_lt hinc⟩
  · rw [← Real.dist_eq]
    dsimp [r] at hsmall hs'
    have ht' := hn t ht
    dsimp [r] at ht'
    linarith
  · simpa [mul_comm] using (lt_div_iff₀ hM).mp hbudget
end P0.IndicatorOracle
