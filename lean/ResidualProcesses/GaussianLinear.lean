import ResidualProcesses.GaussianChaining
import ResidualProcesses.Algebra

/-! Apply the checked chaining bound to linear combinations of independent
standard normal observations. Increment MGFs and the covariance semimetric
are derived from the sampling law and coefficient vectors. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped BigOperators NNReal ENNReal

namespace ResidualProcesses
namespace GaussianLinear

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The sub-Gaussian variance parameter of a weighted sum is the sum of
squared weights, derived from independent standard normal observations. -/
theorem weighted_sum_subgaussian {ι : Type*} [Fintype ι]
    (Z : ι → Ω → ℝ) (hi : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (a : ι → ℝ) :
    HasSubgaussianMGF (fun ω ↦ ∑ i, a i * Z i ω)
      (Real.toNNReal (∑ i, (a i)^2)) P := by
  classical
  have hia : iIndepFun (fun i ω ↦ a i * Z i ω) P :=
    hi.comp (fun i x ↦ a i*x) (fun i ↦ measurable_const.mul measurable_id)
  have hsub (i : ι) : HasSubgaussianMGF (fun ω ↦ a i*Z i ω)
      (NNReal.mk ((a i)^2) (sq_nonneg _)) P := by
    have h := (GaussianChaining.gaussian_subgaussian (hZ i)).const_mul (a i)
    change HasSubgaussianMGF (fun ω ↦ a i*Z i ω)
      (NNReal.mk ((a i)^2) (sq_nonneg _)*1) P at h
    rwa [mul_one] at h
  have h := HasSubgaussianMGF.sum_of_iIndepFun hia (fun i (_ : i ∈ univ) ↦ hsub i)
  have heq : (∑ i, NNReal.mk ((a i)^2) (sq_nonneg _)) =
      Real.toNNReal (∑ i, (a i)^2) := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum, Real.coe_toNNReal _ (sum_nonneg fun i _ ↦ sq_nonneg (a i))]
    rfl
  convert! h using 1
  exact heq.symm

noncomputable def linearProcess {ι T : Type*} [Fintype ι]
    (a : T → EuclideanSpace ℝ ι) (Z : ι → Ω → ℝ) (t : T) (ω : Ω) : ℝ :=
  ∑ i, a t i * Z i ω

/-- Every increment has the MGF bound corresponding to Euclidean distance
between its coefficient vectors. No process regularity is assumed. -/
theorem linear_increment_subgaussian {ι T : Type*} [Fintype ι]
    (Z : ι → Ω → ℝ) (hi : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (a : T → EuclideanSpace ℝ ι) (s t : T) :
    HasSubgaussianMGF (fun ω ↦ linearProcess a Z s ω-linearProcess a Z t ω)
      (Real.toNNReal ((dist (a s) (a t))^2)) P := by
  have h := weighted_sum_subgaussian Z hi hZ (fun i ↦ a s i-a t i)
  have heq : (dist (a s) (a t))^2 = ∑ i, (a s i-a t i)^2 := by
    rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [heq]
  convert h using 1
  ext ω
  simp only [linearProcess, sub_mul, sum_sub_distrib]

/-- The chaining modulus for a Gaussian linear process follows from cdf
domination of coefficient distances and finitely many coefficient patterns.
These are deterministic algebraic properties, not convergence assumptions. -/
theorem linear_process_modulus [IsProbabilityMeasure P]
    {ι T L : Type*} [Fintype ι] [Nonempty T] [Finite L]
    (Z : ι → Ω → ℝ) (hi : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (a : T → EuclideanSpace ℝ ι) (label : T → L)
    (hlabel : ∀ s t, label s = label t → a s = a t)
    (F : T → ℝ) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1)
    (hdom : ∀ s t, (dist (a s) (a t))^2 ≤ |F s-F t|) (K : ℕ) :
    P {ω | ∃ s t, dist (a s) (a t) ≤ GaussianChaining.dyadicRadius K ∧
      2*GaussianChaining.chainBudget K+2*GaussianChaining.dyadicBudget K <
        |linearProcess a Z s ω-linearProcess a Z t ω|} ≤
      GaussianChaining.chainFailure K+ENNReal.ofReal (20*(1/2:ℝ)^K) := by
  apply GaussianChaining.finite_pattern_gaussian_modulus label F h0 h1
    (fun s t ↦ dist (a s) (a t)) (fun _ _ ↦ dist_nonneg)
    (fun _ _ ↦ dist_comm _ _) (fun _ _ _ ↦ dist_triangle _ _ _) hdom
    (linearProcess a Z) ?_ (linear_increment_subgaussian Z hi hZ a) K
  intro s t heq
  have ha := hlabel s t heq
  exact ⟨by simp [ha], fun ω ↦ by simp [linearProcess,ha]⟩

noncomputable def indicatorCdf {n : ℕ} (u : Fin n → ℝ) (t : ℝ) : ℝ :=
  (∑ i, threshold (u i) t)/(n:ℝ)

noncomputable def indicatorVector {n : ℕ} (u : Fin n → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ threshold (u i) t)

noncomputable def projectedCoefficient {n : ℕ} (u : Fin n → ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (Real.sqrt (n:ℝ))⁻¹ • Q (indicatorVector u t)

/-- The empirical ordering map has values in the unit interval. -/
theorem indicator_cdf_bounds {n : ℕ} (u : Fin n → ℝ) (t : ℝ) :
    0 ≤ indicatorCdf u t ∧ indicatorCdf u t ≤ 1 := by
  have h0 (i : Fin n) : 0 ≤ threshold (u i) t := by unfold threshold; split_ifs <;> norm_num
  have h1 (i : Fin n) : threshold (u i) t ≤ 1 := by unfold threshold; split_ifs <;> norm_num
  constructor
  · exact div_nonneg (sum_nonneg fun i _ ↦ h0 i) (Nat.cast_nonneg n)
  · by_cases hn : n = 0
    · subst n
      simp [indicatorCdf]
    · have hnr : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      unfold indicatorCdf
      apply (div_le_iff₀ hnr).mpr
      simpa using sum_le_sum (fun i (_ : i ∈ univ) ↦ h1 i)

/-- Projection contraction proves the cdf domination used by chaining
for the actual normalized indicator coefficient vectors. -/
theorem projected_indicator_domination {n : ℕ} (u : Fin n → ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hidem : ∀ x, Q (Q x) = Q x)
    (hsymm : ∀ x y, inner ℝ (Q x) y = inner ℝ x (Q y)) (s t : ℝ) :
    (dist (projectedCoefficient u Q s) (projectedCoefficient u Q t))^2 ≤
      |indicatorCdf u s-indicatorCdf u t| := by
  have hordered (s t : ℝ) (hst : s ≤ t) :
      (dist (projectedCoefficient u Q t) (projectedCoefficient u Q s))^2 ≤
        indicatorCdf u t-indicatorCdf u s := by
    have h := universal_indicator_modulus n u s t hst Q hidem hsymm
    have heq : projectedCoefficient u Q t-projectedCoefficient u Q s =
        (Real.sqrt (n:ℝ))⁻¹ • Q
          (WithLp.toLp 2 (fun i ↦ threshold (u i) t-threshold (u i) s)) := by
      simp only [projectedCoefficient,← smul_sub,← map_sub]
      rfl
    rw [dist_eq_norm,heq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    simpa only [indicatorCdf,div_eq_mul_inv,sub_mul,mul_comm,mul_sub] using h
  rcases le_total s t with hst | hts
  · rw [dist_comm]
    exact (hordered s t hst).trans (by rw [abs_sub_comm]; exact le_abs_self _)
  · exact (hordered t s hts).trans (le_abs_self _)

/-- Indicator vectors have at most `2^n` patterns; equal patterns give
identical coefficients even after projection. -/
theorem projected_indicator_pattern {n : ℕ} (u : Fin n → ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (s t : ℝ) (h : (fun i ↦ decide (u i ≤ s)) = (fun i ↦ decide (u i ≤ t))) :
    projectedCoefficient u Q s = projectedCoefficient u Q t := by
  have hv : indicatorVector u s = indicatorVector u t := by
    apply congrArg (WithLp.toLp 2)
    funext i
    have hi := congrFun h i
    change threshold (u i) s = threshold (u i) t
    unfold threshold
    by_cases hs : u i ≤ s <;> by_cases ht : u i ≤ t
    all_goals simp [hs,ht] at hi ⊢
  simp only [projectedCoefficient,hv]

/-- A nonasymptotic oracle indicator bound derived from independent
standard normals and a self-adjoint projection. It holds for every design,
sample size, and real ordering vector, with no asymptotic assumption. -/
theorem projected_indicator_modulus [IsProbabilityMeasure P]
    {n : ℕ} (u : Fin n → ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hidem : ∀ x, Q (Q x) = Q x)
    (hsymm : ∀ x y, inner ℝ (Q x) y = inner ℝ x (Q y))
    (Z : Fin n → Ω → ℝ) (hi : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (K : ℕ) :
    P {ω | ∃ s t : ℝ,
      dist (projectedCoefficient u Q s) (projectedCoefficient u Q t) ≤ 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K <
        |linearProcess (projectedCoefficient u Q) Z s ω-
          linearProcess (projectedCoefficient u Q) Z t ω|} ≤
      ENNReal.ofReal (60/(2:ℝ)^K) := by
  have h := linear_process_modulus Z hi hZ (projectedCoefficient u Q)
    (fun t i ↦ decide (u i ≤ t)) (projected_indicator_pattern u Q)
    (indicatorCdf u) (fun t ↦ (indicator_cdf_bounds u t).1)
    (fun t ↦ (indicator_cdf_bounds u t).2)
    (projected_indicator_domination u Q hidem hsymm) K
  simpa only [GaussianChaining.modulus_budget_eq,GaussianChaining.modulus_failure_eq,
    GaussianChaining.dyadicRadius] using h

/-- A measurable list of representatives for all attained indicator
patterns. The extra point lies strictly below every observation. -/
noncomputable def patternRepresentative {n : ℕ} (u : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => -(∑ i, |u i|)-1
  | some i => u i

theorem empty_representative_lt {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    patternRepresentative u none < u i := by
  have hi : |u i| ≤ ∑ j, |u j| := single_le_sum (fun j _ ↦ abs_nonneg (u j)) (mem_univ i)
  have hn := neg_abs_le (u i)
  change -(∑ j, |u j|)-1 < u i
  linarith

/-- Every real threshold agrees exactly with one of the `n+1` measurable
representatives, including ties and the empty pattern. -/
theorem indicator_representative_exists {n : ℕ} (u : Fin n → ℝ) (t : ℝ) :
    ∃ i : Option (Fin n), indicatorVector u (patternRepresentative u i) = indicatorVector u t := by
  classical
  let S := univ.filter (fun i ↦ u i ≤ t)
  by_cases hs : S.Nonempty
  · obtain ⟨i,hi,hmax⟩ := S.exists_max_image u hs
    refine ⟨some i,?_⟩
    apply congrArg (WithLp.toLp 2)
    funext j
    have hit : u i ≤ t := (mem_filter.mp hi).2
    have hiff : u j ≤ u i ↔ u j ≤ t := by
      constructor
      · exact fun h ↦ h.trans hit
      · intro h
        exact hmax j (mem_filter.mpr ⟨mem_univ _,h⟩)
    change threshold (u j) (u i) = threshold (u j) t
    simp only [threshold,hiff]
  · refine ⟨none,?_⟩
    apply congrArg (WithLp.toLp 2)
    funext j
    have hj : ¬u j ≤ t := fun h ↦ hs ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    change threshold (u j) (patternRepresentative u none) = threshold (u j) t
    simp only [threshold,hj,not_le.mpr (empty_representative_lt u j),↓reduceIte]

/-- Reducing a supremum event to `n+1` explicitly measurable pattern
representatives avoids measurability assumptions on uncountable suprema. -/
theorem indicator_pair_reduction {n : ℕ} (u : Fin n → ℝ)
    (R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Prop) :
    (∃ s t : ℝ, R (indicatorVector u s) (indicatorVector u t)) ↔
      ∃ i j : Option (Fin n),
        R (indicatorVector u (patternRepresentative u i))
          (indicatorVector u (patternRepresentative u j)) := by
  constructor
  · rintro ⟨s,t,h⟩
    obtain ⟨i,hi⟩ := indicator_representative_exists u s
    obtain ⟨j,hj⟩ := indicator_representative_exists u t
    exact ⟨i,j,by simpa only [hi,hj] using h⟩
  · rintro ⟨i,j,h⟩
    exact ⟨patternRepresentative u i,patternRepresentative u j,h⟩

end GaussianLinear
end ResidualProcesses
