import Paper0.ProjectedScore
import Paper0.HalfspacePatterns
import ResidualProcesses.GaussianChaining

/-! Projected scores indexed by all pairs of weak linear cuts whose difference
has support in a thin band. Both cuts may be selected after seeing the marks. -/
open MeasureTheory ProbabilityTheory Finset Matrix
open scoped ENNReal NNReal BigOperators
namespace P0.IndicatorBand
open ResidualProcesses GeneralProjection ScoreEnvelope ProjectedScore
variable {n : ℕ} {K Ω : Type*} [Fintype K] [DecidableEq K]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem projected_mgf (G : Matrix (Fin n) K ℝ) (e : Ω → Fin n → ℝ)
    (ind : iIndepFun (fun i ω ↦ e ω i) P) {C b : ℝ≥0}
    (mgf : ∀ i, HasSubgaussianMGF (fun ω ↦ e ω i) C P)
    (w : Fin n → ℝ) (h : ∑ i, w i^2 ≤ (n:ℝ)*b) :
    HasSubgaussianMGF (fun ω ↦ score (marks G (e ω)) w) (b*C) P := by
  let q := residualMatrix G *ᵥ w
  let v := fun i ↦ (Real.sqrt n)⁻¹*q i
  have hv : ∑ i, v i^2 ≤ (b:ℝ) := by
    have hq := (RandomInterceptVerification.residual_sum_sq_le G w).trans h
    simp only [v,mul_pow,← mul_sum]
    by_cases hn : n=0
    · simp [hn]
    · have hs : Real.sqrt n ≠ 0 := by positivity
      rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      exact (inv_mul_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr hq
  have hi := ind.comp (fun i (x:ℝ) ↦ v i*x) (fun i ↦ measurable_const.mul measurable_id)
  let c (i : Fin n) : ℝ≥0 := ⟨v i^2,sq_nonneg _⟩
  have hsub : HasSubgaussianMGF (fun ω ↦ ∑ i, v i*e ω i) (∑ i, c i*C) P :=
    HasSubgaussianMGF.sum_of_iIndepFun hi (s:=univ) (c:=fun i ↦ c i*C)
    (fun i _ ↦ (mgf i).const_mul (v i))
  apply (GaussianChaining.subgaussian_mono hsub (w:=b*C) ?_).congr
  swap
  · rw [← sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]; exact hv
  apply ae_of_all; intro ω
  change ∑ i, v i * e ω i = score (marks G (e ω)) w
  rw [ProjectedScore.swap]; simp only [score,mul_sum,v,mul_assoc,q]

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

def diff (p : Finset (Fin n) × Finset (Fin n)) (i : Fin n) : ℝ :=
  (if i ∈ p.1 then 1 else 0) - (if i ∈ p.2 then 1 else 0)

noncomputable def patterns (z : Fin n → E) (b : ℝ≥0) :=
  ((HalfspacePatterns.cuts z) ×ˢ (HalfspacePatterns.cuts z)).filter
    fun p ↦ ∑ i, diff p i^2 ≤ (n:ℝ)*b

theorem pattern_count (z : Fin n → E) (b : ℝ≥0) :
    (patterns z b).card ≤ ((Module.finrank ℝ E+1)*(n+1)^(Module.finrank ℝ E))^2 := by
  apply (card_filter_le _ _).trans
  rw [card_product,sq]; apply Nat.mul_le_mul <;> simpa using HalfspacePatterns.count z

theorem tail (z : Fin n → E) (G : Matrix (Fin n) K ℝ) (e : Ω → Fin n → ℝ)
    (ind : iIndepFun (fun i ω ↦ e ω i) P) {C b : ℝ≥0}
    (mgf : ∀ i, HasSubgaussianMGF (fun ω ↦ e ω i) C P) {ε : ℝ} (hε : 0 ≤ ε) :
    P {ω | ∃ p ∈ patterns z b, ε ≤ |score (marks G (e ω)) (diff p)|} ≤
      (((Module.finrank ℝ E+1)*(n+1)^Module.finrank ℝ E)^2:ℕ) *
      ENNReal.ofReal (2*Real.exp (-ε^2/(2*(b*C:ℝ≥0)))) := by
  apply (GaussianChaining.finite_max_tail (patterns z b) _ (fun _ ↦ b*C) (fun _ ↦ ε)
    (fun p hp ↦ projected_mgf G e ind mgf (diff p) (mem_filter.mp hp).2) (fun _ _ ↦ hε)).trans
  simp only [sum_const,nsmul_eq_mul]
  gcongr; exact_mod_cast pattern_count z b

omit [FiniteDimensional ℝ E] in
/-- The sparsity premise of the tail bound follows from agreement off a band.
This allows arbitrary ties on either boundary. -/
theorem in_patterns (z : Fin n → E) {b : ℝ≥0} {p : Finset (Fin n) × Finset (Fin n)}
    (h1 : p.1 ∈ HalfspacePatterns.cuts z) (h2 : p.2 ∈ HalfspacePatterns.cuts z)
    (band : Finset (Fin n)) (size : (band.card:ℝ) ≤ n*b)
    (agree : ∀ i ∉ band, i ∈ p.1 ↔ i ∈ p.2) : p ∈ patterns z b := by
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨h1,h2⟩, ?_⟩
  calc ∑ i, diff p i^2 ≤ ∑ i : Fin n, (if i ∈ band then (1:ℝ) else 0) := by
         apply sum_le_sum; intro i _
         by_cases hi : i ∈ band
         · unfold diff; split_ifs <;> norm_num
         · simp [diff,agree i hi,hi]
       _ = (band.card : ℝ) := by simp
       _ ≤ _ := size
end P0.IndicatorBand
