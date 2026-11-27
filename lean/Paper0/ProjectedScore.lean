import Paper0.ScoreEnvelope
open MeasureTheory ProbabilityTheory Finset Matrix Filter Topology
open scoped BigOperators ENNReal
namespace P0.ProjectedScore
open ScoreEnvelope ResidualProcesses.GeneralProjection
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {n : ℕ} {K : Type*} [Fintype K] [DecidableEq K]

noncomputable def marks (G : Matrix (Fin n) K ℝ) (e : Fin n → ℝ) (i : Fin n) : ℝ :=
  (Real.sqrt n)⁻¹ * (residualMatrix G *ᵥ e) i

theorem swap (G : Matrix (Fin n) K ℝ) (e w : Fin n → ℝ) :
    score (marks G e) w = (Real.sqrt n)⁻¹ * score e (residualMatrix G *ᵥ w) := by
  have eq : w ⬝ᵥ (residualMatrix G *ᵥ e) = (residualMatrix G *ᵥ w) ⬝ᵥ e := by
    rw [dotProduct_mulVec, ← mulVec_transpose, residual_matrix_symmetric]
  unfold score marks
  rw [mul_sum]
  simp_rw [mul_left_comm _ (Real.sqrt (n:ℝ))⁻¹, ← mul_sum]
  exact congrArg ((Real.sqrt (n:ℝ))⁻¹ * ·) eq

theorem contrast_mean (G : Matrix (Fin n) K ℝ) (e : Ω → Fin n → ℝ)
    (h2 : ∀ i, MemLp (fun ω ↦ e ω i) 2 P)
    (iso : ∀ i j, (∫ ω, e ω i * e ω j ∂P) = if i=j then 1 else 0)
    (w : Fin n → ℝ) :
    (∫ ω, |score (marks G (e ω)) w| ∂P) ≤ (Real.sqrt n)⁻¹ * Real.sqrt (∑ i, w i ^ 2) := by
  have hmem : MemLp (fun ω ↦ score (e ω) (residualMatrix G *ᵥ w)) 2 P :=
    memLp_finsetSum _ (fun i _ ↦ (h2 i).const_mul _)
  have henergy := projected_energy G e h2 iso w
  have hp := abs_mean_of_energy hmem (Real.sqrt_nonneg (∑ i, w i^2))
    (by rwa [Real.sq_sqrt (sum_nonneg (fun i _ ↦ sq_nonneg _))])
  simp_rw [swap, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), integral_const_mul]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

theorem coordinate (G : Matrix (Fin n) K ℝ) (e : Ω → Fin n → ℝ)
    (h2 : ∀ i, MemLp (fun ω ↦ e ω i) 2 P)
    (iso : ∀ i j, (∫ ω, e ω i * e ω j ∂P) = if i=j then 1 else 0) (i : Fin n) :
    (∫ ω, |marks G (e ω) i| ∂P) ≤ (Real.sqrt n)⁻¹ := by
  simpa [score, Pi.single_apply] using contrast_mean G e h2 iso (Pi.single i 1)

theorem box (G : Matrix (Fin n) K ℝ) (e : Ω → Fin n → ℝ)
    (h2 : ∀ i, MemLp (fun ω ↦ e ω i) 2 P)
    (iso : ∀ i j, (∫ ω, e ω i * e ω j ∂P) = if i=j then 1 else 0)
    (w : Fin n → ℝ) (B : ℝ) (hB : 0 ≤ B) (hw : ∀ i, |w i| ≤ B) :
    (∫ ω, |score (marks G (e ω)) w| ∂P) ≤ B := by
  have hsq : ∑ i, w i^2 ≤ (n:ℝ)*B^2 := by
    simpa using sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ ↦
      show w i^2 ≤ B^2 from by simpa using (sq_le_sq₀ (abs_nonneg _) hB).mpr (hw i))
  apply (contrast_mean G e h2 iso w).trans
  have h := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hB] at h
  calc _ ≤ (Real.sqrt n)⁻¹ * (Real.sqrt n * B) := by gcongr
       _ ≤ B := by by_cases hn : n=0 <;> simp [hn, ← mul_assoc, hB]

end P0.ProjectedScore
