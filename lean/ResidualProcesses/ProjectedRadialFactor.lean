import ResidualProcesses.MLPrediction

/-! The observed radial factor is consistent from the actual sampling
model and any already-proved positive noise-variance consistent fit. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology

namespace ResidualProcesses
namespace ProjectedRadialFactor

open PredictionMatrices ProjectedLikelihood ProjectedMoments MLPrediction LikelihoodPrediction

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Actual residual response energy: arbitrary random effects in col(Z)
drop out identically, so their distribution and moments are not needed. -/
theorem response_energy_converges (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (d q : ℕ → ℕ) (p : ℕ) (hd : ∀ n, 0 < d n) (hdlim : Tendsto d atTop atTop)
    (Z : (n : ℕ) → Matrix (Fin (d n)) (Fin (q n)) ℝ)
    (X : (n : ℕ) → Matrix (Fin (d n)) (Fin p) ℝ)
    (hq : Tendsto (fun n ↦ ((Z n).rank : ℝ)/(d n : ℝ)) atTop (𝓝 0))
    (β : ℕ → Fin p → ℝ) (σ : ℝ) (u ε : (n : ℕ) → Ω → Fin (d n) → ℝ)
    (huspace : ∀ n ω, u n ω ∈ LinearMap.range (Z n).mulVecLin)
    (hlaw : ∀ n, IdentDistrib (ε n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (d n)))) :
    Converges P (fun n ω ↦ sqNorm (noiseProjection (Z n) (X n) *ᵥ
      (X n *ᵥ β n+u n ω+σ • ε n ω))/(d n : ℝ)) (σ^2) := by
  let S := fun n ↦ meanProjection (Z n) (X n)
  have hrank := combined_rank_small d q p Z X hd hdlim hq
  have hres := residual_energy_converges P d (fun n ↦ (hd n).ne') hdlim S
    (fun n ↦ mean_projection_symmetric (Z n) (X n))
    (fun n ↦ mean_projection_idempotent (Z n) (X n)) ε hlaw hrank
  have hscaled := continuous_transfer P _ 1 hres (fun x ↦ σ^2*x) (by fun_prop)
  simp only [mul_one] at hscaled
  apply small_congr_ae P _ _ hscaled
  intro n
  apply Eventually.of_forall
  intro ω
  dsimp only
  rw [projected_sample (Z n) (X n) (β n) (u n ω) (ε n ω) σ (huspace n ω),sqNorm_smul]
  simp only [S,meanProjection,sub_sub_cancel]
  ring

/-- The observed radial multiplier uses the same variance fit as the
manuscript. Both numerator and denominator convergence are accounted for. -/
theorem radial_factor_converges (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (d q : ℕ → ℕ) (p : ℕ) (hd : ∀ n, 0 < d n) (hdlim : Tendsto d atTop atTop)
    (Z : (n : ℕ) → Matrix (Fin (d n)) (Fin (q n)) ℝ)
    (X : (n : ℕ) → Matrix (Fin (d n)) (Fin p) ℝ)
    (hq : Tendsto (fun n ↦ ((Z n).rank : ℝ)/(d n : ℝ)) atTop (𝓝 0))
    (β : ℕ → Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (u ε : (n : ℕ) → Ω → Fin (d n) → ℝ)
    (huspace : ∀ n ω, u n ω ∈ LinearMap.range (Z n).mulVecLin)
    (hlaw : ∀ n, IdentDistrib (ε n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (d n))))
    (t : ℕ → Ω → ℝ) (ht : Converges P t (σ^2)) :
    Converges P (fun n ω ↦ Real.sqrt (sqNorm (noiseProjection (Z n) (X n) *ᵥ
      (X n *ᵥ β n+u n ω+σ • ε n ω))/((d n : ℝ)*t n ω))) 1 := by
  have hE := response_energy_converges P d q p hd hdlim Z X hq β σ u ε huspace hlaw
  have hInv := continuous_transfer P t (σ^2) ht (fun z ↦ z⁻¹)
    (continuousAt_inv₀ (sq_pos_of_pos hσ).ne')
  have hprod := mul_converges P _ _ (σ^2) (σ^2)⁻¹ hE hInv
  rw [mul_inv_cancel₀ (sq_pos_of_pos hσ).ne'] at hprod
  have hroot := continuous_transfer P _ 1 hprod Real.sqrt Real.continuous_sqrt.continuousAt
  simp only [Real.sqrt_one] at hroot
  convert hroot using 1
  funext n ω
  congr 1
  field_simp

/-- Exact algebra connecting the normalized-energy factor with the
observable spherical-kernel simulation formula. -/
theorem radial_factor_identity (E n t : ℝ) (hE : 0 ≤ E) (hn : 0 ≤ n) :
    Real.sqrt (E/(n*t))=Real.sqrt E/(Real.sqrt t*Real.sqrt n) := by
  rw [Real.sqrt_div hE,Real.sqrt_mul hn]
  rw [mul_comm (Real.sqrt n)]

end ProjectedRadialFactor
end ResidualProcesses
