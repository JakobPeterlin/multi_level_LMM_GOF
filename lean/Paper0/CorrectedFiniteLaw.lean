import Paper0.CorrectedPartition
import Paper0.UnitGaussianComparison

/-! Proposition 8 on finite lists. All weights in the calculation include
the common factor 1/√n. The probability concerns the residual direction
given the fitting summaries. The multiplier law itself is given the data. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset
open scoped Matrix.Norms.L2Operator ENNReal
namespace P0.CorrectedFiniteLaw
open ResidualProcesses RandomLMMKernels ProjectedLikelihood GaussianSubspaces PredictionMatrices
  TildeCalibration SphericalLeverage CorrectedKernel CorrectedPartition CorrectedScoreBounds
  RadialGeneral FiniteGaussianLaws ProfileMultiplier
variable {N k m : ℕ} {I : Fin m → Type*} [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
    {J : Type*} [Fintype J] [DecidableEq J]
    (ids : (Σ u,I u) ≃ Fin N) (W : Matrix (Fin N) (Fin k) ℝ)
local notation "R" => noiseProjection W (noFixed N)
local notation "G" => standardNormalLaw (Fin N)

noncomputable def score (w : J → Fin N → ℝ) (z : Fin N → ℝ) (u : Fin m) (j : J) :=
  contribution (unit ids) (R *ᵥ w j) (matrix ids W *ᵥ marks W z) u

noncomputable def gram (w : J → Fin N → ℝ) : Matrix J J ℝ := fun i j ↦ (R *ᵥ w i) ⬝ᵥ (R *ᵥ w j)

theorem mean (hr : 0<noiseDimension W (noFixed N)) (w : J → Fin N → ℝ) (i j : J) :
    (∫ z, ∑ u, score ids W w z u i * score ids W w z u j ∂G)=gram W w i j := by
  have h := CorrectedPartition.mean ids W hr (w i) (w j)
  rw [integral_div] at h
  by_cases hn : 0<N
  · exact (div_left_inj' (by exact_mod_cast hn.ne' : (N:ℝ)≠0)).mp h
  · have hz : N=0 := Nat.eq_zero_of_not_pos hn
    subst N
    simp [gram,score,contribution,dotProduct]

theorem gram_bound (w : J → Fin N → ℝ) (hw : ∀ j, ∑ i, (w j i)^2≤1) :
    (gram W w).PosSemidef ∧ (∀ i j, |gram W w i j|≤1) ∧ (∀ j, ∑ i, ((R *ᵥ w j) i)^2≤1) := by
  let C : Matrix J (Fin N) ℝ := fun j ↦ R *ᵥ w j
  have le j : (∑ i, (C j i)^2)≤1 := (RandomInterceptVerification.residual_sum_sq_le _ _).trans (hw j)
  refine ⟨RadialGeneral.gram_posSemidef C,fun i j ↦ ?_,le⟩
  have h := (sum_mul_sq_le_sq_mul_sq univ (C i) (C j)).trans
    (mul_le_mul (le i) (le j) (sum_nonneg (fun _ _ ↦ sq_nonneg _)) zero_le_one)
  change |C i ⬝ᵥ C j|≤1
  rw [abs_le]; unfold dotProduct; constructor <;> nlinarith

/-- For fixed J, the probability of any given BL discrepancy is bounded
by L times χ² times the largest squared norm of a normalised unit weight.
L is independent of design, partition, fitted weights and residual rank. -/
theorem finite (μ : Measure ℝ) [IsProbabilityMeasure μ] (h₁ : ∫ x,x ∂μ=0)
    (h₂ : ∫ x,x^2 ∂μ=1) {ε : ℝ} (he : 0<ε) :
    ∃ L>0, ∀ {N k m : ℕ} {I : Fin m → Type} [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
      (ids : (Σ u,I u) ≃ Fin N) (W : Matrix (Fin N) (Fin k) ℝ)
      (w : J → Fin N → ℝ) (b : ℝ), 0<noiseDimension W (noFixed N) → 0≤b →
      (∀ j, ∑ i, (w j i)^2≤1) →
      (∀ j u, ∑ i ∈ univ.filter (fun i ↦ unit ids i=u), ((noiseProjection W (noFixed N) *ᵥ w j) i)^2 ≤ b) →
      (standardNormalLaw (Fin N)).real {z | ε≤blDistance (multiplierLaw μ (score ids W w z)) (centeredLaw (gram W w))} ≤
        L*(‖matrix ids W*noiseProjection W (noFixed N)*matrix ids W‖^2*b) := by
  -- The comparison constant depends only on J, the draw law and ε.
  obtain ⟨δ,hδ,near⟩ := MovingGaussian.uniform (J:=J) μ h₁ h₂ 1 ε he
  let d : ℝ := Fintype.card J
  let L := d*d*(2/δ^2)+d*(3/δ^4)+1
  refine ⟨L,by dsimp [L,d]; positivity,?_⟩
  intro N k m I fI de ids W w b hr hb hw units
  let A := matrix ids W
  let B := A*noiseProjection W (noFixed N)
  let C (j : J) := noiseProjection W (noFixed N) *ᵥ w j
  let coeff := score ids W w
  let K := gram W w
  let rate := ‖B*B.transpose‖^2*b
  have hg := gram_bound W w hw
  have h4 (j : J) (u : Fin m) : Integrable (fun z ↦ (coeff z u j)^4) (standardNormalLaw (Fin N)) := by
    let f (y : Fin N → ℝ) := (contribution (unit ids) (C j) (A *ᵥ y) u)^2
    have h := GaussianBlockMoments.direction_moment W f (by unfold f contribution mulVec dotProduct; fun_prop)
    simpa only [f,coeff,score,← pow_mul] using h.integrable_sq
  have mx j : (∑ u, ∫ z,(coeff z u j)^4 ∂standardNormalLaw (Fin N))≤3*rate := by
    have h := total_fourth W hr (unit ids) A (C j) b (units j)
    apply h.trans; unfold rate
    have h' := mul_le_mul_of_nonneg_left (hg.2.2 j) hb
    rw [mul_one] at h'
    exact (mul_le_mul_of_nonneg_left h' (by positivity : 0≤3*‖B*B.transpose‖^2)).trans_eq (by ring)
  have lp i j : MemLp (fun z ↦ ∑ u,coeff z u i*coeff z u j) 2 (standardNormalLaw (Fin N)) :=
    GaussianBlockMoments.direction_moment W (kernel (unit ids) A (C i) (C j)) (by unfold kernel contribution mulVec dotProduct; fun_prop)
  have var i j : Var[fun z ↦ ∑ u, coeff z u i*coeff z u j;standardNormalLaw (Fin N)]≤2*rate := by
    have h := covariance_variance W hr (unit ids) A (C i) (C j) b (units j)
    apply h.trans; unfold rate
    have h' := mul_le_mul_of_nonneg_left (hg.2.2 i) hb
    rw [mul_one] at h'
    exact (mul_le_mul_of_nonneg_left h' (by positivity : 0≤2*‖B*B.transpose‖^2)).trans_eq (by ring)
  have q := UnitGaussianComparison.at_radius μ ε δ hδ near (standardNormalLaw (Fin N)) coeff K rate
    hg.1 hg.2.1 (mul_nonneg (sq_nonneg _) hb) h4 mx lp (mean ids W hr w) var
  simpa only [rate,B,A,CorrectedPartition.covariance_matrix] using q
end P0.CorrectedFiniteLaw
