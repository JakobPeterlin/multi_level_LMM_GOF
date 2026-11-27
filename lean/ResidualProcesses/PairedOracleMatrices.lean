import ResidualProcesses.PairedJointCoefficient
import ResidualProcesses.PairedMatrixLimit

/-! The oracle statistic and the coefficient in (E2), computed from
the original design and projection matrices of the paired model. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace PairedOracleMatrices

open PairedMatrices PairedMatrixLimit PairedJointCoefficient

theorem projected_design (m : ℕ) :
    projection m*design m = Matrix.of (fun i k ↦
      (!![0,1;0,-1] : Matrix (Fin 2) (Fin 2) ℝ) i.1 k) := by
  rw [projection_blocks]
  ext ⟨i,j⟩ k
  fin_cases i <;> fin_cases k <;>
    norm_num [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
      Matrix.blockDiagonal_apply,contrastBlock,design]

noncomputable def oracleStatistic (m : ℕ) (v w : ℝ) (y : Row m → ℝ)
    (a β t : ℝ) : ℝ :=
  (√(2*m:ℝ))⁻¹/√(2*w) * ∑ i, threshold (ordering m v w y a β i) t *
    (projection m *ᵥ (y-design m *ᵥ ![a,β])) i

noncomputable def matrixCoefficient (m : ℕ) (v w : ℝ) (y : Row m → ℝ)
    (a β t : ℝ) : Fin 2 → ℝ :=
  fun k ↦ (((design m).transpose*(projection m).transpose) *ᵥ
    (fun i ↦ threshold (ordering m v w y a β i) t)) k/(2*m*√(2*w))

theorem oracle_eq_scalar (m : ℕ) (v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0)
    (y : Row m → ℝ) (a β t : ℝ) :
    oracleStatistic m v w y a β t = (1/√w)*((√(m:ℝ))⁻¹/2)*
      ∑ j, ((y (0,j)-y (1,j))/2-β)*
        Paired.h β t (a+(1-w/v)*((y (0,j)+y (1,j))/2-a)) := by
  rw [oracleStatistic,paired_normalization]
  congr 1
  rw [Fintype.sum_prod_type,Fin.sum_univ_two,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [ordering_apply m v w hv hw,projected_residual,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  dsimp only [Paired.h]
  ring

theorem matrix_coefficient_eq_scalar (m : ℕ) (v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0)
    (y : Row m → ℝ) (a β t : ℝ) :
    matrixCoefficient m v w y a β t =
      ![0,((∑ j, Paired.h β t (a+(1-w/v)*((y (0,j)+y (1,j))/2-a)))/m)/(2*√(2*w))] := by
  funext k
  dsimp only [matrixCoefficient]
  rw [← Matrix.transpose_mul,projected_design]
  fin_cases k
  · norm_num [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Fintype.sum_prod_type,
      Fin.sum_univ_two]
  · norm_num [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Fintype.sum_prod_type,
      Fin.sum_univ_two]
    simp only [ordering_apply m v w hv hw,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_fin_one,Paired.h]
    rw [sum_sub_distrib]
    ring

theorem observation_coefficient_eq {Ω : Type*} (M D : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (a β : ℝ) (v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) (t : ℝ) :
    matrixCoefficient n v w (observations M D n ω) a β t =
      ![0,coefficient (fun j ω ↦ a+(1-w/v)*(M j ω-a)) β (√2*√w) n ω t] := by
  rw [matrix_coefficient_eq_scalar n v w hv hw]
  have hm (j : Fin n) :
      (observations M D n ω (0,j)+observations M D n ω (1,j))/2 = M j.val ω := by
    dsimp [observations]
    ring
  simp_rw [hm]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ Paired.h β t (a+(1-w/v)*(M j ω-a)))]
  simp only [coefficient,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]

theorem observation_oracle_eq {Ω : Type*} (M D : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (a β : ℝ) (v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) (t : ℝ) :
    oracleStatistic n v w (observations M D n ω) a β t =
      (√n)⁻¹*∑ j ∈ range n, ((D j ω-β)/√w)*
        (Paired.h β t (a+(1-w/v)*(M j ω-a))/2) := by
  rw [oracle_eq_scalar n v w hv hw]
  have hm (j : Fin n) :
      (observations M D n ω (0,j)+observations M D n ω (1,j))/2 = M j.val ω := by
    dsimp [observations]
    ring
  have hd (j : Fin n) :
      (observations M D n ω (0,j)-observations M D n ω (1,j))/2 = D j.val ω := by
    dsimp [observations]
    ring
  simp_rw [hm,hd]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (D j ω-β)*Paired.h β t (a+(1-w/v)*(M j ω-a)))]
  simp only [mul_sum]
  apply sum_congr rfl
  intro j hj
  ring

noncomputable def matrixSampleVector {Ω ι : Type*} (M D : ℕ → Ω → ℝ)
    (a β : ℝ) (v w : ℝ≥0) (t : ι → ℝ) (n : ℕ) (ω : Ω) : Option (Option ι) → ℝ
  | none => √(2*n:ℝ)*(Probability.sampleMean M n ω-a)
  | some none => √(2*n:ℝ)*(Probability.sampleMean D n ω-β)
  | some (some i) => oracleStatistic n v w (observations M D n ω) a β (t i)

theorem matrix_sample_vector_eq {Ω ι : Type*} (M D : ℕ → Ω → ℝ)
    (a β : ℝ) (v w : ℝ≥0) (hv : v ≠ 0) (hw : w ≠ 0) (t : ι → ℝ) (n : ℕ) (ω : Ω) :
    matrixSampleVector M D a β v w t n ω =
      PairedJointLimit.sampleVector M D a β (1-(w:ℝ)/(v:ℝ)) w t n ω := by
  have hvR : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  have hwR : (w:ℝ) ≠ 0 := by exact_mod_cast hw
  funext i
  cases i with
  | none => rfl
  | some i =>
    cases i with
    | none => rfl
    | some i => exact observation_oracle_eq M D n ω a β v w hvR hwR (t i)

/-- The finite joint limit in (E2) for the original matrix oracle and
matrix coefficient, with the fitted means included. All hypotheses are
the primitive sampling assumptions of the paired indicator example. -/
theorem original_array_matrix_joint_limit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ × Fin 3 → Ω → ℝ) (hX : ∀ p, Measurable (X p)) (hi : iIndepFun X P)
    (b e : ℝ≥0) (hb : 0 < b) (he : 0 < e)
    (hB : ∀ j, HasLaw (X (j,0)) (gaussianReal 0 b) P)
    (hplus : ∀ j, HasLaw (X (j,1)) (gaussianReal 0 e) P)
    (hminus : ∀ j, HasLaw (X (j,2)) (gaussianReal 0 e) P)
    (a β : ℝ) (hβ : 0 ≤ β) :
    let v : ℝ≥0 := b+e/2
    let w : ℝ≥0 := e/2
    let κ : ℝ := 1-(w:ℝ)/(v:ℝ)
    let vC : ℝ≥0 := NNReal.mk (κ^2) (sq_nonneg κ)*v
    let σ := √2*√(w:ℝ)
    let M := fun j ω ↦ PairedSampling.pairMean a (fun i ↦ X (j,i) ω)
    let D := fun j ω ↦ PairedSampling.pairDifference β (fun i ↦ X (j,i) ω)
    ∃ (P' : Measure ((ℕ → ℝ) × ℝ))
      (Y : ((ℕ → ℝ) × ℝ) → C(BrownianProperties.Time,ℝ))
      (T : ((ℕ → ℝ) × ℝ) → ℝ), ∃ hP' : IsProbabilityMeasure P', letI := hP'
      Measurable Y ∧ Measurable T ∧ BrownianProperties.HasBrownianLaws (fun ω t ↦ Y ω t) P' ∧
      HasLaw T (gaussianReal 0 (2*v)) P' ∧ IndepFun T (fun ω t ↦ Y ω t) P' ∧
      ∀ (d : ℕ) (t : Fin d → ℝ), TendstoInDistribution
        (fun n ω ↦ (matrixSampleVector M D a β v w t n ω,
          fun i ↦ matrixCoefficient n v w (observations M D n ω) a β (t i))) atTop
        (fun ω ↦ (BrownianJoint.jointCandidate σ
          (fun i ↦ PairedFiniteLimits.normalTime a vC (t i-β))
          (fun i ↦ PairedFiniteLimits.normalTime a vC (t i+β)) (fun u ↦ Y ω u) (T ω),
          limitCoefficient a vC β σ t)) (fun _ ↦ P) P' := by
  intro v w κ vC σ M D
  obtain ⟨P',Y,T,hP',hY,hT,hBrown,hTL,hInd,_,hlimit⟩ :=
    original_array_joint_limit_with_coefficients X hX hi b e hb he hB hplus hminus a β hβ
  let := hP'
  have hw : w ≠ 0 := ne_of_gt (by dsimp [w]; positivity)
  have hv : v ≠ 0 := ne_of_gt (by dsimp [v]; positivity)
  have hvR : (v:ℝ) ≠ 0 := by exact_mod_cast hv
  have hwR : (w:ℝ) ≠ 0 := by exact_mod_cast hw
  refine ⟨P',Y,T,hP',hY,hT,hBrown,hTL,hInd,?_⟩
  intro d t
  simp only [matrix_sample_vector_eq M D a β v w hv hw t,
    observation_coefficient_eq M D _ _ a β v w hvR hwR]
  exact hlimit d t

end PairedOracleMatrices
end ResidualProcesses
