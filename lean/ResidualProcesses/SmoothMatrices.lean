import ResidualProcesses.SmoothWeights
import ResidualProcesses.ContinuousModulus
import ResidualProcesses.LMMFiniteLimits
import ResidualProcesses.BoundedProcesses

/-! The smooth process and covariance are the paper's actual finite matrix
expressions. Their measurability, path boundedness, and projected Gaussian
modulus are derived from the continuous scalar weights. -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped Real ENNReal

namespace ResidualProcesses
namespace SmoothMatrices

open SmoothWeights GeneralProjection GaussianMatrixTransforms RandomLMMKernels
open BoundedProcesses MatrixMeasurability ProjectionMeasurability

variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

noncomputable def weights {I : Type*} (w : Weight) (u : Fin n → ℝ) (t : I → ℝ) :
    Matrix I (Fin n) ℝ := fun j i ↦ (Real.sqrt (n:ℝ))⁻¹*w (u i-t j)

noncomputable def canonicalMetric (w : Weight) (G : Matrix (Fin n) κ ℝ)
    (u : Fin n → ℝ) (s t : ℝ) : ℝ :=
  dist (coefficient w u (residualProjection G) s) (coefficient w u (residualProjection G) t)

omit [Fintype κ] [DecidableEq κ] in
theorem weights_measurable {Ω I : Type*} [MeasurableSpace Ω]
    (w : Weight) (u : Ω → Fin n → ℝ) (hu : Measurable u) (t : I → ℝ) :
    Measurable (fun ω ↦ weights w (u ω) t) := by
  apply Measurable.of_eval
  intro j
  apply Measurable.of_eval
  intro i
  exact (w.continuous.measurable.comp (((measurable_pi_apply i).comp hu).sub_const (t j))).const_mul _

omit [Fintype κ] [DecidableEq κ] in
theorem weights_process {I : Type*} (w : Weight) (u z : Fin n → ℝ) (t : I → ℝ) :
    weights w u t *ᵥ z = fun j ↦ process w u z (t j) := by
  ext j
  simp only [weights,process,Matrix.mulVec,dotProduct,mul_assoc,Finset.mul_sum]

theorem coefficient_matrix (w : Weight) (G : Matrix (Fin n) κ ℝ) (u : Fin n → ℝ) (t : ℝ) :
    coefficient w u (residualProjection G) t =
      WithLp.toLp 2 (fun i ↦ (Real.sqrt (n:ℝ))⁻¹*(residualMatrix G *ᵥ (fun j ↦ w (u j-t))) i) := by
  unfold coefficient
  rw [← residual_matrix_apply]
  rfl

theorem projected_process (w : Weight) (G : Matrix (Fin n) κ ℝ) (u x : Fin n → ℝ) (t : ℝ) :
    process w u (residualMatrix G *ᵥ x) t =
      ∑ i, coefficient w u (residualProjection G) t i*x i := by
  rw [coefficient_matrix]
  simp only [process,mul_assoc,← Finset.mul_sum]
  congr 1
  change (fun i ↦ w (u i-t)) ⬝ᵥ (residualMatrix G *ᵥ x) =
    (residualMatrix G *ᵥ (fun i ↦ w (u i-t))) ⬝ᵥ x
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,residual_matrix_symmetric]

theorem canonical_metric_domination (w : Weight) (G : Matrix (Fin n) κ ℝ)
    (u : Fin n → ℝ) (s t : ℝ) :
    (canonicalMetric w G u s t)^2 ≤ |mean w u s-mean w u t| :=
  universal_smooth_modulus w u (residualProjection G)
    (residual_projection_idempotent G) (residual_projection_symmetric G) s t

theorem canonical_metric_matrix (w : Weight) (G : Matrix (Fin n) κ ℝ)
    (u : Fin n → ℝ) (s t : ℝ) :
    (canonicalMetric w G u s t)^2 =
      ((fun i ↦ w (u i-s)-w (u i-t)) ⬝ᵥ
        (residualMatrix G *ᵥ (fun i ↦ w (u i-s)-w (u i-t))))/(n:ℝ) := by
  unfold canonicalMetric coefficient
  rw [dist_eq_norm,← smul_sub,← map_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)]
  have hdiff : vector w u s-vector w u t =
      WithLp.toLp 2 (fun i ↦ w (u i-s)-w (u i-t)) := rfl
  rw [hdiff,projection_norm_sq_matrix,div_eq_mul_inv,mul_comm]

theorem coefficient_measurable {Ω : Type*} [MeasurableSpace Ω]
    (w : Weight) (G : Ω → Matrix (Fin n) κ ℝ) (u : Ω → Fin n → ℝ)
    (hG : Measurable G) (hu : Measurable u) (t : ℝ) :
    Measurable (fun ω ↦ coefficient w (u ω) (residualProjection (G ω)) t) := by
  simp_rw [coefficient_matrix]
  apply (WithLp.measurable_toLp 2 _).comp
  have hv : Measurable (fun ω i ↦ w (u ω i-t)) :=
    Measurable.of_eval (fun i ↦ w.continuous.measurable.comp
      (((measurable_pi_apply i).comp hu).sub_const t))
  have hmul := measurable_mulVec _ _ (residual_matrix_measurable.comp hG) hv
  exact Measurable.of_eval (fun i ↦ ((measurable_pi_apply i).comp hmul).const_mul _)

theorem canonical_metric_measurable {Ω : Type*} [MeasurableSpace Ω]
    (w : Weight) (G : Ω → Matrix (Fin n) κ ℝ) (u : Ω → Fin n → ℝ)
    (hG : Measurable G) (hu : Measurable u) (s t : ℝ) :
    Measurable (fun ω ↦ canonicalMetric w (G ω) (u ω) s t) :=
  (coefficient_measurable w G u hG hu s).dist (coefficient_measurable w G u hG hu t)

theorem canonical_metric_continuous (w : Weight) (G : Matrix (Fin n) κ ℝ) (u : Fin n → ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ canonicalMetric w G u p.1 p.2) :=
  ((coefficient_continuous w u (residualProjection G)).comp continuous_fst).dist
    ((coefficient_continuous w u (residualProjection G)).comp continuous_snd)

theorem modulus_measurable {Ω : Type*} [MeasurableSpace Ω]
    (w : Weight) (G : Ω → Matrix (Fin n) κ ℝ) (u z : Ω → Fin n → ℝ)
    (hG : Measurable G) (hu : Measurable u) (hz : Measurable z) (r b : ℝ) :
    MeasurableSet {ω | ∃ s t, canonicalMetric w (G ω) (u ω) s t < r ∧
      b < |process w (u ω) (z ω) s-process w (u ω) (z ω) t|} :=
  ContinuousModulus.strict_modulus_measurable _ _
    (canonical_metric_measurable w G u hG hu) (process_measurable w u z hu hz)
    (fun ω ↦ canonical_metric_continuous w (G ω) (u ω))
    (fun ω ↦ process_continuous w (u ω) (z ω)) r b

omit [Fintype κ] [DecidableEq κ] in
theorem process_abs_bound (w : Weight) (u z : Fin n → ℝ) (t : ℝ) :
    |process w u z t| ≤ (Real.sqrt (n:ℝ))⁻¹*∑ i, |z i| := by
  rw [process,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (n:ℝ))⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (w.bounds _).1]
  exact mul_le_of_le_one_left (abs_nonneg _) (w.bounds _).2

omit [Fintype κ] [DecidableEq κ] in
noncomputable def path {I : Type*} (w : Weight) (t : I → ℝ) (u z : Fin n → ℝ) : BoundedPath I :=
  ⟨fun i ↦ process w u z (t i),memℓp_infty ⟨(Real.sqrt (n:ℝ))⁻¹*∑ i, |z i|,by
    rintro _ ⟨i,rfl⟩
    exact process_abs_bound w u z (t i)⟩⟩

omit [Fintype κ] [DecidableEq κ] in
theorem path_apply {I : Type*} (w : Weight) (t : I → ℝ) (u z : Fin n → ℝ) (i : I) :
    path w t u z i = process w u z (t i) := rfl

theorem projected_gaussian_modulus (w : Weight) (G : Matrix (Fin n) κ ℝ)
    (u : Fin n → ℝ) (K : ℕ) :
    (standardNormalLaw (Fin n)) {x | ∃ s t, canonicalMetric w G u s t < 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K <
        |process w u (residualMatrix G *ᵥ x) s-process w u (residualMatrix G *ᵥ x) t|} ≤
      ENNReal.ofReal (60/(2:ℝ)^K) := by
  apply ContinuousModulus.continuous_gaussian_modulus _ (mean w u) (mean_bounds w u)
    (canonicalMetric w G u) (fun _ _ ↦ dist_nonneg) (fun _ _ ↦ dist_comm _ _)
    (fun _ _ _ ↦ dist_triangle _ _ _) (canonical_metric_domination w G u)
    (canonical_metric_continuous w G u) _ (fun x ↦ process_continuous w u _) ?_ K
  intro s t
  simp_rw [projected_process]
  exact GaussianLinear.linear_increment_subgaussian _ (standard_normal_independent (Fin n))
    standard_normal_coordinate_law (coefficient w u (residualProjection G)) s t

theorem normal_mark_modulus {E : Type*} [MeasurableSpace E]
    (w : Weight) (G : E → Matrix (Fin n) κ ℝ) (hG : Measurable G)
    (e : E) (u : Fin n → ℝ) (K : ℕ) :
    normalMarkKernel G hG e {z | ∃ s t, canonicalMetric w (G e) u s t < 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K < |process w u z s-process w u z t|} ≤
        ENNReal.ofReal (60/(2:ℝ)^K) := by
  have hm : Measurable (fun z : Fin n → ℝ ↦ residualMatrix (G e) *ᵥ z) :=
    measurable_mulVec _ _ measurable_const measurable_id
  have hA : MeasurableSet {z : Fin n → ℝ | ∃ s t,
      canonicalMetric w (G e) u s t < 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K < |process w u z s-process w u z t|} :=
    modulus_measurable w (fun _ ↦ G e) (fun _ ↦ u) id
      measurable_const measurable_const measurable_id _ _
  rw [normal_mark_kernel_apply,Measure.map_apply hm hA]
  exact projected_gaussian_modulus w (G e) u K

end SmoothMatrices
end ResidualProcesses
