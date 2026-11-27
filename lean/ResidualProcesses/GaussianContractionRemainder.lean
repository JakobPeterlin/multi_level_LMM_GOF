import ResidualProcesses.MonotoneWeightGeometry
import ResidualProcesses.DiagnosticCovariance

/-! Uniform Gaussian remainder control for actual secondary diagnostic
matrices. The entropy bound is derived from bounded nested weights and the
secondary covariance contraction; no process supremum bound is assumed. -/

open Matrix Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators MatrixOrder ENNReal

namespace ResidualProcesses
namespace GaussianContractionRemainder

noncomputable def transposeMap {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (Matrix.toEuclideanLin D.transpose).toContinuousLinearMap

theorem transpose_map_apply {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    transposeMap D (WithLp.toLp 2 w)=WithLp.toLp 2 (D.transpose *ᵥ w) := rfl

/-- The squared coefficient norm is the actual secondary-remainder
quadratic variance, with the paper's normalisation. -/
theorem coefficient_variance {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    ‖MonotoneWeightGeometry.coefficient (transposeMap D) w‖^2=
      (w ⬝ᵥ ((D*D.transpose) *ᵥ w))/(n : ℝ) := by
  rw [MonotoneWeightGeometry.coefficient_norm_sq,transpose_map_apply,
    EuclideanSpace.real_norm_sq_eq]
  congr 1
  change (∑ i, (D.transpose *ᵥ w) i^2)=w ⬝ᵥ ((D*D.transpose) *ᵥ w)
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]
  simp only [dotProduct,pow_two]

/-- A covariance contraction supplies the coefficient-map contraction. -/
theorem transpose_map_contraction {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D*D.transpose ≤ 1) (x : EuclideanSpace ℝ (Fin n)) :
    ‖transposeMap D x‖ ≤ ‖x‖ := by
  have hp : (1-D*D.transpose).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hD)
  have hh := hp.dotProduct_mulVec_nonneg x.ofLp
  simp only [star_trivial,Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub] at hh
  have he : ‖transposeMap D x‖^2=x.ofLp ⬝ᵥ ((D*D.transpose) *ᵥ x.ofLp) := by
    rw [show x=WithLp.toLp 2 x.ofLp from rfl,transpose_map_apply,EuclideanSpace.real_norm_sq_eq]
    change (∑ i, (D.transpose *ᵥ x.ofLp) i^2)=x.ofLp ⬝ᵥ ((D*D.transpose) *ᵥ x.ofLp)
    rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]
    simp only [dotProduct,pow_two]
  have hx : ‖x‖^2=x.ofLp ⬝ᵥ x.ofLp := by rw [EuclideanSpace.real_norm_sq_eq]; simp only [dotProduct,pow_two]
  nlinarith [norm_nonneg (transposeMap D x),norm_nonneg x]

/-- The constructed coefficient process equals the weighted actual
secondary-remainder marks, without a distributional replacement. -/
theorem coefficient_process {n : ℕ} {Ω T : Type*}
    (D : Matrix (Fin n) (Fin n) ℝ) (w : T → Fin n → ℝ)
    (Z : Fin n → Ω → ℝ) (t : T) (ω : Ω) :
    GaussianLinear.linearProcess
      (fun t ↦ MonotoneWeightGeometry.coefficient (transposeMap D) (w t)) Z t ω=
      (Real.sqrt (n : ℝ))⁻¹*(w t ⬝ᵥ (D *ᵥ (fun i ↦ Z i ω))) := by
  simp only [GaussianLinear.linearProcess,MonotoneWeightGeometry.coefficient,
    transpose_map_apply,PiLp.smul_apply,smul_eq_mul,WithLp.ofLp_toLp,mul_assoc,← Finset.mul_sum]
  congr 1
  change (D.transpose *ᵥ w t) ⬝ᵥ (fun i ↦ Z i ω)=w t ⬝ᵥ (D *ᵥ (fun i ↦ Z i ω))
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]

/-- Uniform small-variance bound for every finite monotone-weight grid.
The selected variance threshold is independent of sample/grid dimension. -/
theorem uniform_remainder {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω T : Type*} [MeasurableSpace Ω] [Fintype T] [Nonempty T]
      (n : ℕ), 0 < n → ∀ (P : Measure Ω) [IsProbabilityMeasure P]
      (Z : Fin n → Ω → ℝ), iIndepFun Z P →
      (∀ i, HasLaw (Z i) (gaussianReal 0 1) P) →
      ∀ (D : Matrix (Fin n) (Fin n) ℝ), D*D.transpose ≤ 1 →
      ∀ (w : T → Fin n → ℝ), (∀ t i, 0 ≤ w t i ∧ w t i ≤ 1) →
      (∀ s t, (∀ i, w s i ≤ w t i) ∨ (∀ i, w t i ≤ w s i)) →
      (∀ t, (w t ⬝ᵥ ((D*D.transpose) *ᵥ w t))/(n : ℝ) ≤ δ) →
      P {ω | ∃ t, ε < |(Real.sqrt (n : ℝ))⁻¹*(w t ⬝ᵥ (D *ᵥ (fun i ↦ Z i ω)))|}<ENNReal.ofReal η := by
  obtain ⟨r,hr,hbound⟩ := GaussianLowVariance.uniform_small_coefficients hε hη
  refine ⟨r^2,sq_pos_of_pos hr,?_⟩
  intro Ω T _ _ _ n hn P _ Z hi hZ D hD w hw ho hv
  have hc := transpose_map_contraction D hD
  have ha t : ‖MonotoneWeightGeometry.coefficient (transposeMap D) (w t)‖ ≤ r := by
    have hvv := hv t
    rw [← coefficient_variance D (w t)] at hvv
    nlinarith [hvv,norm_nonneg (MonotoneWeightGeometry.coefficient (transposeMap D) (w t))]
  have hh := hbound P Z hi hZ
    (fun t ↦ MonotoneWeightGeometry.coefficient (transposeMap D) (w t))
    (fun t ↦ MonotoneWeightGeometry.mean (w t))
    (fun t ↦ (MonotoneWeightGeometry.mean_bounds hn (w t) (hw t)).1)
    (fun t ↦ (MonotoneWeightGeometry.mean_bounds hn (w t) (hw t)).2)
    (fun s t ↦ MonotoneWeightGeometry.metric_domination (transposeMap D) hc
      (w s) (w t) (hw s) (hw t) (ho s t)) ha
  simpa only [coefficient_process] using hh

/-- Vanishing maximum remainder variance implies conditional process
replacement in outer probability. The matrix and fitted grid may be random. -/
theorem conditional_remainder {E : Type*} [MeasurableSpace E]
    (P : ℕ → Measure E) [∀ n, IsProbabilityMeasure (P n)]
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n)
    (D : (n : ℕ) → E → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (hD : ∀ n e, D n e*(D n e).transpose ≤ 1)
    (w : (n : ℕ) → E → Fin (N n) → Fin (N n) → ℝ)
    (hw : ∀ n e t i, 0 ≤ w n e t i ∧ w n e t i ≤ 1)
    (ho : ∀ n e s t, (∀ i, w n e s i ≤ w n e t i) ∨ (∀ i, w n e t i ≤ w n e s i))
    (hv : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P n {e | ∃ t,
      δ < (w n e t ⬝ᵥ ((D n e*(D n e).transpose) *ᵥ w n e t))/(N n : ℝ)}) atTop (𝓝 0)) :
    ∀ ε γ : ℝ, 0 < ε → 0 < γ → Tendsto (fun n ↦ P n {e |
      γ < (RandomLMMKernels.standardNormalLaw (Fin (N n))).real {z | ∃ t,
        ε < |(Real.sqrt (N n : ℝ))⁻¹*(w n e t ⬝ᵥ (D n e *ᵥ z))|}}) atTop (𝓝 0) := by
  intro ε γ hε hγ
  obtain ⟨δ,hδ,hbound⟩ := uniform_remainder hε hγ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hv δ hδ) (fun _ ↦ bot_le)
  intro n
  apply measure_mono
  intro e he
  by_contra hh
  have hvv t : (w n e t ⬝ᵥ ((D n e*(D n e).transpose) *ᵥ w n e t))/(N n : ℝ) ≤ δ :=
    le_of_not_gt (fun h ↦ hh ⟨t,h⟩)
  letI : Nonempty (Fin (N n)) := ⟨⟨0,hN n⟩⟩
  have hb := hbound (N n) (hN n) (RandomLMMKernels.standardNormalLaw (Fin (N n)))
    (fun i z ↦ z i) (RandomLMMKernels.standard_normal_independent _)
    RandomLMMKernels.standard_normal_coordinate_law (D n e) (hD n e)
    (w n e) (hw n e) (ho n e) hvv
  have hr := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hb
  rw [ENNReal.toReal_ofReal hγ.le] at hr
  exact (not_lt_of_ge hr.le) he

/-- For actual fitted secondary F/O matrices, the remainder covariance is
Sigma-R and its contraction hypothesis follows from the proved identities. -/
theorem secondary_remainder {E : Type*} [MeasurableSpace E]
    (P : ℕ → Measure E) [∀ n, IsProbabilityMeasure (P n)]
    (N q p : ℕ → ℕ) (hN : ∀ n, 0 < N n)
    (Z : (n : ℕ) → Matrix (Fin (N n)) (Fin (q n)) ℝ)
    (X : (n : ℕ) → Matrix (Fin (N n)) (Fin (p n)) ℝ)
    (J : (n : ℕ) → E → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (hJR : ∀ n e, J n e*ProjectedLikelihood.noiseProjection (Z n) (X n)=
      ProjectedLikelihood.noiseProjection (Z n) (X n))
    (hJJ : ∀ n e, J n e*(J n e).transpose ≤ 1)
    (w : (n : ℕ) → E → Fin (N n) → Fin (N n) → ℝ)
    (hw : ∀ n e t i, 0 ≤ w n e t i ∧ w n e t i ≤ 1)
    (ho : ∀ n e s t, (∀ i, w n e s i ≤ w n e t i) ∨ (∀ i, w n e t i ≤ w n e s i))
    (hv : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P n {e | ∃ t,
      δ < (w n e t ⬝ᵥ ((J n e*(J n e).transpose-ProjectedLikelihood.noiseProjection (Z n) (X n))
        *ᵥ w n e t))/(N n : ℝ)}) atTop (𝓝 0)) :
    ∀ ε γ : ℝ, 0 < ε → 0 < γ → Tendsto (fun n ↦ P n {e |
      γ < (RandomLMMKernels.standardNormalLaw (Fin (N n))).real {z | ∃ t,
        ε < |(Real.sqrt (N n : ℝ))⁻¹*(w n e t ⬝ᵥ
          ((J n e-ProjectedLikelihood.noiseProjection (Z n) (X n)) *ᵥ z))|}}) atTop (𝓝 0) := by
  have he n e := DiagnosticCovariance.extra_covariance (Z n) (X n) (J n e) (hJR n e) (hJJ n e)
  apply conditional_remainder P N hN (fun n e ↦ J n e-ProjectedLikelihood.noiseProjection (Z n) (X n))
    (fun n e ↦ by rw [(he n e).1]; exact (he n e).2.2) w hw ho
  simpa only [fun n e ↦ (he n e).1] using hv

end GaussianContractionRemainder
end ResidualProcesses
