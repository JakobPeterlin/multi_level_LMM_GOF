import Paper0.CorrectedFiniteLaw
import Paper0.ConditionalLawDistance

/-! Proposition 8 with the printed weights in [0,1], a possibly changing
fitted covariance and convergence in probability over the data. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator ENNReal
namespace P0.CorrectedFiniteLimit
open ResidualProcesses RandomLMMKernels ProjectedLikelihood GaussianSubspaces PredictionMatrices
  GeneralProjection TildeCalibration CorrectedPartition CorrectedFiniteLaw FiniteGaussianLaws
  RadialGeneral ProfileMultiplier
variable {J Ω : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace Ω]
variable {N : ℕ}
noncomputable def normalize (w : J → Fin N → ℝ) (j : J) := (Real.sqrt N)⁻¹ • w j

theorem energy (w : J → Fin N → ℝ) (hw : ∀ j i, |w j i|≤1) (j : J) :
    (∑ i, (normalize w j i)^2)≤1 := by
  have h : (∑ i, (w j i)^2) ≤ (N:ℝ) := by
    calc _ ≤ ∑ _ : Fin N, (1:ℝ)^2 := sum_le_sum (fun i _ ↦ (sq_le_sq).mpr (by simpa using hw j i))
         _ = _ := by simp
  simp only [normalize,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum,inv_pow,Real.sq_sqrt (Nat.cast_nonneg N)]
  by_cases hp : 0<N
  · exact (mul_le_mul_of_nonneg_left h (by positivity : 0≤(N:ℝ)⁻¹)).trans_eq (inv_mul_cancel₀ (by exact_mod_cast hp.ne' : (N:ℝ)≠0))
  · have e : N=0 := Nat.eq_zero_of_not_pos hp
    simp [e]

theorem unit_energy {m : ℕ} (unit : Fin N → Fin m) (R : Matrix (Fin N) (Fin N) ℝ)
    (w : J → Fin N → ℝ) {b : ℝ} (hb : ∀ j u, ∑ i ∈ univ.filter (fun i ↦ unit i=u), ((R *ᵥ w j) i)^2 ≤ b) (j : J) (u : Fin m) :
    (∑ i ∈ univ.filter (fun i ↦ unit i=u), ((R *ᵥ normalize w j) i)^2)≤b/N := by
  simp only [normalize,mulVec_smul,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum,inv_pow,Real.sq_sqrt (Nat.cast_nonneg N)]
  rw [div_eq_inv_mul]; gcongr; exact hb j u

theorem measurable_gap {m : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (v : Ω → Fin m → J → ℝ) (mv : Measurable v) (K : Ω → Matrix J J ℝ) (mk : Measurable K) :
    Measurable (fun x ↦ blDistance (multiplierLaw μ (v x)) (centeredLaw (K x))) := by
  let X (x : Ω) := multiplierSum (v x)
  let Y (x : Ω) (g : J → ℝ) := CFC.sqrt (K x) *ᵥ g
  have mx : Measurable (fun z : Ω × (Fin m → ℝ) ↦ X z.1 z.2) := by
    unfold X multiplierSum; fun_prop
  have my : Measurable (fun z : Ω × (J → ℝ) ↦ Y z.1 z.2) := factor_measurable K mk
  let u := TopologicalSpace.denseSeq (J → ℝ)
  have hu := TopologicalSpace.denseRange_denseSeq (J → ℝ)
  exact ConditionalLawDistance.measurable_distance
    (Kernel.const Ω (Measure.pi fun _ : Fin m ↦ μ)) (Kernel.const Ω (standardNormalLaw J))
    X Y (fun x ↦ mx.comp (measurable_const.prodMk measurable_id)) (fun x ↦ my.comp (measurable_const.prodMk measurable_id))
    (fun _ ↦ u) (fun x a ↦ hu _) (fun x a ↦ hu _) (fun i ↦ mx.dist measurable_const) (fun i ↦ my.dist measurable_const)

/-- The design is given. Fitted weights may be arbitrary measurable
functions of the fitting summaries. The second coordinate of the product
law represents the independent residual direction. -/
theorem converges (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (mean : ∫ x,x ∂μ=0) (second : ∫ x,x^2 ∂μ=1)
    (N k m : ℕ → ℕ) (I : (n : ℕ) → Fin (m n) → Type)
    [∀ n u,Fintype (I n u)] [∀ n u,DecidableEq (I n u)]
    (ids : ∀ n, (Σ u,I n u) ≃ Fin (N n)) (W : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (w : (n : ℕ) → Ω → J → Fin (N n) → ℝ) (mw : ∀ n, Measurable (w n))
    (b : ℕ → Ω → ℝ) (hb : ∀ n x, 0≤b n x) (hw : ∀ n x j i, |w n x j i|≤1)
    (rank : ∀ᶠ n in atTop, 0<noiseDimension (W n) (noFixed (N n)))
    (units : ∀ n x j u, ∑ i ∈ univ.filter (fun i ↦ unit (ids n) i=u),
      ((noiseProjection (W n) (noFixed (N n)) *ᵥ w n x j) i)^2 ≤ b n x)
    (rate : ∀ η>0, Tendsto (fun n ↦ P {x | η < ‖matrix (ids n) (W n)*noiseProjection (W n) (noFixed (N n))*matrix (ids n) (W n)‖^2*(b n x/(N n))}) atTop (𝓝 0)) :
    ∀ ε>0, Tendsto (fun n ↦ (P.prod (standardNormalLaw (Fin (N n))))
      {z | ε≤blDistance (multiplierLaw μ (score (ids n) (W n) (normalize (w n z.1)) z.2))
        (centeredLaw (gram (W n) (normalize (w n z.1))))}) atTop (𝓝 0) := by
  intro ε he
  let Q n := standardNormalLaw (Fin (N n))
  let E n := {z : Ω × (Fin (N n) → ℝ) | ε≤blDistance (multiplierLaw μ
    (score (ids n) (W n) (normalize (w n z.1)) z.2)) (centeredLaw (gram (W n) (normalize (w n z.1))))}
  have me n : MeasurableSet (E n) := by
    apply measurableSet_le measurable_const (measurable_gap μ _ ?_ _ ?_)
    · have md := TildeRepresentation.direction_measurable (W n)
      unfold score CorrectedKernel.contribution normalize SphericalLeverage.marks mulVec dotProduct
      fun_prop
    · unfold CorrectedFiniteLaw.gram normalize mulVec dotProduct; fun_prop
  obtain ⟨L,hL,comp⟩ := CorrectedFiniteLaw.finite (J:=J) μ mean second he
  apply MinimumRankConsistency.unconditional P Q E me
  intro η hp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (rate (η/L) (div_pos hp hL)) (Eventually.of_forall fun _ ↦ zero_le)
  filter_upwards [rank] with n hn
  apply measure_mono; intro x hx
  have upper := comp (ids n) (W n) (normalize (w n x)) (b n x/(N n)) hn (div_nonneg (hb n x) (Nat.cast_nonneg _))
    (energy _ (hw n x)) (unit_energy _ _ _ (units n x))
  have lo := (ENNReal.ofReal_lt_iff_lt_toReal hp.le (measure_ne_top _ _)).mp hx
  apply (div_lt_iff₀ hL).mpr
  rw [mul_comm]
  exact lt_of_lt_of_le lo upper
end P0.CorrectedFiniteLimit
