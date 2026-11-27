import ResidualProcesses.ProjectedCalibration

/-! Joint conditional statistic kernels for finitely many smoothing scales
of one projected diagnostic and one statistic. One common Gaussian draw
preserves all dependence between the scale columns. -/

open MeasureTheory ProbabilityTheory Matrix

namespace ResidualProcesses
namespace ProjectedScaleKernel

open ProjectedLikelihood PredictionMatrices LikelihoodSummaries GaussianSubspaces
  ProjectedConditional SphericalDiagnosticDraw ConditionalParameterMaps
  RandomLMMKernels ProjectedStatisticKernel ProjectedRadialProcess FiniteGridStatistics

variable {J : Type*} [Fintype J]

/-- Joint measurability of the vector of scale statistics on one mark. -/
theorem statistics_measurable {H : Type*} [MeasurableSpace H] {n : ℕ} (useCvM : Bool)
    (w : H → J → Fin n → Fin n → ℝ) (hw : Measurable w) :
    Measurable (fun v : H × (Fin n → ℝ) ↦ fun j ↦ statistic useCvM (w v.1 j) v.2) := by
  apply Measurable.of_eval
  intro j
  exact ProjectedStatisticKernel.statistic_measurable useCvM (fun v ↦ w v j) ((measurable_pi_apply j).comp hw)

noncomputable def primaryKernel {n q p : ℕ} (useCvM : Bool)
    (Z : Matrix (Fin n) (Fin q) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (t : ((Fin n → ℝ) × ℝ) → ℝ) (ht : Measurable t)
    (w : ((Fin n → ℝ) × ℝ) → J → Fin n → Fin n → ℝ) (hw : Measurable w) :=
  parameterMap (markKernel Z X (fun v ↦ Real.sqrt (t v)) (Real.continuous_sqrt.measurable.comp ht))
    (fun v ↦ fun j ↦ statistic useCvM (w v.1 j) v.2) (statistics_measurable useCvM w hw)

instance primaryKernel_markov {n q p : ℕ} (useCvM : Bool)
    (Z : Matrix (Fin n) (Fin q) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    [Nonempty (Fin (noiseDimension Z X))]
    (t : ((Fin n → ℝ) × ℝ) → ℝ) (ht : Measurable t)
    (w : ((Fin n → ℝ) × ℝ) → J → Fin n → Fin n → ℝ) (hw : Measurable w) :
    IsMarkovKernel (primaryKernel useCvM Z X t ht w hw) := by
  unfold primaryKernel markKernel
  infer_instance

/-- Actual original-sample joint conditional law across smoothing scales,
not a reconstruction from separate marginal conditional laws. -/
theorem actual_primary_kernel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n q p : ℕ}
    (useCvM : Bool) (Z : Matrix (Fin n) (Fin q) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (hR : 0 < noiseDimension Z X)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 ≤ σ)
    (b : Ω → Fin q → ℝ) (ε : Ω → Fin n → ℝ)
    (hmb : Measurable b) (hmε : Measurable ε)
    (hε : HasLaw ε (standardNormalLaw (Fin n)) P) (hbε : IndepFun b ε P)
    (t : ((Fin n → ℝ) × ℝ) → ℝ) (ht : Measurable t)
    (w : ((Fin n → ℝ) × ℝ) → J → Fin n → Fin n → ℝ) (hw : Measurable w) :
    let y := fun ω ↦ X *ᵥ β+Z *ᵥ b ω+σ • ε ω
    (P.map (fun ω ↦ (summary Z X (y ω),fun j ↦ statistic useCvM (w (summary Z X (y ω)) j)
      ((Real.sqrt (t (summary Z X (y ω))))⁻¹ • (noiseProjection Z X *ᵥ y ω))))).IsCondKernel
      (primaryKernel useCvM Z X t ht w hw) := by
  intro y
  letI : Nonempty (Fin (noiseDimension Z X)) := ⟨⟨0,hR⟩⟩
  let scale := fun v ↦ Real.sqrt (t v)
  have hs : Measurable scale := Real.continuous_sqrt.measurable.comp ht
  let U := fun ω ↦ (summary Z X (y ω),(scale (summary Z X (y ω)))⁻¹ • (noiseProjection Z X *ᵥ y ω))
  have hy : Measurable y := by dsimp [y]; fun_prop
  have hQ : Measurable (fun ω ↦ summary Z X (y ω)) := (summary_measurable Z X).comp hy
  have hU : Measurable U := hQ.prodMk ((hs.comp hQ).inv.smul
    (MatrixMeasurability.measurable_mulVec _ _ measurable_const hy))
  haveI : IsProbabilityMeasure (P.map U) := ⟨by rw [Measure.map_apply hU MeasurableSet.univ]; simp⟩
  haveI : IsMarkovKernel (markKernel Z X scale hs) := by unfold markKernel; infer_instance
  have hk := actual_projected_conditional_kernel P Z X hR β σ hσ b ε hmb hmε hε hbε scale hs
  have hh := GeneralConditionalMarks.conditional_parameter_transform (P.map U) (markKernel Z X scale hs) hk
    (fun v ↦ fun j ↦ statistic useCvM (w v.1 j) v.2) (statistics_measurable useCvM w hw)
  rw [Measure.map_map (measurable_fst.prodMk (statistics_measurable useCvM w hw)) hU] at hh
  exact hh

/-- The same radial Gaussian draw implements the entire primary vector. -/
theorem primary_kernel_radial {n q p : ℕ} (hn : 0 < n) (useCvM : Bool)
    (Z : Matrix (Fin n) (Fin q) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (hR : 0 < noiseDimension Z X)
    (t : ((Fin n → ℝ) × ℝ) → ℝ) (ht : Measurable t)
    (w : ((Fin n → ℝ) × ℝ) → J → Fin n → Fin n → ℝ) (hw : Measurable w)
    (y : Fin n → ℝ) :
    primaryKernel useCvM Z X t ht w hw (summary Z X y)=(standardNormalLaw (Fin n)).map
      (fun z ↦ fun j ↦ gridStatistic useCvM
        (radialDraw Z X (w (summary Z X y) j) y (t (summary Z X y)) z)) := by
  letI : Nonempty (Fin (noiseDimension Z X)) := ⟨⟨0,hR⟩⟩
  haveI : IsMarkovKernel (markKernel Z X (fun v ↦ Real.sqrt (t v)) (Real.continuous_sqrt.measurable.comp ht)) := by
    unfold markKernel
    infer_instance
  have hm : Measurable (fun z ↦ fun j ↦ statistic useCvM (w (summary Z X y) j) z) :=
    Measurable.of_eval (fun j ↦ ProjectedStatisticKernel.fixed_statistic_measurable useCvM (w (summary Z X y) j))
  have hdraw : Measurable (fun z : Fin n → ℝ ↦
      (Real.sqrt (summary Z X y).2/(Real.sqrt (t (summary Z X y))*
        ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ z)‖)) • (noiseProjection Z X *ᵥ z)) := by fun_prop
  rw [primaryKernel,parameter_map_apply,mark_kernel_gaussian,Measure.map_map hm hdraw]
  congr 1
  funext z j
  simp only [Function.comp_apply]
  rw [radial_draw_formula hn,projected_statistic_identity]
  have hnorm : ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ z)‖=
      Real.sqrt (sqNorm (noiseProjection Z X *ᵥ z)) := by
    rw [sqNorm,← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (noiseProjection Z X *ᵥ z)),Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm]
  rfl

/-- Joint measurable reference draw with one shared Gaussian row. -/
theorem reference_measurable {H : Type*} [MeasurableSpace H] {n q p : ℕ} (useCvM : Bool)
    (Z : Matrix (Fin n) (Fin q) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (w : H → J → Fin n → Fin n → ℝ) (hw : Measurable w) :
    Measurable (fun v : H × (Fin n → ℝ) ↦ fun j ↦ gridStatistic useCvM (process Z X (w v.1 j) v.2)) := by
  apply Measurable.of_eval
  intro j
  apply (FiniteGridStatistics.statistic_measurable n useCvM).comp
  unfold process
  fun_prop

noncomputable def referenceKernel {H : Type*} [MeasurableSpace H] {n q p : ℕ} (useCvM : Bool)
    (Z : Matrix (Fin n) (Fin q) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (w : H → J → Fin n → Fin n → ℝ) (hw : Measurable w) :=
  parameterMap (Kernel.const H (standardNormalLaw (Fin n)))
    (fun v ↦ fun j ↦ gridStatistic useCvM (process Z X (w v.1 j) v.2))
    (reference_measurable useCvM Z X w hw)

instance referenceKernel_markov {H : Type*} [MeasurableSpace H] {n q p : ℕ} (useCvM : Bool)
    (Z : Matrix (Fin n) (Fin q) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (w : H → J → Fin n → Fin n → ℝ) (hw : Measurable w) :
    IsMarkovKernel (referenceKernel useCvM Z X w hw) := by unfold referenceKernel; infer_instance

theorem reference_kernel_apply {H : Type*} [MeasurableSpace H] {n q p : ℕ} (useCvM : Bool)
    (Z : Matrix (Fin n) (Fin q) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (w : H → J → Fin n → Fin n → ℝ) (hw : Measurable w) (e : H) :
    referenceKernel useCvM Z X w hw e=(standardNormalLaw (Fin n)).map
      (fun z ↦ fun j ↦ gridStatistic useCvM (process Z X (w e j) z)) := by
  rw [referenceKernel,parameter_map_apply,Kernel.const_apply]

end ProjectedScaleKernel
end ResidualProcesses
