import ResidualProcesses.SphericalDiagnosticDraw
import ResidualProcesses.ProjectedRadialProcess
import ResidualProcesses.FiniteGridStatistics

/-! Actual conditional statistic law under Gaussian observation sampling.
Weights and the fitted scale use only the observed likelihood summary.
The proved law agrees exactly with the radial Gaussian draw used for coupling. -/

open MeasureTheory ProbabilityTheory Matrix

namespace ResidualProcesses
namespace ProjectedPrimaryStatistic

open ProjectedLikelihood PredictionMatrices LikelihoodSummaries GaussianSubspaces
  ProjectedConditional SphericalDiagnosticDraw ConditionalParameterMaps
  RandomLMMKernels ProjectedStatisticKernel ProjectedRadialProcess FiniteGridStatistics

noncomputable def primaryKernel {n q p : ℕ} (useCvM : Bool)
    (Z : Matrix (Fin n) (Fin q) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (t : ((Fin n → ℝ) × ℝ) → ℝ) (ht : Measurable t)
    (w : ((Fin n → ℝ) × ℝ) → Fin n → Fin n → ℝ) (hw : Measurable w) :=
  parameterMap (markKernel Z X (fun v ↦ Real.sqrt (t v)) (Real.continuous_sqrt.measurable.comp ht))
    (fun v ↦ statistic useCvM (w v.1) v.2) (ProjectedStatisticKernel.statistic_measurable useCvM w hw)

instance primaryKernel_markov {n q p : ℕ} (useCvM : Bool)
    (Z : Matrix (Fin n) (Fin q) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    [Nonempty (Fin (noiseDimension Z X))]
    (t : ((Fin n → ℝ) × ℝ) → ℝ) (ht : Measurable t)
    (w : ((Fin n → ℝ) × ℝ) → Fin n → Fin n → ℝ) (hw : Measurable w) :
    IsMarkovKernel (primaryKernel useCvM Z X t ht w hw) := by
  unfold primaryKernel markKernel
  infer_instance

/-- The actual original-sample conditional law, rather than an assumed
spherical representation. Summary-measurable fitting and grid construction
are explicit; the random effects need no moments or Gaussian distribution. -/
theorem actual_primary_statistic_kernel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n q p : ℕ}
    (useCvM : Bool) (Z : Matrix (Fin n) (Fin q) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (hR : 0 < noiseDimension Z X)
    (β : Fin p → ℝ) (σ : ℝ) (hσ : 0 ≤ σ)
    (b : Ω → Fin q → ℝ) (ε : Ω → Fin n → ℝ)
    (hmb : Measurable b) (hmε : Measurable ε)
    (hε : HasLaw ε (standardNormalLaw (Fin n)) P) (hbε : IndepFun b ε P)
    (t : ((Fin n → ℝ) × ℝ) → ℝ) (ht : Measurable t)
    (w : ((Fin n → ℝ) × ℝ) → Fin n → Fin n → ℝ) (hw : Measurable w) :
    let y := fun ω ↦ X *ᵥ β+Z *ᵥ b ω+σ • ε ω
    (P.map (fun ω ↦ (summary Z X (y ω),statistic useCvM (w (summary Z X (y ω)))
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
    (fun v ↦ statistic useCvM (w v.1) v.2) (ProjectedStatisticKernel.statistic_measurable useCvM w hw)
  rw [Measure.map_map (measurable_fst.prodMk (ProjectedStatisticKernel.statistic_measurable useCvM w hw)) hU] at hh
  exact hh

/-- Exact radial implementation of the actual conditional primary kernel
at an observed summary, outside a Gaussian null event already proved by the
sphere construction. No limiting or coupling assertion enters this identity. -/
theorem primary_kernel_radial {n q p : ℕ} (hn : 0 < n) (useCvM : Bool)
    (Z : Matrix (Fin n) (Fin q) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (hR : 0 < noiseDimension Z X)
    (t : ((Fin n → ℝ) × ℝ) → ℝ) (ht : Measurable t)
    (w : ((Fin n → ℝ) × ℝ) → Fin n → Fin n → ℝ) (hw : Measurable w)
    (y : Fin n → ℝ) :
    primaryKernel useCvM Z X t ht w hw (summary Z X y)=(standardNormalLaw (Fin n)).map
      (fun z ↦ gridStatistic useCvM
        (radialDraw Z X (w (summary Z X y)) y (t (summary Z X y)) z)) := by
  letI : Nonempty (Fin (noiseDimension Z X)) := ⟨⟨0,hR⟩⟩
  haveI : IsMarkovKernel (markKernel Z X (fun v ↦ Real.sqrt (t v)) (Real.continuous_sqrt.measurable.comp ht)) := by
    unfold markKernel
    infer_instance
  have hm := ProjectedStatisticKernel.fixed_statistic_measurable useCvM (w (summary Z X y))
  have hdraw : Measurable (fun z : Fin n → ℝ ↦
      (Real.sqrt (summary Z X y).2/(Real.sqrt (t (summary Z X y))*
        ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ z)‖)) • (noiseProjection Z X *ᵥ z)) := by fun_prop
  rw [primaryKernel,parameter_map_apply,mark_kernel_gaussian,Measure.map_map hm hdraw]
  congr 1
  funext z
  simp only [Function.comp_apply]
  rw [radial_draw_formula hn,projected_statistic_identity]
  have hnorm : ‖WithLp.toLp 2 (noiseProjection Z X *ᵥ z)‖=
      Real.sqrt (sqNorm (noiseProjection Z X *ᵥ z)) := by
    rw [sqNorm,← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (noiseProjection Z X *ᵥ z)),Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm]
  rfl

end ProjectedPrimaryStatistic
end ResidualProcesses
