import ResidualProcesses.GeneralScaleCalibration
import ResidualProcesses.REMLPrediction

/-! Actual approximate-global ML/REML sampling-to-calibration assembly for
one F/O diagnostic under the explicit fitted-matrix condition (GC). -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal MatrixOrder

namespace ResidualProcesses
namespace MLREMLGeneralCalibration

open ProjectedLikelihood LikelihoodSummaries GaussianSubspaces MLPrediction
  ProjectedStatisticKernel RandomLMMKernels LikelihoodPrediction

noncomputable def objective {n q p : ℕ} (restricted : Bool)
    (Z : Matrix (Fin n) (Fin q) ℝ) (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (θ : CovarianceParameter (Fin q)) : ℝ :=
  if restricted then REMLProjected.contrastObjective (ContrastBasis.contrastMatrix X)
    (fittedCovariance Z θ) y else profiledObjective X (fittedCovariance Z θ) y

set_option maxHeartbeats 1200000

/-- Primitive finite-covariance mixed-model sampling and actual approximate
ML/REML optimisation imply original F/O conditional laws and conditional/
unconditional fixed/growing-B scale calibration under (GC)/(PN). Neither
noise consistency nor a statistic/process approximation is a premise.
The explicit (GC)/(PN) conditions still require verification for a design. -/
theorem mlreml_general_calibration {Ω J : Type*} [Fintype J] [Nonempty J] [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (N q : ℕ → ℕ) (p : ℕ) (hN : ∀ n, 0 < N n) (hNlim : Tendsto N atTop atTop)
    (Z : (n : ℕ) → Matrix (Fin (N n)) (Fin (q n)) ℝ)
    (X : (n : ℕ) → Matrix (Fin (N n)) (Fin p) ℝ)
    (hX : ∀ n, Function.Injective (X n).mulVec)
    (hR : ∀ n, 0 < noiseDimension (Z n) (X n))
    (hq : Tendsto (fun n ↦ ((Z n).rank : ℝ)/(N n : ℝ)) atTop (𝓝 0))
    (β : ℕ → Fin p → ℝ) (G₀ : (n : ℕ) → Matrix (Fin (q n)) (Fin (q n)) ℝ)
    (σ K : ℝ) (hσ : 0 < σ) (hK : 0 < K) (hG : ∀ n, (G₀ n).PosSemidef)
    (htrace : ∀ n, (Z n*G₀ n*(Z n).transpose).trace ≤ K*(N n : ℝ))
    (b : (n : ℕ) → Ω → Fin (q n) → ℝ) (ε : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (hmb : ∀ n, Measurable (b n)) (hmε : ∀ n, Measurable (ε n))
    (hu : ∀ n i, MemLp (fun ω ↦ (Z n *ᵥ b n ω) i) 2 (P n))
    (hum : ∀ n i, (∫ ω, (Z n *ᵥ b n ω) i ∂P n)=0)
    (hucov : ∀ n, GaussianMatrixTransforms.covarianceMatrix (fun ω ↦ Z n *ᵥ b n ω) (P n)=Z n*G₀ n*(Z n).transpose)
    (hε : ∀ n, HasLaw (ε n) (standardNormalLaw (Fin (N n))) (P n))
    (hbε : ∀ n, IndepFun (b n) (ε n) (P n))
    (F : (n : ℕ) → Set (CovarianceParameter (Fin (q n))))
    (htrue : ∀ n, (⟨(σ^2,G₀ n),sq_pos_of_pos hσ,hG n⟩ : CovarianceParameter (Fin (q n))) ∈ F n)
    (fit : (n : ℕ) → Ω → F n) (δ : ℕ → Ω → ℝ) (restricted : Bool)
    (hδ : StochasticBounds.Small P (fun n ω ↦ δ n ω/(N n : ℝ)))
    (hfit : ∀ n, ∀ᵐ ω ∂P n,
      ApproximateGlobal (fun θ : F n ↦ objective restricted (Z n) (X n)
        (X n *ᵥ β n+Z n *ᵥ b n ω+σ • ε n ω) θ.val) (fit n ω) (δ n ω))
    (select : (n : ℕ) → ((Fin (N n) → ℝ) × ℝ) → F n)
    (hselect : ∀ n, Measurable (select n))
    (hselection : ∀ n ω, fit n ω=select n (summary (Z n) (X n)
      (X n *ᵥ β n+Z n *ᵥ b n ω+σ • ε n ω)))
    (w : (n : ℕ) → ((Fin (N n) → ℝ) × ℝ) → J → Fin (N n) → Fin (N n) → ℝ)
    (hw : ∀ n, Measurable (w n))
    (hw01 : ∀ n v c j i, 0 ≤ w n v c j i ∧ w n v c j i ≤ 1)
    (ho : ∀ n v c j l, (∀ i, w n v c j i ≤ w n v c l i) ∨ (∀ i, w n v c l i ≤ w n v c j i))
    (isF useCvM : Bool) :
    let y := fun n ω ↦ X n *ᵥ β n+Z n *ᵥ b n ω+σ • ε n ω
    let Q := fun n ω ↦ summary (Z n) (X n) (y n ω)
    let θ := fun n v ↦ (select n v).val
    let hθ : ∀ n, Measurable (θ n) := fun n ↦ measurable_subtype_coe.comp (hselect n)
    let t := fun n v ↦ (θ n v).val.1
    let ht : ∀ n, Measurable (t n) := fun n ↦ (measurable_subtype_coe.comp (hθ n)).fst
    let G := fun n v ↦ (t n v)⁻¹ • (θ n v).val.2
    let hmG : ∀ n, Measurable (G n) := fun n ↦ (ht n).inv.smul ((measurable_subtype_coe.comp (hθ n)).snd)
    let A := fun n v ↦ GeneralConditionalMarks.fittedDiagnostics (Z n) (X n) (G n) v isF
    let hmA : ∀ n, Measurable (A n) := fun n ↦ (measurable_pi_apply isF).comp
      (GeneralConditionalMarks.fitted_diagnostics_measurable (Z n) (X n) (G n) (hmG n))
    let D := fun n v ↦ SecondaryDiagnosticLaw.fittedSecondary (Z n) (X n) (G n) v isF
    let hmD : ∀ n, Measurable (D n) := fun n ↦ (measurable_pi_apply isF).comp
      (SecondaryDiagnosticLaw.fitted_secondary_measurable (Z n) (X n) (G n) (hmG n))
    let μ := fun n ↦ GeneralScaleKernel.primaryKernel useCvM (Z n) (X n) (t n) (ht n) (A n) (hmA n) (w n) (hw n)
    let ρ := fun n ↦ GeneralScaleKernel.referenceKernel useCvM (D n) (hmD n) (w n) (hw n)
    (∀ c : J, ∀ r : ℝ, 0 < r → Tendsto (fun n ↦ P n {ω | r < ‖fun l ↦
      (Real.sqrt (N n : ℝ))⁻¹*(w n (Q n ω) c l ⬝ᵥ GeneralScaleKernel.offset (t n) (A n) (Q n ω))‖}) atTop (𝓝 0)) →
    (∀ c : J, ∀ a : ℝ, 0 < a → Tendsto (fun n ↦ P n {ω | ∃ l,
      a < (w n (Q n ω) c l ⬝ᵥ ((D n (Q n ω)*(D n (Q n ω)).transpose-noiseProjection (Z n) (X n))
        *ᵥ w n (Q n ω) c l))/(N n : ℝ)}) atTop (𝓝 0)) →
    (∀ c γ, 0 < γ → ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop,
      P n {ω | ¬Nondegenerate useCvM (Matrix.fromCols (Z n) (X n)) (w n (Q n ω) c) a}<ENNReal.ofReal γ) →
    (∀ n, (P n |>.map (fun ω ↦ (Q n ω,fun c ↦ statistic useCvM (w n (Q n ω) c)
      ((Real.sqrt (t n (Q n ω)))⁻¹ • (A n (Q n ω) *ᵥ y n ω))))).IsCondKernel (μ n)) ∧
    ScaleRankLaw.RankValid P (fun n ω ↦ μ n (Q n ω)) (fun n ω ↦ ρ n (Q n ω)) ∧
    ScaleUnconditionalCalibration.RankValid P (fun n ↦ (Fin (N n) → ℝ) × ℝ) Q μ ρ := by
  intro y Q θ hθ t ht G hmG A hmA D hmD μ ρ hoff hvar hPN
  let u := fun n ω ↦ Z n *ᵥ b n ω
  have huspace n ω : u n ω ∈ LinearMap.range (Z n).mulVecLin := ⟨b n ω,rfl⟩
  have hind n : IndepFun (u n) (ε n) (P n) := (hbε n).comp
    (MatrixMeasurability.measurable_mulVec (fun _ ↦ Z n) id measurable_const measurable_id) measurable_id
  have hnoise : Converges P (fun n ω ↦ (fit n ω).val.val.1) (σ^2) := by
    cases restricted
    · exact (ml_noise_and_prediction_asymptotic P N q p Z X β G₀ σ K hσ hK hG hX hN hNlim
        hq htrace u ε hu hum hucov huspace hind (fun n ↦ (hε n).identDistrib HasLaw.id)
        F htrue fit δ hδ hfit).1
    · exact (REMLPrediction.reml_noise_and_prediction_asymptotic P N q p Z X β G₀ σ K hσ hK hG hX hN hNlim
        hq htrace u ε hu hum hucov huspace hind (fun n ↦ (hε n).identDistrib HasLaw.id)
        F htrue fit δ hδ hfit).1
  have hfitθ n ω : (fit n ω).val=θ n (Q n ω) := congrArg Subtype.val (hselection n ω)
  have htcons : Converges P (fun n ω ↦ t n (Q n ω)) (σ^2) := by simpa only [hfitθ] using hnoise
  have hGfit n v : (G n v).PosSemidef := (θ n v).property.2.smul (inv_nonneg.mpr (θ n v).property.1.le)
  have hAR n v : A n v*noiseProjection (Z n) (X n)=noiseProjection (Z n) (X n) := by
    have hh := DiagnosticDecomposition.diagnostics_preserve_combined (Z n) (X n) (G n v) (hGfit n v)
    cases isF
    · exact hh.2.2.1
    · exact hh.1
  have hDR n v : D n v*noiseProjection (Z n) (X n)=noiseProjection (Z n) (X n) := by
    have hh := DiagnosticCovariance.secondary_preserves_combined (Z n) (X n) (G n v) (hGfit n v)
    cases isF
    · exact hh.2
    · exact hh.1
  have hDD n v : D n v*(D n v).transpose ≤ 1 := by
    have hh := DiagnosticCovariance.secondary_covariances_le_one (Z n) (X n) (G n v) (hGfit n v) (hX n)
    cases isF
    · exact hh.2
    · exact hh.1
  exact GeneralScaleCalibration.general_scale_calibration P N q p hN hNlim Z X hR hq β σ hσ b ε
    hmb hmε hε hbε t ht A D hmA hmD hAR hDR hDD w hw hw01 ho useCvM htcons hoff hvar hPN

end MLREMLGeneralCalibration
end ResidualProcesses
