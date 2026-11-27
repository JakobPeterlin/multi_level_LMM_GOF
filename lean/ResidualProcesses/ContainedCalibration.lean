import ResidualProcesses.MLREMLGeneralCalibration

/-! Theorem `thm:projected-calibration` (main-text Theorem 8) for an arbitrary
contained fixed design `X = Z H`, as an explicit instance of the general (GC)
assembly: the fitted O offset and the extra secondary covariance vanish for every
feasible covariance, so only (PN) remains. Corollary `cor:projected-layouts`
derives the rank and trace hypotheses from a multilevel random-coefficient
description (bounded covariance, bounded average squared random covariates,
total coefficient count o(n)). -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal MatrixOrder

namespace ResidualProcesses
namespace ContainedCalibration

open GeneralProjection ProjectedLikelihood LikelihoodSummaries GaussianSubspaces MLPrediction
  ProjectedStatisticKernel RandomLMMKernels LikelihoodPrediction MLREMLGeneralCalibration
  DiagnosticDecomposition DiagnosticCovariance ConditionalDiagnosticAssembly

set_option maxHeartbeats 1600000 in
/-- Theorem `thm:projected-calibration`: ML/REML calibration of a projected O
diagnostic for a contained fixed design `X = Z H`, from primitive sampling
(Gaussian errors, finite-covariance random effects), rank(Z) = o(n), the trace
bound, approximate-global fitting with measurable summary selection, and (PN). -/
theorem contained_O_calibration {Ω J : Type*} [Fintype J] [Nonempty J] [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (N q : ℕ → ℕ) (p : ℕ) (hN : ∀ n, 0 < N n) (hNlim : Tendsto N atTop atTop)
    (Z : (n : ℕ) → Matrix (Fin (N n)) (Fin (q n)) ℝ)
    (X : (n : ℕ) → Matrix (Fin (N n)) (Fin p) ℝ)
    (H : (n : ℕ) → Matrix (Fin (q n)) (Fin p) ℝ) (hcontain : ∀ n, X n=Z n*H n)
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
    (useCvM : Bool) :
    let y := fun n ω ↦ X n *ᵥ β n+Z n *ᵥ b n ω+σ • ε n ω
    let Q := fun n ω ↦ summary (Z n) (X n) (y n ω)
    let θ := fun n v ↦ (select n v).val
    let hθ : ∀ n, Measurable (θ n) := fun n ↦ measurable_subtype_coe.comp (hselect n)
    let t := fun n v ↦ (θ n v).val.1
    let ht : ∀ n, Measurable (t n) := fun n ↦ (measurable_subtype_coe.comp (hθ n)).fst
    let G := fun n v ↦ (t n v)⁻¹ • (θ n v).val.2
    let hmG : ∀ n, Measurable (G n) := fun n ↦ (ht n).inv.smul ((measurable_subtype_coe.comp (hθ n)).snd)
    let A := fun n v ↦ GeneralConditionalMarks.fittedDiagnostics (Z n) (X n) (G n) v false
    let hmA : ∀ n, Measurable (A n) := fun n ↦ (measurable_pi_apply false).comp
      (GeneralConditionalMarks.fitted_diagnostics_measurable (Z n) (X n) (G n) (hmG n))
    let D := fun n v ↦ SecondaryDiagnosticLaw.fittedSecondary (Z n) (X n) (G n) v false
    let hmD : ∀ n, Measurable (D n) := fun n ↦ (measurable_pi_apply false).comp
      (SecondaryDiagnosticLaw.fitted_secondary_measurable (Z n) (X n) (G n) (hmG n))
    let μ := fun n ↦ GeneralScaleKernel.primaryKernel useCvM (Z n) (X n) (t n) (ht n) (A n) (hmA n) (w n) (hw n)
    let ρ := fun n ↦ GeneralScaleKernel.referenceKernel useCvM (D n) (hmD n) (w n) (hw n)
    (∀ c γ, 0 < γ → ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop,
      P n {ω | ¬Nondegenerate useCvM (Matrix.fromCols (Z n) (X n)) (w n (Q n ω) c) a}<ENNReal.ofReal γ) →
    (∀ n, (P n |>.map (fun ω ↦ (Q n ω,fun c ↦ statistic useCvM (w n (Q n ω) c)
      ((Real.sqrt (t n (Q n ω)))⁻¹ • (A n (Q n ω) *ᵥ y n ω))))).IsCondKernel (μ n)) ∧
    ScaleRankLaw.RankValid P (fun n ω ↦ μ n (Q n ω)) (fun n ω ↦ ρ n (Q n ω)) ∧
    ScaleUnconditionalCalibration.RankValid P (fun n ↦ (Fin (N n) → ℝ) × ℝ) Q μ ρ := by
  intro y Q θ hθ t ht G hmG A hmA D hmD μ ρ hPN
  have hgen := mlreml_general_calibration P N q p hN hNlim Z X hX hR hq β G₀ σ K hσ hK hG htrace
    b ε hmb hmε hu hum hucov hε hbε F htrue fit δ restricted hδ hfit select hselect hselection
    w hw hw01 ho false useCvM
  have hGfit n v : (G n v).PosSemidef :=
    (θ n v).property.2.smul (inv_nonneg.mpr (θ n v).property.1.le)
  have hA n v : A n v=noiseProjection (Z n) (X n) := by
    change diagnosticO (Z n) (X n) (G n v)=_
    rw [contained_O_identity (Z n) (X n) (G n v) (H n) (hcontain n),
      contained_projection (Z n) (X n) (H n) (hcontain n)]
  have hD n v : D n v=noiseProjection (Z n) (X n) :=
    contained_O_secondary (Z n) (X n) (H n) (hcontain n) (G n v) (hGfit n v)
  have hoff : ∀ c : J, ∀ r : ℝ, 0 < r → Tendsto (fun n ↦ P n {ω | r < ‖fun l ↦
      (Real.sqrt (N n : ℝ))⁻¹*(w n (Q n ω) c l ⬝ᵥ GeneralScaleKernel.offset (t n) (A n) (Q n ω))‖})
      atTop (𝓝 0) := by
    intro c r hr
    have hz n ω : GeneralScaleKernel.offset (t n) (A n) (Q n ω)=0 := by
      rw [GeneralScaleKernel.offset,hA n]
      change (Real.sqrt (t n (Q n ω)))⁻¹ • (noiseProjection (Z n) (X n) *ᵥ
        (meanProjection (Z n) (X n) *ᵥ y n ω))=0
      rw [Matrix.mulVec_mulVec,meanProjection,Matrix.mul_sub,Matrix.mul_one,noiseProjection,
        residual_matrix_idempotent,sub_self,Matrix.zero_mulVec,smul_zero]
    have he n : {ω | r < ‖fun l ↦ (Real.sqrt (N n : ℝ))⁻¹*(w n (Q n ω) c l ⬝ᵥ
        GeneralScaleKernel.offset (t n) (A n) (Q n ω))‖}=∅ := by
      ext ω
      simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false,not_lt]
      rw [hz n ω]
      simp only [dotProduct_zero,mul_zero]
      have h0 : (fun _ : Fin (N n) ↦ (0 : ℝ))=0 := rfl
      rw [h0,norm_zero]
      exact hr.le
    simp only [he,measure_empty,tendsto_const_nhds]
  have hvar : ∀ c : J, ∀ a : ℝ, 0 < a → Tendsto (fun n ↦ P n {ω | ∃ l,
      a < (w n (Q n ω) c l ⬝ᵥ ((D n (Q n ω)*(D n (Q n ω)).transpose-noiseProjection (Z n) (X n))
        *ᵥ w n (Q n ω) c l))/(N n : ℝ)}) atTop (𝓝 0) := by
    intro c a ha
    have hzero n v : D n v*(D n v).transpose-noiseProjection (Z n) (X n)=0 := by
      rw [hD n v,noiseProjection,residual_matrix_symmetric,residual_matrix_idempotent,sub_self]
    have he n : {ω | ∃ l, a < (w n (Q n ω) c l ⬝ᵥ ((D n (Q n ω)*(D n (Q n ω)).transpose-
        noiseProjection (Z n) (X n)) *ᵥ w n (Q n ω) c l))/(N n : ℝ)}=∅ := by
      ext ω
      simp only [hzero,Matrix.zero_mulVec,dotProduct_zero,zero_div,Set.mem_setOf_eq,
        Set.mem_empty_iff_false,iff_false,not_exists,not_lt]
      exact fun _ ↦ ha.le
    simp only [he,measure_empty,tendsto_const_nhds]
  exact hgen hoff hvar hPN

/-- Trace control from a Loewner bound on the random-effect covariance:
`tr(Z G Zᵀ) ≤ c ∑ᵢⱼ Zᵢⱼ²`. -/
theorem trace_le_of_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Z : Matrix ι κ ℝ) (G : Matrix κ κ ℝ) (c : ℝ) (hGc : G ≤ c • (1 : Matrix κ κ ℝ)) :
    (Z*G*Z.transpose).trace ≤ c*∑ i, ∑ j, (Z i j)^2 := by
  have hp : (c • (1 : Matrix κ κ ℝ)-G).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hGc)
  have hrow : ∀ i, (Z*G*Z.transpose) i i ≤ c*∑ j, (Z i j)^2 := by
    intro i
    have hq := hp.dotProduct_mulVec_nonneg (fun j ↦ Z i j)
    simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
      dotProduct_sub,dotProduct_smul,smul_eq_mul] at hq
    have he : (Z*G*Z.transpose) i i=(fun j ↦ Z i j) ⬝ᵥ (G *ᵥ fun j ↦ Z i j) := by
      simp only [Matrix.mul_apply,Matrix.transpose_apply,dotProduct,Matrix.mulVec,
        Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun k _ ↦ Finset.sum_congr rfl (fun j _ ↦ by ring))
    have hs : (fun j ↦ Z i j) ⬝ᵥ (fun j ↦ Z i j)=∑ j, (Z i j)^2 := by
      simp only [dotProduct,pow_two]
    rw [hs] at hq
    rw [he]
    linarith
  calc
    (Z*G*Z.transpose).trace=∑ i, (Z*G*Z.transpose) i i := rfl
    _ ≤ ∑ i, c*∑ j, (Z i j)^2 := Finset.sum_le_sum (fun i _ ↦ hrow i)
    _ = c*∑ i, ∑ j, (Z i j)^2 := by rw [Finset.mul_sum]

set_option maxHeartbeats 1600000 in
/-- Corollary `cor:projected-layouts`: with total random-coefficient count
`q_n = ∑ m_l k_l = o(n)`, true random-coefficient covariance bounded in the
Loewner order (bounded level covariance operator norms), bounded average squared
random covariates, and each fixed column in the random-design span, Theorem
`thm:projected-calibration` applies to ML and REML. No balance, commutation,
minimum group size or divergence of group counts is used. -/
theorem projected_layouts {Ω J : Type*} [Fintype J] [Nonempty J] [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (N q : ℕ → ℕ) (p : ℕ) (hN : ∀ n, 0 < N n) (hNlim : Tendsto N atTop atTop)
    (Z : (n : ℕ) → Matrix (Fin (N n)) (Fin (q n)) ℝ)
    (X : (n : ℕ) → Matrix (Fin (N n)) (Fin p) ℝ)
    (H : (n : ℕ) → Matrix (Fin (q n)) (Fin p) ℝ) (hcontain : ∀ n, X n=Z n*H n)
    (hX : ∀ n, Function.Injective (X n).mulVec)
    (hR : ∀ n, 0 < noiseDimension (Z n) (X n))
    (hcount : Tendsto (fun n ↦ (q n : ℝ)/(N n : ℝ)) atTop (𝓝 0))
    (Kc Kz : ℝ) (hKc : 0 < Kc) (hKz : 0 < Kz)
    (hcovariates : ∀ n, (∑ i, ∑ j, (Z n i j)^2) ≤ Kz*(N n : ℝ))
    (β : ℕ → Fin p → ℝ) (G₀ : (n : ℕ) → Matrix (Fin (q n)) (Fin (q n)) ℝ)
    (σ : ℝ) (hσ : 0 < σ) (hG : ∀ n, (G₀ n).PosSemidef)
    (hGbound : ∀ n, G₀ n ≤ Kc • (1 : Matrix (Fin (q n)) (Fin (q n)) ℝ))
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
    (useCvM : Bool) :
    let y := fun n ω ↦ X n *ᵥ β n+Z n *ᵥ b n ω+σ • ε n ω
    let Q := fun n ω ↦ summary (Z n) (X n) (y n ω)
    let θ := fun n v ↦ (select n v).val
    let hθ : ∀ n, Measurable (θ n) := fun n ↦ measurable_subtype_coe.comp (hselect n)
    let t := fun n v ↦ (θ n v).val.1
    let ht : ∀ n, Measurable (t n) := fun n ↦ (measurable_subtype_coe.comp (hθ n)).fst
    let G := fun n v ↦ (t n v)⁻¹ • (θ n v).val.2
    let hmG : ∀ n, Measurable (G n) := fun n ↦ (ht n).inv.smul ((measurable_subtype_coe.comp (hθ n)).snd)
    let A := fun n v ↦ GeneralConditionalMarks.fittedDiagnostics (Z n) (X n) (G n) v false
    let hmA : ∀ n, Measurable (A n) := fun n ↦ (measurable_pi_apply false).comp
      (GeneralConditionalMarks.fitted_diagnostics_measurable (Z n) (X n) (G n) (hmG n))
    let D := fun n v ↦ SecondaryDiagnosticLaw.fittedSecondary (Z n) (X n) (G n) v false
    let hmD : ∀ n, Measurable (D n) := fun n ↦ (measurable_pi_apply false).comp
      (SecondaryDiagnosticLaw.fitted_secondary_measurable (Z n) (X n) (G n) (hmG n))
    let μ := fun n ↦ GeneralScaleKernel.primaryKernel useCvM (Z n) (X n) (t n) (ht n) (A n) (hmA n) (w n) (hw n)
    let ρ := fun n ↦ GeneralScaleKernel.referenceKernel useCvM (D n) (hmD n) (w n) (hw n)
    (∀ c γ, 0 < γ → ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop,
      P n {ω | ¬Nondegenerate useCvM (Matrix.fromCols (Z n) (X n)) (w n (Q n ω) c) a}<ENNReal.ofReal γ) →
    (∀ n, (P n |>.map (fun ω ↦ (Q n ω,fun c ↦ statistic useCvM (w n (Q n ω) c)
      ((Real.sqrt (t n (Q n ω)))⁻¹ • (A n (Q n ω) *ᵥ y n ω))))).IsCondKernel (μ n)) ∧
    ScaleRankLaw.RankValid P (fun n ω ↦ μ n (Q n ω)) (fun n ω ↦ ρ n (Q n ω)) ∧
    ScaleUnconditionalCalibration.RankValid P (fun n ↦ (Fin (N n) → ℝ) × ℝ) Q μ ρ := by
  have hNpos n : (0 : ℝ) < N n := by exact_mod_cast hN n
  have hq : Tendsto (fun n ↦ ((Z n).rank : ℝ)/(N n : ℝ)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcount
      (fun n ↦ by positivity)
    intro n
    apply div_le_div_of_nonneg_right _ (hNpos n).le
    exact_mod_cast Matrix.rank_le_width (Z n)
  have htrace n : (Z n*G₀ n*(Z n).transpose).trace ≤ (Kc*Kz)*(N n : ℝ) := by
    calc
      (Z n*G₀ n*(Z n).transpose).trace ≤ Kc*∑ i, ∑ j, (Z n i j)^2 :=
        trace_le_of_le (Z n) (G₀ n) Kc (hGbound n)
      _ ≤ Kc*(Kz*(N n : ℝ)) := mul_le_mul_of_nonneg_left (hcovariates n) hKc.le
      _ = (Kc*Kz)*(N n : ℝ) := by ring
  exact contained_O_calibration P N q p hN hNlim Z X H hcontain hX hR hq β G₀ σ (Kc*Kz) hσ
    (mul_pos hKc hKz) hG htrace b ε hmb hmε hu hum hucov hε hbε F htrue fit δ restricted hδ hfit
    select hselect hselection w hw hw01 ho useCvM

end ContainedCalibration
end ResidualProcesses
