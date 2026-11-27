import ResidualProcesses.RadialGeneralConditioning
import ResidualProcesses.GeneralScaleKernel
import ResidualProcesses.GaussianContractionContinuity
import ResidualProcesses.ScaleUnconditionalCalibration

/-! # General radial calibration

A calibration theorem for an abstract deterministic orthogonal projection
`R_n` of rank `r_n → ∞` satisfying the hypotheses of
Lemma `lem:radial-conditioning` (`RadialGeneralConditioning`), with zero
offsets: the primary marks are `R_n y_n/σ̂_n` and the reference marks are
`R_n ξ`. The weights are arbitrary measurable functions of the summary
`((1-R_n) y_n, ‖R_n y_n‖²)`, bounded and nested within each scale column.

Hypotheses beyond Lemma `lem:radial-conditioning` are only noise
consistency `σ̂_n² → σ²` (or directly `d_n → 1`) and the `R`-grid
nondegeneracy (PN) of each column. Conclusions: the exact conditional kernel
of the primary statistic vector, and both rank-validity conclusions
(conditional and unconditional; fixed-`B` tie interval, growing-`B` exact
level, symmetric minimum-`p` over the `J` columns).

Unlike `GeneralScaleCalibration.general_scale_calibration`, no low-rank
condition `rank(Z)=o(n)` and no combined-design structure is assumed.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal MatrixOrder

set_option autoImplicit false

namespace ResidualProcesses
namespace RadialGeneral

open PredictionMatrices RandomLMMKernels ConditionalParameterMaps ProjectedStatisticKernel
  FiniteGridStatistics

section Kernels

variable {N : ℕ} {J : Type*} [Fintype J]

/-- The statistic vector (one entry per scale column) of the marks `m/σ̂`. -/
noncomputable def statisticMap (useCvM : Bool) (t : ((Fin N → ℝ) × ℝ) → ℝ)
    (w : ((Fin N → ℝ) × ℝ) → J → Fin N → Fin N → ℝ)
    (p : ((Fin N → ℝ) × ℝ) × (Fin N → ℝ)) : J → ℝ :=
  fun c ↦ statistic useCvM (w p.1 c) ((Real.sqrt (t p.1))⁻¹ • p.2)

omit [Fintype J] in
theorem statisticMap_measurable (useCvM : Bool) (t : ((Fin N → ℝ) × ℝ) → ℝ) (ht : Measurable t)
    (w : ((Fin N → ℝ) × ℝ) → J → Fin N → Fin N → ℝ) (hw : Measurable w) :
    Measurable (statisticMap useCvM t w) := by
  apply Measurable.of_eval
  intro c
  unfold statisticMap
  have hwc : Measurable (fun p : ((Fin N → ℝ) × ℝ) × (Fin N → ℝ) ↦ w p.1 c) :=
    (measurable_pi_apply c).comp (hw.comp measurable_fst)
  have hm : Measurable (fun p : ((Fin N → ℝ) × ℝ) × (Fin N → ℝ) ↦
      (Real.sqrt (t p.1))⁻¹ • p.2) :=
    ((Real.continuous_sqrt.measurable.comp (ht.comp measurable_fst)).inv).smul measurable_snd
  have hst : Measurable (fun p : (Fin N → Fin N → ℝ) × (Fin N → ℝ) ↦ statistic useCvM p.1 p.2) :=
    ProjectedStatisticKernel.statistic_measurable useCvM (fun q : Fin N → Fin N → ℝ ↦ q) measurable_id
  exact hst.comp (f := fun p : ((Fin N → ℝ) × ℝ) × (Fin N → ℝ) ↦
    (w p.1 c,(Real.sqrt (t p.1))⁻¹ • p.2)) (hwc.prodMk hm)

/-- Conditional kernel of the primary statistic vector given the summary. -/
noncomputable def primaryKernel (useCvM : Bool) (R : Matrix (Fin N) (Fin N) ℝ)
    (t : ((Fin N → ℝ) × ℝ) → ℝ) (ht : Measurable t)
    (w : ((Fin N → ℝ) × ℝ) → J → Fin N → Fin N → ℝ) (hw : Measurable w) :
    Kernel ((Fin N → ℝ) × ℝ) (J → ℝ) :=
  parameterMap (markKernel R) (statisticMap useCvM t w) (statisticMap_measurable useCvM t ht w hw)

instance primaryKernel_markov (useCvM : Bool) (R : Matrix (Fin N) (Fin N) ℝ)
    (t : ((Fin N → ℝ) × ℝ) → ℝ) (ht : Measurable t)
    (w : ((Fin N → ℝ) × ℝ) → J → Fin N → Fin N → ℝ) (hw : Measurable w) :
    IsMarkovKernel (primaryKernel useCvM R t ht w hw) := by
  unfold primaryKernel; infer_instance

/-- The reference kernel: statistics of `R ξ` with the frozen fitted weights. -/
noncomputable def referenceKernel (useCvM : Bool) (R : Matrix (Fin N) (Fin N) ℝ)
    (w : ((Fin N → ℝ) × ℝ) → J → Fin N → Fin N → ℝ) (hw : Measurable w) :
    Kernel ((Fin N → ℝ) × ℝ) (J → ℝ) :=
  GeneralScaleKernel.referenceKernel useCvM (fun _ ↦ R) measurable_const w hw

instance referenceKernel_markov (useCvM : Bool) (R : Matrix (Fin N) (Fin N) ℝ)
    (w : ((Fin N → ℝ) × ℝ) → J → Fin N → Fin N → ℝ) (hw : Measurable w) :
    IsMarkovKernel (referenceKernel useCvM R w hw) := by
  unfold referenceKernel; infer_instance

theorem primaryKernel_apply (useCvM : Bool) (R : Matrix (Fin N) (Fin N) ℝ)
    (t : ((Fin N → ℝ) × ℝ) → ℝ) (ht : Measurable t)
    (w : ((Fin N → ℝ) × ℝ) → J → Fin N → Fin N → ℝ) (hw : Measurable w) (q : (Fin N → ℝ) × ℝ) :
    primaryKernel useCvM R t ht w hw q=(standardNormalLaw (Fin N)).map
      (fun z ↦ statisticMap useCvM t w (q,radialMark R q z)) := by
  have hm : Measurable (fun m : Fin N → ℝ ↦ statisticMap useCvM t w (q,m)) :=
    (statisticMap_measurable useCvM t ht w hw).comp (measurable_const.prodMk measurable_id)
  have hr : Measurable (radialMark R q) :=
    (radialMark_measurable R).comp (measurable_const.prodMk measurable_id)
  rw [primaryKernel,parameter_map_apply,markKernel_apply,Measure.map_map hm hr]
  rfl

theorem referenceKernel_apply (useCvM : Bool) (R : Matrix (Fin N) (Fin N) ℝ)
    (w : ((Fin N → ℝ) × ℝ) → J → Fin N → Fin N → ℝ) (hw : Measurable w) (q : (Fin N → ℝ) × ℝ) :
    referenceKernel useCvM R w hw q=(standardNormalLaw (Fin N)).map
      (fun z ↦ fun c ↦ statistic useCvM (w q c) (R *ᵥ z)) :=
  GeneralScaleKernel.reference_kernel_apply useCvM (fun _ ↦ R) measurable_const w hw q

omit [Fintype J] in
/-- The statistic of the radial draw is the statistic of the radially
rescaled Gaussian process. -/
theorem radial_statistic_identity (useCvM : Bool) (R : Matrix (Fin N) (Fin N) ℝ)
    (t : ((Fin N → ℝ) × ℝ) → ℝ) (w : ((Fin N → ℝ) × ℝ) → J → Fin N → Fin N → ℝ)
    (q : (Fin N → ℝ) × ℝ) (z : Fin N → ℝ) (c : J) :
    statistic useCvM (w q c) ((Real.sqrt (t q))⁻¹ • radialMark R q z)=
      gridStatistic useCvM (fun l ↦ radialFactor R (fun q ↦ Real.sqrt (t q)) q z*
        gaussianProcess R (w q) z c l) := by
  rw [projected_statistic_identity]
  congr 1
  funext l
  simp only [radialMark,radialFactor,gaussianProcess,smul_smul,dotProduct_smul,smul_eq_mul]
  rw [div_eq_mul_inv,div_eq_mul_inv,_root_.mul_inv]
  ring

omit [Fintype J] in
theorem reference_statistic_identity (useCvM : Bool) (R : Matrix (Fin N) (Fin N) ℝ)
    (w : ((Fin N → ℝ) × ℝ) → J → Fin N → Fin N → ℝ)
    (q : (Fin N → ℝ) × ℝ) (z : Fin N → ℝ) (c : J) :
    statistic useCvM (w q c) (R *ᵥ z)=gridStatistic useCvM (fun l ↦ gaussianProcess R (w q) z c l) :=
  projected_statistic_identity useCvM (w q c) (R *ᵥ z)

end Kernels

/-- Gaussian energy concentration in `ran R_n` at its rank, transported to
the sampling space. -/
theorem rank_energy_converges {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)] (N : ℕ → ℕ)
    (R : (n : ℕ) → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (hs : ∀ n, (R n).transpose=R n) (hi : ∀ n, R n*R n=R n)
    (hr : Tendsto (fun n ↦ (R n).rank) atTop atTop)
    (ε : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (hε : ∀ n, HasLaw (ε n) (standardNormalLaw (Fin (N n))) (P n)) :
    LikelihoodPrediction.Converges P
      (fun n ω ↦ sqNorm (R n *ᵥ ε n ω)/((R n).rank : ℝ)) 1 := by
  intro δ hδ
  have hrR : Tendsto (fun n ↦ ((R n).rank : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hr
  have hvar : Tendsto (fun n ↦ ProjectedMoments.normalSquareVariance/(((R n).rank : ℝ)*δ^2))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hrR.atTop_mul_const (by positivity))
  have hvar' := ENNReal.tendsto_ofReal hvar
  rw [ENNReal.ofReal_zero] at hvar'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hvar'
    (Eventually.of_forall (fun _ ↦ zero_le))
  filter_upwards [hr.eventually (Filter.eventually_gt_atTop 0)] with n hrn
  have hmeas : MeasurableSet {ξ : Fin (N n) → ℝ | δ < |sqNorm (R n *ᵥ ξ)/((R n).rank : ℝ)-1|} := by
    apply measurableSet_lt measurable_const
    unfold sqNorm
    fun_prop
  have he : {ω | δ < ‖sqNorm (R n *ᵥ ε n ω)/((R n).rank : ℝ)-1‖}=
      ε n ⁻¹' {ξ : Fin (N n) → ℝ | δ < |sqNorm (R n *ᵥ ξ)/((R n).rank : ℝ)-1|} := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_setOf_eq,Real.norm_eq_abs]
  have hb := rank_energy_tail (R n) (hs n) (hi n) hrn δ hδ
  rw [he,← Measure.map_apply_of_aemeasurable (hε n).aemeasurable hmeas,(hε n).map_eq]
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hb

/-- Noise consistency gives `d_n → 1`, with `d_n = ‖R_n y_n‖/(σ̂_n √r_n)`. -/
theorem ratio_converges {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)] (N : ℕ → ℕ)
    (R : (n : ℕ) → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (hs : ∀ n, (R n).transpose=R n) (hi : ∀ n, R n*R n=R n)
    (hr : Tendsto (fun n ↦ (R n).rank) atTop atTop)
    (σ : ℝ) (hσ : 0 < σ) (y ε : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (hε : ∀ n, HasLaw (ε n) (standardNormalLaw (Fin (N n))) (P n))
    (hRy : ∀ n ω, R n *ᵥ y n ω=σ • (R n *ᵥ ε n ω))
    (t : (n : ℕ) → ((Fin (N n) → ℝ) × ℝ) → ℝ)
    (ht : LikelihoodPrediction.Converges P (fun n ω ↦ t n (summary (R n) (y n ω))) (σ^2)) :
    LikelihoodPrediction.Converges P
      (fun n ω ↦ radialRatio (R n) (fun q ↦ Real.sqrt (t n q)) (summary (R n) (y n ω))) 1 := by
  have hE := rank_energy_converges P N R hs hi hr ε hε
  have hσ2 : σ^2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  have hInv := LikelihoodPrediction.continuous_transfer P _ (σ^2) ht (fun z ↦ z⁻¹)
    (continuousAt_inv₀ hσ2)
  have hprod := LikelihoodPrediction.mul_converges P _ _ 1 (σ^2)⁻¹ hE hInv
  have hprod2 := LikelihoodPrediction.mul_converges P (fun _ _ ↦ σ^2) _ (σ^2) _
    (fun e he ↦ by simp [not_lt_of_ge he.le]) hprod
  rw [one_mul,mul_inv_cancel₀ hσ2] at hprod2
  have hroot := LikelihoodPrediction.continuous_transfer P _ 1 hprod2 Real.sqrt
    Real.continuous_sqrt.continuousAt
  simp only [Real.sqrt_one] at hroot
  convert hroot using 1
  funext n ω
  rw [radialRatio]
  change Real.sqrt (sqNorm (R n *ᵥ y n ω))/(Real.sqrt (t n (summary (R n) (y n ω)))*
    Real.sqrt ((R n).rank : ℝ))=Real.sqrt (σ^2*(sqNorm (R n *ᵥ ε n ω)/((R n).rank : ℝ)*
      (t n (summary (R n) (y n ω)))⁻¹))
  rw [hRy n ω,sqNorm_smul]
  have hr0 : (0 : ℝ) ≤ (R n).rank := Nat.cast_nonneg _
  have ha : 0 ≤ σ^2*sqNorm (R n *ᵥ ε n ω) := mul_nonneg (sq_nonneg _) (sqNorm_nonneg _)
  have he : σ^2*(sqNorm (R n *ᵥ ε n ω)/((R n).rank : ℝ)*(t n (summary (R n) (y n ω)))⁻¹)=
      σ^2*sqNorm (R n *ᵥ ε n ω)/(((R n).rank : ℝ)*t n (summary (R n) (y n ω))) := by
    rw [div_eq_mul_inv,div_eq_mul_inv,_root_.mul_inv]
    ring
  rw [he,Real.sqrt_div ha,Real.sqrt_mul hr0,mul_comm (Real.sqrt ((R n).rank : ℝ))]

set_option maxHeartbeats 1200000 in
/-- **General radial calibration, from `d_n → 1`.** The primary statistic
vector uses the marks `R_n y_n/σ̂_n`, `σ̂_n² = t_n(summary)`; the references use
`R_n ξ`. Under the hypotheses of Lemma `lem:radial-conditioning`, `d_n → 1`
and the `R`-grid nondegeneracy (PN) of every scale column, the exact
conditional statistic kernel holds and both rank-validity conclusions follow
(fixed-`B` tie interval, growing-`B` exact level, minimum-`p` over the `J`
columns). No low-rank or `r_n/n → 1` condition is used. -/
theorem radial_scale_calibration_of_ratio {Ω J : Type*} [Fintype J] [Nonempty J] [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)] (N : ℕ → ℕ) (hN : ∀ n, 0 < N n)
    (R : (n : ℕ) → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (hs : ∀ n, (R n).transpose=R n) (hi : ∀ n, R n*R n=R n)
    (hr : Tendsto (fun n ↦ (R n).rank) atTop atTop)
    (σ : ℝ) (hσ : 0 ≤ σ) (y ε : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (hmy : ∀ n, Measurable (y n)) (hmε : ∀ n, Measurable (ε n))
    (hε : ∀ n, HasLaw (ε n) (standardNormalLaw (Fin (N n))) (P n))
    (hRy : ∀ n ω, R n *ᵥ y n ω=σ • (R n *ᵥ ε n ω))
    (hind : ∀ n, IndepFun (fun ω ↦ R n *ᵥ ε n ω) (fun ω ↦ (1-R n) *ᵥ y n ω) (P n))
    (t : (n : ℕ) → ((Fin (N n) → ℝ) × ℝ) → ℝ) (ht : ∀ n, Measurable (t n))
    (w : (n : ℕ) → ((Fin (N n) → ℝ) × ℝ) → J → Fin (N n) → Fin (N n) → ℝ)
    (hw : ∀ n, Measurable (w n))
    (hw01 : ∀ n v c l i, 0 ≤ w n v c l i ∧ w n v c l i ≤ 1)
    (ho : ∀ n v c l k, (∀ i, w n v c l i ≤ w n v c k i) ∨ (∀ i, w n v c k i ≤ w n v c l i))
    (useCvM : Bool) :
    let Q := fun n ω ↦ summary (R n) (y n ω)
    let μ := fun n ↦ primaryKernel useCvM (R n) (t n) (ht n) (w n) (hw n)
    let ρ := fun n ↦ referenceKernel useCvM (R n) (w n) (hw n)
    LikelihoodPrediction.Converges P
      (fun n ω ↦ radialRatio (R n) (fun q ↦ Real.sqrt (t n q)) (Q n ω)) 1 →
    (∀ c γ, 0 < γ → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      P n {ω | ¬Nondegenerate useCvM (1-R n) (w n (Q n ω) c) δ}<ENNReal.ofReal γ) →
    (∀ n, ((P n).map (fun ω ↦ (Q n ω,fun c ↦ statistic useCvM (w n (Q n ω) c)
      ((Real.sqrt (t n (Q n ω)))⁻¹ • (R n *ᵥ y n ω))))).IsCondKernel (μ n)) ∧
    ScaleRankLaw.RankValid P (fun n ω ↦ μ n (Q n ω)) (fun n ω ↦ ρ n (Q n ω)) ∧
    ScaleUnconditionalCalibration.RankValid P (fun n ↦ (Fin (N n) → ℝ) × ℝ) Q μ ρ := by
  intro Q μ ρ hd hPN
  have hQ n : Measurable (Q n) := (summary_measurable (R n)).comp (hmy n)
  let ν := fun n (_ : Ω) ↦ standardNormalLaw (Fin (N n))
  let X := fun n ω (z : Fin (N n) → ℝ) ↦
    statisticMap useCvM (t n) (w n) (Q n ω,radialMark (R n) (Q n ω) z)
  let T := fun n ω (z : Fin (N n) → ℝ) (c : J) ↦ statistic useCvM (w n (Q n ω) c) (R n *ᵥ z)
  have hX n ω : Measurable (X n ω) := by
    have hr : Measurable (radialMark (R n) (Q n ω)) :=
      (radialMark_measurable (R n)).comp (measurable_const.prodMk measurable_id)
    exact (statisticMap_measurable useCvM (t n) (ht n) (w n) (hw n)).comp
      (measurable_const.prodMk hr)
  have hT n ω : Measurable (T n ω) := by
    apply Measurable.of_eval
    intro c
    exact (fixed_statistic_measurable useCvM (w n (Q n ω) c)).comp
      (MatrixMeasurability.measurable_mulVec (fun _ ↦ R n) id measurable_const measurable_id)
  -- The radial coupling of the full process vector.
  have hcoup := radial_coupling P N R hs hi hr (fun n ↦ Fin (N n)) (fun n ω ↦ w n (Q n ω))
    (fun n ω ↦ hw01 n (Q n ω)) (fun n ω ↦ ho n (Q n ω)) _ hd
  have herr : ∀ c r γ, 0 < r → 0 < γ → Tendsto (fun n ↦ P n {ω |
      γ < (ν n ω).real {z | r < |X n ω z c-T n ω z c|}}) atTop (𝓝 0) := by
    intro c r γ hr0 hγ
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hcoup r γ hr0 hγ)
      (Eventually.of_forall (fun _ ↦ zero_le))
    filter_upwards [hr.eventually (Filter.eventually_gt_atTop 0)] with n hrn
    apply measure_mono
    intro ω hω
    change γ < _ at hω
    change γ < _
    refine lt_of_lt_of_le hω (measureReal_mono ?_ (measure_ne_top _ _))
    intro z hz
    change r < |statistic useCvM (w n (Q n ω) c) ((Real.sqrt (t n (Q n ω)))⁻¹ •
      radialMark (R n) (Q n ω) z)-statistic useCvM (w n (Q n ω) c) (R n *ᵥ z)| at hz
    rw [radial_statistic_identity,reference_statistic_identity] at hz
    have hlip := lt_of_lt_of_le hz (statistic_lipschitz (hN n) useCvM _ _)
    by_contra hh
    simp only [Set.mem_setOf_eq,not_exists,not_lt] at hh
    have hle : ‖(fun l ↦ radialFactor (R n) (fun q ↦ Real.sqrt (t n q)) (Q n ω) z*
        gaussianProcess (R n) (w n (Q n ω)) z c l)-
        (fun l ↦ gaussianProcess (R n) (w n (Q n ω)) z c l)‖ ≤ r := by
      apply (pi_norm_le_iff_of_nonneg hr0.le).mpr
      intro l
      have h := hh c l
      rw [← radialFactor_eq (R n) hrn] at h
      simpa only [Pi.sub_apply,Real.norm_eq_abs] using h
    linarith
  -- Anti-concentration and atoms of the reference statistic, from (PN).
  have hD : ∀ (n : ℕ) (_ : Ω), R n*(R n).transpose ≤ 1 := by
    intro n _
    rw [hs n,hi n]
    exact DiagnosticCovariance.orthogonal_projection_le_one (R n) (hs n) (hi n)
  have hcore : ∀ (n : ℕ) (_ : Ω), (R n*(R n).transpose-
      GeneralProjection.residualMatrix ((1 : Matrix (Fin (N n)) (Fin (N n)) ℝ)-R n)).PosSemidef := by
    intro n _
    rw [hs n,hi n,residual_eq (R n) (hs n) (hi n),sub_self]
    exact Matrix.PosSemidef.zero
  have hcont c := GaussianContractionContinuity.random_secondary_continuity P N hN useCvM
    (fun n ↦ Fin (N n)) (fun n _ ↦ (1 : Matrix (Fin (N n)) (Fin (N n)) ℝ)-R n) (fun n _ ↦ R n) hD hcore
    (fun n ω ↦ w n (Q n ω) c) (fun n ω ↦ hw01 n (Q n ω) c) (fun n ω ↦ ho n (Q n ω) c) (hPN c)
  have hatom : Tendsto (fun n ↦ P n {ω | ∃ c, ¬NullSingletonClass
      ((ν n ω).map (fun z ↦ T n ω z c))}) atTop (𝓝 0) := by
    have hsum := tendsto_finsetSum Finset.univ (fun c _ ↦ (hcont c).2)
    simp only [Finset.sum_const_zero] at hsum
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le)
    intro n
    have he : {ω | ∃ c, ¬NullSingletonClass ((ν n ω).map (fun z ↦ T n ω z c))}=
        ⋃ c, {ω | ¬NullSingletonClass ((standardNormalLaw (Fin (N n))).map
          (fun z ↦ statistic useCvM (w n (Q n ω) c) (R n *ᵥ z)))} := by
      ext ω; simp [ν,T]
    dsimp only at ⊢
    rw [he]
    exact measure_iUnion_fintype_le (P n) _
  have hc := ScaleRankLaw.draw_calibration P (fun n ↦ Fin (N n) → ℝ) ν X T hX hT herr
    (fun c ↦ (hcont c).1) hatom
  have hμ n ω : μ n (Q n ω)=(ν n ω).map (X n ω) :=
    primaryKernel_apply useCvM (R n) (t n) (ht n) (w n) (hw n) (Q n ω)
  have hρ n ω : ρ n (Q n ω)=(ν n ω).map (T n ω) :=
    referenceKernel_apply useCvM (R n) (w n) (hw n) (Q n ω)
  have hc' : ScaleRankLaw.RankValid P (fun n ω ↦ μ n (Q n ω)) (fun n ω ↦ ρ n (Q n ω)) := by
    simpa only [hμ,hρ] using hc
  refine ⟨?_,hc',ScaleUnconditionalCalibration.rank_valid_unconditional P _ Q hQ μ ρ hc'⟩
  intro n
  have hk := marks_conditional_kernel (P n) (R n) (hs n) (hi n) σ hσ (y n) (ε n) (hmy n) (hmε n)
    (hε n) (hRy n) (hind n)
  have hU : Measurable (fun ω ↦ (summary (R n) (y n ω),R n *ᵥ y n ω)) :=
    (hQ n).prodMk (MatrixMeasurability.measurable_mulVec (fun _ ↦ R n) (y n) measurable_const (hmy n))
  have hh := GeneralConditionalMarks.conditional_parameter_transform _ (markKernel (R n)) hk
    (statisticMap useCvM (t n) (w n)) (statisticMap_measurable useCvM (t n) (ht n) (w n) (hw n))
  rw [Measure.map_map (measurable_fst.prodMk (statisticMap_measurable useCvM (t n) (ht n) (w n) (hw n))) hU] at hh
  exact hh

set_option maxHeartbeats 1200000 in
/-- **General radial calibration** (`thm`-level form): as
`radial_scale_calibration_of_ratio`, with noise consistency `σ̂_n² → σ² > 0`
in place of `d_n → 1`; the latter is derived from `r_n → ∞`. -/
theorem radial_scale_calibration {Ω J : Type*} [Fintype J] [Nonempty J] [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)] (N : ℕ → ℕ) (hN : ∀ n, 0 < N n)
    (R : (n : ℕ) → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (hs : ∀ n, (R n).transpose=R n) (hi : ∀ n, R n*R n=R n)
    (hr : Tendsto (fun n ↦ (R n).rank) atTop atTop)
    (σ : ℝ) (hσ : 0 < σ) (y ε : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (hmy : ∀ n, Measurable (y n)) (hmε : ∀ n, Measurable (ε n))
    (hε : ∀ n, HasLaw (ε n) (standardNormalLaw (Fin (N n))) (P n))
    (hRy : ∀ n ω, R n *ᵥ y n ω=σ • (R n *ᵥ ε n ω))
    (hind : ∀ n, IndepFun (fun ω ↦ R n *ᵥ ε n ω) (fun ω ↦ (1-R n) *ᵥ y n ω) (P n))
    (t : (n : ℕ) → ((Fin (N n) → ℝ) × ℝ) → ℝ) (ht : ∀ n, Measurable (t n))
    (w : (n : ℕ) → ((Fin (N n) → ℝ) × ℝ) → J → Fin (N n) → Fin (N n) → ℝ)
    (hw : ∀ n, Measurable (w n))
    (hw01 : ∀ n v c l i, 0 ≤ w n v c l i ∧ w n v c l i ≤ 1)
    (ho : ∀ n v c l k, (∀ i, w n v c l i ≤ w n v c k i) ∨ (∀ i, w n v c k i ≤ w n v c l i))
    (useCvM : Bool) :
    let Q := fun n ω ↦ summary (R n) (y n ω)
    let μ := fun n ↦ primaryKernel useCvM (R n) (t n) (ht n) (w n) (hw n)
    let ρ := fun n ↦ referenceKernel useCvM (R n) (w n) (hw n)
    LikelihoodPrediction.Converges P (fun n ω ↦ t n (Q n ω)) (σ^2) →
    (∀ c γ, 0 < γ → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      P n {ω | ¬Nondegenerate useCvM (1-R n) (w n (Q n ω) c) δ}<ENNReal.ofReal γ) →
    (∀ n, ((P n).map (fun ω ↦ (Q n ω,fun c ↦ statistic useCvM (w n (Q n ω) c)
      ((Real.sqrt (t n (Q n ω)))⁻¹ • (R n *ᵥ y n ω))))).IsCondKernel (μ n)) ∧
    ScaleRankLaw.RankValid P (fun n ω ↦ μ n (Q n ω)) (fun n ω ↦ ρ n (Q n ω)) ∧
    ScaleUnconditionalCalibration.RankValid P (fun n ↦ (Fin (N n) → ℝ) × ℝ) Q μ ρ := by
  intro Q μ ρ htc hPN
  exact radial_scale_calibration_of_ratio P N hN R hs hi hr σ hσ.le y ε hmy hmε hε hRy hind t ht
    w hw hw01 ho useCvM (ratio_converges P N R hs hi hr σ hσ y ε hε hRy t htc) hPN

end RadialGeneral
end ResidualProcesses
