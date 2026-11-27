import ResidualProcesses.ContainedCalibration
import ResidualProcesses.OrthogonalFixedCalibration

/-! Theorem `thm:projected-calibration` (main-text Theorem 8) with the rank and
trace conditions (R), (T) replaced by noise-variance consistency and a diverging
noise dimension `r = n − rank[Z, X]` (STATEMENT_CHANGES entry 49). The radial
coupling is normalised by `r` instead of `n`: `‖R ε‖²/r` concentrates at 1 as
soon as `r → ∞`, by the orthonormal coordinate law of the noise space, so
`rank(Z) = o(n)` is not needed and bounded group sizes are covered whenever the
fitted noise variance is consistent. The original `n`-normalised theorems are
untouched; each result here repeats the corresponding proof with that one step
changed. The final theorem makes no likelihood assumption at all: the fit may be
any measurable function of the sufficient summaries whose noise variance is
consistent. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal MatrixOrder

namespace ResidualProcesses
namespace DimensionRadialCalibration

open GeneralProjection ProjectedLikelihood LikelihoodSummaries GaussianSubspaces MLPrediction
  ProjectedStatisticKernel RandomLMMKernels LikelihoodPrediction MLREMLGeneralCalibration
  DiagnosticDecomposition DiagnosticCovariance ConditionalDiagnosticAssembly
  GaussianRadialEnergy GaussianRadialCoupling GaussianLinear PredictionMatrices ProjectedMoments
  ProjectedRadialFactor ProjectedRadialProcess MonotoneWeightGeometry GeneralScaleCalibration
  FiniteGridStatistics GaussianLowVariance OrthogonalFixedCalibration ProjectionGeometry
  GLSProjections LMMOracle

set_option maxHeartbeats 1600000

/-! ### The noise energy normalised by the noise dimension -/

/-- `‖R z‖² = ‖Uᵀ z‖²` for the orthonormal basis `U` of the noise space. -/
theorem noise_energy_coordinates {n q p : ℕ} (Z : Matrix (Fin n) (Fin q) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (z : Fin n → ℝ) :
    sqNorm (noiseProjection Z X *ᵥ z)=sqNorm ((noiseBasis Z X).transpose *ᵥ z) := by
  have h1 : noiseProjection Z X *ᵥ z=noiseBasis Z X *ᵥ ((noiseBasis Z X).transpose *ᵥ z) := by
    rw [Matrix.mulVec_mulVec z (noiseBasis Z X) (noiseBasis Z X).transpose,noise_basis_spans]
  rw [h1,sqNorm_eq_dot,sqNorm_eq_dot,
    Matrix.dotProduct_mulVec (noiseBasis Z X *ᵥ ((noiseBasis Z X).transpose *ᵥ z)) (noiseBasis Z X)
      ((noiseBasis Z X).transpose *ᵥ z),
    ← Matrix.mulVec_transpose (noiseBasis Z X) (noiseBasis Z X *ᵥ ((noiseBasis Z X).transpose *ᵥ z)),
    Matrix.mulVec_mulVec ((noiseBasis Z X).transpose *ᵥ z) (noiseBasis Z X).transpose (noiseBasis Z X),
    noise_basis_orthonormal,Matrix.one_mulVec]

/-- Chebyshev bound for the noise energy normalised by the noise dimension:
`‖R z‖²` has the law of a chi-square variable with `r` degrees of freedom. -/
theorem noise_energy_tail_dim {n q p : ℕ} (Z : Matrix (Fin n) (Fin q) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (hr : 0 < noiseDimension Z X) (a : ℝ) (ha : 0 < a) :
    (standardNormalLaw (Fin n)).real {z | a < |sqNorm (noiseProjection Z X *ᵥ z)/
      (noiseDimension Z X : ℝ)-1|} ≤ normalSquareVariance/((noiseDimension Z X : ℝ)*a^2) := by
  let f : (Fin n → ℝ) → (Fin (noiseDimension Z X) → ℝ) := fun z ↦ (noiseBasis Z X).transpose *ᵥ z
  have hf : Measurable f := by unfold f; fun_prop
  have hlaw : HasLaw f (standardNormalLaw (Fin (noiseDimension Z X))) (standardNormalLaw (Fin n)) :=
    orthonormal_coordinates_law id measurable_id HasLaw.id (noiseBasis Z X) (noise_basis_orthonormal Z X)
  let E : Set (Fin (noiseDimension Z X) → ℝ) := {w | a < |sqNorm w/(noiseDimension Z X : ℝ)-1|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (by unfold sqNorm; fun_prop)
  have hpre : {z | a < |sqNorm (noiseProjection Z X *ᵥ z)/(noiseDimension Z X : ℝ)-1|}=f ⁻¹' E := by
    ext z
    simp only [Set.mem_setOf_eq,Set.mem_preimage,E,f,noise_energy_coordinates Z X z]
  rw [hpre]
  change ((standardNormalLaw (Fin n)) (f ⁻¹' E)).toReal ≤ _
  rw [← Measure.map_apply hf hE,hlaw.map_eq]
  exact normal_energy_tail (noiseDimension Z X) hr a ha

/-- Convergence in probability of the normalised noise energy on the sampling space,
from a diverging noise dimension alone. -/
theorem noise_energy_converges_dim {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (N q : ℕ → ℕ) (p : ℕ)
    (Z : (n : ℕ) → Matrix (Fin (N n)) (Fin (q n)) ℝ)
    (X : (n : ℕ) → Matrix (Fin (N n)) (Fin p) ℝ)
    (hR : ∀ n, 0 < noiseDimension (Z n) (X n))
    (hrlim : Tendsto (fun n ↦ (noiseDimension (Z n) (X n) : ℝ)) atTop atTop)
    (ε : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (hlaw : ∀ n, IdentDistrib (ε n) id (P n) (standardNormalLaw (Fin (N n)))) :
    Converges P (fun n ω ↦ sqNorm (noiseProjection (Z n) (X n) *ᵥ ε n ω)/
      (noiseDimension (Z n) (X n) : ℝ)) 1 := by
  intro a ha
  have hb : Tendsto (fun n ↦ normalSquareVariance/((noiseDimension (Z n) (X n) : ℝ)*a^2))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hrlim.atTop_mul_const (by positivity))
  have hle n : P n {ω | a < ‖sqNorm (noiseProjection (Z n) (X n) *ᵥ ε n ω)/
      (noiseDimension (Z n) (X n) : ℝ)-1‖} ≤
      ENNReal.ofReal (normalSquareVariance/((noiseDimension (Z n) (X n) : ℝ)*a^2)) := by
    let S : Set (Fin (N n) → ℝ) := {z | a < |sqNorm (noiseProjection (Z n) (X n) *ᵥ z)/
      (noiseDimension (Z n) (X n) : ℝ)-1|}
    have hS : MeasurableSet S := measurableSet_lt measurable_const (by unfold sqNorm; fun_prop)
    have hset : {ω | a < ‖sqNorm (noiseProjection (Z n) (X n) *ᵥ ε n ω)/
        (noiseDimension (Z n) (X n) : ℝ)-1‖}=ε n ⁻¹' S := by
      ext ω
      simp only [Set.mem_setOf_eq,Set.mem_preimage,S,Real.norm_eq_abs]
    rw [hset,(hlaw n).measure_mem_eq hS,Set.preimage_id,
      ← ENNReal.ofReal_toReal (measure_ne_top (standardNormalLaw (Fin (N n))) S)]
    exact ENNReal.ofReal_le_ofReal (noise_energy_tail_dim (Z n) (X n) (hR n) a ha)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun _ ↦ zero_le) hle
  simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hb

/-! ### The radial factor normalised by the noise dimension -/

/-- The manuscript's radial factor `d = ‖R y‖/(σ̂ √r)`. -/
noncomputable def observedFactorDim {n q p : ℕ} (Z : Matrix (Fin n) (Fin q) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (sqNorm (noiseProjection Z X *ᵥ y)/((noiseDimension Z X : ℝ)*t))

/-- `d → 1` from noise-variance consistency and `r → ∞`; random effects in
`col(Z)` drop out identically. -/
theorem radial_factor_converges_dim {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (N q : ℕ → ℕ) (p : ℕ)
    (Z : (n : ℕ) → Matrix (Fin (N n)) (Fin (q n)) ℝ)
    (X : (n : ℕ) → Matrix (Fin (N n)) (Fin p) ℝ)
    (hR : ∀ n, 0 < noiseDimension (Z n) (X n))
    (hrlim : Tendsto (fun n ↦ (noiseDimension (Z n) (X n) : ℝ)) atTop atTop)
    (β : ℕ → Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (u ε : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (huspace : ∀ n ω, u n ω ∈ LinearMap.range (Z n).mulVecLin)
    (hlaw : ∀ n, IdentDistrib (ε n) id (P n) (standardNormalLaw (Fin (N n))))
    (t : ℕ → Ω → ℝ) (ht : Converges P t (σ^2)) :
    Converges P (fun n ω ↦ observedFactorDim (Z n) (X n) (X n *ᵥ β n+u n ω+σ • ε n ω) (t n ω)) 1 := by
  have hE : Converges P (fun n ω ↦ sqNorm (noiseProjection (Z n) (X n) *ᵥ
      (X n *ᵥ β n+u n ω+σ • ε n ω))/(noiseDimension (Z n) (X n) : ℝ)) (σ^2) := by
    have h1 := noise_energy_converges_dim P N q p Z X hR hrlim ε hlaw
    have hscaled := continuous_transfer P _ 1 h1 (fun x ↦ σ^2*x) (by fun_prop)
    simp only [mul_one] at hscaled
    apply small_congr_ae P _ _ hscaled
    intro n
    apply Eventually.of_forall
    intro ω
    dsimp only
    rw [projected_sample (Z n) (X n) (β n) (u n ω) (ε n ω) σ (huspace n ω),sqNorm_smul]
    ring
  have hInv := continuous_transfer P t (σ^2) ht (fun z ↦ z⁻¹)
    (continuousAt_inv₀ (sq_pos_of_pos hσ).ne')
  have hprod := mul_converges P _ _ (σ^2) (σ^2)⁻¹ hE hInv
  rw [mul_inv_cancel₀ (sq_pos_of_pos hσ).ne'] at hprod
  have hroot := continuous_transfer P _ 1 hprod Real.sqrt Real.continuous_sqrt.continuousAt
  simp only [Real.sqrt_one] at hroot
  convert hroot using 1
  funext n ω
  unfold observedFactorDim
  congr 1
  field_simp

/-- The observed-radius normalisation is the same whether energies are divided
by `n` or by `r`: `√(E/(m t))/√(F/m) = √E/(√t √F)` for every `m > 0`. -/
theorem factor_ratio_normalisation (E F t m : ℝ) (hE : 0 ≤ E) (hF : 0 ≤ F) (hm : 0 < m) :
    Real.sqrt (E/(m*t))/Real.sqrt (F/m)=Real.sqrt E/(Real.sqrt t*Real.sqrt F) := by
  rw [radial_factor_identity E m t hE hm.le,Real.sqrt_div hF,← div_div,
    div_div_div_cancel_right₀ (Real.sqrt_pos.mpr hm).ne',div_div]

/-- The spherical draw of the manuscript written with the `r`-normalised factor. -/
theorem radial_draw_dim {n q p : ℕ} (hn : 0 < n) (Z : Matrix (Fin n) (Fin q) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (hr : 0 < noiseDimension Z X)
    (w : Fin n → Fin n → ℝ) (y z : Fin n → ℝ) (t : ℝ) :
    radialDraw Z X w y t z=(observedFactorDim Z X y t/
      Real.sqrt (sqNorm (noiseProjection Z X *ᵥ z)/(noiseDimension Z X : ℝ))) • process Z X w z := by
  unfold radialDraw observedFactor observedFactorDim
  congr 1
  rw [factor_ratio_normalisation _ _ _ _ (sqNorm_nonneg _) (sqNorm_nonneg _)
      (by exact_mod_cast hn : (0 : ℝ) < n),
    factor_ratio_normalisation _ _ _ _ (sqNorm_nonneg _) (sqNorm_nonneg _)
      (by exact_mod_cast hr : (0 : ℝ) < noiseDimension Z X)]

/-! ### The coupling with the `r`-normalised radius -/

/-- Uniform coupling bound of `GaussianRadialCoupling.uniform_radial_process_bound`
with the radius normalised by the noise dimension: the rank term disappears. -/
theorem uniform_radial_process_bound_dim (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧
      ∀ {T : Type*} [Fintype T] [Nonempty T] (n q p : ℕ)
      (Z : Matrix (Fin n) (Fin q) ℝ) (X : Matrix (Fin n) (Fin p) ℝ), 0 < noiseDimension Z X →
      ∀ (a : T → EuclideanSpace ℝ (Fin n)) (F : T → ℝ),
      (∀ t, 0 ≤ F t) → (∀ t, F t ≤ 1) →
      (∀ s t, (dist (a s) (a t))^2 ≤ |F s-F t|) →
      (∀ t, ‖a t‖ ≤ 1) → ∀ d : ℝ, |d-1| ≤ δ →
      (standardNormalLaw (Fin n)).real {z |
        ε < ‖(d/Real.sqrt (sqNorm (noiseProjection Z X *ᵥ z)/(noiseDimension Z X : ℝ))) •
          (fun t ↦ linearProcess a (fun i z ↦ z i) t z)-
          (fun t ↦ linearProcess a (fun i z ↦ z i) t z)‖} ≤
        η+normalSquareVariance/((noiseDimension Z X : ℝ)*δ^2) := by
  obtain ⟨M,hM,hTail⟩ := uniform_supremum_tight hη
  let δ := min (1/4) (ε/(8*M))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ1 : δ ≤ 1/4 := min_le_left _ _
  have hδM : 4*δ*M ≤ ε/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8*M)).mp (min_le_right (1/4) (ε/(8*M)))
    change δ*(8*M) ≤ ε at h
    nlinarith
  refine ⟨δ,hδ,hδ1,?_⟩
  intro T _ _ n q p Z X hr a F h0 h1 hdom ha d hd
  let P := standardNormalLaw (Fin n)
  let Y : (Fin n → ℝ) → T → ℝ := fun z t ↦ linearProcess a (fun i z ↦ z i) t z
  let W := fun z ↦ sqNorm (noiseProjection Z X *ᵥ z)/(noiseDimension Z X : ℝ)
  have hTailR : P.real {z | ∃ t, M < |Y z t|}<η := by
    have hh := (ENNReal.toReal_lt_toReal (by finiteness) ENNReal.ofReal_ne_top).mpr
      (hTail P (fun i z ↦ z i) (standard_normal_independent _) standard_normal_coordinate_law a F h0 h1 hdom ha)
    simpa only [Measure.real,ENNReal.toReal_ofReal hη.le] using hh
  have hsub : {z | ε < ‖(d/Real.sqrt (W z)) • Y z-Y z‖} ⊆
      {z | ∃ t, M < |Y z t|} ∪ {z | δ < |W z-1|} := by
    intro z hz
    by_contra hh
    have hnY : ‖Y z‖ ≤ M := by
      apply (pi_norm_le_iff_of_nonneg hM.le).mpr
      intro t
      have hb : |Y z t| ≤ M := le_of_not_gt (fun h ↦ hh (Or.inl ⟨t,h⟩))
      simpa only [Real.norm_eq_abs] using hb
    have hw : |W z-1| ≤ δ := le_of_not_gt (fun h ↦ hh (Or.inr h))
    have hw0 : 0 ≤ W z := div_nonneg (sqNorm_nonneg _) (Nat.cast_nonneg _)
    have hr' := radial_ratio_gap (W z) d δ hw0 hδ.le hδ1 hw hd
    have he : (d/Real.sqrt (W z)) • Y z-Y z=(d/Real.sqrt (W z)-1) • Y z := by
      rw [sub_smul,one_smul]
    have hb : ‖(d/Real.sqrt (W z)) • Y z-Y z‖ ≤ 4*δ*M := by
      rw [he,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul hr' hnY (norm_nonneg _) (by positivity)
    change ε < ‖(d/Real.sqrt (W z)) • Y z-Y z‖ at hz
    linarith
  have hh := (measureReal_mono (μ := P) hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  have hR := noise_energy_tail_dim Z X hr δ hδ
  exact hh.trans (add_le_add hTailR.le hR)

/-- `RadialKernelLocalisation.conditional_radial_replacement` with the radius
normalised by the noise dimension; only `r → ∞` and `d → 1` are needed. -/
theorem conditional_radial_replacement_dim {E : Type*} [MeasurableSpace E]
    (P : ℕ → Measure E) [∀ k, IsProbabilityMeasure (P k)]
    (N q : ℕ → ℕ) (p : ℕ)
    (Z : (k : ℕ) → Matrix (Fin (N k)) (Fin (q k)) ℝ)
    (X : (k : ℕ) → Matrix (Fin (N k)) (Fin p) ℝ)
    (hR : ∀ k, 0 < noiseDimension (Z k) (X k))
    (hrlim : Tendsto (fun k ↦ (noiseDimension (Z k) (X k) : ℝ)) atTop atTop)
    (T : ℕ → Type*) [∀ k, Fintype (T k)] [∀ k, Nonempty (T k)]
    (a : (k : ℕ) → E → T k → EuclideanSpace ℝ (Fin (N k))) (F : (k : ℕ) → E → T k → ℝ)
    (h0 : ∀ k e t, 0 ≤ F k e t) (h1 : ∀ k e t, F k e t ≤ 1)
    (hdom : ∀ k e s t, (dist (a k e s) (a k e t))^2 ≤ |F k e s-F k e t|)
    (ha : ∀ k e t, ‖a k e t‖ ≤ 1)
    (d : ℕ → E → ℝ) (hd : Converges P d 1) :
    ∀ ε γ : ℝ, 0 < ε → 0 < γ →
      Tendsto (fun k ↦ P k {e | γ < (standardNormalLaw (Fin (N k))).real {z |
        ε < ‖(d k e/Real.sqrt (sqNorm (noiseProjection (Z k) (X k) *ᵥ z)/
          (noiseDimension (Z k) (X k) : ℝ))) •
          (fun t ↦ linearProcess (a k e) (fun i z ↦ z i) t z)-
          (fun t ↦ linearProcess (a k e) (fun i z ↦ z i) t z)‖}}) atTop (𝓝 0) := by
  intro ε γ hε hγ
  obtain ⟨δ,hδ,hδ1,hbound⟩ := uniform_radial_process_bound_dim ε (γ/3) hε (by positivity)
  let b := fun k ↦ normalSquareVariance/((noiseDimension (Z k) (X k) : ℝ)*δ^2)
  have hb : Tendsto b atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hrlim.atTop_mul_const (by positivity))
  have hsmall := hb.eventually (gt_mem_nhds (by positivity : 0 < γ/3))
  have hdsmall : Tendsto (fun k ↦ P k {e | δ < |d k e-1|}) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using hd δ hδ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdsmall
    (Eventually.of_forall (fun _ ↦ zero_le))
  filter_upwards [hsmall] with k hk
  apply measure_mono
  intro e he
  change δ < |d k e-1|
  by_contra hh
  have hd' : |d k e-1| ≤ δ := le_of_not_gt hh
  have hval := hbound (N k) (q k) p (Z k) (X k) (hR k) (a k e) (F k e) (h0 k e) (h1 k e)
    (hdom k e) (ha k e) (d k e) hd'
  change γ < (standardNormalLaw (Fin (N k))).real {z |
    ε < ‖(d k e/Real.sqrt (sqNorm (noiseProjection (Z k) (X k) *ᵥ z)/
      (noiseDimension (Z k) (X k) : ℝ))) •
      (fun t ↦ linearProcess (a k e) (fun i z ↦ z i) t z)-
      (fun t ↦ linearProcess (a k e) (fun i z ↦ z i) t z)‖} at he
  have hb' : normalSquareVariance/((noiseDimension (Z k) (X k) : ℝ)*δ^2)<γ/3 := hk
  linarith

/-- `ProjectedRadialProcess.projected_radial_replacement` from `r → ∞` and
noise-variance consistency instead of `rank(Z) = o(n)`. The conclusion is the
same statement about the same spherical draws. -/
theorem projected_radial_replacement_dim {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ k, IsProbabilityMeasure (P k)]
    (N q : ℕ → ℕ) (p : ℕ) (hN : ∀ k, 0 < N k)
    (Z : (k : ℕ) → Matrix (Fin (N k)) (Fin (q k)) ℝ)
    (X : (k : ℕ) → Matrix (Fin (N k)) (Fin p) ℝ)
    (hR : ∀ k, 0 < noiseDimension (Z k) (X k))
    (hrlim : Tendsto (fun k ↦ (noiseDimension (Z k) (X k) : ℝ)) atTop atTop)
    (β : ℕ → Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (u ε : (k : ℕ) → Ω → Fin (N k) → ℝ)
    (huspace : ∀ k ω, u k ω ∈ LinearMap.range (Z k).mulVecLin)
    (hlaw : ∀ k, IdentDistrib (ε k) id (P k) (standardNormalLaw (Fin (N k))))
    (t : ℕ → Ω → ℝ) (ht : Converges P t (σ^2))
    (w : (k : ℕ) → Ω → Fin (N k) → Fin (N k) → ℝ)
    (hw : ∀ k ω j i, 0 ≤ w k ω j i ∧ w k ω j i ≤ 1)
    (horder : ∀ k ω j l, (∀ i, w k ω j i ≤ w k ω l i) ∨ (∀ i, w k ω l i ≤ w k ω j i)) :
    ∀ e γ : ℝ, 0 < e → 0 < γ →
      Tendsto (fun k ↦ P k {ω | γ < (standardNormalLaw (Fin (N k))).real {z |
        e < ‖radialDraw (Z k) (X k) (w k ω) (X k *ᵥ β k+u k ω+σ • ε k ω) (t k ω) z-
          process (Z k) (X k) (w k ω) z‖}}) atTop (𝓝 0) := by
  let Q := fun k ↦ GeneralProjection.residualProjection (Matrix.fromCols (Z k) (X k))
  let a := fun k ω j ↦ coefficient (Q k) (w k ω j)
  let F := fun k ω j ↦ mean (w k ω j)
  let dR := fun k ω ↦ observedFactorDim (Z k) (X k) (X k *ᵥ β k+u k ω+σ • ε k ω) (t k ω)
  haveI (k : ℕ) : Nonempty (Fin (N k)) := ⟨⟨0,hN k⟩⟩
  have hQ k : ∀ z, ‖Q k z‖ ≤ ‖z‖ := GeneralProjection.residual_projection_contracts _
  have hd : Converges P dR 1 :=
    radial_factor_converges_dim P N q p Z X hR hrlim β σ hσ u ε huspace hlaw t ht
  have hh := conditional_radial_replacement_dim P N q p Z X hR hrlim (fun k ↦ Fin (N k)) a F
    (fun k ω j ↦ (mean_bounds (hN k) (w k ω j) (hw k ω j)).1)
    (fun k ω j ↦ (mean_bounds (hN k) (w k ω j) (hw k ω j)).2)
    (fun k ω j l ↦ metric_domination (Q k) (hQ k) _ _ (hw k ω j) (hw k ω l) (horder k ω j l))
    (fun k ω j ↦ coefficient_norm_bound (hN k) (Q k) (hQ k) _ (hw k ω j)) dR hd
  have he k ω z : (fun j ↦ GaussianLinear.linearProcess (a k ω) (fun i z ↦ z i) j z)=
      process (Z k) (X k) (w k ω) z := by
    funext j
    exact projected_linear_process (Matrix.fromCols (Z k) (X k)) (w k ω) (fun i z ↦ z i) j z
  have hdraw k ω z : radialDraw (Z k) (X k) (w k ω) (X k *ᵥ β k+u k ω+σ • ε k ω) (t k ω) z=
      (dR k ω/Real.sqrt (sqNorm (noiseProjection (Z k) (X k) *ᵥ z)/
        (noiseDimension (Z k) (X k) : ℝ))) • process (Z k) (X k) (w k ω) z :=
    radial_draw_dim (hN k) (Z k) (X k) (hR k) (w k ω) _ z (t k ω)
  simpa only [he,hdraw] using hh

/-! ### Calibration from consistency and a diverging noise dimension -/

/-- `GeneralScaleCalibration.general_scale_calibration` with `rank(Z)/n → 0`
replaced by `r → ∞`; the proof is the same with the `r`-normalised coupling. -/
theorem general_scale_calibration_dim {Ω J : Type*} [Fintype J] [Nonempty J] [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (N q : ℕ → ℕ) (p : ℕ) (hN : ∀ n, 0 < N n)
    (Z : (n : ℕ) → Matrix (Fin (N n)) (Fin (q n)) ℝ)
    (X : (n : ℕ) → Matrix (Fin (N n)) (Fin p) ℝ)
    (hR : ∀ n, 0 < noiseDimension (Z n) (X n))
    (hrlim : Tendsto (fun n ↦ (noiseDimension (Z n) (X n) : ℝ)) atTop atTop)
    (β : ℕ → Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (b : (n : ℕ) → Ω → Fin (q n) → ℝ) (ε : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (hmb : ∀ n, Measurable (b n)) (hmε : ∀ n, Measurable (ε n))
    (hε : ∀ n, HasLaw (ε n) (standardNormalLaw (Fin (N n))) (P n))
    (hbε : ∀ n, IndepFun (b n) (ε n) (P n))
    (t : (n : ℕ) → ((Fin (N n) → ℝ) × ℝ) → ℝ) (ht : ∀ n, Measurable (t n))
    (A D : (n : ℕ) → ((Fin (N n) → ℝ) × ℝ) → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (hmA : ∀ n, Measurable (A n)) (hmD : ∀ n, Measurable (D n))
    (hAR : ∀ n v, A n v*noiseProjection (Z n) (X n)=noiseProjection (Z n) (X n))
    (hDR : ∀ n v, D n v*noiseProjection (Z n) (X n)=noiseProjection (Z n) (X n))
    (hDD : ∀ n v, D n v*(D n v).transpose ≤ 1)
    (w : (n : ℕ) → ((Fin (N n) → ℝ) × ℝ) → J → Fin (N n) → Fin (N n) → ℝ)
    (hw : ∀ n, Measurable (w n))
    (hw01 : ∀ n v c j i, 0 ≤ w n v c j i ∧ w n v c j i ≤ 1)
    (ho : ∀ n v c j l, (∀ i, w n v c j i ≤ w n v c l i) ∨ (∀ i, w n v c l i ≤ w n v c j i))
    (useCvM : Bool) :
    let y := fun n ω ↦ X n *ᵥ β n+Z n *ᵥ b n ω+σ • ε n ω
    let Q := fun n ω ↦ summary (Z n) (X n) (y n ω)
    let μ := fun n ↦ GeneralScaleKernel.primaryKernel useCvM (Z n) (X n) (t n) (ht n) (A n) (hmA n) (w n) (hw n)
    let ρ := fun n ↦ GeneralScaleKernel.referenceKernel useCvM (D n) (hmD n) (w n) (hw n)
    LikelihoodPrediction.Converges P (fun n ω ↦ t n (Q n ω)) (σ^2) →
    (∀ c : J, ∀ r : ℝ, 0 < r → Tendsto (fun n ↦ P n {ω | r < ‖fun l ↦
      (Real.sqrt (N n : ℝ))⁻¹*(w n (Q n ω) c l ⬝ᵥ GeneralScaleKernel.offset (t n) (A n) (Q n ω))‖}) atTop (𝓝 0)) →
    (∀ c : J, ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P n {ω | ∃ l,
      δ < (w n (Q n ω) c l ⬝ᵥ ((D n (Q n ω)*(D n (Q n ω)).transpose-noiseProjection (Z n) (X n))
        *ᵥ w n (Q n ω) c l))/(N n : ℝ)}) atTop (𝓝 0)) →
    (∀ c γ, 0 < γ → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      P n {ω | ¬Nondegenerate useCvM (Matrix.fromCols (Z n) (X n)) (w n (Q n ω) c) δ}<ENNReal.ofReal γ) →
    (∀ n, (P n |>.map (fun ω ↦ (Q n ω,fun c ↦ statistic useCvM (w n (Q n ω) c)
      ((Real.sqrt (t n (Q n ω)))⁻¹ • (A n (Q n ω) *ᵥ y n ω))))).IsCondKernel (μ n)) ∧
    ScaleRankLaw.RankValid P (fun n ω ↦ μ n (Q n ω)) (fun n ω ↦ ρ n (Q n ω)) ∧
    ScaleUnconditionalCalibration.RankValid P (fun n ↦ (Fin (N n) → ℝ) × ℝ) Q μ ρ := by
  intro y Q μ ρ htcons hoff hvar hPN
  have hy n : Measurable (y n) := by dsimp [y]; fun_prop
  have hQ n : Measurable (Q n) := (summary_measurable (Z n) (X n)).comp (hy n)
  let W := fun c n ω ↦ w n (Q n ω) c
  let V := fun c n ω l ↦ (Real.sqrt (N n : ℝ))⁻¹*
    (W c n ω l ⬝ᵥ GeneralScaleKernel.offset (t n) (A n) (Q n ω))
  let U := fun n ω z ↦ GeneralScaleKernel.radialStatistic useCvM (Z n) (X n) (t n) (A n) (w n) (y n ω) z
  let B := fun n ω z c ↦ gridStatistic useCvM (radialDraw (Z n) (X n) (W c n ω) (y n ω) (t n (Q n ω)) z)
  let C := fun n ω z c ↦ gridStatistic useCvM (process (Z n) (X n) (W c n ω) z)
  let T := fun n ω z c ↦ statistic useCvM (W c n ω) (D n (Q n ω) *ᵥ z)
  have hU n ω : Measurable (U n ω) := by
    apply Measurable.of_eval
    intro c
    exact (FiniteGridStatistics.statistic_measurable _ useCvM).comp
      (measurable_const.add (ProjectedCalibration.radial_draw_measurable (Z n) (X n) (W c n ω) (y n ω) (t n (Q n ω))))
  have hT n ω : Measurable (T n ω) := Measurable.of_eval (fun c ↦
    (fixed_statistic_measurable useCvM (W c n ω)).comp (by fun_prop))
  have hUB c := GeneralDiagnosticCoupling.offset_replacement P N hN useCvM (V c)
    (fun n ω ↦ radialDraw (Z n) (X n) (W c n ω) (y n ω) (t n (Q n ω))) (hoff c)
  have hBC c r γ (hr : 0 < r) (hγ : 0 < γ) : Tendsto (fun n ↦ P n {ω |
      γ < (standardNormalLaw (Fin (N n))).real {z | r < |B n ω z c-C n ω z c|}}) atTop (𝓝 0) := by
    have hh := projected_radial_replacement_dim P N q p hN Z X hR hrlim β σ hσ
      (fun n ω ↦ Z n *ᵥ b n ω) ε (fun n ω ↦ ⟨b n ω,rfl⟩)
      (fun n ↦ (hε n).identDistrib HasLaw.id) (fun n ω ↦ t n (Q n ω)) htcons
      (W c) (fun n ω ↦ hw01 n (Q n ω) c) (fun n ω ↦ ho n (Q n ω) c) r γ hr hγ
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ ↦ bot_le)
    intro n
    apply measure_mono
    intro ω hω
    exact lt_of_lt_of_le hω (measureReal_mono (μ := standardNormalLaw (Fin (N n)))
      (statistic_error_subset (hN n) useCvM _ _ r) (measure_ne_top _ _))
  have hTC c := GeneralDiagnosticCoupling.secondary_replacement P N q (fun _ ↦ p) hN useCvM Z X
    (fun n ω ↦ D n (Q n ω)) (fun n ω ↦ hDR n (Q n ω)) (fun n ω ↦ hDD n (Q n ω)) (W c)
    (fun n ω ↦ hw01 n (Q n ω) c) (fun n ω ↦ ho n (Q n ω) c) (hvar c)
  have herr c := ConditionalReferenceTransfer.conditional_coupling_transitive P (fun n ↦ Fin (N n) → ℝ)
    (fun n _ ↦ standardNormalLaw (Fin (N n))) (fun n ω z ↦ U n ω z c)
    (fun n ω z ↦ C n ω z c) (fun n ω z ↦ T n ω z c)
    (ConditionalReferenceTransfer.conditional_coupling_transitive P (fun n ↦ Fin (N n) → ℝ)
      (fun n _ ↦ standardNormalLaw (Fin (N n))) (fun n ω z ↦ U n ω z c)
      (fun n ω z ↦ B n ω z c) (fun n ω z ↦ C n ω z c) (hUB c) (hBC c))
    (by
      change ∀ r γ : ℝ, 0 < r → 0 < γ → Tendsto (fun n ↦ P n {ω |
        γ < (standardNormalLaw (Fin (N n))).real {z | r < |statistic useCvM (W c n ω)
          (noiseProjection (Z n) (X n) *ᵥ z)-statistic useCvM (W c n ω) (D n (Q n ω) *ᵥ z)|}}) atTop (𝓝 0)
      simpa only [abs_sub_comm] using hTC c)
  have hcont c := GaussianContractionContinuity.random_secondary_continuity P N hN useCvM
    (fun n ↦ Fin (q n) ⊕ Fin p) (fun n _ ↦ Matrix.fromCols (Z n) (X n))
    (fun n ω ↦ D n (Q n ω)) (fun n ω ↦ hDD n (Q n ω))
    (fun n ω ↦ (DiagnosticCovariance.extra_covariance (Z n) (X n) _ (hDR n (Q n ω)) (hDD n (Q n ω))).2.1)
    (W c) (fun n ω ↦ hw01 n (Q n ω) c) (fun n ω ↦ ho n (Q n ω) c) (hPN c)
  have hatom : Tendsto (fun n ↦ P n {ω | ∃ c, ¬NullSingletonClass
      ((standardNormalLaw (Fin (N n))).map (fun z ↦ T n ω z c))}) atTop (𝓝 0) := by
    have hs := tendsto_finsetSum Finset.univ (fun c _ ↦ (hcont c).2)
    simp only [Finset.sum_const_zero] at hs
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ ↦ bot_le)
    intro n
    have he : {ω | ∃ c, ¬NullSingletonClass ((standardNormalLaw (Fin (N n))).map (fun z ↦ T n ω z c))}=
        ⋃ c, {ω | ¬NullSingletonClass ((standardNormalLaw (Fin (N n))).map (fun z ↦ T n ω z c))} := by ext ω; simp
    dsimp only at ⊢
    rw [he]
    exact measure_iUnion_fintype_le (P n) _
  have hc := ScaleRankLaw.draw_calibration P (fun n ↦ Fin (N n) → ℝ)
    (fun n _ ↦ standardNormalLaw (Fin (N n))) U T hU hT herr (fun c ↦ (hcont c).1) hatom
  have hμ n ω : μ n (Q n ω)=(standardNormalLaw (Fin (N n))).map (U n ω) :=
    GeneralScaleKernel.primary_kernel_radial (hN n) useCvM (Z n) (X n) (hR n) (t n) (ht n)
      (A n) (hmA n) (w n) (hw n) (y n ω)
  have hρ n ω : ρ n (Q n ω)=(standardNormalLaw (Fin (N n))).map (T n ω) :=
    GeneralScaleKernel.reference_kernel_apply useCvM (D n) (hmD n) (w n) (hw n) (Q n ω)
  have hc' : ScaleRankLaw.RankValid P (fun n ω ↦ μ n (Q n ω)) (fun n ω ↦ ρ n (Q n ω)) := by
    simpa only [hμ,hρ] using hc
  haveI (n : ℕ) : Nonempty (Fin (noiseDimension (Z n) (X n))) := ⟨⟨0,hR n⟩⟩
  refine ⟨?_,hc',?_⟩
  · intro n
    exact GeneralScaleKernel.actual_primary_kernel (P n) useCvM (Z n) (X n) (hR n) (β n) σ hσ.le
      (b n) (ε n) (hmb n) (hmε n) (hε n) (hbε n) (t n) (ht n) (A n) (hmA n) (hAR n) (w n) (hw n)
  · exact ScaleUnconditionalCalibration.rank_valid_unconditional P _ Q hQ μ ρ hc'

/-- The fitted F/O diagnostics of ANY fit that is a measurable function of the
sufficient summaries `(Πy, ‖Ry‖²)` with a consistent noise variance, under
(GC)/(PN), Gaussian errors independent of random effects of arbitrary law, and
`r → ∞`. No likelihood, rank or trace hypothesis enters: this is
`MLREMLGeneralCalibration.mlreml_general_calibration` with Lemma 6 removed. -/
theorem summary_fit_general_calibration_dim {Ω J : Type*} [Fintype J] [Nonempty J] [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (N q : ℕ → ℕ) (p : ℕ) (hN : ∀ n, 0 < N n)
    (Z : (n : ℕ) → Matrix (Fin (N n)) (Fin (q n)) ℝ)
    (X : (n : ℕ) → Matrix (Fin (N n)) (Fin p) ℝ)
    (hX : ∀ n, Function.Injective (X n).mulVec)
    (hR : ∀ n, 0 < noiseDimension (Z n) (X n))
    (hrlim : Tendsto (fun n ↦ (noiseDimension (Z n) (X n) : ℝ)) atTop atTop)
    (β : ℕ → Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (b : (n : ℕ) → Ω → Fin (q n) → ℝ) (ε : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (hmb : ∀ n, Measurable (b n)) (hmε : ∀ n, Measurable (ε n))
    (hε : ∀ n, HasLaw (ε n) (standardNormalLaw (Fin (N n))) (P n))
    (hbε : ∀ n, IndepFun (b n) (ε n) (P n))
    (F : (n : ℕ) → Set (CovarianceParameter (Fin (q n))))
    (fit : (n : ℕ) → Ω → F n)
    (hnoise : Converges P (fun n ω ↦ (fit n ω).val.val.1) (σ^2))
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
  exact general_scale_calibration_dim P N q p hN Z X hR hrlim β σ hσ b ε
    hmb hmε hε hbε t ht A D hmA hmD hAR hDR hDD w hw hw01 ho useCvM htcons hoff hvar hPN

/-- Theorem `thm:projected-calibration` (main-text Theorem 8) for a contained fixed
design `X = Z H` with (R) and (T) replaced by consistency of the fitted noise
variance and `r → ∞`, for any fit that is a measurable function of the sufficient
summaries: the projected O diagnostic is calibrated under (PN) alone. Bounded group
sizes at the finest level are covered. -/
theorem contained_O_calibration_consistent {Ω J : Type*} [Fintype J] [Nonempty J] [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (N q : ℕ → ℕ) (p : ℕ) (hN : ∀ n, 0 < N n)
    (Z : (n : ℕ) → Matrix (Fin (N n)) (Fin (q n)) ℝ)
    (X : (n : ℕ) → Matrix (Fin (N n)) (Fin p) ℝ)
    (H : (n : ℕ) → Matrix (Fin (q n)) (Fin p) ℝ) (hcontain : ∀ n, X n=Z n*H n)
    (hX : ∀ n, Function.Injective (X n).mulVec)
    (hR : ∀ n, 0 < noiseDimension (Z n) (X n))
    (hrlim : Tendsto (fun n ↦ (noiseDimension (Z n) (X n) : ℝ)) atTop atTop)
    (β : ℕ → Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (b : (n : ℕ) → Ω → Fin (q n) → ℝ) (ε : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (hmb : ∀ n, Measurable (b n)) (hmε : ∀ n, Measurable (ε n))
    (hε : ∀ n, HasLaw (ε n) (standardNormalLaw (Fin (N n))) (P n))
    (hbε : ∀ n, IndepFun (b n) (ε n) (P n))
    (F : (n : ℕ) → Set (CovarianceParameter (Fin (q n))))
    (fit : (n : ℕ) → Ω → F n)
    (hnoise : Converges P (fun n ω ↦ (fit n ω).val.val.1) (σ^2))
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
  have hgen := summary_fit_general_calibration_dim P N q p hN Z X hX hR hrlim β σ hσ
    b ε hmb hmε hε hbε F fit hnoise select hselect hselection w hw hw01 ho false useCvM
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

/-- Corollary `cor:orthogonal-fixed` in the second form: the orthogonal split
`X = [Z H, X_W] T` with `Zᵀ X_W = 0`, consistency of the fitted noise variance and
`r → ∞`, for any summary-measurable fit. -/
theorem orthogonal_O_calibration_consistent {Ω J : Type*} [Fintype J] [Nonempty J] [MeasurableSpace Ω]
    {p₁ p₂ : Type*} [Fintype p₁] [Fintype p₂] [DecidableEq p₁] [DecidableEq p₂]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (N q : ℕ → ℕ) (p : ℕ) (hN : ∀ n, 0 < N n)
    (Z : (n : ℕ) → Matrix (Fin (N n)) (Fin (q n)) ℝ)
    (X : (n : ℕ) → Matrix (Fin (N n)) (Fin p) ℝ)
    (H : (n : ℕ) → Matrix (Fin (q n)) p₁ ℝ) (XW : (n : ℕ) → Matrix (Fin (N n)) p₂ ℝ)
    (T : ℕ → Matrix (p₁ ⊕ p₂) (Fin p) ℝ) (T' : ℕ → Matrix (Fin p) (p₁ ⊕ p₂) ℝ)
    (hTT' : ∀ n, T n*T' n=1) (hT'T : ∀ n, T' n*T n=1)
    (hsplit : ∀ n, X n=Matrix.fromCols (Z n*H n) (XW n)*T n)
    (hZW : ∀ n, (Z n).transpose*XW n=0)
    (hX : ∀ n, Function.Injective (X n).mulVec)
    (hR : ∀ n, 0 < noiseDimension (Z n) (X n))
    (hrlim : Tendsto (fun n ↦ (noiseDimension (Z n) (X n) : ℝ)) atTop atTop)
    (β : ℕ → Fin p → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (b : (n : ℕ) → Ω → Fin (q n) → ℝ) (ε : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (hmb : ∀ n, Measurable (b n)) (hmε : ∀ n, Measurable (ε n))
    (hε : ∀ n, HasLaw (ε n) (standardNormalLaw (Fin (N n))) (P n))
    (hbε : ∀ n, IndepFun (b n) (ε n) (P n))
    (F : (n : ℕ) → Set (CovarianceParameter (Fin (q n))))
    (fit : (n : ℕ) → Ω → F n)
    (hnoise : Converges P (fun n ω ↦ (fit n ω).val.val.1) (σ^2))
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
  have hgen := summary_fit_general_calibration_dim P N q p hN Z X hX hR hrlim β σ hσ
    b ε hmb hmε hε hbε F fit hnoise select hselect hselection w hw hw01 ho false useCvM
  have hGfit n v : (G n v).PosSemidef :=
    (θ n v).property.2.smul (inv_nonneg.mpr (θ n v).property.1.le)
  have hXs n : Function.Injective (Matrix.fromCols (Z n*H n) (XW n)).mulVec := by
    have he : Matrix.fromCols (Z n*H n) (XW n)=X n*T' n := by
      rw [hsplit n,Matrix.mul_assoc,hTT' n,Matrix.mul_one]
    rw [he]
    exact DesignReparametrization.reparam_injective (X n) (T' n) (T n) (hTT' n) (hX n)
  have hA n v : A n v=noiseProjection (Z n) (X n) := by
    change GeneralConditionalMarks.fittedDiagnostics (Z n) (X n) (G n) v false=_
    rw [hsplit n,DesignReparametrization.fittedDiagnostics_reparam (Z n) _ (T n) (T' n)
      (hTT' n) (hT'T n) (hXs n) (G n) (hGfit n) v false,
      DesignReparametrization.noise_reparam (Z n) _ (T n) (T' n) (hTT' n)]
    exact O_eq_noise (Z n) (H n) (XW n) (hZW n) (hXs n) (G n v) (hGfit n v)
  have hD n v : D n v=noiseProjection (Z n) (X n) := by
    change SecondaryDiagnosticLaw.fittedSecondary (Z n) (X n) (G n) v false=_
    rw [hsplit n,DesignReparametrization.fittedSecondary_reparam (Z n) _ (T n) (T' n)
      (hTT' n) (hT'T n) (hXs n) (G n) (hGfit n) v false,
      DesignReparametrization.noise_reparam (Z n) _ (T n) (T' n) (hTT' n)]
    exact O_secondary_eq_noise (Z n) (H n) (XW n) (hZW n) (hXs n) (G n v) (hGfit n v)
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

end DimensionRadialCalibration
end ResidualProcesses
