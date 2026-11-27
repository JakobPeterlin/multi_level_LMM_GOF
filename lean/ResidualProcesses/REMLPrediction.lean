import ResidualProcesses.ContrastBasis

/-! Sampling-to-likelihood assembly for low-rank REML prediction. -/

open Matrix Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal

namespace ResidualProcesses
namespace REMLPrediction

open PredictionMatrices ProjectedLikelihood ProjectedMoments LikelihoodPrediction
open MLPrediction REMLProjected

/-- Removing a fixed number of fixed-effect directions changes neither
sample-size normalisation asymptotically. -/
theorem contrast_size_ratios (d r : ℕ → ℕ) (p : ℕ)
    (hd : ∀ n, 0 < d n) (hdlim : Tendsto d atTop atTop)
    (hdim : ∀ n, r n+p=d n) :
    Tendsto (fun n ↦ (r n : ℝ)/(d n : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun n ↦ (d n : ℝ)/(r n : ℝ)) atTop (𝓝 1) := by
  have hp : Tendsto (fun n ↦ (p : ℝ)/(d n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hdlim)
  have he n : (r n : ℝ)/(d n : ℝ)=1-(p : ℝ)/(d n : ℝ) := by
    have hh : (r n : ℝ)+(p : ℝ)=(d n : ℝ) := by exact_mod_cast hdim n
    have hn : (d n : ℝ) ≠ 0 := by exact_mod_cast (hd n).ne'
    field_simp
    linarith
  have hlim : Tendsto (fun n ↦ (r n : ℝ)/(d n : ℝ)) atTop (𝓝 1) := by
    simp_rw [he]
    simpa only [sub_zero] using tendsto_const_nhds.sub hp
  refine ⟨hlim,?_⟩
  simpa only [inv_div,inv_one] using hlim.inv₀ (by norm_num : (1 : ℝ) ≠ 0)

theorem deterministic_converges {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (v : ℕ → ℝ) (a : ℝ)
    (hv : Tendsto v atTop (𝓝 a)) : Converges P (fun n _ ↦ v n) a := by
  exact ShrinkingProbabilityBounds.deterministic_small P (fun n ↦ v n-a)
    (by simpa only [sub_self] using hv.sub_const a)

theorem rescale_small {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (Y : ℕ → Ω → ℝ) (a b : ℕ → ℝ)
    (ha : ∀ n, a n ≠ 0) (hb : ∀ n, b n ≠ 0)
    (hratio : Tendsto (fun n ↦ a n/b n) atTop (𝓝 1))
    (hY : StochasticBounds.Small P (fun n ω ↦ Y n ω/a n)) :
    StochasticBounds.Small P (fun n ω ↦ Y n ω/b n) := by
  have h := StochasticBounds.small_mul_bounded P _ _ hY
    (bounded_of_converges P _ 1 (deterministic_converges P _ 1 hratio))
  convert h using 1
  funext n ω
  field_simp [ha n,hb n]

theorem rescale_converges {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (Y : ℕ → Ω → ℝ) (a b : ℕ → ℝ) (c : ℝ)
    (ha : ∀ n, a n ≠ 0) (hb : ∀ n, b n ≠ 0)
    (hratio : Tendsto (fun n ↦ a n/b n) atTop (𝓝 1))
    (hY : Converges P (fun n ω ↦ Y n ω/a n) c) :
    Converges P (fun n ω ↦ Y n ω/b n) c := by
  have h := mul_converges P _ _ c 1 hY (deterministic_converges P _ 1 hratio)
  simp only [mul_one] at h
  convert h using 1
  funext n ω
  field_simp [ha n,hb n]

set_option maxHeartbeats 2000000 in
/-- Actual approximate-global REML fits give consistent noise variance and
full realised-mean prediction under primitive low-rank sampling assumptions.
The orthonormal contrast matrix can be constructed by ContrastBasis. -/
theorem reml_noise_and_prediction {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (d q r : ℕ → ℕ) (p : ℕ)
    (Z : (n : ℕ) → Matrix (Fin (d n)) (Fin (q n)) ℝ)
    (X : (n : ℕ) → Matrix (Fin (d n)) (Fin p) ℝ)
    (E : (n : ℕ) → Matrix (Fin (d n)) (Fin (r n)) ℝ)
    (hE : ∀ n, (E n).transpose*E n=1)
    (hspan : ∀ n, E n*(E n).transpose=GeneralProjection.residualMatrix (X n))
    (hdim : ∀ n, r n+p=d n) (hrpos : ∀ n, 0 < r n)
    (β : ℕ → Fin p → ℝ) (G₀ : (n : ℕ) → Matrix (Fin (q n)) (Fin (q n)) ℝ)
    (σ K : ℝ) (hσ : 0 < σ) (hK : 0 < K)
    (hG : ∀ n, (G₀ n).PosSemidef) (hX : ∀ n, Function.Injective (X n).mulVec)
    (hd : ∀ n, 0 < d n) (hdlim : Tendsto d atTop atTop)
    (hr : ∀ n, (Z n).rank+p < d n)
    (hq : Tendsto (fun n ↦ ((Z n).rank : ℝ)/(d n : ℝ)) atTop (𝓝 0))
    (htrace : ∀ n, (Z n*G₀ n*(Z n).transpose).trace ≤ K*(d n : ℝ))
    (u ε : (n : ℕ) → Ω → Fin (d n) → ℝ)
    (hu : ∀ n i, MemLp (fun ω ↦ u n ω i) 2 (P n))
    (hum : ∀ n i, (∫ ω, u n ω i ∂P n)=0)
    (hucov : ∀ n, GaussianMatrixTransforms.covarianceMatrix (u n) (P n)=Z n*G₀ n*(Z n).transpose)
    (huspace : ∀ n ω, u n ω ∈ LinearMap.range (Z n).mulVecLin)
    (hind : ∀ n, IndepFun (u n) (ε n) (P n))
    (hlaw : ∀ n, IdentDistrib (ε n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (d n))))
    (F : (n : ℕ) → Set (CovarianceParameter (Fin (q n))))
    (htrue : ∀ n, (⟨(σ^2,G₀ n),sq_pos_of_pos hσ,hG n⟩ : CovarianceParameter (Fin (q n))) ∈ F n)
    (fit : (n : ℕ) → Ω → F n) (δ : ℕ → Ω → ℝ)
    (hδ : StochasticBounds.Small P (fun n ω ↦ δ n ω/(d n : ℝ)))
    (hfit : ∀ n, ∀ᵐ ω ∂P n,
      ApproximateGlobal (fun θ : F n ↦ contrastObjective (E n) (fittedCovariance (Z n) θ.val)
        (X n *ᵥ β n+u n ω+σ • ε n ω)) (fit n ω) (δ n ω)) :
    Converges P (fun n ω ↦ (fit n ω).val.val.1) (σ^2) ∧
      StochasticBounds.Small P (fun n ω ↦
        sqNorm (fittedPrediction (Z n) (X n) (fit n ω).val
          (X n *ᵥ β n+u n ω+σ • ε n ω)-(X n *ᵥ β n+u n ω))/(d n : ℝ)) := by
  let y := fun n ω ↦ X n *ᵥ β n+u n ω+σ • ε n ω
  let μ := fun n ω ↦ X n *ᵥ β n+u n ω
  let S := fun n ↦ meanProjection (Z n) (X n)
  let C := fun n ω ↦ fittedCovariance (Z n) (fit n ω).val
  let t := fun n ω ↦ (fit n ω).val.val.1
  let b := fun n ω ↦ GLSProjections.estimator (X n) (C n ω) *ᵥ y n ω
  let a := fun n ω ↦ sqNorm (noiseProjection (Z n) (X n) *ᵥ y n ω)/(r n : ℝ)
  let candidate := fun n ω ↦ structuredQuadratic (Z n) (X n) (covariance (Z n) (G₀ n) (σ^2))
    (β n) (y n ω)/(r n : ℝ)
  let D := fun n ↦ Real.log (1+(σ^2)⁻¹ • (((E n).transpose*Z n)*G₀ n*((E n).transpose*Z n).transpose)).det/(r n : ℝ)
  let z := fun n ω ↦ D n+candidate n ω+δ n ω/(r n : ℝ)
  have hn n : (0 : ℝ)<d n := by exact_mod_cast hd n
  have hν n : (0 : ℝ)<r n := by exact_mod_cast hrpos n
  have hratio := contrast_size_ratios d r p hd hdlim hdim
  have hS := fun n ↦ mean_projection_symmetric (Z n) (X n)
  have hi := fun n ↦ mean_projection_idempotent (Z n) (X n)
  have hSrankd := combined_rank_small d q p Z X hd hdlim hq
  have hSrank : Tendsto (fun n ↦ ((S n).rank : ℝ)/(r n : ℝ)) atTop (𝓝 0) := by
    have hh := hSrankd.mul hratio.2
    simp only [zero_mul] at hh
    convert hh using 1
    funext n
    dsimp [S]
    field_simp [(hn n).ne']
  have hArank : Tendsto (fun n ↦
      ((((E n).transpose*Z n)*G₀ n*((E n).transpose*Z n).transpose).rank : ℝ)/(d n : ℝ))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq
      (fun n ↦ by positivity)
    intro n
    apply div_le_div_of_nonneg_right _ (hn n).le
    apply Nat.cast_le.mpr
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
  have htraceE n : (((E n).transpose*Z n)*G₀ n*((E n).transpose*Z n).transpose).trace
      ≤ K*(d n : ℝ) := by
    have hh := contrast_trace_le (E n) (Z n*G₀ n*(Z n).transpose) (hE n)
      (LMMOracle.contribution_posSemidef (Z n) (G₀ n) (hG n))
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc] at hh ⊢
    exact hh.trans (by simpa only [Matrix.mul_assoc] using htrace n)
  have hDd := LowRankDeterminant.normalized_logdet_tends_to_zero r
    (fun n ↦ ((E n).transpose*Z n)*G₀ n*((E n).transpose*Z n).transpose)
    (fun n ↦ LMMOracle.contribution_posSemidef ((E n).transpose*Z n) (G₀ n) (hG n))
    (fun n ↦ (d n : ℝ)) hn K (σ^2) hK (sq_pos_of_pos hσ) htraceE hArank
  have hD : StochasticBounds.Small P (fun n _ ↦ D n) := by
    apply ShrinkingProbabilityBounds.deterministic_small P D
    have hh := hDd.mul hratio.2
    simp only [zero_mul] at hh
    convert hh using 1
    funext n
    dsimp [D]
    field_simp [(hn n).ne']
  have hδr := rescale_small P δ (fun n ↦ (d n : ℝ)) (fun n ↦ (r n : ℝ))
    (fun n ↦ (hn n).ne') (fun n ↦ (hν n).ne') hratio.2 hδ
  have hy n i : MemLp (fun ω ↦ y n ω i) 2 (P n) :=
    ((memLp_const ((X n *ᵥ β n) i)).add (hu n i)).add
      (((normal_vector_coordinate_law (ε n) (hlaw n) i).hasGaussianLaw.memLp_two).const_mul σ)
  have hcint n : Integrable (candidate n) (P n) :=
    (structured_quadratic_integrable (Z n) (X n) (covariance (Z n) (G₀ n) (σ^2))
      (β n) (y n) (hy n)).div_const (r n : ℝ)
  have hcnonneg n ω : 0 ≤ candidate n ω := div_nonneg
    (structured_quadratic_nonneg (Z n) (X n) _
      (covariance_posDef (Z n) (G₀ n) (σ^2) (hG n) (sq_pos_of_pos hσ)) (β n) (y n ω)) (hν n).le
  have hcmom n : (∫ ω, |candidate n ω| ∂P n)=((S n).rank : ℝ)/(r n : ℝ) := by
    simp only [abs_of_nonneg (hcnonneg n _)]
    dsimp [candidate,y]
    rw [integral_div,lmm_candidate_moment (Z n) (X n) (G₀ n) σ hσ (hG n) (β n)
      (u n) (ε n) (hu n) (hum n) (hucov n) (hind n) (hlaw n)]
  have hcsmall : StochasticBounds.Small P candidate :=
    small_of_integral_abs P candidate hcint (by simpa only [hcmom] using hSrank)
  have hz : StochasticBounds.Small P z := StochasticBounds.small_add P _ _
    (StochasticBounds.small_add P _ _ hD hcsmall) hδr
  have hres := residual_energy_converges P d (fun n ↦ (hd n).ne') hdlim S hS hi ε hlaw hSrankd
  have hresr : Converges P (fun n ω ↦ sqNorm ((1-S n) *ᵥ ε n ω)/(r n : ℝ)) 1 :=
    rescale_converges P (fun n ω ↦ sqNorm ((1-S n) *ᵥ ε n ω))
      (fun n ↦ (d n : ℝ)) (fun n ↦ (r n : ℝ)) 1
      (fun n ↦ (hn n).ne') (fun n ↦ (hν n).ne') hratio.2 hres
  have hscaled : Converges P
      (fun n ω ↦ σ^2*(sqNorm ((1-S n) *ᵥ ε n ω)/(r n : ℝ))) (σ^2) := by
    have hh := continuous_transfer P
      (fun n ω ↦ sqNorm ((1-S n) *ᵥ ε n ω)/(r n : ℝ)) 1 hresr
      (fun x ↦ σ^2*x) (by fun_prop)
    simpa only [mul_one] using hh
  have ha : Converges P a (σ^2) := by
    apply small_congr_ae P _ _ hscaled
    intro n
    apply Eventually.of_forall
    intro ω
    dsimp [a,y,S]
    rw [projected_sample (Z n) (X n) (β n) (u n ω) (ε n ω) σ (huspace n ω),sqNorm_smul]
    simp only [meanProjection, sub_sub_cancel]
    ring
  have henergy n : ∀ᵐ ω ∂P n, 0 < sqNorm (noiseProjection (Z n) (X n) *ᵥ y n ω) := by
    have hp := gaussian_projection_energy_positive (noiseProjection (Z n) (X n))
      (pure_error_nonzero (Z n) (X n) (hr n))
    have hpm : MeasurableSet {v : Fin (d n) → ℝ |
        0 < sqNorm (noiseProjection (Z n) (X n) *ᵥ v)} :=
      measurableSet_lt measurable_const (by unfold sqNorm; fun_prop)
    have hpt : ∀ᵐ ω ∂P n, 0 < sqNorm (noiseProjection (Z n) (X n) *ᵥ ε n ω) :=
      (hlaw n).symm.ae_snd hpm hp
    filter_upwards [hpt] with ω hω
    dsimp [y]
    rw [projected_sample (Z n) (X n) (β n) (u n ω) (ε n ω) σ (huspace n ω),sqNorm_smul]
    exact mul_pos (sq_pos_of_pos hσ) hω
  have hgeom : ∀ n, ∀ᵐ ω ∂P n, (C n ω).PosDef ∧ 0 < t n ω ∧
      (C n ω-t n ω • 1).PosSemidef ∧ S n*(C n ω-t n ω • 1)=C n ω-t n ω • 1 ∧
      S n *ᵥ μ n ω=μ n ω := by
    intro n
    apply Eventually.of_forall
    intro ω
    refine ⟨covariance_posDef _ _ _ (fit n ω).val.property.2 (fit n ω).val.property.1,
      (fit n ω).val.property.1,?_,mean_projection_fixes_component _ _ _ _,
      mean_sample (Z n) (X n) (β n) (u n ω) (huspace n ω)⟩
    simpa only [C,t,fittedCovariance,ProjectedLikelihood.covariance,add_sub_cancel_left,
      LMMOracle.contribution] using
      LMMOracle.contribution_posSemidef (Z n) (fit n ω).val.val.2 (fit n ω).val.property.2
  have hf : ∀ n, ∀ᵐ ω ∂P n, 0 < a n ω ∧
      Real.log (t n ω)+a n ω/t n ω+
        ((S n *ᵥ (μ n ω+σ • ε n ω-X n *ᵥ b n ω)) ⬝ᵥ
          ((C n ω)⁻¹ *ᵥ (S n *ᵥ (μ n ω+σ • ε n ω-X n *ᵥ b n ω))))/(r n : ℝ) ≤
        Real.log (σ^2)+a n ω/(σ^2)+z n ω := by
    intro n
    filter_upwards [hfit n,henergy n] with ω hopt hpos
    have hbdd := reml_objective_bounded_below (Z n) (X n) (E n) (hX n)
      (hE n) (hspan n) (y n ω) (by simpa only [Fintype.card_fin] using hν n) hpos (F n)
    let θ₀ : F n := ⟨⟨(σ^2,G₀ n),sq_pos_of_pos hσ,hG n⟩,htrue n⟩
    have hcomp := approximate_global_comparison
      (fun θ : F n ↦ contrastObjective (E n) (fittedCovariance (Z n) θ.val) (y n ω))
      hbdd (fit n ω) θ₀ (δ n ω) hopt
    have hb := reml_fitted_comparison (Z n) (X n) (E n) (hX n) (hE n) (hspan n) (fit n ω).val.val.2
      (G₀ n) (t n ω) (σ^2) (δ n ω) (fit n ω).val.property.2 (hG n)
      (fit n ω).val.property.1 (sq_pos_of_pos hσ) (y n ω) (β n) hcomp
    refine ⟨div_pos hpos (hν n),?_⟩
    have hdiv := div_le_div_of_nonneg_right hb (hν n).le
    simp only [Fintype.card_fin] at hdiv
    convert hdiv using 1 <;>
      dsimp [a,z,D,candidate,structuredQuadratic,S,C,b,μ,y,fittedCovariance] <;>
      field_simp [(hν n).ne'] <;> ring
  have hout := matrix_prediction_consistency P d p X S C b μ ε a t z (fun n ↦ (r n : ℝ)) σ hσ
    hν hS hi (fun n ↦ (mean_projection_fixes_design (Z n) (X n)).2) hlaw hSrank ha hz hgeom hf
  refine ⟨hout.1,?_⟩
  exact rescale_small P _ (fun n ↦ (r n : ℝ)) (fun n ↦ (d n : ℝ))
    (fun n ↦ (hν n).ne') (fun n ↦ (hn n).ne') hratio.1 hout.2

set_option maxHeartbeats 1000000 in
/-- The complete REML result with constructed contrasts, so no geometric
contrast hypotheses are left to the caller. -/
theorem reml_noise_and_prediction_canonical {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (d q : ℕ → ℕ) (p : ℕ)
    (Z : (n : ℕ) → Matrix (Fin (d n)) (Fin (q n)) ℝ)
    (X : (n : ℕ) → Matrix (Fin (d n)) (Fin p) ℝ)
    (β : ℕ → Fin p → ℝ) (G₀ : (n : ℕ) → Matrix (Fin (q n)) (Fin (q n)) ℝ)
    (σ K : ℝ) (hσ : 0 < σ) (hK : 0 < K)
    (hG : ∀ n, (G₀ n).PosSemidef) (hX : ∀ n, Function.Injective (X n).mulVec)
    (hd : ∀ n, 0 < d n) (hdlim : Tendsto d atTop atTop)
    (hr : ∀ n, (Z n).rank+p < d n)
    (hq : Tendsto (fun n ↦ ((Z n).rank : ℝ)/(d n : ℝ)) atTop (𝓝 0))
    (htrace : ∀ n, (Z n*G₀ n*(Z n).transpose).trace ≤ K*(d n : ℝ))
    (u ε : (n : ℕ) → Ω → Fin (d n) → ℝ)
    (hu : ∀ n i, MemLp (fun ω ↦ u n ω i) 2 (P n))
    (hum : ∀ n i, (∫ ω, u n ω i ∂P n)=0)
    (hucov : ∀ n, GaussianMatrixTransforms.covarianceMatrix (u n) (P n)=Z n*G₀ n*(Z n).transpose)
    (huspace : ∀ n ω, u n ω ∈ LinearMap.range (Z n).mulVecLin)
    (hind : ∀ n, IndepFun (u n) (ε n) (P n))
    (hlaw : ∀ n, IdentDistrib (ε n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (d n))))
    (F : (n : ℕ) → Set (CovarianceParameter (Fin (q n))))
    (htrue : ∀ n, (⟨(σ^2,G₀ n),sq_pos_of_pos hσ,hG n⟩ : CovarianceParameter (Fin (q n))) ∈ F n)
    (fit : (n : ℕ) → Ω → F n) (δ : ℕ → Ω → ℝ)
    (hδ : StochasticBounds.Small P (fun n ω ↦ δ n ω/(d n : ℝ)))
    (hfit : ∀ n, ∀ᵐ ω ∂P n,
      ApproximateGlobal (fun θ : F n ↦ contrastObjective (ContrastBasis.contrastMatrix (X n)) (fittedCovariance (Z n) θ.val)
        (X n *ᵥ β n+u n ω+σ • ε n ω)) (fit n ω) (δ n ω)) :
    Converges P (fun n ω ↦ (fit n ω).val.val.1) (σ^2) ∧
      StochasticBounds.Small P (fun n ω ↦
        sqNorm (fittedPrediction (Z n) (X n) (fit n ω).val
          (X n *ᵥ β n+u n ω+σ • ε n ω)-(X n *ᵥ β n+u n ω))/(d n : ℝ)) := by
  let r := fun n ↦ Module.finrank ℝ (ContrastBasis.contrastSpace (X n))
  have hdim n : r n+p=d n := by
    simpa only [Fintype.card_fin] using ContrastBasis.contrast_dimension (X n) (hX n)
  have hpos n : 0 < r n := by
    have h := hdim n
    have hh := hr n
    omega
  exact reml_noise_and_prediction P d q r p Z X
    (fun n ↦ ContrastBasis.contrastMatrix (X n))
    (fun n ↦ ContrastBasis.contrast_matrix_orthonormal (X n))
    (fun n ↦ ContrastBasis.contrast_matrix_spans (X n)) hdim hpos
    β G₀ σ K hσ hK hG hX hd hdlim hr hq htrace u ε hu hum hucov huspace hind hlaw
    F htrue fit δ hδ hfit

set_option maxHeartbeats 1000000 in
/-- Complete REML assembly, with constructed contrasts and the eventual
pure-error-rank condition derived from rank(Z)=o(n). -/
theorem reml_noise_and_prediction_asymptotic {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (d q : ℕ → ℕ) (p : ℕ)
    (Z : (n : ℕ) → Matrix (Fin (d n)) (Fin (q n)) ℝ)
    (X : (n : ℕ) → Matrix (Fin (d n)) (Fin p) ℝ)
    (β : ℕ → Fin p → ℝ) (G₀ : (n : ℕ) → Matrix (Fin (q n)) (Fin (q n)) ℝ)
    (σ K : ℝ) (hσ : 0 < σ) (hK : 0 < K)
    (hG : ∀ n, (G₀ n).PosSemidef) (hX : ∀ n, Function.Injective (X n).mulVec)
    (hd : ∀ n, 0 < d n) (hdlim : Tendsto d atTop atTop)
    (hq : Tendsto (fun n ↦ ((Z n).rank : ℝ)/(d n : ℝ)) atTop (𝓝 0))
    (htrace : ∀ n, (Z n*G₀ n*(Z n).transpose).trace ≤ K*(d n : ℝ))
    (u ε : (n : ℕ) → Ω → Fin (d n) → ℝ)
    (hu : ∀ n i, MemLp (fun ω ↦ u n ω i) 2 (P n))
    (hum : ∀ n i, (∫ ω, u n ω i ∂P n)=0)
    (hucov : ∀ n, GaussianMatrixTransforms.covarianceMatrix (u n) (P n)=Z n*G₀ n*(Z n).transpose)
    (huspace : ∀ n ω, u n ω ∈ LinearMap.range (Z n).mulVecLin)
    (hind : ∀ n, IndepFun (u n) (ε n) (P n))
    (hlaw : ∀ n, IdentDistrib (ε n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (d n))))
    (F : (n : ℕ) → Set (CovarianceParameter (Fin (q n))))
    (htrue : ∀ n, (⟨(σ^2,G₀ n),sq_pos_of_pos hσ,hG n⟩ : CovarianceParameter (Fin (q n))) ∈ F n)
    (fit : (n : ℕ) → Ω → F n) (δ : ℕ → Ω → ℝ)
    (hδ : StochasticBounds.Small P (fun n ω ↦ δ n ω/(d n : ℝ)))
    (hfit : ∀ n, ∀ᵐ ω ∂P n,
      ApproximateGlobal (fun θ : F n ↦ contrastObjective (ContrastBasis.contrastMatrix (X n)) (fittedCovariance (Z n) θ.val)
        (X n *ᵥ β n+u n ω+σ • ε n ω)) (fit n ω) (δ n ω)) :
    Converges P (fun n ω ↦ (fit n ω).val.val.1) (σ^2) ∧
      StochasticBounds.Small P (fun n ω ↦
        sqNorm (fittedPrediction (Z n) (X n) (fit n ω).val
          (X n *ᵥ β n+u n ω+σ • ε n ω)-(X n *ᵥ β n+u n ω))/(d n : ℝ)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_pure_error_dimension d q p Z hd hdlim hq)
  have hshift := tendsto_add_atTop_nat N
  have hδshift : StochasticBounds.Small (fun n ↦ P (n+N))
      (fun n ω ↦ δ (n+N) ω/(d (n+N) : ℝ)) := (small_shift_iff P _ N).mpr hδ
  have hh := reml_noise_and_prediction_canonical (fun n ↦ P (n+N))
    (fun n ↦ d (n+N)) (fun n ↦ q (n+N)) p (fun n ↦ Z (n+N)) (fun n ↦ X (n+N))
    (fun n ↦ β (n+N)) (fun n ↦ G₀ (n+N)) σ K hσ hK
    (fun n ↦ hG (n+N)) (fun n ↦ hX (n+N)) (fun n ↦ hd (n+N)) (hdlim.comp hshift)
    (fun n ↦ hN (n+N) (Nat.le_add_left N n)) (hq.comp hshift)
    (fun n ↦ htrace (n+N)) (fun n ↦ u (n+N)) (fun n ↦ ε (n+N))
    (fun n ↦ hu (n+N)) (fun n ↦ hum (n+N)) (fun n ↦ hucov (n+N))
    (fun n ↦ huspace (n+N)) (fun n ↦ hind (n+N)) (fun n ↦ hlaw (n+N))
    (fun n ↦ F (n+N)) (fun n ↦ htrue (n+N)) (fun n ↦ fit (n+N))
    (fun n ↦ δ (n+N)) hδshift (fun n ↦ hfit (n+N))
  exact ⟨(small_shift_iff P _ N).mp hh.1,(small_shift_iff P _ N).mp hh.2⟩

end REMLPrediction
end ResidualProcesses
