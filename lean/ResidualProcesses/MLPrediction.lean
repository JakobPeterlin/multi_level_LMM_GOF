import ResidualProcesses.ProjectedMoments

/-! Assembly of actual low-rank Gaussian ML prediction from primitive
sampling assumptions. Random-effect normality is not assumed. -/

open Matrix Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal

namespace ResidualProcesses
namespace MLPrediction

open PredictionMatrices ProjectedLikelihood ProjectedMoments LikelihoodPrediction

abbrev CovarianceParameter (κ : Type*) :=
  {θ : ℝ × Matrix κ κ ℝ // 0 < θ.1 ∧ θ.2.PosSemidef}

theorem combined_rank_small (d q : ℕ → ℕ) (p : ℕ)
    (Z : (n : ℕ) → Matrix (Fin (d n)) (Fin (q n)) ℝ)
    (X : (n : ℕ) → Matrix (Fin (d n)) (Fin p) ℝ)
    (hd : ∀ n, 0 < d n) (hdlim : Tendsto d atTop atTop)
    (hq : Tendsto (fun n ↦ ((Z n).rank : ℝ)/(d n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ((meanProjection (Z n) (X n)).rank : ℝ)/(d n : ℝ)) atTop (𝓝 0) := by
  have hp : Tendsto (fun n ↦ (p : ℝ)/(d n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hdlim)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_add] using hq.add hp) (fun n ↦ by positivity)
  intro n
  dsimp only
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := mean_projection_rank_bound (Z n) (X n)
  simp only [Fintype.card_fin] at h
  exact_mod_cast h

theorem contribution_rank_small (d q : ℕ → ℕ)
    (Z : (n : ℕ) → Matrix (Fin (d n)) (Fin (q n)) ℝ)
    (G : (n : ℕ) → Matrix (Fin (q n)) (Fin (q n)) ℝ)
    (hd : ∀ n, 0 < d n)
    (hq : Tendsto (fun n ↦ ((Z n).rank : ℝ)/(d n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ((Z n*G n*(Z n).transpose).rank : ℝ)/(d n : ℝ)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq
    (fun n ↦ by positivity)
  intro n
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr ((Matrix.rank_mul_le_left (Z n*G n) (Z n).transpose).trans
    (Matrix.rank_mul_le_left (Z n) (G n)))

/-- The positive pure-error dimension needed for a finite likelihood
infimum is eventually automatic in the manuscript regime. -/
theorem eventually_pure_error_dimension (d q : ℕ → ℕ) (p : ℕ)
    (Z : (n : ℕ) → Matrix (Fin (d n)) (Fin (q n)) ℝ)
    (hd : ∀ n, 0 < d n) (hdlim : Tendsto d atTop atTop)
    (hq : Tendsto (fun n ↦ ((Z n).rank : ℝ)/(d n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, (Z n).rank+p < d n := by
  have hp : Tendsto (fun n ↦ (p : ℝ)/(d n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hdlim)
  have hh := ((hq.add hp).eventually (gt_mem_nhds (by norm_num : (0 : ℝ)+0<1)))
  filter_upwards [hh] with n hn
  have hnpos : (0 : ℝ)<d n := by exact_mod_cast hd n
  have he : ((Z n).rank : ℝ)+(p : ℝ)<(d n : ℝ) := by
    apply (div_lt_one hnpos).mp
    simpa only [add_div] using hn
  exact_mod_cast he

theorem pure_error_nonzero {d q p : ℕ}
    (Z : Matrix (Fin d) (Fin q) ℝ) (X : Matrix (Fin d) (Fin p) ℝ)
    (hr : Z.rank+p < d) : noiseProjection Z X ≠ 0 := by
  intro h
  have hs : meanProjection Z X=1 := by simp [meanProjection,h]
  have hb := mean_projection_rank_bound Z X
  rw [hs, Matrix.rank_one, Fintype.card_fin, Fintype.card_fin] at hb
  omega

theorem objective_on_family_bounded {d q p : ℕ}
    (Z : Matrix (Fin d) (Fin q) ℝ) (X : Matrix (Fin d) (Fin p) ℝ)
    (y : Fin d → ℝ) (hd : 0 < d) (hE : 0 < sqNorm (noiseProjection Z X *ᵥ y))
    (F : Set (CovarianceParameter (Fin q))) :
    BddBelow (Set.range (fun θ : F ↦ profiledObjective X (covariance Z θ.val.val.2 θ.val.val.1) y)) := by
  apply (profiled_objective_bounded_below Z X y (by simpa using (show (0 : ℝ)<d from by exact_mod_cast hd)) hE).mono
  rintro _ ⟨θ,rfl⟩
  exact ⟨θ.val,rfl⟩

noncomputable def fittedCovariance {ι κ : Type*} [Fintype κ] [DecidableEq ι]
    (Z : Matrix ι κ ℝ) (θ : CovarianceParameter κ) : Matrix ι ι ℝ :=
  covariance Z θ.val.2 θ.val.1

noncomputable def fittedPrediction {ι κ p : Type*} [Fintype ι] [Fintype κ] [Fintype p]
    [DecidableEq ι] [DecidableEq p] (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (θ : CovarianceParameter κ) (y : ι → ℝ) : ι → ℝ :=
  prediction X (fittedCovariance Z θ) θ.val.1
    (GLSProjections.estimator X (fittedCovariance Z θ) *ᵥ y) y

theorem projected_sample {d q p : ℕ} (Z : Matrix (Fin d) (Fin q) ℝ)
    (X : Matrix (Fin d) (Fin p) ℝ) (β : Fin p → ℝ) (u ε : Fin d → ℝ) (σ : ℝ)
    (hu : u ∈ LinearMap.range Z.mulVecLin) :
    noiseProjection Z X *ᵥ (X *ᵥ β+u+σ • ε)=σ • (noiseProjection Z X *ᵥ ε) := by
  obtain ⟨b,hb⟩ := hu
  change Z *ᵥ b=u at hb
  rw [← hb, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp only [noiseProjection, (ProjectionGeometry.augmented_annihilates Z X).1,
    (ProjectionGeometry.augmented_annihilates Z X).2, Matrix.zero_mulVec, zero_add]

theorem mean_sample {d q p : ℕ} (Z : Matrix (Fin d) (Fin q) ℝ)
    (X : Matrix (Fin d) (Fin p) ℝ) (β : Fin p → ℝ) (u : Fin d → ℝ)
    (hu : u ∈ LinearMap.range Z.mulVecLin) :
    meanProjection Z X *ᵥ (X *ᵥ β+u)=X *ᵥ β+u := by
  obtain ⟨b,hb⟩ := hu
  change Z *ᵥ b=u at hb
  rw [← hb]
  exact mean_projection_fixes_mean Z X b β

set_option maxHeartbeats 1600000 in
/-- ML noise and full-prediction consistency from actual sampling and
approximate global optimisation. The family may impose arbitrary further
covariance restrictions, provided the true candidate is feasible. The
finite pure-error-rank restriction is eventually automatic from rank(Z)=o(d)
and fixed p; it discards only an irrelevant initial sample-size segment. -/
theorem ml_noise_and_prediction {Ω : Type*} [MeasurableSpace Ω]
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
      ApproximateGlobal (fun θ : F n ↦ profiledObjective (X n) (fittedCovariance (Z n) θ.val)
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
  let a := fun n ω ↦ sqNorm (noiseProjection (Z n) (X n) *ᵥ y n ω)/(d n : ℝ)
  let candidate := fun n ω ↦ structuredQuadratic (Z n) (X n) (covariance (Z n) (G₀ n) (σ^2))
    (β n) (y n ω)/(d n : ℝ)
  let D := fun n ↦ Real.log (1+(σ^2)⁻¹ • (Z n*G₀ n*(Z n).transpose)).det/(d n : ℝ)
  let z := fun n ω ↦ D n+candidate n ω+δ n ω/(d n : ℝ)
  have hn n : (0 : ℝ)<d n := by exact_mod_cast hd n
  have hS := fun n ↦ mean_projection_symmetric (Z n) (X n)
  have hi := fun n ↦ mean_projection_idempotent (Z n) (X n)
  have hSrank := combined_rank_small d q p Z X hd hdlim hq
  have hArank := contribution_rank_small d q Z G₀ hd hq
  have hD : StochasticBounds.Small P (fun n _ ↦ D n) :=
    ShrinkingProbabilityBounds.deterministic_small P D
      (LowRankDeterminant.normalized_logdet_tends_to_zero d
        (fun n ↦ Z n*G₀ n*(Z n).transpose)
        (fun n ↦ LMMOracle.contribution_posSemidef (Z n) (G₀ n) (hG n))
        (fun n ↦ (d n : ℝ)) hn K (σ^2) hK (sq_pos_of_pos hσ) htrace hArank)
  have hy n i : MemLp (fun ω ↦ y n ω i) 2 (P n) :=
    ((memLp_const ((X n *ᵥ β n) i)).add (hu n i)).add
      (((normal_vector_coordinate_law (ε n) (hlaw n) i).hasGaussianLaw.memLp_two).const_mul σ)
  have hcint n : Integrable (candidate n) (P n) :=
    (structured_quadratic_integrable (Z n) (X n) (covariance (Z n) (G₀ n) (σ^2))
      (β n) (y n) (hy n)).div_const (d n : ℝ)
  have hcnonneg n ω : 0 ≤ candidate n ω := div_nonneg
    (structured_quadratic_nonneg (Z n) (X n) _
      (covariance_posDef (Z n) (G₀ n) (σ^2) (hG n) (sq_pos_of_pos hσ)) (β n) (y n ω)) (hn n).le
  have hcmom n : (∫ ω, |candidate n ω| ∂P n)=((S n).rank : ℝ)/(d n : ℝ) := by
    simp only [abs_of_nonneg (hcnonneg n _)]
    dsimp [candidate,y]
    rw [integral_div,lmm_candidate_moment (Z n) (X n) (G₀ n) σ hσ (hG n) (β n)
      (u n) (ε n) (hu n) (hum n) (hucov n) (hind n) (hlaw n)]
  have hcsmall : StochasticBounds.Small P candidate :=
    small_of_integral_abs P candidate hcint (by simpa only [hcmom] using hSrank)
  have hz : StochasticBounds.Small P z := StochasticBounds.small_add P _ _
    (StochasticBounds.small_add P _ _ hD hcsmall) hδ
  have hres := residual_energy_converges P d (fun n ↦ (hd n).ne') hdlim S hS hi ε hlaw hSrank
  have hscaled : Converges P
      (fun n ω ↦ σ^2*(sqNorm ((1-S n) *ᵥ ε n ω)/(d n : ℝ))) (σ^2) := by
    have hh := continuous_transfer P
      (fun n ω ↦ sqNorm ((1-S n) *ᵥ ε n ω)/(d n : ℝ)) 1 hres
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
  have hE n : ∀ᵐ ω ∂P n, 0 < sqNorm (noiseProjection (Z n) (X n) *ᵥ y n ω) := by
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
          ((C n ω)⁻¹ *ᵥ (S n *ᵥ (μ n ω+σ • ε n ω-X n *ᵥ b n ω))))/(d n : ℝ) ≤
        Real.log (σ^2)+a n ω/(σ^2)+z n ω := by
    intro n
    filter_upwards [hfit n,hE n] with ω hopt hpos
    have hbdd := objective_on_family_bounded (Z n) (X n) (y n ω) (hd n) hpos (F n)
    let θ₀ : F n := ⟨⟨(σ^2,G₀ n),sq_pos_of_pos hσ,hG n⟩,htrue n⟩
    have hcomp := approximate_global_comparison
      (fun θ : F n ↦ profiledObjective (X n) (fittedCovariance (Z n) θ.val) (y n ω))
      hbdd (fit n ω) θ₀ (δ n ω) hopt
    have hb := fitted_likelihood_comparison (Z n) (X n) (hX n) (fit n ω).val.val.2
      (G₀ n) (t n ω) (σ^2) (δ n ω) (fit n ω).val.property.2 (hG n)
      (fit n ω).val.property.1 (sq_pos_of_pos hσ) (y n ω) (β n) hcomp
    refine ⟨div_pos hpos (hn n),?_⟩
    have hdiv := div_le_div_of_nonneg_right hb (hn n).le
    simp only [Fintype.card_fin] at hdiv
    convert hdiv using 1 <;>
      dsimp [a,z,D,candidate,structuredQuadratic,S,C,b,μ,y,fittedCovariance] <;>
      field_simp [(hn n).ne'] <;> ring
  have hout := matrix_prediction_consistency P d p X S C b μ ε a t z (fun n ↦ (d n : ℝ)) σ hσ
    hn hS hi (fun n ↦ (mean_projection_fixes_design (Z n) (X n)).2) hlaw hSrank ha hz hgeom hf
  exact hout

/-- Omitting finitely many sample sizes preserves outer-probability convergence. -/
theorem small_shift_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (Y : ℕ → Ω → ℝ) (N : ℕ) :
    StochasticBounds.Small (fun n ↦ P (n+N)) (fun n ω ↦ Y (n+N) ω) ↔
      StochasticBounds.Small P Y := by
  constructor <;> intro h η hη
  · exact (tendsto_add_atTop_iff_nat N).mp (h η hη)
  · exact (tendsto_add_atTop_iff_nat N).mpr (h η hη)

set_option maxHeartbeats 1000000 in
/-- Complete ML assembly without a finite-sample rank restriction. The
required pure-error dimension is derived on an eventual tail. -/
theorem ml_noise_and_prediction_asymptotic {Ω : Type*} [MeasurableSpace Ω]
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
      ApproximateGlobal (fun θ : F n ↦ profiledObjective (X n) (fittedCovariance (Z n) θ.val)
        (X n *ᵥ β n+u n ω+σ • ε n ω)) (fit n ω) (δ n ω)) :
    Converges P (fun n ω ↦ (fit n ω).val.val.1) (σ^2) ∧
      StochasticBounds.Small P (fun n ω ↦
        sqNorm (fittedPrediction (Z n) (X n) (fit n ω).val
          (X n *ᵥ β n+u n ω+σ • ε n ω)-(X n *ᵥ β n+u n ω))/(d n : ℝ)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_pure_error_dimension d q p Z hd hdlim hq)
  have hshift := tendsto_add_atTop_nat N
  have hδshift : StochasticBounds.Small (fun n ↦ P (n+N))
      (fun n ω ↦ δ (n+N) ω/(d (n+N) : ℝ)) := (small_shift_iff P _ N).mpr hδ
  have hh := ml_noise_and_prediction (fun n ↦ P (n+N))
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

end MLPrediction
end ResidualProcesses
