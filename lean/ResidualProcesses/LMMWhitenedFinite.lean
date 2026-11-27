import ResidualProcesses.LMMFiniteIndicators

/-! The original F-oracle's finite-dimensional mixed-Gaussian limit.
Whitening, conditional means and covariances are derived from M2; only
the design-dependent weighted covariance limit is an asymptotic input. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped Real MatrixOrder Matrix.Norms.L2Operator

namespace ResidualProcesses
namespace LMMWhitenedFinite

open LMMOracle LMMWhitening RandomLMMWhitening GaussianMatrixTransforms MatrixMeasurability
open OriginalGaussianLimits RandomLMMKernels

theorem weighted_whitened_model
    {Ω ι κ τ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ] [Fintype τ]
    [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    (R : Ω → ι → ℝ) (hR : HasGaussianLaw R P)
    (hmean : ∀ i, (∫ ω, R ω i ∂P) = 0)
    (G : Matrix ι κ ℝ) (Λ : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef)
    (σ : ℝ) (hσ : σ ≠ 0) (hcov : covarianceMatrix R P = σ^2 • relativeCovariance G Λ)
    (A : Matrix τ ι ℝ) :
    HasGaussianLaw (fun ω ↦ A *ᵥ ((σ⁻¹ • whitening G Λ) *ᵥ R ω)) P ∧
      (∀ i, (∫ ω, (A *ᵥ ((σ⁻¹ • whitening G Λ) *ᵥ R ω)) i ∂P) = 0) ∧
      covarianceMatrix (fun ω ↦ A *ᵥ ((σ⁻¹ • whitening G Λ) *ᵥ R ω)) P = A*A.transpose := by
  let H := σ⁻¹ • whitening G Λ
  have hH : (A*H)*covarianceMatrix R P*(A*H).transpose = A*A.transpose := by
    calc
      _ = A*(H*covarianceMatrix R P*H.transpose)*A.transpose := by
        simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = _ := by rw [hcov,standardized_whitening_covariance G Λ hΛ σ hσ,Matrix.mul_one]
  refine ⟨?_,?_,?_⟩
  · simpa only [← Matrix.mulVec_mulVec] using matrix_gaussian R hR (A*H)
  · intro i
    simpa only [← Matrix.mulVec_mulVec] using
      matrix_centered R (fun j ↦ (hR.eval j).integrable) hmean (A*H) i
  · ext i j
    simpa only [covarianceMatrix,← Matrix.mulVec_mulVec] using
      (matrix_cross_covariance R (fun j ↦ (hR.eval j).memLp_two) (A*H) (A*H) i j).trans
        (congrFun (congrFun hH i) j)

theorem original_whitened_weighted_limit
    {Ω τ : Type*} [MeasurableSpace Ω] [Fintype τ] [DecidableEq τ]
    {E : ℕ → Type*} [∀ m, MeasurableSpace (E m)] (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (R : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (hmD : ∀ m, Measurable (D m)) (hmR : ∀ m, Measurable (R m))
    (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Λ : (m : ℕ) → E m → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σ : (m : ℕ) → E m → ℝ)
    (hG : ∀ m, Measurable (G m)) (hΛ : ∀ m, Measurable (Λ m)) (hσ : ∀ m, Measurable (σ m))
    (hmodel : ∀ m, ∀ᵐ e ∂P.map (D m), (Λ m e).PosSemidef ∧ σ m e ≠ 0 ∧
      HasGaussianLaw id (condDistrib (R m) (D m) P e) ∧
      (∀ i, (∫ r : Fin (N m) → ℝ, r i ∂condDistrib (R m) (D m) P e) = 0) ∧
      covarianceMatrix id (condDistrib (R m) (D m) P e) =
        (σ m e)^2 • relativeCovariance (G m e) (Λ m e))
    (A : (m : ℕ) → E m → Matrix τ (Fin (N m)) ℝ) (hA : ∀ m, Measurable (A m))
    (S₀ : Ω → Matrix τ τ ℝ) (hmS₀ : Measurable S₀)
    (hpos₀ : ∀ᵐ ω ∂P, (S₀ ω).PosSemidef)
    (hc : TendstoInMeasure P (fun m ω ↦ A m (D m ω)*(A m (D m ω)).transpose) atTop S₀) :
    TendstoInDistribution
      (fun m ω ↦ A m (D m ω) *ᵥ
        (((σ m (D m ω))⁻¹ • whitening (G m (D m ω)) (Λ m (D m ω))) *ᵥ R m ω)) atTop
      (fun p : Ω × (τ → ℝ) ↦ CFC.sqrt (S₀ p.1) *ᵥ p.2)
      (fun _ ↦ P) (P.prod (standardNormalLaw τ)) := by
  refine original_distribution_limit P D R hmD hmR (fun m ↦ condDistrib (R m) (D m) P) ?_
    (fun m p ↦ A m p.1 *ᵥ (((σ m p.1)⁻¹ • whitening (G m p.1) (Λ m p.1)) *ᵥ p.2)) ?_
    (fun m e ↦ A m e*(A m e).transpose) S₀ ?_ hmS₀ ?_ hpos₀ hc
  · intro m
    refine ⟨?_⟩
    rw [Measure.fst_map_prodMk (hmD m) (hmR m)]
    exact compProd_map_condDistrib (hmD m).aemeasurable (hmR m).aemeasurable
  · intro m
    exact measurable_mulVec _ _ ((hA m).comp measurable_fst)
      (whitened_marks_measurable (G m) (Λ m) (σ m) Prod.snd
        (hG m) (hΛ m) (hσ m) measurable_snd)
  · intro m
    exact measurable_matrix_mul _ _ (hA m) (by
      apply Measurable.of_eval
      intro i
      apply Measurable.of_eval
      intro j
      exact (measurable_pi_apply i).comp ((measurable_pi_apply j).comp (hA m)))
  · intro m
    filter_upwards [hmodel m] with e he
    refine ⟨?_,weighted_whitened_model id he.2.2.1 he.2.2.2.1
      (G m e) (Λ m e) he.1 (σ m e) he.2.1 he.2.2.2.2 (A m e)⟩
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose (A m e)

end LMMWhitenedFinite
end ResidualProcesses
