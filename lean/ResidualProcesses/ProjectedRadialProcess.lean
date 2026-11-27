import ResidualProcesses.ProjectedRadialFactor
import ResidualProcesses.RadialKernelLocalisation
import ResidualProcesses.MonotoneWeightGeometry

/-! Radial replacement for the actual projected observation process,
with arbitrary data-dependent bounded nested weights. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace ProjectedRadialProcess

open PredictionMatrices ProjectedLikelihood ProjectedMoments MLPrediction LikelihoodPrediction
  ProjectedRadialFactor RandomLMMKernels MonotoneWeightGeometry

noncomputable def process {n q p : ℕ} (Z : Matrix (Fin n) (Fin q) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (w : Fin n → Fin n → ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ (Real.sqrt (n : ℝ))⁻¹*(w j ⬝ᵥ (noiseProjection Z X *ᵥ z))

noncomputable def observedFactor {n q p : ℕ} (Z : Matrix (Fin n) (Fin q) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (sqNorm (noiseProjection Z X *ᵥ y)/((n : ℝ)*t))

noncomputable def radialDraw {n q p : ℕ} (Z : Matrix (Fin n) (Fin q) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (w : Fin n → Fin n → ℝ)
    (y : Fin n → ℝ) (t : ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  (observedFactor Z X y t/Real.sqrt (sqNorm (noiseProjection Z X *ᵥ z)/(n : ℝ))) • process Z X w z

/-- The normalized-energy coupling is exactly the spherical primary
Gaussian-draw formula, including its zero-denominator convention. -/
theorem radial_draw_formula {n q p : ℕ} (hn : 0 < n) (Z : Matrix (Fin n) (Fin q) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (w : Fin n → Fin n → ℝ)
    (y z : Fin n → ℝ) (t : ℝ) :
    radialDraw Z X w y t z=fun j ↦ (Real.sqrt (n : ℝ))⁻¹*
      (w j ⬝ᵥ ((Real.sqrt (sqNorm (noiseProjection Z X *ᵥ y))/
        (Real.sqrt t*Real.sqrt (sqNorm (noiseProjection Z X *ᵥ z)))) • (noiseProjection Z X *ᵥ z))) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
  have hfac : observedFactor Z X y t/Real.sqrt (sqNorm (noiseProjection Z X *ᵥ z)/(n : ℝ))=
      Real.sqrt (sqNorm (noiseProjection Z X *ᵥ y))/(Real.sqrt t*Real.sqrt (sqNorm (noiseProjection Z X *ᵥ z))) := by
    rw [observedFactor,radial_factor_identity _ _ _ (sqNorm_nonneg _) hnR.le,
      Real.sqrt_div (sqNorm_nonneg _),← div_div]
    rw [div_div_div_cancel_right₀ hr,div_div]
  ext j
  simp only [radialDraw,Pi.smul_apply,smul_eq_mul,hfac,process,dotProduct_smul]
  ring

/-- Actual projected-process coupling in conditional probability, in
probability, from Gaussian sampling, rank(Z)=o(n), and the noise-consistency
conclusion available from the ML/REML objective theorem. No covariance-fit
consistency, limiting ordering, or coupling remainder is assumed. -/
theorem projected_radial_replacement {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ k, IsProbabilityMeasure (P k)]
    (N q : ℕ → ℕ) (p : ℕ) (hN : ∀ k, 0 < N k) (hNlim : Tendsto N atTop atTop)
    (Z : (k : ℕ) → Matrix (Fin (N k)) (Fin (q k)) ℝ)
    (X : (k : ℕ) → Matrix (Fin (N k)) (Fin p) ℝ)
    (hq : Tendsto (fun k ↦ ((Z k).rank : ℝ)/(N k : ℝ)) atTop (𝓝 0))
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
  let S := fun k ↦ meanProjection (Z k) (X k)
  let Q := fun k ↦ GeneralProjection.residualProjection (Matrix.fromCols (Z k) (X k))
  let a := fun k ω j ↦ coefficient (Q k) (w k ω j)
  let F := fun k ω j ↦ mean (w k ω j)
  let d := fun k ω ↦ observedFactor (Z k) (X k) (X k *ᵥ β k+u k ω+σ • ε k ω) (t k ω)
  haveI (k : ℕ) : Nonempty (Fin (N k)) := ⟨⟨0,hN k⟩⟩
  have hQ k : ∀ z, ‖Q k z‖ ≤ ‖z‖ := GeneralProjection.residual_projection_contracts _
  have hd : Converges P d 1 := radial_factor_converges P N q p hN hNlim Z X hq β σ hσ u ε huspace hlaw t ht
  have hh := RadialKernelLocalisation.conditional_radial_replacement P N hN hNlim
    (fun k ↦ Fin (N k)) S (fun k ↦ mean_projection_symmetric (Z k) (X k))
    (fun k ↦ mean_projection_idempotent (Z k) (X k))
    (combined_rank_small N q p Z X hN hNlim hq) a F
    (fun k ω j ↦ (mean_bounds (hN k) (w k ω j) (hw k ω j)).1)
    (fun k ω j ↦ (mean_bounds (hN k) (w k ω j) (hw k ω j)).2)
    (fun k ω j l ↦ metric_domination (Q k) (hQ k) _ _ (hw k ω j) (hw k ω l) (horder k ω j l))
    (fun k ω j ↦ coefficient_norm_bound (hN k) (Q k) (hQ k) _ (hw k ω j)) d hd
  have he k ω z : (fun j ↦ GaussianLinear.linearProcess (a k ω) (fun i z ↦ z i) j z)=process (Z k) (X k) (w k ω) z := by
    funext j
    exact projected_linear_process (Matrix.fromCols (Z k) (X k)) (w k ω) (fun i z ↦ z i) j z
  simpa only [he,S,meanProjection,sub_sub_cancel,d,radialDraw] using hh

end ProjectedRadialProcess
end ResidualProcesses
