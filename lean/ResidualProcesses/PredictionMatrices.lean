import ResidualProcesses.ComponentPrediction
import ResidualProcesses.SecondarySufficient
import Mathlib.LinearAlgebra.Trace

/-! Finite matrix and Gaussian-energy steps of Lemma S26. The prediction
is defined from the actual fitted covariance and coefficient vector. These
results do not assume that either vector or covariance estimator is consistent.
The likelihood determinant decomposition and candidate moment bounds are
separate obligations, not consequences of this module.
-/

open Matrix Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

namespace ResidualProcesses
namespace PredictionMatrices

noncomputable def sqNorm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := ∑ i, (x i)^2

theorem sqNorm_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ sqNorm x :=
  sum_nonneg (fun _ _ ↦ sq_nonneg _)

theorem sqNorm_eq_dot {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    sqNorm x = x ⬝ᵥ x := by simp [sqNorm, dotProduct, sq]

theorem sqNorm_sub_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    sqNorm (x-y) ≤ 2*sqNorm x+2*sqNorm y := by
  simp only [sqNorm, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_le_sum (fun i _ ↦ by nlinarith [sq_nonneg (x i+y i)])

theorem sqNorm_smul {ι : Type*} [Fintype ι] (a : ℝ) (x : ι → ℝ) :
    sqNorm (a • x) = a^2*sqNorm x := by
  simp [sqNorm, mul_pow, Finset.mul_sum]

/-- The inverse quadratic form controls the squared correction uniformly
over all positive fitted scales and positive semidefinite fitted components. -/
theorem inverse_correction_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (t : ℝ) (v : ι → ℝ)
    (hC : C.PosDef) (ht : 0 ≤ t) (hA : (C-t • 1).PosSemidef) :
    sqNorm (t • (C⁻¹ *ᵥ v)) ≤ t*(v ⬝ᵥ (C⁻¹ *ᵥ v)) := by
  have hcv : C *ᵥ (C⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit), Matrix.one_mulVec]
  have h := hA.dotProduct_mulVec_nonneg (C⁻¹ *ᵥ v)
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hcv] at h
  rw [dotProduct_comm (C⁻¹ *ᵥ v) v] at h
  rw [sqNorm_smul, sqNorm_eq_dot]
  nlinarith [mul_nonneg ht h]

/-- Definition of the observed-design BLUP prediction, for any coefficient fit. -/
noncomputable def prediction {ι p : Type*} [Fintype ι] [Fintype p] [DecidableEq ι]
    (X : Matrix ι p ℝ) (C : Matrix ι ι ℝ) (t : ℝ) (β : p → ℝ) (y : ι → ℝ) :=
  X *ᵥ β+(C-t • 1) *ᵥ (C⁻¹ *ᵥ (y-X *ᵥ β))

theorem prediction_identity {ι p : Type*} [Fintype ι] [Fintype p] [DecidableEq ι]
    (X : Matrix ι p ℝ) (C : Matrix ι ι ℝ) (t : ℝ) (β : p → ℝ) (y : ι → ℝ)
    (hC : C.PosDef) :
    prediction X C t β y = y-t • (C⁻¹ *ᵥ (y-X *ᵥ β)) := by
  unfold prediction
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit), Matrix.one_mulVec]
  abel

theorem prediction_in_range {ι p : Type*} [Fintype ι] [Fintype p] [DecidableEq ι]
    (X : Matrix ι p ℝ) (C S : Matrix ι ι ℝ) (t : ℝ) (β : p → ℝ) (y : ι → ℝ)
    (hX : S*X=X) (hA : S*(C-t • 1)=C-t • 1) :
    S *ᵥ prediction X C t β y = prediction X C t β y := by
  simp only [prediction, Matrix.mulVec_add, Matrix.mulVec_mulVec, hX,
    ← Matrix.mul_assoc, hA]

/-- Invariance of a symmetric covariance under a symmetric projector also
gives invariance of its inverse. No estimated-eigenspace limit is needed. -/
theorem inverse_commutes {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C S : Matrix ι ι ℝ) (hC : C.PosDef) (hS : S.transpose=S)
    (t : ℝ) (hA : S*(C-t • 1)=C-t • 1) : S*C⁻¹=C⁻¹*S := by
  have hCt : C.transpose=C := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.1.eq
  have hAt : (C-t • 1)*S=C-t • 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, hCt, hS] using congrArg Matrix.transpose hA
  have hcomm : S*C=C*S := by
    have h₁ : S*C-t • S=C-t • 1 := by
      simpa only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one] using hA
    have h₂ : C*S-t • S=C-t • 1 := by
      simpa only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] using hAt
    exact sub_left_inj.mp (h₁.trans h₂.symm)
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit
  calc
    S*C⁻¹ = (C⁻¹*C)*S*C⁻¹ := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
    _ = C⁻¹*(C*S)*C⁻¹ := by rw [Matrix.mul_assoc C⁻¹ C S]
    _ = C⁻¹*(S*C)*C⁻¹ := by rw [hcomm]
    _ = C⁻¹*S := by
      rw [← Matrix.mul_assoc C⁻¹ S C, Matrix.mul_assoc _ C C⁻¹,
        Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

/-- Exact error identity for the actual full prediction. The geometric
hypotheses say that S contains the fixed and fitted structured means. -/
theorem prediction_error_identity {ι p : Type*} [Fintype ι] [Fintype p] [DecidableEq ι]
    (X : Matrix ι p ℝ) (C S : Matrix ι ι ℝ) (t σ : ℝ)
    (β : p → ℝ) (μ ε : ι → ℝ)
    (hC : C.PosDef) (hS : S.transpose=S) (hX : S*X=X)
    (hA : S*(C-t • 1)=C-t • 1) (hμ : S *ᵥ μ=μ) :
    prediction X C t β (μ+σ • ε)-μ =
      σ • (S *ᵥ ε)-t • (C⁻¹ *ᵥ (S *ᵥ (μ+σ • ε-X *ᵥ β))) := by
  have hr := prediction_in_range X C S t β (μ+σ • ε) hX hA
  rw [prediction_identity X C t β (μ+σ • ε) hC] at hr
  rw [prediction_identity X C t β (μ+σ • ε) hC, ← hr]
  rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, hμ,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    inverse_commutes C S hC hS t hA, ← Matrix.mulVec_mulVec]
  abel

/-- The finite prediction inequality used in the probability theorem, now
derived from actual matrices instead of supplied as an unexplained bound. -/
theorem full_prediction_bound {ι p : Type*} [Fintype ι] [Fintype p] [DecidableEq ι]
    (X : Matrix ι p ℝ) (C S : Matrix ι ι ℝ) (t σ : ℝ)
    (β : p → ℝ) (μ ε : ι → ℝ)
    (hC : C.PosDef) (ht : 0 ≤ t) (hPSD : (C-t • 1).PosSemidef)
    (hS : S.transpose=S) (hX : S*X=X)
    (hA : S*(C-t • 1)=C-t • 1) (hμ : S *ᵥ μ=μ) :
    sqNorm (prediction X C t β (μ+σ • ε)-μ) ≤
      2*σ^2*sqNorm (S *ᵥ ε)+
      2*t*((S *ᵥ (μ+σ • ε-X *ᵥ β)) ⬝ᵥ
        (C⁻¹ *ᵥ (S *ᵥ (μ+σ • ε-X *ᵥ β)))) := by
  rw [prediction_error_identity X C S t σ β μ ε hC hS hX hA hμ]
  have h := sqNorm_sub_le (σ • (S *ᵥ ε))
    (t • (C⁻¹ *ᵥ (S *ᵥ (μ+σ • ε-X *ᵥ β))))
  rw [sqNorm_smul σ] at h
  have hb := inverse_correction_bound C t (S *ᵥ (μ+σ • ε-X *ᵥ β)) hC ht hPSD
  nlinarith

/-- Exact Gaussian projection energy; the law here is the canonical
finite-dimensional standard normal law, not an assumed moment bound. -/
theorem gaussian_projection_energy {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.transpose=S) (hIdem : S*S=S) :
    ∫ ε, sqNorm (S *ᵥ ε) ∂(RandomLMMKernels.standardNormalLaw (Fin n)) = S.trace := by
  simpa only [sqNorm, hS, hIdem] using SecondarySufficient.sum_sq_second_moment S

theorem gaussian_projection_energy_integrable {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun ε ↦ sqNorm (S *ᵥ ε))
      (RandomLMMKernels.standardNormalLaw (Fin n)) :=
  integrable_finsetSum _ (fun i _ ↦ SecondarySufficient.coordinate_sq_integrable S i)

/-- The trace of the finite projector is its actual matrix rank. -/
theorem projection_trace_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (hIdem : S*S=S) : S.trace=(S.rank : ℝ) := by
  have hi : IsIdempotentElem S.toLin' := by
    change S.toLin'.comp S.toLin'=S.toLin'
    rw [← Matrix.toLin'_mul, hIdem]
  have h := (LinearMap.IsIdempotentElem.isProj_range S.toLin' hi).trace
  rw [Matrix.trace_toLin'_eq] at h
  rw [Matrix.rank_eq_finrank_range_toLin S (Pi.basisFun ℝ ι) (Pi.basisFun ℝ ι)]
  exact h

theorem gaussian_projection_energy_rank {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : S.transpose=S) (hIdem : S*S=S) :
    ∫ ε, sqNorm (S *ᵥ ε) ∂(RandomLMMKernels.standardNormalLaw (Fin n)) = (S.rank : ℝ) := by
  rw [gaussian_projection_energy S hS hIdem, projection_trace_rank S hIdem]

/-- The actual projected Gaussian error energy is small when rank/size
vanishes. Dimensions may vary with n; the law is transported to the common
sampling space explicitly, rather than pretending all Gaussian vectors have
the same finite dimension. -/
theorem gaussian_projection_small {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (d : ℕ → ℕ) (S : (n : ℕ) → Matrix (Fin (d n)) (Fin (d n)) ℝ)
    (ε : (n : ℕ) → Ω → Fin (d n) → ℝ) (ν : ℕ → ℝ)
    (hν : ∀ n, 0 < ν n) (hS : ∀ n, (S n).transpose=S n)
    (hIdem : ∀ n, S n*S n=S n)
    (hlaw : ∀ n, IdentDistrib (ε n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (d n))))
    (hrank : Tendsto (fun n ↦ ((S n).rank : ℝ)/ν n) atTop (𝓝 0)) :
    StochasticBounds.Small P (fun n ω ↦ sqNorm (S n *ᵥ ε n ω)/ν n) := by
  have hdist : ∀ n, IdentDistrib (fun ω ↦ sqNorm (S n *ᵥ ε n ω))
      (fun z ↦ sqNorm (S n *ᵥ z)) (P n)
      (RandomLMMKernels.standardNormalLaw (Fin (d n))) := by
    intro n
    exact (hlaw n).comp (show Measurable (fun z : Fin (d n) → ℝ ↦ sqNorm (S n *ᵥ z)) from
      by unfold sqNorm; fun_prop)
  have hi : ∀ n, Integrable (fun ω ↦ sqNorm (S n *ᵥ ε n ω)) (P n) :=
    fun n ↦ (hdist n).integrable_iff.mpr (gaussian_projection_energy_integrable (S n))
  have hm : ∀ n, (∫ ω, sqNorm (S n *ᵥ ε n ω) ∂P n)=((S n).rank : ℝ) := by
    intro n
    rw [(hdist n).integral_eq, gaussian_projection_energy_rank (S n) (hS n) (hIdem n)]
  apply LikelihoodPrediction.small_of_integral_abs P _ (fun n ↦ (hi n).div_const (ν n))
  simpa only [abs_of_nonneg (div_nonneg (sqNorm_nonneg _) (hν _).le),
    integral_div, hm] using hrank

/-- Actual normalised matrix predictions are consistent once the scalar
likelihood comparison and residual-energy consistency have been established.
The prediction inequality and projected-noise convergence are derived here.
This is an assembly theorem, not a claim that arbitrary ML/REML fits already
satisfy the remaining likelihood hypotheses. -/
theorem matrix_prediction_consistency {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (d : ℕ → ℕ) (p : ℕ)
    (X : (n : ℕ) → Matrix (Fin (d n)) (Fin p) ℝ)
    (S : (n : ℕ) → Matrix (Fin (d n)) (Fin (d n)) ℝ)
    (C : (n : ℕ) → Ω → Matrix (Fin (d n)) (Fin (d n)) ℝ)
    (β : ℕ → Ω → Fin p → ℝ) (μ ε : (n : ℕ) → Ω → Fin (d n) → ℝ)
    (a t z : ℕ → Ω → ℝ) (ν : ℕ → ℝ) (σ : ℝ) (hσ : 0 < σ)
    (hν : ∀ n, 0 < ν n) (hS : ∀ n, (S n).transpose=S n)
    (hIdem : ∀ n, S n*S n=S n) (hX : ∀ n, S n*X n=X n)
    (hlaw : ∀ n, IdentDistrib (ε n) id (P n) (RandomLMMKernels.standardNormalLaw (Fin (d n))))
    (hrank : Tendsto (fun n ↦ ((S n).rank : ℝ)/ν n) atTop (𝓝 0))
    (ha : LikelihoodPrediction.Converges P a (σ^2)) (hz : StochasticBounds.Small P z)
    (hgeom : ∀ n, ∀ᵐ ω ∂P n,
      (C n ω).PosDef ∧ 0 < t n ω ∧ (C n ω-t n ω • 1).PosSemidef ∧
      S n*(C n ω-t n ω • 1)=C n ω-t n ω • 1 ∧ S n *ᵥ μ n ω=μ n ω)
    (hfinite : ∀ n, ∀ᵐ ω ∂P n,
      0 < a n ω ∧ Real.log (t n ω)+a n ω/t n ω+
        ((S n *ᵥ (μ n ω+σ • ε n ω-X n *ᵥ β n ω)) ⬝ᵥ
          ((C n ω)⁻¹ *ᵥ (S n *ᵥ (μ n ω+σ • ε n ω-X n *ᵥ β n ω))))/ν n ≤
        Real.log (σ^2)+a n ω/(σ^2)+z n ω) :
    LikelihoodPrediction.Converges P t (σ^2) ∧
    StochasticBounds.Small P (fun n ω ↦
      sqNorm (prediction (X n) (C n ω) (t n ω) (β n ω) (μ n ω+σ • ε n ω)-μ n ω)/ν n) := by
  let J := fun n ω ↦
    ((S n *ᵥ (μ n ω+σ • ε n ω-X n *ᵥ β n ω)) ⬝ᵥ
      ((C n ω)⁻¹ *ᵥ (S n *ᵥ (μ n ω+σ • ε n ω-X n *ᵥ β n ω))))/ν n
  have hn := gaussian_projection_small P d S ε ν hν hS hIdem hlaw hrank
  have hf : ∀ n, ∀ᵐ ω ∂P n, 0 < a n ω ∧ 0 < t n ω ∧ 0 ≤ J n ω ∧
      Real.log (t n ω)+a n ω/t n ω+J n ω ≤ Real.log (σ^2)+a n ω/(σ^2)+z n ω := by
    intro n
    filter_upwards [hgeom n, hfinite n] with ω hg hf
    refine ⟨hf.1,hg.2.1,?_,hf.2⟩
    apply div_nonneg _ (hν n).le
    simpa only [star_trivial] using hg.1.inv.posSemidef.dotProduct_mulVec_nonneg
      (S n *ᵥ (μ n ω+σ • ε n ω-X n *ᵥ β n ω))
  have hp : ∀ n, ∀ᵐ ω ∂P n,
      0 ≤ sqNorm (prediction (X n) (C n ω) (t n ω) (β n ω) (μ n ω+σ • ε n ω)-μ n ω)/ν n ∧
      sqNorm (prediction (X n) (C n ω) (t n ω) (β n ω) (μ n ω+σ • ε n ω)-μ n ω)/ν n ≤
        2*σ^2*(sqNorm (S n *ᵥ ε n ω)/ν n)+2*t n ω*J n ω := by
    intro n
    filter_upwards [hgeom n] with ω hg
    refine ⟨div_nonneg (sqNorm_nonneg _) (hν n).le,?_⟩
    have hb := div_le_div_of_nonneg_right
      (full_prediction_bound (X n) (C n ω) (S n) (t n ω) σ (β n ω) (μ n ω) (ε n ω)
        hg.1 hg.2.1.le hg.2.2.1 (hS n) (hX n) hg.2.2.2.1 hg.2.2.2.2) (hν n).le
    convert hb using 1
    dsimp only [J]
    ring
  have h := LikelihoodPrediction.prediction_consistency P a t J z _ _ (σ^2)
    (sq_pos_of_pos hσ) ha hz hn hf hp
  exact ⟨h.1,h.2.2⟩

end PredictionMatrices
end ResidualProcesses
