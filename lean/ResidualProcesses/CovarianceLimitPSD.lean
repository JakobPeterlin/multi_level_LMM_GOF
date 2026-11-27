import ResidualProcesses.LMMGlobalOracle
import Mathlib.Analysis.Matrix.Order

/-! The oracle theorems list, besides (O2), that every finite covariance
matrix of the limiting kernel is almost surely positive semidefinite.
The paper does not state this separately because it follows from (O2):
a limit in probability of positive semidefinite matrices is positive
semidefinite almost surely. This file proves that implication, so the
extra hypothesis is redundant. -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace ResidualProcesses
namespace CovarianceLimitPSD

open MixedGaussianConstruction LMMFiniteLaws

/-- A limit in probability of almost surely positive semidefinite
matrices is almost surely positive semidefinite. -/
theorem posSemidef_of_tendstoInMeasure {Ω S : Type*} [MeasurableSpace Ω]
    [Fintype S] [DecidableEq S] (P : Measure Ω)
    (C : ℕ → Ω → Matrix S S ℝ) (B : Ω → Matrix S S ℝ)
    (hC : ∀ n, ∀ᵐ ω ∂P, (C n ω).PosSemidef) (h : TendstoInMeasure P C atTop B) :
    ∀ᵐ ω ∂P, (B ω).PosSemidef := by
  obtain ⟨ns,-,hns⟩ := h.exists_seq_tendsto_ae
  have hall : ∀ᵐ ω ∂P, ∀ n, (C n ω).PosSemidef := ae_all_iff.2 hC
  filter_upwards [hns,hall] with ω hω hpos
  exact Matrix.posSemidef_is_closed.mem_of_tendsto hω
    (Eventually.of_forall fun i ↦ hpos (ns i))

/-- **(O2) gives the positive semidefiniteness hypothesis.** If the
empirical weighted covariances converge in probability to the finite
covariance matrices of `K`, then those matrices are almost surely
positive semidefinite. This discharges `hposK` in the oracle,
estimated and secondary theorems from their (O2) hypothesis. -/
theorem limit_kernel_posSemidef {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I]
    (P : Measure Ω) (K : Ω → I → I → ℝ)
    (C : (S : Finset I) → ℕ → Ω → Matrix S S ℝ)
    (hC : ∀ S n, ∀ᵐ ω ∂P, (C S n ω).PosSemidef)
    (hconv : ∀ S : Finset I, TendstoInMeasure P (C S) atTop (fun ω ↦ finiteCovariance (K ω) S)) :
    ∀ S : Finset I, ∀ᵐ ω ∂P, (finiteCovariance (K ω) S).PosSemidef :=
  fun S ↦ posSemidef_of_tendstoInMeasure P (C S) _ (hC S) (hconv S)

/-- The (O2) matrices of the indicator oracles, `A Bᵀ B Aᵀ` with the residual
projection `B`, are positive semidefinite, so (O2) alone gives `hposK`. -/
theorem weighted_limit_kernel_posSemidef {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I]
    {N J : ℕ → ℕ} (P : Measure Ω) (K : Ω → I → I → ℝ)
    (G : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (A : (S : Finset I) → (m : ℕ) → Ω → Matrix S (Fin (N m)) ℝ)
    (hconv : ∀ S : Finset I, TendstoInMeasure P (fun m ω ↦ weightedCovariance (G m ω) (A S m ω))
      atTop (fun ω ↦ finiteCovariance (K ω) S)) :
    ∀ S : Finset I, ∀ᵐ ω ∂P, (finiteCovariance (K ω) S).PosSemidef :=
  limit_kernel_posSemidef P K _
    (fun S n ↦ Eventually.of_forall fun ω ↦ weighted_covariance_posSemidef _ _) hconv

/-- The (O2) matrices of the whitened oracles, `A Aᵀ`, are positive
semidefinite, so (O2) alone gives `hposK` there as well. -/
theorem gram_limit_kernel_posSemidef {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I]
    {N : ℕ → ℕ} (P : Measure Ω) (K : Ω → I → I → ℝ)
    (A : (S : Finset I) → (m : ℕ) → Ω → Matrix S (Fin (N m)) ℝ)
    (hconv : ∀ S : Finset I, TendstoInMeasure P (fun m ω ↦ A S m ω*(A S m ω).transpose)
      atTop (fun ω ↦ finiteCovariance (K ω) S)) :
    ∀ S : Finset I, ∀ᵐ ω ∂P, (finiteCovariance (K ω) S).PosSemidef :=
  limit_kernel_posSemidef P K _
    (fun S n ↦ Eventually.of_forall fun ω ↦ by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose (A S n ω)) hconv

end CovarianceLimitPSD
end ResidualProcesses
