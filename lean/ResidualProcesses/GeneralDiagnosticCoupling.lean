import ResidualProcesses.GaussianContractionRemainder
import ResidualProcesses.ProjectedRadialStatistic
import ResidualProcesses.ConditionalReferenceTransfer

/-! Statistic-level couplings for fitted diagnostic offsets and actual
secondary matrices. All supremum control comes from sampling or covariance
variance assumptions, never from an assumed statistic approximation. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal MatrixOrder

namespace ResidualProcesses
namespace GeneralDiagnosticCoupling

open FiniteGridStatistics ProjectedStatisticKernel RandomLMMKernels ProjectedLikelihood

/-- A deterministic fitted offset with vanishing grid sup norm gives a
vanishing conditional statistic error, for KS and root CvM alike. -/
theorem offset_replacement {E : Type*} [MeasurableSpace E]
    (P : ℕ → Measure E) [∀ n, IsProbabilityMeasure (P n)]
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (useCvM : Bool)
    (V : (n : ℕ) → E → Fin (N n) → ℝ)
    (B : (n : ℕ) → E → (Fin (N n) → ℝ) → Fin (N n) → ℝ)
    (hv : ∀ r : ℝ, 0 < r → Tendsto (fun n ↦ P n {e | r < ‖V n e‖}) atTop (𝓝 0)) :
    ∀ r γ : ℝ, 0 < r → 0 < γ → Tendsto (fun n ↦ P n {e |
      γ < (standardNormalLaw (Fin (N n))).real {z |
        r < |gridStatistic useCvM (V n e+B n e z)-gridStatistic useCvM (B n e z)|}}) atTop (𝓝 0) := by
  intro r γ hr hγ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hv r hr) (fun _ ↦ bot_le)
  intro n
  apply measure_mono
  intro e he
  by_contra hh
  have hvv : ‖V n e‖ ≤ r := le_of_not_gt hh
  have hempty : {z | r < |gridStatistic useCvM (V n e+B n e z)-gridStatistic useCvM (B n e z)|}=∅ := by
    ext z
    simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false,not_lt]
    have hb := statistic_lipschitz (hN n) useCvM (V n e+B n e z) (B n e z)
    simp only [add_sub_cancel_right] at hb
    exact hb.trans hvv
  simp only [Set.mem_setOf_eq] at he
  rw [hempty,measureReal_empty] at he
  exact (not_lt_of_ge hγ.le) he

/-- Conditional actual-secondary/core statistic replacement follows
from vanishing maximum variance of Sigma-R and the proved contraction. -/
theorem secondary_replacement {E : Type*} [MeasurableSpace E]
    (P : ℕ → Measure E) [∀ n, IsProbabilityMeasure (P n)]
    (N q p : ℕ → ℕ) (hN : ∀ n, 0 < N n) (useCvM : Bool)
    (Z : (n : ℕ) → Matrix (Fin (N n)) (Fin (q n)) ℝ)
    (X : (n : ℕ) → Matrix (Fin (N n)) (Fin (p n)) ℝ)
    (J : (n : ℕ) → E → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (hJR : ∀ n e, J n e*noiseProjection (Z n) (X n)=noiseProjection (Z n) (X n))
    (hJJ : ∀ n e, J n e*(J n e).transpose ≤ 1)
    (w : (n : ℕ) → E → Fin (N n) → Fin (N n) → ℝ)
    (hw : ∀ n e t i, 0 ≤ w n e t i ∧ w n e t i ≤ 1)
    (ho : ∀ n e s t, (∀ i, w n e s i ≤ w n e t i) ∨ (∀ i, w n e t i ≤ w n e s i))
    (hv : ∀ δ : ℝ, 0 < δ → Tendsto (fun n ↦ P n {e | ∃ t,
      δ < (w n e t ⬝ᵥ ((J n e*(J n e).transpose-noiseProjection (Z n) (X n))
        *ᵥ w n e t))/(N n : ℝ)}) atTop (𝓝 0)) :
    ∀ r γ : ℝ, 0 < r → 0 < γ → Tendsto (fun n ↦ P n {e |
      γ < (standardNormalLaw (Fin (N n))).real {z |
        r < |statistic useCvM (w n e) (J n e *ᵥ z)-
          statistic useCvM (w n e) (noiseProjection (Z n) (X n) *ᵥ z)|}}) atTop (𝓝 0) := by
  intro r γ hr hγ
  have hh := GaussianContractionRemainder.secondary_remainder P N q p hN Z X J hJR hJJ w hw ho hv r γ hr hγ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh (fun _ ↦ bot_le)
  intro n
  apply measure_mono
  intro e he
  simp only [Set.mem_setOf_eq] at he ⊢
  apply lt_of_lt_of_le he
  apply measureReal_mono _ (measure_ne_top _ _)
  intro z hz
  by_contra hnot
  have hb l : |(Real.sqrt (N n : ℝ))⁻¹*(w n e l ⬝ᵥ
      ((J n e-noiseProjection (Z n) (X n)) *ᵥ z))| ≤ r := le_of_not_gt (fun h ↦ hnot ⟨l,h⟩)
  have hnorm : ‖(fun l ↦ (Real.sqrt (N n : ℝ))⁻¹*(w n e l ⬝ᵥ (J n e *ᵥ z)))-
      (fun l ↦ (Real.sqrt (N n : ℝ))⁻¹*(w n e l ⬝ᵥ (noiseProjection (Z n) (X n) *ᵥ z)))‖ ≤ r := by
    apply (pi_norm_le_iff_of_nonneg hr.le).mpr
    intro l
    simpa only [Pi.sub_apply,Real.norm_eq_abs,Matrix.sub_mulVec,dotProduct_sub,mul_sub] using hb l
  exact (not_lt_of_ge ((statistic_lipschitz (hN n) useCvM _ _).trans hnorm)) hz

end GeneralDiagnosticCoupling
end ResidualProcesses
