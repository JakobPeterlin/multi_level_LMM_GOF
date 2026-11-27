import ResidualProcesses.PredictionMatrices
import Mathlib.Analysis.Matrix.PosDef

/-! The deterministic low-rank log-determinant bound used at the true
covariance in the ML/REML comparison. The zero-rank case is included. -/

open Matrix Finset Unitary Filter Topology
open scoped BigOperators

namespace ResidualProcesses
namespace LowRankDeterminant

theorem log_tangent (x m : ℝ) (hx : 0 < x) (hm : 0 < m) :
    Real.log x ≤ Real.log m+x/m-1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hm)
  rw [Real.log_div hx.ne' hm.ne'] at h
  linarith

/-- Finite logarithm concavity proved at the actual arithmetic mean. -/
theorem sum_log_le {ι : Type*} (s : Finset ι) (x : ι → ℝ) (m : ℝ)
    (hx : ∀ i ∈ s, 0 < x i) (hm : 0 < m)
    (hsum : ∑ i ∈ s, x i=(s.card : ℝ)*m) :
    ∑ i ∈ s, Real.log (x i) ≤ (s.card : ℝ)*Real.log m := by
  have h := sum_le_sum (fun i hi ↦ log_tangent (x i) m (hx i hi) hm)
  calc
    _ ≤ ∑ i ∈ s, (Real.log m+x i/m-1) := h
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div, hsum]
      simp [hm.ne']

theorem sum_log_one_add_le {ι : Type*} (s : Finset ι) (eig : ι → ℝ)
    (heig : ∀ i ∈ s, 0 ≤ eig i) (t : ℝ) (ht : 0 < t) :
    ∑ i ∈ s, Real.log (1+eig i/t) ≤
      (s.card : ℝ)*Real.log (1+(∑ i ∈ s, eig i)/((s.card : ℝ)*t)) := by
  by_cases he : s=∅
  · simp [he]
  have hq : (0 : ℝ)<s.card := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
  have hn : 0 ≤ ∑ i ∈ s, eig i := sum_nonneg heig
  apply sum_log_le s (fun i ↦ 1+eig i/t) _
  · intro i hi
    have := heig i hi
    positivity
  · positivity
  · rw [Finset.sum_add_distrib, ← Finset.sum_div]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    field_simp

/-- Spectral decomposition of the actual covariance determinant. -/
theorem det_one_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (a : ℝ) :
    (1+a • A).det=∏ i, (1+a*hA.eigenvalues i) := by
  let U := hA.eigenvectorUnitary
  have he : 1+a • A =
      conjStarAlgAut ℝ _ U (diagonal (fun i ↦ 1+a*hA.eigenvalues i)) := by
    rw [show diagonal (fun i ↦ 1+a*hA.eigenvalues i) =
      1+a • diagonal hA.eigenvalues by ext i j; by_cases h : i=j <;> simp [h]]
    rw [map_add, map_one, map_smul]
    congr 2
    simpa using hA.spectral_theorem
  rw [he, conjStarAlgAut_apply, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have hu : (U : Matrix ι ι ℝ).det*(star (U : Matrix ι ι ℝ)).det=1 := by
    rw [← Matrix.det_mul]
    simp
  calc
    _ = ((U : Matrix ι ι ℝ).det*(star (U : Matrix ι ι ℝ)).det)*
      (∏ i, (1+a*hA.eigenvalues i)) := by ring
    _ = _ := by rw [hu, one_mul]

/-- Exact sum over positive eigenvalues; zero eigenvalues contribute zero. -/
theorem logdet_spectral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (t : ℝ) (ht : 0 < t) :
    Real.log (1+t⁻¹ • A).det = ∑ i, Real.log (1+hA.1.eigenvalues i/t) := by
  rw [det_one_add_smul A hA.1, Real.log_prod]
  · apply sum_congr rfl
    intro i _
    congr 2
    ring
  · intro i _
    have hi := hA.eigenvalues_nonneg i
    positivity

/-- Actual matrix rank/trace log-determinant bound, including singular A
and rank zero. No covariance-estimator rate is used. -/
theorem logdet_rank_trace_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (t : ℝ) (ht : 0 < t) :
    0 ≤ Real.log (1+t⁻¹ • A).det ∧
    Real.log (1+t⁻¹ • A).det ≤
      (A.rank : ℝ)*Real.log (1+A.trace/((A.rank : ℝ)*t)) := by
  classical
  rw [logdet_spectral A hA t ht]
  constructor
  · apply sum_nonneg
    intro i _
    apply Real.log_nonneg
    have := div_nonneg (hA.eigenvalues_nonneg i) ht.le
    linarith
  · let s := univ.filter (fun i ↦ hA.1.eigenvalues i ≠ 0)
    have hr : s.card=A.rank := by
      rw [hA.1.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    have hsum : (∑ i ∈ s, hA.1.eigenvalues i)=A.trace := by
      rw [hA.1.trace_eq_sum_eigenvalues]
      apply sum_subset (filter_subset _ _)
      intro i _ hi
      simpa [s] using hi
    have hlog : (∑ i ∈ s, Real.log (1+hA.1.eigenvalues i/t)) =
        ∑ i, Real.log (1+hA.1.eigenvalues i/t) := by
      apply sum_subset (filter_subset _ _)
      intro i _ hi
      have hz : hA.1.eigenvalues i=0 := by simpa [s] using hi
      simp [hz]
    have hb := sum_log_one_add_le s hA.1.eigenvalues
      (fun i _ ↦ hA.eigenvalues_nonneg i) t ht
    rwa [hlog, hsum, hr] at hb

/-- Deterministic o(size) log determinant for varying matrix dimensions,
derived from rank=o(size) and the covariance trace bound. -/
theorem normalized_logdet_tends_to_zero
    (d : ℕ → ℕ) (A : (n : ℕ) → Matrix (Fin (d n)) (Fin (d n)) ℝ)
    (hA : ∀ n, (A n).PosSemidef) (ν : ℕ → ℝ) (hν : ∀ n, 0 < ν n)
    (K t : ℝ) (hK : 0 < K) (ht : 0 < t)
    (htrace : ∀ n, (A n).trace ≤ K*ν n)
    (hrank : Tendsto (fun n ↦ ((A n).rank : ℝ)/ν n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ Real.log (1+t⁻¹ • A n).det/ν n) atTop (𝓝 0) := by
  let r := fun n ↦ ((A n).rank : ℝ)/ν n
  have hr : ∀ n, 0 ≤ r n := fun n ↦ div_nonneg (Nat.cast_nonneg _) (hν n).le
  have hlim := LikelihoodPrediction.rank_log_penalty r hr hrank (K/t) (div_pos hK ht)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
  · intro n
    exact div_nonneg (logdet_rank_trace_bound (A n) (hA n) t ht).1 (hν n).le
  · intro n
    have hb := (logdet_rank_trace_bound (A n) (hA n) t ht).2
    by_cases hzero : (A n).rank=0
    · simpa [r, hzero] using div_le_div_of_nonneg_right hb (hν n).le
    have hq : (0 : ℝ)<(A n).rank := by exact_mod_cast Nat.pos_of_ne_zero hzero
    have htr := (hA n).trace_nonneg
    have hlog : Real.log (1+(A n).trace/(((A n).rank : ℝ)*t)) ≤
        Real.log (1+K*ν n/(((A n).rank : ℝ)*t)) := by
      apply Real.log_le_log
      · positivity
      · exact add_le_add_right (div_le_div_of_nonneg_right (htrace n) (mul_pos hq ht).le) 1
    have hb' := (div_le_div_of_nonneg_right hb (hν n).le).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hq.le) (hν n).le)
    convert hb' using 1
    dsimp only [r]
    have he : K*ν n/(((A n).rank : ℝ)*t)=(K/t)/(((A n).rank : ℝ)/ν n) := by
      field_simp
    rw [he]
    ring

end LowRankDeterminant
end ResidualProcesses
