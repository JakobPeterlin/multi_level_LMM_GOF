import ResidualProcesses.GaussianUniformKS
import ResidualProcesses.SmoothMatrices

/-! Actual normalized coefficient geometry for arbitrary bounded, nested
weight vectors and a contraction. This covers indicator ties and smoothing
without assuming continuity of a finite grid. -/

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace ResidualProcesses
namespace MonotoneWeightGeometry

variable {n : ℕ}

noncomputable def coefficient
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (w : Fin n → ℝ) :=
  (Real.sqrt (n : ℝ))⁻¹ • Q (WithLp.toLp 2 w)

noncomputable def mean (w : Fin n → ℝ) : ℝ := (∑ i, w i)/(n : ℝ)

theorem coefficient_sub (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (w z : Fin n → ℝ) : coefficient Q w-coefficient Q z=coefficient Q (w-z) := by
  simp only [coefficient,← smul_sub,← map_sub]
  rfl

theorem coefficient_norm_sq (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (w : Fin n → ℝ) : ‖coefficient Q w‖^2=‖Q (WithLp.toLp 2 w)‖^2/(n : ℝ) := by
  simp only [coefficient,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg n),div_eq_mul_inv,mul_comm]

theorem coefficient_contraction (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖) (w : Fin n → ℝ) :
    ‖coefficient Q w‖^2 ≤ (∑ i, (w i)^2)/(n : ℝ) := by
  rw [coefficient_norm_sq]
  have h := pow_le_pow_left₀ (norm_nonneg _) (hQ (WithLp.toLp 2 w)) 2
  rw [EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 w)] at h
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg n)

theorem mean_bounds (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) :
    0 ≤ mean w ∧ mean w ≤ 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · exact div_nonneg (sum_nonneg (fun i _ ↦ (hw i).1)) hnR.le
  · apply (div_le_one hnR).mpr
    calc
      ∑ i, w i ≤ ∑ _ : Fin n, (1 : ℝ) := sum_le_sum (fun i _ ↦ (hw i).2)
      _ = n := by simp

theorem coefficient_norm_bound (hn : 0 < n)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) :
    ‖coefficient Q w‖ ≤ 1 := by
  have hsum : (∑ i, (w i)^2) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _ : Fin n, (1 : ℝ) := by
        apply sum_le_sum
        intro i hi
        nlinarith [(hw i).1,(hw i).2]
      _ = n := by simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hh := (coefficient_contraction Q hQ w).trans ((div_le_one hnR).mpr hsum)
  nlinarith [norm_nonneg (coefficient Q w)]

theorem ordered_metric_domination
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖) (w z : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (hle : ∀ i, w i ≤ z i) :
    (dist (coefficient Q z) (coefficient Q w))^2 ≤ mean z-mean w := by
  rw [dist_eq_norm,coefficient_sub]
  have hsum : (∑ i, ((z-w) i)^2) ≤ ∑ i, (z i-w i) := by
    apply sum_le_sum
    intro i hi
    change (z i-w i)^2 ≤ z i-w i
    have hb : 0 ≤ z i-w i ∧ z i-w i ≤ 1 := by constructor <;> linarith [(hw i).1,(hz i).2,hle i]
    nlinarith [hb.1,hb.2]
  have hh := (coefficient_contraction Q hQ (z-w)).trans
    (div_le_div_of_nonneg_right hsum (Nat.cast_nonneg n))
  simpa only [mean,sum_sub_distrib,sub_div] using hh

theorem metric_domination
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hQ : ∀ x, ‖Q x‖ ≤ ‖x‖) (w z : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1)
    (horder : (∀ i, w i ≤ z i) ∨ (∀ i, z i ≤ w i)) :
    (dist (coefficient Q w) (coefficient Q z))^2 ≤ |mean w-mean z| := by
  rcases horder with h | h
  · rw [dist_comm,abs_sub_comm]
    exact (ordered_metric_domination Q hQ w z hw hz h).trans (le_abs_self _)
  · exact (ordered_metric_domination Q hQ z w hz hw h).trans (le_abs_self _)

/-- Projection variance is the squared norm of the constructed coefficient. -/
theorem projected_variance {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin n) κ ℝ) (w : Fin n → ℝ) :
    ‖coefficient (GeneralProjection.residualProjection G) w‖^2=
      (w ⬝ᵥ (GeneralProjection.residualMatrix G *ᵥ w))/(n : ℝ) := by
  rw [coefficient_norm_sq,GeneralProjection.projection_norm_sq_matrix]


/-- The actual projected residual statistic is exactly the coefficient
Gaussian process used by the anti-concentration theorem. -/
theorem projected_linear_process {κ T Ω : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin n) κ ℝ) (w : T → Fin n → ℝ) (Z : Fin n → Ω → ℝ) (t : T) (ω : Ω) :
    GaussianLinear.linearProcess (fun t ↦ coefficient (GeneralProjection.residualProjection G) (w t)) Z t ω=
      (Real.sqrt (n : ℝ))⁻¹*(w t ⬝ᵥ (GeneralProjection.residualMatrix G *ᵥ (fun i ↦ Z i ω))) := by
  have he : GeneralProjection.residualProjection G (WithLp.toLp 2 (w t))=
      WithLp.toLp 2 (GeneralProjection.residualMatrix G *ᵥ w t) :=
    (GeneralProjection.residual_matrix_apply G (w t)).symm
  simp only [GaussianLinear.linearProcess,coefficient,he,PiLp.smul_apply,smul_eq_mul,
    WithLp.ofLp_toLp,mul_assoc,← Finset.mul_sum]
  congr 1
  change (GeneralProjection.residualMatrix G *ᵥ w t) ⬝ᵥ (fun i ↦ Z i ω)=
    w t ⬝ᵥ (GeneralProjection.residualMatrix G *ᵥ (fun i ↦ Z i ω))
  symm
  rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,GeneralProjection.residual_matrix_symmetric]

/-- The KS part of the projected-Gaussian anti-concentration lemma, with
its actual residual projection, bounded nested weights and maximum grid
variance. No geometric or distributional conclusion is a premise. -/
theorem uniform_projected_ks (v η : ℝ) (hv : 0 < v) (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ ∀ {Ω T κ : Type*} [MeasurableSpace Ω] [Fintype T] [Nonempty T]
      [Fintype κ] [DecidableEq κ] (n : ℕ), 0 < n →
      ∀ (P : Measure Ω) [IsProbabilityMeasure P] (Z : Fin n → Ω → ℝ),
      (∀ i, Measurable (Z i)) → iIndepFun Z P →
      (∀ i, HasLaw (Z i) (gaussianReal 0 1) P) →
      ∀ (G : Matrix (Fin n) κ ℝ) (w : T → Fin n → ℝ),
      (∀ t i, 0 ≤ w t i ∧ w t i ≤ 1) →
      (∀ s t, (∀ i, w s i ≤ w t i) ∨ (∀ i, w t i ≤ w s i)) →
      (∃ t, v^2 ≤ (w t ⬝ᵥ (GeneralProjection.residualMatrix G *ᵥ w t))/(n : ℝ)) →
      ∀ x : ℝ, P.real {ω | |‖(fun t ↦ (Real.sqrt (n : ℝ))⁻¹*
        (w t ⬝ᵥ (GeneralProjection.residualMatrix G *ᵥ (fun i ↦ Z i ω))))‖-x| ≤ e}<η := by
  obtain ⟨e,he,hbound⟩ := GaussianUniformKS.uniform_ks_anticoncentration v η hv hη
  refine ⟨e,he,?_⟩
  intro Ω T κ _ _ _ _ _ n hn P _ Z hmZ hi hZ G w hw horder hvar x
  let Q := GeneralProjection.residualProjection G
  let a := fun t ↦ coefficient Q (w t)
  have hQ : ∀ y, ‖Q y‖ ≤ ‖y‖ := GeneralProjection.residual_projection_contracts G
  have ha : ∀ t, ‖a t‖ ≤ 1 := fun t ↦ coefficient_norm_bound hn Q hQ (w t) (hw t)
  have hnondeg : ∃ t, v ≤ ‖a t‖ := by
    obtain ⟨t,ht⟩ := hvar
    rw [← projected_variance G (w t)] at ht
    refine ⟨t,?_⟩
    change v ≤ ‖coefficient Q (w t)‖
    nlinarith [norm_nonneg (coefficient Q (w t))]
  have hh := hbound P Z hmZ hi hZ a (fun t ↦ mean (w t))
    (fun t ↦ (mean_bounds hn (w t) (hw t)).1) (fun t ↦ (mean_bounds hn (w t) (hw t)).2)
    (fun s t ↦ metric_domination Q hQ (w s) (w t) (hw s) (hw t) (horder s t)) ha hnondeg x
  simpa only [a,Q,projected_linear_process] using hh


/-- The geometry premises hold for the paper's actual quintic weights at
any positive smoothing scale and any finite grid, including repeated values. -/
theorem quintic_weights {T : Type*} (u : Fin n → ℝ) (t : T → ℝ)
    (lam : ℝ) (hlam : 0 < lam) :
    (∀ j i, 0 ≤ QuinticSmoothing.sigma lam (u i-t j) ∧ QuinticSmoothing.sigma lam (u i-t j) ≤ 1) ∧
    (∀ s j, (∀ i, QuinticSmoothing.sigma lam (u i-t s) ≤ QuinticSmoothing.sigma lam (u i-t j)) ∨
      (∀ i, QuinticSmoothing.sigma lam (u i-t j) ≤ QuinticSmoothing.sigma lam (u i-t s))) := by
  refine ⟨fun j i ↦ QuinticSmoothing.base_bounds _,?_⟩
  intro s j
  rcases le_total (t s) (t j) with h | h
  · exact Or.inl (fun i ↦ QuinticSmoothing.sigma_antitone lam hlam (sub_le_sub_left h _))
  · exact Or.inr (fun i ↦ QuinticSmoothing.sigma_antitone lam hlam (sub_le_sub_left h _))

/-- Closed indicator weights satisfy the same geometry, without discarding
tied ordering values. -/
theorem indicator_weights {T : Type*} (u : Fin n → ℝ) (t : T → ℝ) :
    (∀ j i, 0 ≤ (if u i ≤ t j then (1 : ℝ) else 0) ∧ (if u i ≤ t j then (1 : ℝ) else 0) ≤ 1) ∧
    (∀ s j, (∀ i, (if u i ≤ t s then (1 : ℝ) else 0) ≤ (if u i ≤ t j then (1 : ℝ) else 0)) ∨
      (∀ i, (if u i ≤ t j then (1 : ℝ) else 0) ≤ (if u i ≤ t s then (1 : ℝ) else 0))) := by
  have hmono (s j : T) (h : t s ≤ t j) (i : Fin n) :
      (if u i ≤ t s then (1 : ℝ) else 0) ≤ (if u i ≤ t j then (1 : ℝ) else 0) := by
    by_cases hs : u i ≤ t s
    · simp [hs,hs.trans h]
    · simp only [if_neg hs]
      split_ifs <;> norm_num
  constructor
  · intro j i
    split_ifs <;> norm_num
  · intro s j
    rcases le_total (t s) (t j) with h | h
    · exact Or.inl (hmono s j h)
    · exact Or.inr (hmono j s h)

end MonotoneWeightGeometry
end ResidualProcesses
