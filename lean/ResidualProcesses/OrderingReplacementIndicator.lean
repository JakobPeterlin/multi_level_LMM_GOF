import ResidualProcesses.Consistency
import ResidualProcesses.SecondarySufficient
import ResidualProcesses.GeneralPenrose

/-! **Ordering replacement for indicator weights, the `F` process and a
linear fixed-effect estimator.** The whitened oracle marks are `ξ ~ N(0,I_n)`,
the fixed-effect estimation error is `d = Λ ξ`, the fitted ordering is
`ŷ = y + X d` and the adjusted marks are `ē = ξ − B_X d`, where the adjustment matrix
satisfies the operator bound `‖B_X v‖₂ ≤ K_B √n ‖v‖₂`. The ordering
remainder `R(t) = n^{-1/2} ∑ᵢ (1{ŷᵢ ≤ t} − 1{yᵢ ≤ t}) ēᵢ` vanishes uniformly
in `t` in probability. The proof splits `ξ = Πξ + Rξ` along the orthogonal
projection `Π` onto the row space of `Λ`: `d` depends only on `Πξ`, the
part `Rξ` is independent of `Πξ` and is handled by the Gaussian chaining
modulus conditionally on `Πξ`, and the remaining terms are controlled by
the band condition on the oracle fitted values. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Finset
open scoped ENNReal NNReal BigOperators

namespace ResidualProcesses
namespace OrderingReplacementIndicator

open GeneralProjection GeneralPenrose GaussianLinear LMMIndicatorOracle RandomLMMKernels
open StochasticBounds BoundedProcesses LMMGlobalOracle

/-! ### Projection algebra -/

section Projection

variable {n : ℕ} {q : Type*} [Fintype q] [DecidableEq q]

/-- The projection onto the orthogonal complement of the row space of `Λ`. -/
noncomputable def kerProjection (Λ : Matrix q (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  residualMatrix Λ.transpose

/-- The projection onto the row space of `Λ`. -/
noncomputable def rowProjection (Λ : Matrix q (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1-kerProjection Λ

theorem ker_projection_symmetric (Λ : Matrix q (Fin n) ℝ) :
    (kerProjection Λ).transpose = kerProjection Λ := residual_matrix_symmetric _

theorem ker_projection_idempotent (Λ : Matrix q (Fin n) ℝ) :
    kerProjection Λ*kerProjection Λ = kerProjection Λ := residual_matrix_idempotent _

theorem row_projection_symmetric (Λ : Matrix q (Fin n) ℝ) :
    (rowProjection Λ).transpose = rowProjection Λ := by
  rw [rowProjection,Matrix.transpose_sub,Matrix.transpose_one,ker_projection_symmetric]

theorem row_projection_idempotent (Λ : Matrix q (Fin n) ℝ) :
    rowProjection Λ*rowProjection Λ = rowProjection Λ := by
  rw [rowProjection,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,
    Matrix.one_mul,ker_projection_idempotent]
  abel

theorem row_mul_ker (Λ : Matrix q (Fin n) ℝ) : rowProjection Λ*kerProjection Λ = 0 := by
  rw [rowProjection,Matrix.sub_mul,Matrix.one_mul,ker_projection_idempotent,sub_self]

/-- `Λ` annihilates the kernel projection: `Λ R = (R Λᵀ)ᵀ = 0`. -/
theorem lambda_mul_ker (Λ : Matrix q (Fin n) ℝ) : Λ*kerProjection Λ = 0 := by
  have h := residual_matrix_annihilates Λ.transpose
  have h' := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero,
    residual_matrix_symmetric] at h'
  exact h'

theorem lambda_mul_row (Λ : Matrix q (Fin n) ℝ) : Λ*rowProjection Λ = Λ := by
  rw [rowProjection,Matrix.mul_sub,Matrix.mul_one,lambda_mul_ker,sub_zero]

theorem lambda_mulVec_row (Λ : Matrix q (Fin n) ℝ) (z : Fin n → ℝ) :
    Λ *ᵥ (rowProjection Λ *ᵥ z) = Λ *ᵥ z := by
  rw [Matrix.mulVec_mulVec,lambda_mul_row]

theorem row_add_ker_mulVec (Λ : Matrix q (Fin n) ℝ) (z : Fin n → ℝ) :
    rowProjection Λ *ᵥ z+kerProjection Λ *ᵥ z = z := by
  rw [rowProjection,Matrix.sub_mulVec,Matrix.one_mulVec]
  abel

theorem row_projection_gram (Λ : Matrix q (Fin n) ℝ) :
    rowProjection Λ*(rowProjection Λ).transpose = rowProjection Λ := by
  rw [row_projection_symmetric,row_projection_idempotent]

/-- A symmetric idempotent matrix has diagonal entries in `[0,1]`. -/
theorem diag_le_one_of_symmetric_idempotent {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (hsym : A.transpose = A) (hidem : A*A = A) (i : ι) : A i i ≤ 1 := by
  have h : A i i = ∑ j, (A i j)^2 := by
    conv_lhs => rw [← hidem]
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    have hji : A j i = A i j := by
      have := congrFun (congrFun hsym i) j
      simpa only [Matrix.transpose_apply] using this
    rw [hji,sq]
  have hge : (A i i)^2 ≤ ∑ j, (A i j)^2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (A i j)) (Finset.mem_univ i)
  rw [← h] at hge
  nlinarith

/-- The trace of the row-space projection is at most the number of fixed effects. -/
theorem row_projection_trace_le (Λ : Matrix q (Fin n) ℝ) :
    (rowProjection Λ).trace ≤ Fintype.card q := by
  have hform : rowProjection Λ = Λ.transpose*pseudoinverse Λ.transpose := by
    rw [rowProjection,kerProjection,residual_pseudoinverse_formula,sub_sub_cancel]
  obtain ⟨-,hJYJ,-,hJY⟩ := penrose_equations Λ.transpose
  rw [hform,Matrix.trace_mul_comm]
  have hidem : (pseudoinverse Λ.transpose*Λ.transpose)*(pseudoinverse Λ.transpose*Λ.transpose) =
      pseudoinverse Λ.transpose*Λ.transpose := by
    rw [← Matrix.mul_assoc,hJYJ]
  set B := pseudoinverse Λ.transpose*Λ.transpose with hB
  have hle (j : q) : B j j ≤ 1 := diag_le_one_of_symmetric_idempotent B hJY hidem j
  calc B.trace = ∑ j, B j j := rfl
    _ ≤ ∑ _j : q, (1:ℝ) := Finset.sum_le_sum (fun j _ ↦ hle j)
    _ = Fintype.card q := by simp

end Projection

/-! ### Indicator increments and the ordering remainder -/

section Deterministic

variable {n : ℕ} {q : Type*} [Fintype q] [DecidableEq q]

/-- The indicator increment `1{ŷᵢ ≤ t} − 1{yᵢ ≤ t}` between the fitted and oracle orderings. -/
noncomputable def increment (y yhat : Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ :=
  threshold (yhat i) t-threshold (y i) t

theorem increment_abs_le_one (y yhat : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    |increment y yhat t i| ≤ 1 := by
  unfold increment threshold
  split_ifs <;> norm_num

/-- An increment is nonzero only if `t` lies between `yᵢ` and `ŷᵢ`, so `|yᵢ − t|` is at
most the fitted displacement `|ŷᵢ − yᵢ|`. -/
theorem increment_band (y w : Fin n → ℝ) (t : ℝ) (i : Fin n)
    (h : increment y (y+w) t i ≠ 0) : |y i-t| ≤ |w i| := by
  unfold increment threshold at h
  simp only [Pi.add_apply] at h
  by_cases h1 : y i+w i ≤ t <;> by_cases h2 : y i ≤ t
  · simp [h1,h2] at h
  · rw [abs_of_pos (by linarith),abs_of_neg (by linarith)]
    linarith
  · rw [abs_of_nonpos (by linarith),abs_of_pos (by linarith)]
    linarith
  · simp [h1,h2] at h

/-- The ordering remainder for marks `r`: the difference of the indicator processes under
the fitted and oracle orderings. -/
noncomputable def fibre (y yhat r : Fin n → ℝ) (t : ℝ) : ℝ :=
  indicatorProcess yhat r t-indicatorProcess y r t

theorem fibre_eq_sum (y yhat r : Fin n → ℝ) (t : ℝ) :
    fibre y yhat r t = (Real.sqrt (n:ℝ))⁻¹*∑ i, increment y yhat t i*r i := by
  unfold fibre indicatorProcess increment
  rw [← mul_sub,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem fibre_add (y yhat r w : Fin n → ℝ) (t : ℝ) :
    fibre y yhat (r+w) t = fibre y yhat r t+fibre y yhat w t := by
  simp only [fibre_eq_sum,Pi.add_apply,mul_add,Finset.sum_add_distrib,mul_add]

/-- Cauchy–Schwarz for a `{−1,0,1}`-valued coefficient vector supported on `S`. -/
theorem scaled_sum_sq_le (δ v : Fin n → ℝ) (S : Finset (Fin n))
    (hδ : ∀ i, |δ i| ≤ 1) (hS : ∀ i, δ i ≠ 0 → i ∈ S) :
    ((Real.sqrt (n:ℝ))⁻¹*∑ i, δ i*v i)^2 ≤ ((S.card:ℝ)/n)*∑ i, (v i)^2 := by
  have hcs := sum_mul_sq_le_sq_mul_sq Finset.univ δ v
  have hsq : (∑ i, (δ i)^2) ≤ S.card := by
    calc (∑ i, (δ i)^2) ≤ ∑ i, (if i ∈ S then (1:ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : i ∈ S
          · simp only [hi,ite_true]
            rw [← sq_abs]
            exact pow_le_one₀ (abs_nonneg _) (hδ i)
          · have h0 : δ i = 0 := by
              by_contra hne
              exact hi (hS i hne)
            simp [h0,hi]
      _ = S.card := by
          rw [Finset.sum_ite_mem,Finset.univ_inter]
          simp
  have hn : ((Real.sqrt (n:ℝ))⁻¹)^2 = ((n:ℝ))⁻¹ := by
    rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [mul_pow,hn,div_eq_inv_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg n))
  calc (∑ i, δ i*v i)^2 ≤ (∑ i, (δ i)^2)*∑ i, (v i)^2 := hcs
    _ ≤ S.card*∑ i, (v i)^2 :=
        mul_le_mul_of_nonneg_right hsq (Finset.sum_nonneg (fun i _ ↦ sq_nonneg _))

omit [DecidableEq q] in
/-- An entrywise bound on a matrix gives an entrywise bound on its action, in terms of the
supremum norm of the vector. -/
theorem mulVec_entry_abs_le {ι : Type*} [Fintype ι] (A : Matrix ι q ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hA : ∀ i j, |A i j| ≤ K) (v : q → ℝ) (i : ι) :
    |(A *ᵥ v) i| ≤ K*Fintype.card q*‖v‖ := by
  have hv (j : q) : |v j| ≤ ‖v‖ := by
    have := norm_le_pi_norm v j
    simpa only [Real.norm_eq_abs] using this
  calc |(A *ᵥ v) i| = |∑ j, A i j*v j| := rfl
    _ ≤ ∑ j, |A i j*v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : q, K*‖v‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hA i j) (hv j) (abs_nonneg _) hK
    _ = K*Fintype.card q*‖v‖ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        ring

omit [DecidableEq q] in
/-- The squared Euclidean length of a vector is at most `card q` times its squared supremum
norm. -/
theorem sum_sq_le_card_mul_norm_sq (v : q → ℝ) :
    (∑ j, (v j)^2) ≤ Fintype.card q*‖v‖^2 := by
  have hterm (j : q) : (v j)^2 ≤ ‖v‖^2 := by
    rw [← sq_abs]
    have := norm_le_pi_norm v j
    simp only [Real.norm_eq_abs] at this
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  calc (∑ j, (v j)^2) ≤ ∑ _j : q, ‖v‖^2 := Finset.sum_le_sum (fun j _ ↦ hterm j)
    _ = Fintype.card q*‖v‖^2 := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem sum_sq_sub_le (v w : Fin n → ℝ) :
    (∑ i, (v i-w i)^2) ≤ 2*∑ i, (v i)^2+2*∑ i, (w i)^2 := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith [sq_nonneg (v i+w i)]

omit [DecidableEq q] in
/-- The scaled supremum norm `√n ‖v‖` of a vector. -/
theorem norm_sqrt_smul (v : q → ℝ) :
    ‖Real.sqrt (n:ℝ) • v‖ = Real.sqrt (n:ℝ)*‖v‖ := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]

end Deterministic

/-! ### The conditional chaining bound for a fixed row-space component -/

section Chaining

variable {n : ℕ} {q : Type*} [Fintype q] [DecidableEq q]

/-- The coefficient vectors of the ordering remainder with marks `R ζ`: the difference of
the projected indicator coefficients of the two orderings. -/
noncomputable def coefficient (y yhat : Fin n → ℝ) (Λ : Matrix q (Fin n) ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  projectedCoefficient yhat (residualProjection Λ.transpose) t-
    projectedCoefficient y (residualProjection Λ.transpose) t

theorem fibre_ker_eq_linear (y yhat : Fin n → ℝ) (Λ : Matrix q (Fin n) ℝ)
    (ζ : Fin n → ℝ) (t : ℝ) :
    fibre y yhat (kerProjection Λ *ᵥ ζ) t =
      linearProcess (coefficient y yhat Λ) (fun i (z : Fin n → ℝ) ↦ z i) t ζ := by
  unfold fibre kerProjection coefficient linearProcess
  rw [projected_indicator_identity,projected_indicator_identity,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [WithLp.ofLp_sub,Pi.sub_apply]
  ring

/-- The average of the two empirical cdfs. -/
noncomputable def meanCdf (y yhat : Fin n → ℝ) (t : ℝ) : ℝ :=
  (indicatorCdf yhat t+indicatorCdf y t)/2

theorem mean_cdf_bounds (y yhat : Fin n → ℝ) (t : ℝ) :
    0 ≤ meanCdf y yhat t ∧ meanCdf y yhat t ≤ 1 := by
  have h1 := indicator_cdf_bounds yhat t
  have h2 := indicator_cdf_bounds y t
  unfold meanCdf
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

/-- For monotone functions the absolute increments add up to the increment of the average. -/
theorem abs_increment_add_of_monotone (F G : ℝ → ℝ) (hF : Monotone F) (hG : Monotone G)
    (s t : ℝ) : |F s-F t|+|G s-G t| = 2*|(F s+G s)/2-(F t+G t)/2| := by
  rcases le_total s t with hst | hts
  · have h1 := hF hst
    have h2 := hG hst
    rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
    ring
  · have h1 := hF hts
    have h2 := hG hts
    rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
    ring

theorem coefficient_domination (y yhat : Fin n → ℝ) (Λ : Matrix q (Fin n) ℝ) (s t : ℝ) :
    (dist (coefficient y yhat Λ s) (coefficient y yhat Λ t))^2 ≤
      4*|meanCdf y yhat s-meanCdf y yhat t| := by
  set Q := residualProjection Λ.transpose with hQ
  have hd1 := projected_indicator_domination yhat Q (residual_projection_idempotent _)
    (residual_projection_symmetric _) s t
  have hd2 := projected_indicator_domination y Q (residual_projection_idempotent _)
    (residual_projection_symmetric _) s t
  have htri := dist_sub_sub_le (projectedCoefficient yhat Q s) (projectedCoefficient y Q s)
    (projectedCoefficient yhat Q t) (projectedCoefficient y Q t)
  have hsum := abs_increment_add_of_monotone (indicatorCdf yhat) (indicatorCdf y)
    (EmpiricalBridge.indicator_cdf_monotone yhat) (EmpiricalBridge.indicator_cdf_monotone y) s t
  unfold coefficient meanCdf
  set d₁ := dist (projectedCoefficient yhat Q s) (projectedCoefficient yhat Q t)
  set d₂ := dist (projectedCoefficient y Q s) (projectedCoefficient y Q t)
  have h0 : 0 ≤ dist (projectedCoefficient yhat Q s-projectedCoefficient y Q s)
    (projectedCoefficient yhat Q t-projectedCoefficient y Q t) := dist_nonneg
  calc (dist (projectedCoefficient yhat Q s-projectedCoefficient y Q s)
        (projectedCoefficient yhat Q t-projectedCoefficient y Q t))^2 ≤ (d₁+d₂)^2 :=
        pow_le_pow_left₀ h0 htri 2
    _ ≤ 2*d₁^2+2*d₂^2 := by nlinarith [sq_nonneg (d₁-d₂)]
    _ ≤ 2*|indicatorCdf yhat s-indicatorCdf yhat t|+2*|indicatorCdf y s-indicatorCdf y t| := by
        linarith
    _ = _ := by rw [← mul_add,hsum]; ring

/-- The halved coefficients satisfy the exact cdf domination required by chaining. -/
theorem half_coefficient_domination (y yhat : Fin n → ℝ) (Λ : Matrix q (Fin n) ℝ) (s t : ℝ) :
    (dist ((1/2:ℝ) • coefficient y yhat Λ s) ((1/2:ℝ) • coefficient y yhat Λ t))^2 ≤
      |meanCdf y yhat s-meanCdf y yhat t| := by
  rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2),
    ← dist_eq_norm,mul_pow]
  have h := coefficient_domination y yhat Λ s t
  nlinarith

/-- The indicator pattern of both orderings determines the coefficient vector. -/
theorem coefficient_pattern (y yhat : Fin n → ℝ) (Λ : Matrix q (Fin n) ℝ) (s t : ℝ)
    (h : ((fun i ↦ decide (yhat i ≤ s)),(fun i ↦ decide (y i ≤ s))) =
      ((fun i ↦ decide (yhat i ≤ t)),(fun i ↦ decide (y i ≤ t)))) :
    coefficient y yhat Λ s = coefficient y yhat Λ t := by
  unfold coefficient
  rw [projected_indicator_pattern yhat _ s t (congrArg Prod.fst h),
    projected_indicator_pattern y _ s t (congrArg Prod.snd h)]

/-- A threshold below every observation of both orderings. -/
noncomputable def anchor (y yhat : Fin n → ℝ) : ℝ :=
  min (patternRepresentative yhat none) (patternRepresentative y none)

theorem indicator_vector_anchor_left (y yhat : Fin n → ℝ) :
    indicatorVector yhat (anchor y yhat) = 0 := by
  ext i
  change threshold (yhat i) (anchor y yhat) = 0
  have hlt : anchor y yhat < yhat i := (min_le_left _ _).trans_lt (empty_representative_lt yhat i)
  simp only [threshold,not_le.mpr hlt,↓reduceIte]

theorem indicator_vector_anchor_right (y yhat : Fin n → ℝ) :
    indicatorVector y (anchor y yhat) = 0 := by
  ext i
  change threshold (y i) (anchor y yhat) = 0
  have hlt : anchor y yhat < y i := (min_le_right _ _).trans_lt (empty_representative_lt y i)
  simp only [threshold,not_le.mpr hlt,↓reduceIte]

theorem coefficient_anchor (y yhat : Fin n → ℝ) (Λ : Matrix q (Fin n) ℝ) :
    coefficient y yhat Λ (anchor y yhat) = 0 := by
  simp only [coefficient,projectedCoefficient,indicator_vector_anchor_left,
    indicator_vector_anchor_right,map_zero,smul_zero,sub_zero]

/-- The coefficient vector is the projected increment vector, scaled by `n^{-1/2}`. -/
theorem coefficient_eq_projected_increment (y yhat : Fin n → ℝ) (Λ : Matrix q (Fin n) ℝ)
    (t : ℝ) :
    coefficient y yhat Λ t = (Real.sqrt (n:ℝ))⁻¹ •
      residualProjection Λ.transpose (WithLp.toLp 2 (fun i ↦ increment y yhat t i)) := by
  unfold coefficient projectedCoefficient
  rw [← smul_sub,← map_sub]
  rfl

/-- The squared length of a coefficient vector is at most the relative size of the band. -/
theorem coefficient_norm_sq_le (y yhat : Fin n → ℝ) (Λ : Matrix q (Fin n) ℝ) (t : ℝ)
    (S : Finset (Fin n)) (hS : ∀ i, increment y yhat t i ≠ 0 → i ∈ S) :
    ‖coefficient y yhat Λ t‖^2 ≤ (S.card:ℝ)/n := by
  rw [coefficient_eq_projected_increment,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),mul_pow,inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg n),div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg n))
  have hc := residual_projection_contracts Λ.transpose
    (WithLp.toLp 2 (fun i ↦ increment y yhat t i))
  have hsq : ‖(WithLp.toLp 2 (fun i ↦ increment y yhat t i) : EuclideanSpace ℝ (Fin n))‖^2 ≤
      S.card := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ i, (increment y yhat t i)^2) ≤ S.card
    calc (∑ i, (increment y yhat t i)^2) ≤ ∑ i, (if i ∈ S then (1:ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hi : i ∈ S
          · simp only [hi,ite_true]
            rw [← sq_abs]
            exact pow_le_one₀ (abs_nonneg _) (increment_abs_le_one y yhat t i)
          · have h0 : increment y yhat t i = 0 := by
              by_contra hne
              exact hi (hS i hne)
            simp [h0,hi]
      _ = S.card := by
          rw [Finset.sum_ite_mem,Finset.univ_inter]
          simp
  calc ‖residualProjection Λ.transpose (WithLp.toLp 2 (fun i ↦ increment y yhat t i))‖^2 ≤
        ‖(WithLp.toLp 2 (fun i ↦ increment y yhat t i) : EuclideanSpace ℝ (Fin n))‖^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hc 2
    _ ≤ S.card := hsq

/-- **The conditional supremum tail of the ordering remainder** for a fixed row-space
component: if every band has relative size at most `4·4^{-K}`, the remainder with marks
`R ζ`, `ζ ~ N(0, I_n)`, exceeds `2(96K+160)/2^K` somewhere with probability at most
`60/2^K`. -/
theorem fibre_tail_fixed (y yhat : Fin n → ℝ) (Λ : Matrix q (Fin n) ℝ) (ε' : ℝ) (K : ℕ)
    (hε' : ε' ≤ 4/(4:ℝ)^K)
    (S : ℝ → Finset (Fin n)) (hS : ∀ t i, increment y yhat t i ≠ 0 → i ∈ S t)
    (hcard : ∀ t, ((S t).card:ℝ)/n ≤ ε') :
    standardNormalLaw (Fin n) {ζ | ∃ t : ℝ, 2*((96*(K:ℝ)+160)/(2:ℝ)^K) <
      |fibre y yhat (kerProjection Λ *ᵥ ζ) t|} ≤ ENNReal.ofReal (60/(2:ℝ)^K) := by
  set a := coefficient y yhat Λ with ha
  let b (t : ℝ) : EuclideanSpace ℝ (Fin n) := (1/2:ℝ) • a t
  have hmod := linear_process_modulus (P := standardNormalLaw (Fin n))
    (fun i (z : Fin n → ℝ) ↦ z i) (standard_normal_independent (Fin n))
    standard_normal_coordinate_law b
    (fun t ↦ ((fun i ↦ decide (yhat i ≤ t)),(fun i ↦ decide (y i ≤ t))))
    (fun s t h ↦ by simp only [b,ha,coefficient_pattern y yhat Λ s t h])
    (meanCdf y yhat) (fun t ↦ (mean_cdf_bounds y yhat t).1)
    (fun t ↦ (mean_cdf_bounds y yhat t).2) (half_coefficient_domination y yhat Λ) K
  rw [GaussianChaining.modulus_budget_eq,GaussianChaining.modulus_failure_eq] at hmod
  apply (measure_mono ?_).trans hmod
  rintro ζ ⟨t,ht⟩
  set t₀ := anchor y yhat with ht₀
  have ha0 : a t₀ = 0 := coefficient_anchor y yhat Λ
  refine ⟨t,t₀,?_,?_⟩
  · -- the rescaled coefficient lies within the dyadic radius of the anchor
    have hsq : (dist (b t) (b t₀))^2 ≤ (GaussianChaining.dyadicRadius K)^2 := by
      rw [GaussianChaining.dyadic_radius_sq]
      simp only [b,ha0,smul_zero,dist_zero_right,norm_smul,Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0:ℝ) < 1/2),mul_pow]
      have hn := coefficient_norm_sq_le y yhat Λ t (S t) (hS t)
      have h4 : (0:ℝ) < 4^K := by positivity
      calc (1/2:ℝ)^2*‖a t‖^2 ≤ (1/2:ℝ)^2*ε' :=
            mul_le_mul_of_nonneg_left (hn.trans (hcard t)) (by positivity)
        _ ≤ (1/2:ℝ)^2*(4/(4:ℝ)^K) := mul_le_mul_of_nonneg_left hε' (by positivity)
        _ = 1/(4:ℝ)^K := by field_simp; norm_num
    have := abs_le_of_sq_le_sq hsq (GaussianChaining.dyadic_radius_pos K).le
    rwa [abs_of_nonneg dist_nonneg] at this
  · -- the anchored increment is the rescaled remainder itself
    have hb (s : ℝ) : linearProcess b (fun i (z : Fin n → ℝ) ↦ z i) s ζ =
        (1/2:ℝ)*linearProcess a (fun i (z : Fin n → ℝ) ↦ z i) s ζ :=
      AnchoredSupremum.linear_process_smul a _ (1/2:ℝ) s ζ
    have h0 : linearProcess a (fun i (z : Fin n → ℝ) ↦ z i) t₀ ζ = 0 := by
      simp [linearProcess,ha0]
    rw [hb,hb,h0,mul_zero,sub_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    rw [ha,← fibre_ker_eq_linear]
    linarith

end Chaining

/-! ### Measurability of the supremum event in both components -/

section Measurability

variable {n : ℕ} {q : Type*} [Fintype q] [DecidableEq q]

/-- The fitted ordering determined by the row-space component `p` of the marks. -/
noncomputable def fitted (y : Fin n → ℝ) (X : Matrix (Fin n) q ℝ) (Λ : Matrix q (Fin n) ℝ)
    (p : Fin n → ℝ) : Fin n → ℝ :=
  y+X *ᵥ (Λ *ᵥ p)

omit [DecidableEq q] in
theorem mulVec_measurable {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    Measurable (fun z : κ → ℝ ↦ A *ᵥ z) :=
  MatrixMeasurability.measurable_mulVec (fun _ ↦ A) id measurable_const measurable_id

omit [DecidableEq q] in
theorem fitted_measurable (y : Fin n → ℝ) (X : Matrix (Fin n) q ℝ) (Λ : Matrix q (Fin n) ℝ) :
    Measurable (fitted y X Λ) :=
  measurable_const.add ((mulVec_measurable X).comp (mulVec_measurable Λ))

/-- The ordering remainder is right-continuous in the threshold. -/
theorem fibre_right_continuous (y yhat r : Fin n → ℝ) (t : ℝ) :
    ContinuousWithinAt (fun s ↦ fibre y yhat r s) (Set.Ici t) t := by
  simp_rw [fibre_eq_sum]
  apply ContinuousWithinAt.mul continuousWithinAt_const
  change Tendsto (fun s ↦ ∑ i, increment y yhat s i*r i) (𝓝[Set.Ici t] t)
    (𝓝 (∑ i, increment y yhat t i*r i))
  apply tendsto_finsetSum
  intro i _
  apply Tendsto.mul_const
  exact (SecondarySufficient.threshold_right_continuous (yhat i) t).sub
    (SecondarySufficient.threshold_right_continuous (y i) t)

/-- A right-continuous function exceeding a level somewhere exceeds it at a rational. -/
theorem exists_rat_witness (f : ℝ → ℝ) (hf : ∀ t, ContinuousWithinAt f (Set.Ici t) t)
    (B t : ℝ) (ht : B < |f t|) : ∃ q : ℚ, B < |f q| := by
  have hopen : IsOpen {x : ℝ | B < |x|} := isOpen_lt continuous_const continuous_abs
  have hev : ∀ᶠ s in 𝓝[Set.Ici t] t, B < |f s| := (hf t).eventually (hopen.mem_nhds ht)
  obtain ⟨u,hu,hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
  obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn (Set.mem_Ioi.mp hu)
  exact ⟨q,hsub ⟨hq1.le,hq2⟩⟩

omit [DecidableEq q] in
/-- The supremum event of the ordering remainder is jointly measurable in the two
components of the marks. -/
theorem fibre_event_measurable (y : Fin n → ℝ) (X : Matrix (Fin n) q ℝ)
    (Λ : Matrix q (Fin n) ℝ) (B : ℝ) :
    MeasurableSet {pr : (Fin n → ℝ) × (Fin n → ℝ) |
      ∃ t : ℝ, B < |fibre y (fitted y X Λ pr.1) pr.2 t|} := by
  have heq : {pr : (Fin n → ℝ) × (Fin n → ℝ) | ∃ t : ℝ, B < |fibre y (fitted y X Λ pr.1) pr.2 t|} =
      ⋃ q : ℚ, {pr : (Fin n → ℝ) × (Fin n → ℝ) | B < |fibre y (fitted y X Λ pr.1) pr.2 q|} := by
    ext pr
    simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨t,ht⟩
      exact exists_rat_witness _ (fibre_right_continuous _ _ _) B t ht
    · rintro ⟨q,hq⟩
      exact ⟨q,hq⟩
  rw [heq]
  refine MeasurableSet.iUnion (fun q ↦ measurableSet_lt measurable_const ?_)
  apply continuous_abs.measurable.comp
  simp_rw [fibre_eq_sum]
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i _
  apply Measurable.mul
  · unfold increment
    apply Measurable.sub _ measurable_const
    exact ConditionalIndicators.random_threshold_measurable
      (fun pr : (Fin n → ℝ) × (Fin n → ℝ) ↦ fitted y X Λ pr.1 i) (fun _ ↦ (q:ℝ))
      (((measurable_pi_apply i).comp (fitted_measurable y X Λ)).comp measurable_fst) measurable_const
  · exact (measurable_pi_apply i).comp measurable_snd

end Measurability

/-! ### Independence of the two components and integration of the conditional bound -/

section Integration

variable {n : ℕ} {q : Type*} [Fintype q] [DecidableEq q]

theorem standard_normal_hasGaussianLaw :
    HasGaussianLaw (fun z : Fin n → ℝ ↦ z) (standardNormalLaw (Fin n)) :=
  iIndepFun.hasGaussianLaw (fun i ↦ (standard_normal_coordinate_law i).hasGaussianLaw)
    (standard_normal_independent (Fin n))

theorem standard_normal_covariance :
    GaussianMatrixTransforms.covarianceMatrix (fun z : Fin n → ℝ ↦ z) (standardNormalLaw (Fin n)) =
      1 := by
  ext i j
  have h := GaussianMatrixLaws.matrix_covariance (1 : Matrix (Fin n) (Fin n) ℝ)
    (fun i (z : Fin n → ℝ) ↦ z i) (standard_normal_independent (Fin n))
    standard_normal_coordinate_law i j
  simp only [Matrix.one_mulVec,Matrix.transpose_one,Matrix.mul_one] at h
  exact h

/-- The row-space and kernel components of a standard normal vector are independent. -/
theorem row_ker_independent (Λ : Matrix q (Fin n) ℝ) :
    IndepFun (fun z ↦ rowProjection Λ *ᵥ z) (fun z ↦ kerProjection Λ *ᵥ z)
      (standardNormalLaw (Fin n)) :=
  GaussianMatrixTransforms.matrix_transforms_independent (fun z : Fin n → ℝ ↦ z)
    standard_normal_hasGaussianLaw (rowProjection Λ) (kerProjection Λ)
    (by rw [standard_normal_covariance,Matrix.mul_one,ker_projection_symmetric,row_mul_ker])

theorem row_ker_joint_law (Λ : Matrix q (Fin n) ℝ) :
    (standardNormalLaw (Fin n)).map (fun z ↦ (rowProjection Λ *ᵥ z,kerProjection Λ *ᵥ z)) =
      ((standardNormalLaw (Fin n)).map (fun z ↦ rowProjection Λ *ᵥ z)).prod
        ((standardNormalLaw (Fin n)).map (fun z ↦ kerProjection Λ *ᵥ z)) :=
  (row_ker_independent Λ).map_prod_eq_prod_map_map (mulVec_measurable _).aemeasurable
    (mulVec_measurable _).aemeasurable

/-- **Integrating the conditional bound.** If the conditional supremum tail is at most `c`
for every row-space component in a measurable good set, the unconditional tail is at most
`c` plus the probability of a bad row-space component. -/
theorem fibre_tail_integrated (y : Fin n → ℝ) (X : Matrix (Fin n) q ℝ)
    (Λ : Matrix q (Fin n) ℝ) (Good : Set (Fin n → ℝ)) (hGood : MeasurableSet Good)
    (B : ℝ) (c : ℝ≥0∞)
    (hfib : ∀ p ∈ Good, standardNormalLaw (Fin n)
      {ζ | ∃ t : ℝ, B < |fibre y (fitted y X Λ p) (kerProjection Λ *ᵥ ζ) t|} ≤ c) :
    standardNormalLaw (Fin n) {z | ∃ t : ℝ,
      B < |fibre y (fitted y X Λ (rowProjection Λ *ᵥ z)) (kerProjection Λ *ᵥ z) t|} ≤
      standardNormalLaw (Fin n) {z | rowProjection Λ *ᵥ z ∉ Good}+c := by
  set ν := standardNormalLaw (Fin n) with hν
  set E := {pr : (Fin n → ℝ) × (Fin n → ℝ) | ∃ t : ℝ, B < |fibre y (fitted y X Λ pr.1) pr.2 t|}
    with hE
  have hEm : MeasurableSet E := fibre_event_measurable y X Λ B
  have hrow : Measurable (fun z : Fin n → ℝ ↦ rowProjection Λ *ᵥ z) := mulVec_measurable _
  have hker : Measurable (fun z : Fin n → ℝ ↦ kerProjection Λ *ᵥ z) := mulVec_measurable _
  have hpair : Measurable (fun z : Fin n → ℝ ↦ (rowProjection Λ *ᵥ z,kerProjection Λ *ᵥ z)) :=
    hrow.prodMk hker
  have h1 : ν {z | ∃ t : ℝ,
      B < |fibre y (fitted y X Λ (rowProjection Λ *ᵥ z)) (kerProjection Λ *ᵥ z) t|} =
      (ν.map (fun z ↦ (rowProjection Λ *ᵥ z,kerProjection Λ *ᵥ z))) E := by
    rw [Measure.map_apply hpair hEm]
    rfl
  rw [h1,row_ker_joint_law,Measure.prod_apply hEm]
  have hfibre (p : Fin n → ℝ) : (ν.map (fun z ↦ kerProjection Λ *ᵥ z)) (Prod.mk p ⁻¹' E) ≤
      Goodᶜ.indicator (fun _ ↦ (1:ℝ≥0∞)) p+c := by
    rw [Measure.map_apply hker (measurable_prodMk_left hEm)]
    by_cases hp : p ∈ Good
    · have hle := hfib p hp
      have hind : Goodᶜ.indicator (fun _ ↦ (1:ℝ≥0∞)) p = 0 := by
        simp [hp]
      rw [hind,zero_add]
      exact hle
    · have hind : Goodᶜ.indicator (fun _ ↦ (1:ℝ≥0∞)) p = 1 := by
        simp [hp]
      rw [hind]
      exact prob_le_one.trans le_self_add
  calc ∫⁻ p, (ν.map (fun z ↦ kerProjection Λ *ᵥ z)) (Prod.mk p ⁻¹' E)
        ∂(ν.map (fun z ↦ rowProjection Λ *ᵥ z)) ≤
        ∫⁻ p, (Goodᶜ.indicator (fun _ ↦ (1:ℝ≥0∞)) p+c)
          ∂(ν.map (fun z ↦ rowProjection Λ *ᵥ z)) := lintegral_mono hfibre
    _ = (ν.map (fun z ↦ rowProjection Λ *ᵥ z)) Goodᶜ+c := by
        rw [lintegral_add_right _ measurable_const,lintegral_indicator_const hGood.compl,one_mul,
          lintegral_const,measure_univ,mul_one]
    _ = ν {z | rowProjection Λ *ᵥ z ∉ Good}+c := by
        rw [Measure.map_apply hrow hGood.compl]
        rfl

end Integration

/-! ### The Chebyshev bound for the row-space component -/

section Markov

variable {n : ℕ} {q : Type*} [Fintype q] [DecidableEq q]

/-- `E‖Πξ‖² = tr Π ≤ card q`, hence `P{‖Πξ‖² > M²} ≤ card q/M²`. -/
theorem row_projection_norm_tail (Λ : Matrix q (Fin n) ℝ) (M : ℝ) (hM : 0 < M) :
    standardNormalLaw (Fin n) {z | M^2 < ∑ i, ((rowProjection Λ *ᵥ z) i)^2} ≤
      ENNReal.ofReal (Fintype.card q/M^2) := by
  set ν := standardNormalLaw (Fin n) with hν
  let f : (Fin n → ℝ) → ℝ := fun z ↦ ∑ i, ((rowProjection Λ *ᵥ z) i)^2
  have hf_nonneg : 0 ≤ᵐ[ν] f := Eventually.of_forall (fun z ↦ by
    simp only [f,Pi.zero_apply]
    positivity)
  have hf_int : Integrable f ν :=
    integrable_finsetSum _ (fun j _ ↦ SecondarySufficient.coordinate_sq_integrable (rowProjection Λ) j)
  have hf_val : ∫ z, f z ∂ν ≤ Fintype.card q := by
    simp only [f]
    rw [SecondarySufficient.sum_sq_second_moment,row_projection_gram]
    exact row_projection_trace_le Λ
  have hcheb := mul_meas_ge_le_integral_of_nonneg hf_nonneg hf_int (M^2)
  calc ν {z | M^2 < f z} ≤ ν {z | M^2 ≤ f z} :=
        measure_mono (fun z hz ↦ show M^2 ≤ f z from le_of_lt hz)
    _ = ENNReal.ofReal (ν.real {z | M^2 ≤ f z}) := by
        rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (Fintype.card q/M^2) := by
        apply ENNReal.ofReal_le_ofReal
        rw [le_div_iff₀ (by positivity)]
        linarith [hcheb,hf_val]

end Markov

/-! ### The main theorem -/

section Main

/-- Convergence to zero in `ℝ≥0∞` from eventual real tolerances. -/
theorem tendsto_zero_of_eventually_le (f : ℕ → ℝ≥0∞)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop, f m ≤ ENNReal.ofReal η) :
    Tendsto f atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro γ hγ
  by_cases ht : γ = ∞
  · simp [ht]
  · have hr := ENNReal.toReal_pos hγ.ne' ht
    filter_upwards [h γ.toReal hr] with m hm
    simpa only [ENNReal.ofReal_toReal ht] using hm

/-- **The fixed-sample tail bound** on the canonical space. The supremum of the ordering
remainder exceeds `ε` only on the union of the chaining failure event, the event that the
scaled estimation error `√n‖d‖` exceeds `M` (which also bounds the probability of a bad
row-space component), and the event that `‖Πξ‖² > M₂²`. The adjustment matrix enters only
through the operator bound `‖B_X v‖₂² ≤ K_B² n ‖v‖₂²`. -/
theorem tail_bound_fixed {n : ℕ} {q : Type*} [Fintype q] [DecidableEq q]
    (y : Fin n → ℝ) (X : Matrix (Fin n) q ℝ) (Λ : Matrix q (Fin n) ℝ) (BX : Matrix (Fin n) q ℝ)
    (KX KB : ℝ) (hKX : 0 ≤ KX) (hX : ∀ i j, |X i j| ≤ KX)
    (hBX : ∀ v : q → ℝ, (∑ i, ((BX *ᵥ v) i)^2) ≤ KB^2*(n:ℝ)*∑ j, (v j)^2)
    (ε M M₂ ε' : ℝ) (K : ℕ) (hε : 0 < ε)
    (hK : 2*((96*(K:ℝ)+160)/(2:ℝ)^K) ≤ ε/3)
    (hε'K : ε' ≤ 4/(4:ℝ)^K)
    (hε'C : ε'*(2*(M₂^2+KB^2*Fintype.card q*M^2)) ≤ (ε/3)^2)
    (hband : ∀ s : ℝ, ((Finset.univ.filter (fun i ↦
      |y i-s| ≤ (KX*Fintype.card q*M+1)/Real.sqrt (n:ℝ))).card:ℝ)/n ≤ ε') :
    standardNormalLaw (Fin n) {z | ∃ s : ℝ, ε <
      |fibre y (fitted y X Λ z) (z-BX *ᵥ (Λ *ᵥ z)) s|} ≤
      2*standardNormalLaw (Fin n) {z | M < ‖Real.sqrt (n:ℝ) • (Λ *ᵥ z)‖}+
      standardNormalLaw (Fin n) {z | M₂^2 < ∑ i, ((rowProjection Λ *ᵥ z) i)^2}+
      ENNReal.ofReal (60/(2:ℝ)^K) := by
  set ν := standardNormalLaw (Fin n) with hν
  set c : ℝ := KX*Fintype.card q*M+1 with hc
  set Pr := rowProjection Λ with hPr
  set Kr := kerProjection Λ with hKr
  set S : ℝ → Finset (Fin n) := fun s ↦ Finset.univ.filter (fun i ↦ |y i-s| ≤ c/Real.sqrt (n:ℝ))
    with hSdef
  let Good : Set (Fin n → ℝ) := {p | Real.sqrt (n:ℝ)*‖X *ᵥ (Λ *ᵥ p)‖ ≤ c}
  have hGood : MeasurableSet Good :=
    measurableSet_le (measurable_const.mul (continuous_norm.measurable.comp
      ((mulVec_measurable X).comp (mulVec_measurable Λ)))) measurable_const
  have hXnorm (v : q → ℝ) : ‖X *ᵥ v‖ ≤ KX*Fintype.card q*‖v‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    simpa only [Real.norm_eq_abs] using mulVec_entry_abs_le X KX hKX hX v i
  -- the band support of the increments for a good row-space component
  have hsupport (p : Fin n → ℝ) (hp : Real.sqrt (n:ℝ)*‖X *ᵥ (Λ *ᵥ p)‖ ≤ c) (t : ℝ) (i : Fin n)
      (hi : increment y (fitted y X Λ p) t i ≠ 0) : i ∈ S t := by
    rw [hSdef,Finset.mem_filter]
    refine ⟨Finset.mem_univ _,?_⟩
    have hb := increment_band y (X *ᵥ (Λ *ᵥ p)) t i hi
    have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr i.pos
    have hsq : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hn
    calc |y i-t| ≤ |(X *ᵥ (Λ *ᵥ p)) i| := hb
      _ ≤ ‖X *ᵥ (Λ *ᵥ p)‖ := by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm (X *ᵥ (Λ *ᵥ p)) i
      _ ≤ c/Real.sqrt (n:ℝ) := by
          rw [le_div_iff₀ hsq,mul_comm]
          exact hp
  -- the conditional chaining bound on the good set
  have hfib : ∀ p ∈ Good, ν {ζ | ∃ t : ℝ, 2*((96*(K:ℝ)+160)/(2:ℝ)^K) <
      |fibre y (fitted y X Λ p) (Kr *ᵥ ζ) t|} ≤ ENNReal.ofReal (60/(2:ℝ)^K) := by
    intro p hp
    exact fibre_tail_fixed y (fitted y X Λ p) Λ ε' K hε'K S (hsupport p hp) hband
  have hT1 := fibre_tail_integrated y X Λ Good hGood _ _ hfib
  -- a bad row-space component forces a large scaled estimation error
  have hbad : {z | Pr *ᵥ z ∉ Good} ⊆ {z | M < ‖Real.sqrt (n:ℝ) • (Λ *ᵥ z)‖} := by
    intro z hz
    have hz' : c < Real.sqrt (n:ℝ)*‖X *ᵥ (Λ *ᵥ (Pr *ᵥ z))‖ := not_le.mp hz
    rw [hPr,lambda_mulVec_row] at hz'
    show M < ‖Real.sqrt (n:ℝ) • (Λ *ᵥ z)‖
    rw [norm_sqrt_smul]
    by_contra hcon
    push Not at hcon
    have h1 : Real.sqrt (n:ℝ)*‖X *ᵥ (Λ *ᵥ z)‖ ≤
        Real.sqrt (n:ℝ)*(KX*Fintype.card q*‖Λ *ᵥ z‖) :=
      mul_le_mul_of_nonneg_left (hXnorm _) (Real.sqrt_nonneg _)
    have h2 : KX*Fintype.card q*(Real.sqrt (n:ℝ)*‖Λ *ᵥ z‖) ≤ KX*Fintype.card q*M :=
      mul_le_mul_of_nonneg_left hcon (by positivity)
    have h3 : Real.sqrt (n:ℝ)*(KX*Fintype.card q*‖Λ *ᵥ z‖) =
        KX*Fintype.card q*(Real.sqrt (n:ℝ)*‖Λ *ᵥ z‖) := by ring
    linarith
  -- the supremum event lies in the union of the three exceptional events
  have hsub : {z | ∃ s : ℝ, ε < |fibre y (fitted y X Λ z) (z-BX *ᵥ (Λ *ᵥ z)) s|} ⊆
      {z | ∃ t : ℝ, 2*((96*(K:ℝ)+160)/(2:ℝ)^K) <
        |fibre y (fitted y X Λ (Pr *ᵥ z)) (Kr *ᵥ z) t|} ∪
      {z | M < ‖Real.sqrt (n:ℝ) • (Λ *ᵥ z)‖} ∪
      {z | M₂^2 < ∑ i, ((Pr *ᵥ z) i)^2} := by
    intro z hz
    by_contra hcon
    simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_exists,not_lt] at hcon
    obtain ⟨⟨h1,h2⟩,h3⟩ := hcon
    obtain ⟨s,hs⟩ := hz
    have h2' : Real.sqrt (n:ℝ)*‖Λ *ᵥ z‖ ≤ M := by rwa [norm_sqrt_smul] at h2
    have hfit : fitted y X Λ (Pr *ᵥ z) = fitted y X Λ z := by
      unfold fitted
      rw [hPr,lambda_mulVec_row]
    have hdec : z-BX *ᵥ (Λ *ᵥ z) = Kr *ᵥ z+(Pr *ᵥ z-BX *ᵥ (Λ *ᵥ z)) := by
      have h := row_add_ker_mulVec Λ z
      rw [← hPr,← hKr] at h
      calc z-BX *ᵥ (Λ *ᵥ z) = (Pr *ᵥ z+Kr *ᵥ z)-BX *ᵥ (Λ *ᵥ z) := by rw [h]
        _ = _ := by abel
    have hsplit : fibre y (fitted y X Λ z) (z-BX *ᵥ (Λ *ᵥ z)) s =
        fibre y (fitted y X Λ (Pr *ᵥ z)) (Kr *ᵥ z) s+
        fibre y (fitted y X Λ z) (Pr *ᵥ z-BX *ᵥ (Λ *ᵥ z)) s := by
      rw [hdec,fibre_add,hfit]
    -- the row-space and adjustment term is small by Cauchy–Schwarz and the band condition
    have hT2 : |fibre y (fitted y X Λ z) (Pr *ᵥ z-BX *ᵥ (Λ *ᵥ z)) s| ≤ ε/3 := by
      rw [fibre_eq_sum]
      apply abs_le_of_sq_le_sq _ (by positivity)
      have hgood : Real.sqrt (n:ℝ)*‖X *ᵥ (Λ *ᵥ z)‖ ≤ c := by
        have h1' : Real.sqrt (n:ℝ)*‖X *ᵥ (Λ *ᵥ z)‖ ≤
            Real.sqrt (n:ℝ)*(KX*Fintype.card q*‖Λ *ᵥ z‖) :=
          mul_le_mul_of_nonneg_left (hXnorm _) (Real.sqrt_nonneg _)
        have h2'' : KX*Fintype.card q*(Real.sqrt (n:ℝ)*‖Λ *ᵥ z‖) ≤ KX*Fintype.card q*M :=
          mul_le_mul_of_nonneg_left h2' (by positivity)
        have h3' : Real.sqrt (n:ℝ)*(KX*Fintype.card q*‖Λ *ᵥ z‖) =
            KX*Fintype.card q*(Real.sqrt (n:ℝ)*‖Λ *ᵥ z‖) := by ring
        linarith
      have hcs := scaled_sum_sq_le (increment y (fitted y X Λ z) s) (Pr *ᵥ z-BX *ᵥ (Λ *ᵥ z))
        (S s) (increment_abs_le_one _ _ _) (hsupport z hgood s)
      have hv : (∑ i, ((Pr *ᵥ z-BX *ᵥ (Λ *ᵥ z)) i)^2) ≤ 2*(M₂^2+KB^2*Fintype.card q*M^2) := by
        have hsum := sum_sq_sub_le (Pr *ᵥ z) (BX *ᵥ (Λ *ᵥ z))
        have hB := hBX (Λ *ᵥ z)
        have hvq := sum_sq_le_card_mul_norm_sq (Λ *ᵥ z)
        have hnd : KB^2*(n:ℝ)*(Fintype.card q*‖Λ *ᵥ z‖^2) ≤ KB^2*Fintype.card q*M^2 := by
          have hsq : (Real.sqrt (n:ℝ)*‖Λ *ᵥ z‖)^2 ≤ M^2 :=
            pow_le_pow_left₀ (by positivity) h2' 2
          rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
          calc KB^2*(n:ℝ)*(Fintype.card q*‖Λ *ᵥ z‖^2) =
                KB^2*Fintype.card q*((n:ℝ)*‖Λ *ᵥ z‖^2) := by ring
            _ ≤ KB^2*Fintype.card q*M^2 := mul_le_mul_of_nonneg_left hsq (by positivity)
        have hB' : (∑ i, ((BX *ᵥ (Λ *ᵥ z)) i)^2) ≤ KB^2*Fintype.card q*M^2 :=
          hB.trans ((mul_le_mul_of_nonneg_left hvq (by positivity)).trans hnd)
        simp only [Pi.sub_apply] at hsum ⊢
        linarith
      have hε'0 : 0 ≤ ε' :=
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans (hband s)
      calc ((Real.sqrt (n:ℝ))⁻¹*∑ i, increment y (fitted y X Λ z) s i*
            (Pr *ᵥ z-BX *ᵥ (Λ *ᵥ z)) i)^2 ≤
            (((S s).card:ℝ)/n)*∑ i, ((Pr *ᵥ z-BX *ᵥ (Λ *ᵥ z)) i)^2 := hcs
        _ ≤ ε'*(2*(M₂^2+KB^2*Fintype.card q*M^2)) :=
            mul_le_mul (hband s) hv (Finset.sum_nonneg (fun i _ ↦ sq_nonneg _)) hε'0
        _ ≤ (ε/3)^2 := hε'C
    have hT1' : |fibre y (fitted y X Λ (Pr *ᵥ z)) (Kr *ᵥ z) s| ≤ ε/3 := (h1 s).trans hK
    rw [hsplit] at hs
    have htri := abs_add_le (fibre y (fitted y X Λ (Pr *ᵥ z)) (Kr *ᵥ z) s)
      (fibre y (fitted y X Λ z) (Pr *ᵥ z-BX *ᵥ (Λ *ᵥ z)) s)
    linarith
  calc ν {z | ∃ s : ℝ, ε < |fibre y (fitted y X Λ z) (z-BX *ᵥ (Λ *ᵥ z)) s|} ≤
        ν ({z | ∃ t : ℝ, 2*((96*(K:ℝ)+160)/(2:ℝ)^K) <
          |fibre y (fitted y X Λ (Pr *ᵥ z)) (Kr *ᵥ z) t|} ∪
        {z | M < ‖Real.sqrt (n:ℝ) • (Λ *ᵥ z)‖} ∪
        {z | M₂^2 < ∑ i, ((Pr *ᵥ z) i)^2}) := measure_mono hsub
    _ ≤ ν {z | ∃ t : ℝ, 2*((96*(K:ℝ)+160)/(2:ℝ)^K) <
          |fibre y (fitted y X Λ (Pr *ᵥ z)) (Kr *ᵥ z) t|}+
        ν {z | M < ‖Real.sqrt (n:ℝ) • (Λ *ᵥ z)‖}+
        ν {z | M₂^2 < ∑ i, ((Pr *ᵥ z) i)^2} :=
        (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _ ≤ (ν {z | M < ‖Real.sqrt (n:ℝ) • (Λ *ᵥ z)‖}+ENNReal.ofReal (60/(2:ℝ)^K))+
        ν {z | M < ‖Real.sqrt (n:ℝ) • (Λ *ᵥ z)‖}+
        ν {z | M₂^2 < ∑ i, ((Pr *ᵥ z) i)^2} := by
        gcongr
        exact hT1.trans (add_le_add (measure_mono hbad) le_rfl)
    _ = _ := by ring

set_option linter.unusedVariables false in
/-- **Ordering replacement, real thresholds.** Under a standard normal whitened mark vector,
a linear fixed-effect estimation error `d = Λξ` with `√n‖d‖ = O_p(1)`, entrywise bounded
covariates, the operator bound `n^{-1/2}‖B_X‖_op ≤ K_B` on the adjustment matrix and the
band condition on the oracle fitted values, the ordering remainder vanishes uniformly over
all real thresholds in probability. (The sign condition `0 ≤ K_B` only normalizes the
operator bound and is not used by the proof.) -/
theorem ordering_replacement_indicator_linear_real {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ) {q : Type*} [Fintype q] [DecidableEq q]
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hmξ : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, HasLaw (ξ m) (standardNormalLaw (Fin (N m))) P)
    (y : (m : ℕ) → Fin (N m) → ℝ)
    (X : (m : ℕ) → Matrix (Fin (N m)) q ℝ) (KX : ℝ) (hX : ∀ m i j, |X m i j| ≤ KX)
    (Λ : (m : ℕ) → Matrix q (Fin (N m)) ℝ)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m) • (Λ m *ᵥ ξ m ω)))
    (BX : (m : ℕ) → Matrix (Fin (N m)) q ℝ) (KB : ℝ) (hKB : 0 ≤ KB)
    (hBX : ∀ m (v : q → ℝ), (∑ i, ((BX m *ᵥ v) i)^2) ≤ KB^2*(N m:ℝ)*∑ j, (v j)^2)
    (hband : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ s : ℝ,
      ((Finset.univ.filter (fun i ↦ |y m i-s| ≤ c/Real.sqrt (N m))).card:ℝ)/N m ≤ ε) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ∃ s : ℝ, ε <
      |indicatorProcess (y m+X m *ᵥ (Λ m *ᵥ ξ m ω)) (ξ m ω-BX m *ᵥ (Λ m *ᵥ ξ m ω)) s-
        indicatorProcess (y m) (ξ m ω-BX m *ᵥ (Λ m *ᵥ ξ m ω)) s|}) atTop (𝓝 0) := by
  intro ε hε
  apply tendsto_zero_of_eventually_le
  intro η hη
  set KX' : ℝ := max KX 0 with hKX'
  have hX' (m : ℕ) (i : Fin (N m)) (j : q) : |X m i j| ≤ KX' := (hX m i j).trans (le_max_left _ _)
  -- the chaining level
  obtain ⟨K,hKb,hKf⟩ := GaussianChaining.exists_modulus_scale
    (by positivity : (0:ℝ) < ε/6) (by positivity : (0:ℝ) < η/4)
  rw [GaussianChaining.modulus_budget_eq] at hKb
  rw [GaussianChaining.modulus_failure_eq] at hKf
  have hK : 2*((96*(K:ℝ)+160)/(2:ℝ)^K) ≤ ε/3 := by linarith
  -- the estimation-error level
  obtain ⟨M,hM0,hMev⟩ := hd (η/4) (by positivity)
  -- the row-space level
  obtain ⟨M₂,hM₂0,hM₂⟩ := SecondarySufficient.exists_radius (Fintype.card q) (η/4) (by positivity)
  -- the band level
  set C : ℝ := 2*(M₂^2+KB^2*Fintype.card q*M^2) with hC
  have hC0 : 0 ≤ C := by positivity
  set ε' : ℝ := min ((ε/3)^2/(C+1)) (4/(4:ℝ)^K) with hε'
  have hε'pos : 0 < ε' := lt_min (by positivity) (by positivity)
  have hε'K : ε' ≤ 4/(4:ℝ)^K := min_le_right _ _
  have hε'C : ε'*C ≤ (ε/3)^2 := by
    calc ε'*C ≤ ((ε/3)^2/(C+1))*C :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hC0
      _ ≤ ((ε/3)^2/(C+1))*(C+1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (ε/3)^2 := by field_simp
  set c : ℝ := KX'*Fintype.card q*M+1 with hc
  have hc0 : 0 < c := by positivity
  have hbandev := hband c hc0 ε' hε'pos
  filter_upwards [hMev,hbandev] with m hm hb
  set ν := standardNormalLaw (Fin (N m)) with hν
  have hfixed := tail_bound_fixed (y m) (X m) (Λ m) (BX m) KX' KB (le_max_right _ _)
    (hX' m) (hBX m) ε M M₂ ε' K hε hK hε'K hε'C hb
  -- transport the events to the canonical space
  have hg : Measurable (fun z : Fin (N m) → ℝ ↦ (z,z-BX m *ᵥ (Λ m *ᵥ z))) :=
    measurable_id.prodMk (measurable_id.sub ((mulVec_measurable (BX m)).comp
      (mulVec_measurable (Λ m))))
  have hmeas : MeasurableSet {z : Fin (N m) → ℝ | ∃ s : ℝ, ε <
      |fibre (y m) (fitted (y m) (X m) (Λ m) z) (z-BX m *ᵥ (Λ m *ᵥ z)) s|} :=
    hg (fibre_event_measurable (y m) (X m) (Λ m) ε)
  have hmain : P {ω | ∃ s : ℝ, ε <
      |indicatorProcess (y m+X m *ᵥ (Λ m *ᵥ ξ m ω)) (ξ m ω-BX m *ᵥ (Λ m *ᵥ ξ m ω)) s-
        indicatorProcess (y m) (ξ m ω-BX m *ᵥ (Λ m *ᵥ ξ m ω)) s|} =
      ν {z | ∃ s : ℝ, ε < |fibre (y m) (fitted (y m) (X m) (Λ m) z) (z-BX m *ᵥ (Λ m *ᵥ z)) s|} := by
    rw [hν,← (hξ m).map_eq,Measure.map_apply (hmξ m) hmeas]
    rfl
  have hsm : Measurable (fun z : Fin (N m) → ℝ ↦ Real.sqrt (N m) • (Λ m *ᵥ z)) :=
    (mulVec_measurable (Λ m)).const_smul (Real.sqrt (N m))
  have hmeasB : MeasurableSet {z : Fin (N m) → ℝ | M < ‖Real.sqrt (N m) • (Λ m *ᵥ z)‖} :=
    measurableSet_lt measurable_const (continuous_norm.measurable.comp hsm)
  have hB : ν {z | M < ‖Real.sqrt (N m) • (Λ m *ᵥ z)‖} =
      P {ω | M < ‖Real.sqrt (N m) • (Λ m *ᵥ ξ m ω)‖} :=
    ((hξ m).measure_eq (p := fun z ↦ M < ‖Real.sqrt (N m) • (Λ m *ᵥ z)‖) hmeasB).symm
  have hMarkov := row_projection_norm_tail (Λ m) M₂ hM₂0
  have hq : ENNReal.ofReal (Fintype.card q/M₂^2) ≤ ENNReal.ofReal (η/4) :=
    ENNReal.ofReal_le_ofReal hM₂.le
  have h1 : ν {z | M < ‖Real.sqrt (N m) • (Λ m *ᵥ z)‖} ≤ ENNReal.ofReal (η/4) := by
    rw [hB]
    exact hm.le
  rw [hmain]
  calc ν {z | ∃ s : ℝ, ε < |fibre (y m) (fitted (y m) (X m) (Λ m) z) (z-BX m *ᵥ (Λ m *ᵥ z)) s|} ≤
        2*ν {z | M < ‖Real.sqrt (N m) • (Λ m *ᵥ z)‖}+
        ν {z | M₂^2 < ∑ i, ((rowProjection (Λ m) *ᵥ z) i)^2}+
        ENNReal.ofReal (60/(2:ℝ)^K) := hfixed
    _ = ν {z | M < ‖Real.sqrt (N m) • (Λ m *ᵥ z)‖}+ν {z | M < ‖Real.sqrt (N m) • (Λ m *ᵥ z)‖}+
        ν {z | M₂^2 < ∑ i, ((rowProjection (Λ m) *ᵥ z) i)^2}+
        ENNReal.ofReal (60/(2:ℝ)^K) := by rw [two_mul]
    _ ≤ ENNReal.ofReal (η/4)+ENNReal.ofReal (η/4)+ENNReal.ofReal (η/4)+ENNReal.ofReal (η/4) :=
        add_le_add (add_le_add (add_le_add h1 h1) (hMarkov.trans hq)) hKf.le
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- **Theorem (ordering replacement, indicator weights, `F` process, linear fixed-effect
estimator).** The bounded-path form over an arbitrary index map `t : I → ℝ`. -/
theorem ordering_replacement_indicator_linear {Ω I : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (t : I → ℝ) (N : ℕ → ℕ)
    {q : Type*} [Fintype q] [DecidableEq q]
    (ξ : (m : ℕ) → Ω → Fin (N m) → ℝ) (hmξ : ∀ m, Measurable (ξ m))
    (hξ : ∀ m, HasLaw (ξ m) (standardNormalLaw (Fin (N m))) P)
    (y : (m : ℕ) → Fin (N m) → ℝ)
    (X : (m : ℕ) → Matrix (Fin (N m)) q ℝ) (KX : ℝ) (hX : ∀ m i j, |X m i j| ≤ KX)
    (Λ : (m : ℕ) → Matrix q (Fin (N m)) ℝ)
    (hd : Bounded (fun _ ↦ P) (fun m ω ↦ Real.sqrt (N m) • (Λ m *ᵥ ξ m ω)))
    (BX : (m : ℕ) → Matrix (Fin (N m)) q ℝ) (KB : ℝ) (hKB : 0 ≤ KB)
    (hBX : ∀ m (v : q → ℝ), (∑ i, ((BX m *ᵥ v) i)^2) ≤ KB^2*(N m:ℝ)*∑ j, (v j)^2)
    (hband : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, ∀ s : ℝ,
      ((Finset.univ.filter (fun i ↦ |y m i-s| ≤ c/Real.sqrt (N m))).card:ℝ)/N m ≤ ε) :
    let d := fun m ω ↦ Λ m *ᵥ ξ m ω
    let yhat := fun m ω ↦ y m+X m *ᵥ d m ω
    let ebar := fun m ω ↦ ξ m ω-BX m *ᵥ d m ω
    Small (fun _ ↦ P)
      (fun m ω ↦ oraclePath t (yhat m ω) (ebar m ω)-oraclePath t (y m) (ebar m ω)) := by
  intro d yhat ebar ε hε
  have hreal := ordering_replacement_indicator_linear_real P N ξ hmξ hξ y X KX hX Λ hd BX KB hKB
    hBX hband ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hreal
    (fun _ ↦ zero_le) (fun m ↦ measure_mono ?_)
  intro ω hω
  change ε < ‖oraclePath t (yhat m ω) (ebar m ω)-oraclePath t (y m) (ebar m ω)‖ at hω
  obtain ⟨i,hi⟩ := Consistency.exists_coord_of_norm_gt _ hε.le hω
  refine ⟨t i,?_⟩
  simpa only [lp.coeFn_sub,Pi.sub_apply,oracle_path_apply] using hi

end Main

end OrderingReplacementIndicator
end ResidualProcesses
