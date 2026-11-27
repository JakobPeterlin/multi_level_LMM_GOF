import ResidualProcesses.PairedGeneralModel
import ResidualProcesses.LMMIndicatorOracle
import ResidualProcesses.PairedMatrixLimit
import ResidualProcesses.StochasticBounds
import ResidualProcesses.GLSCovariance
import ResidualProcesses.QuinticSmoothing

/-! Unnumbered claims of the running text of `paper.tex`: right-continuity
and finitely many jumps of indicator paths (preamble of Section 3), the
matrix form of (O2) (condition (O2) of the paper), band confinement of
indicator disagreements (Section 4.2, verifying (E3)), the scale-only form
of (E4) for the `O_S` processes (Section 4.2, verifying (E4)), the
sufficiency of `Q X = 0` for zero cross-covariance (Section 4.3, where the
projection `Q` is now written `P` and `P X = 0` makes the GLS
cross-covariance vanish), and the Lipschitz constant `L_λ` of the quintic
weight (Section 4.2, finite λ). -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped BigOperators Real NNReal ENNReal Matrix.Norms.L2Operator

namespace ResidualProcesses
namespace TextFacts

open LMMIndicatorOracle GaussianLinear

/-! ### Indicator paths (preamble of Section 3 of the paper) -/

section IndicatorPaths

variable {n : ℕ}

/-- The preamble of Section 3 of the paper: each single indicator `t ↦ 1{x ≤ t}` agrees with its
value at `t` on a right neighbourhood of `t`. -/
theorem threshold_eventually_eq_right (x t : ℝ) :
    ∀ᶠ s in 𝓝[Set.Ici t] t, threshold x s = threshold x t := by
  by_cases hx : x ≤ t
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hxs : x ≤ s := hx.trans hs
    simp only [threshold,hxs,hx,ite_true]
  · have hlt : t < x := lt_of_not_ge hx
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hlt)] with s hs
    have hxs : ¬x ≤ s := not_le.mpr hs
    simp only [threshold,hxs,hx,ite_false]

/-- The preamble of Section 3 of the paper: away from the jump location `x`, the indicator
`t ↦ 1{x ≤ t}` is locally constant. -/
theorem threshold_eventually_eq_of_ne (x t : ℝ) (hxt : x ≠ t) :
    ∀ᶠ s in 𝓝 t, threshold x s = threshold x t := by
  rcases lt_or_gt_of_ne hxt with hlt|hlt
  · filter_upwards [eventually_gt_nhds hlt] with s hs
    have hxs : x ≤ s := hs.le
    have hxt' : x ≤ t := hlt.le
    simp only [threshold,hxs,hxt',ite_true]
  · filter_upwards [eventually_lt_nhds hlt] with s hs
    have hxs : ¬x ≤ s := not_le.mpr hs
    have hxt' : ¬x ≤ t := not_le.mpr hlt
    simp only [threshold,hxs,hxt',ite_false]

/-- The preamble of Section 3 of the paper ("every path has finitely many jumps and is
right-continuous"): the indicator process agrees with its value at `t` on a
right neighbourhood of `t`. -/
theorem indicatorProcess_eventually_eq_right (u z : Fin n → ℝ) (t : ℝ) :
    ∀ᶠ s in 𝓝[Set.Ici t] t, indicatorProcess u z s = indicatorProcess u z t := by
  have h : ∀ᶠ s in 𝓝[Set.Ici t] t, ∀ i, threshold (u i) s = threshold (u i) t :=
    Filter.eventually_all.2 (fun i ↦ threshold_eventually_eq_right (u i) t)
  filter_upwards [h] with s hs
  simp only [indicatorProcess,hs]

/-- The preamble of Section 3 of the paper: the indicator process `t ↦ n^{-1/2} ∑ᵢ 1{uᵢ ≤ t} zᵢ`
is right-continuous at every `t`. -/
theorem indicatorProcess_continuousWithinAt_Ici (u z : Fin n → ℝ) (t : ℝ) :
    ContinuousWithinAt (fun s ↦ indicatorProcess u z s) (Set.Ici t) t :=
  continuousWithinAt_const.congr_of_eventuallyEq (indicatorProcess_eventually_eq_right u z t) rfl

/-- The preamble of Section 3 of the paper: the indicator process is right-continuous. -/
theorem indicatorProcess_rightContinuous (u z : Fin n → ℝ) :
    ∀ t, ContinuousWithinAt (fun s ↦ indicatorProcess u z s) (Set.Ici t) t :=
  indicatorProcess_continuousWithinAt_Ici u z

/-- The preamble of Section 3 of the paper: away from the finitely many values `uᵢ`, the
indicator process is continuous. -/
theorem indicatorProcess_continuousAt_of_notMem_range (u z : Fin n → ℝ) (t : ℝ)
    (ht : t ∉ Set.range u) :
    ContinuousAt (fun s ↦ indicatorProcess u z s) t := by
  have h : ∀ᶠ s in 𝓝 t, ∀ i, threshold (u i) s = threshold (u i) t :=
    Filter.eventually_all.2 (fun i ↦ threshold_eventually_eq_of_ne (u i) t
      (fun heq ↦ ht ⟨i,heq⟩))
  have hc : ContinuousAt (fun _ : ℝ ↦ indicatorProcess u z t) t := continuousAt_const
  apply hc.congr_of_eventuallyEq
  filter_upwards [h] with s hs
  simp only [indicatorProcess,hs]

/-- The preamble of Section 3 of the paper ("finitely many jumps"): the discontinuity points of
the indicator process lie in the finite set `{u₁,…,uₙ}`. -/
theorem indicatorProcess_discontinuities_subset_range (u z : Fin n → ℝ) :
    {t | ¬ContinuousAt (fun s ↦ indicatorProcess u z s) t} ⊆ Set.range u := by
  intro t ht
  by_contra hcon
  exact ht (indicatorProcess_continuousAt_of_notMem_range u z t hcon)

/-- The preamble of Section 3 of the paper: the indicator process is constant between
consecutive values of `u`: if no `uᵢ` lies in `(s, t]`, the values at `s`
and `t` agree. -/
theorem indicatorProcess_eq_of_no_jump (u z : Fin n → ℝ) (s t : ℝ) (hst : s ≤ t)
    (hgap : ∀ i, ¬(s < u i ∧ u i ≤ t)) :
    indicatorProcess u z s = indicatorProcess u z t := by
  simp only [indicatorProcess]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  by_cases hi : u i ≤ s
  · simp only [threshold,hi,hi.trans hst,ite_true]
  · have hit : ¬u i ≤ t := fun h ↦ hgap i ⟨lt_of_not_ge hi,h⟩
    simp only [threshold,hi,hit,ite_false]

/-- The preamble of Section 3 of the paper: the indicator process takes at most `n + 1`
values, namely its values at `-∞`-type points and at the jump locations.
Formally, every value is attained at some `uᵢ` or at a point below all `uᵢ`. -/
theorem indicatorProcess_value_mem (u z : Fin n → ℝ) (t : ℝ) :
    indicatorProcess u z t ∈
      insert ((√(n:ℝ))⁻¹ * 0) ((Finset.univ.image (fun i ↦ indicatorProcess u z (u i))) : Set ℝ) := by
  by_cases hex : ∃ i, u i ≤ t
  · obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun i ↦ u i ≤ t))
      u (by obtain ⟨i,hi⟩ := hex; exact ⟨i,by simp [hi]⟩)
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hj hmax
    refine Set.mem_insert_of_mem _ ?_
    simp only [Finset.coe_image,Finset.coe_univ,Set.image_univ,Set.mem_range]
    refine ⟨j,?_⟩
    apply indicatorProcess_eq_of_no_jump u z (u j) t hj
    intro i ⟨hlt,hle⟩
    exact absurd (hmax i hle) (not_le.mpr hlt)
  · simp only [not_exists,not_le] at hex
    refine Set.mem_insert_iff.mpr (Or.inl ?_)
    simp only [indicatorProcess]
    congr 1
    apply Finset.sum_eq_zero
    intro i _
    simp only [threshold,not_le.mpr (hex i),ite_false,zero_mul]

end IndicatorPaths

/-! ### The matrix form of (O2) (condition (O2) of the paper) -/

section MatrixForm

/-- Each entry of a real square matrix is bounded by its `L²` operator norm. -/
theorem abs_entry_le_l2_opNorm {S : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℝ) (i j : S) : |A i j| ≤ ‖A‖ := by
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 (Pi.single j (1:ℝ)))
  have hcol : (A *ᵥ Pi.single j (1:ℝ)) i = A i j := by
    rw [Matrix.mulVec_single_one]
    rfl
  have hone : ‖(WithLp.toLp 2 (Pi.single j (1:ℝ)) : EuclideanSpace ℝ S)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have : ∑ k, ‖(WithLp.toLp 2 (Pi.single j (1:ℝ)) : EuclideanSpace ℝ S) k‖^2 = 1 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [hk]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [this,Real.sqrt_one]
  rw [hone,mul_one] at h
  refine le_trans ?_ h
  have happ := PiLp.norm_apply_le
    ((EuclideanSpace.equiv S ℝ).symm (A *ᵥ Pi.single j (1:ℝ))) i
  have h2 : ((EuclideanSpace.equiv S ℝ).symm (A *ᵥ Pi.single j (1:ℝ))) i = A i j := hcol
  rw [← h2]
  simpa only [Real.norm_eq_abs] using happ

/-- Condition (O2) of the paper, matrix form: convergence in probability of a matrix (in the `L²`
operator norm) gives convergence in probability of every entry. -/
theorem tendstoInMeasure_entries_of_matrix {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S]
    (P : Measure Ω) (C : ℕ → Ω → Matrix S S ℝ) (B : Ω → Matrix S S ℝ)
    (h : TendstoInMeasure P C atTop B) (i j : S) :
    TendstoInMeasure P (fun n ω ↦ C n ω i j) atTop (fun ω ↦ B ω i j) := by
  rw [tendstoInMeasure_iff_dist] at h ⊢
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε) (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  intro ω hω
  simp only [Set.mem_ofPred_eq,Real.dist_eq] at hω
  simp only [Set.mem_ofPred_eq,dist_eq_norm]
  refine hω.trans ?_
  have := abs_entry_le_l2_opNorm (C n ω-B ω) i j
  simpa only [Matrix.sub_apply] using this

/-- Condition (O2) of the paper, matrix form: the matrix form of (O2). Convergence in
probability of the matrices `(K_n(t_i,t_j))_{i,j}` in the `L²` operator norm
is equivalent to convergence in probability of every entry. -/
theorem tendstoInMeasure_matrix_iff_entries {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S]
    (P : Measure Ω) (C : ℕ → Ω → Matrix S S ℝ) (B : Ω → Matrix S S ℝ) :
    TendstoInMeasure P C atTop B ↔
      ∀ i j, TendstoInMeasure P (fun n ω ↦ C n ω i j) atTop (fun ω ↦ B ω i j) := by
  constructor
  · intro h i j
    exact tendstoInMeasure_entries_of_matrix P C B h i j
  · intro h
    apply PairedGeneralForm.tendstoInMeasure_matrix_of_entries
    intro i j ε hε
    have := (tendstoInMeasure_iff_dist.mp (h i j)) ε hε
    simpa only [Real.dist_eq] using this

end MatrixForm

/-! ### Band confinement (Section 4.2 of the paper, verifying (E3)) -/

section Band

variable {n : ℕ}

/-- Section 4.2 of the paper (verifying (E3)): the entries of `a_t(û) − a_t(u)` take values in
`{-1, 0, 1}`. -/
theorem threshold_sub_mem (x y t : ℝ) :
    threshold x t-threshold y t ∈ ({-1,0,1} : Set ℝ) := by
  unfold threshold
  split_ifs <;> simp

/-- Section 4.2 of the paper (verifying (E3)): a perturbed indicator can disagree with the
original one only when the original ordering value lies in the band
`(t − δ, t + δ]`. -/
theorem band_of_threshold_ne (x y t δ : ℝ) (_hδ : 0 ≤ δ) (hxy : |x-y| ≤ δ)
    (hne : threshold x t ≠ threshold y t) : t-δ < y ∧ y ≤ t+δ := by
  have habs := abs_le.mp hxy
  unfold threshold at hne
  by_cases hx : x ≤ t <;> by_cases hy : y ≤ t
  · simp [hx,hy] at hne
  · constructor <;> linarith
  · constructor <;> linarith
  · simp [hx,hy] at hne

/-- Section 4.2 of the paper (verifying (E3)), closed version: a disagreeing index has
`|uᵢ − t| ≤ δ`. -/
theorem abs_sub_le_of_threshold_ne (x y t δ : ℝ) (hδ : 0 ≤ δ) (hxy : |x-y| ≤ δ)
    (hne : threshold x t ≠ threshold y t) : |y-t| ≤ δ := by
  obtain ⟨h1,h2⟩ := band_of_threshold_ne x y t δ hδ hxy hne
  rw [abs_le]
  constructor <;> linarith

/-- Section 4.2 of the paper (verifying (E3)): the number of indicator disagreements at `t` is
at most the number of ordering values in `(t − δ, t + δ]`, that is
`n (F_n(t + δ) − F_n(t − δ))`. No endpoint correction is needed because the
disagreement band is exactly the half-open interval `(t − δ, t + δ]`. -/
theorem card_disagreements_le (u û : Fin n → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hclose : ∀ i, |û i-u i| ≤ δ) (t : ℝ) :
    ((Finset.univ.filter (fun i ↦ threshold (û i) t ≠ threshold (u i) t)).card : ℝ) ≤
      ∑ i, (threshold (u i) (t+δ)-threshold (u i) (t-δ)) := by
  rw [Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : threshold (û i) t ≠ threshold (u i) t
  · obtain ⟨h1,h2⟩ := band_of_threshold_ne (û i) (u i) t δ hδ (hclose i) hi
    rw [ite_eq_left hi]
    simp only [Nat.cast_one,threshold,h2,not_le.mpr h1,ite_true,ite_false]
    norm_num
  · rw [ite_eq_right hi,Nat.cast_zero]
    unfold threshold
    split_ifs with h1 h2 <;> norm_num
    linarith

/-- Section 4.2 of the paper (verifying (E3)), in terms of the empirical ordering map `F_n`:
the fraction of disagreeing indices is at most `F_n(t + δ) − F_n(t − δ)`. -/
theorem card_disagreements_div_le (u û : Fin n → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hclose : ∀ i, |û i-u i| ≤ δ) (t : ℝ) :
    ((Finset.univ.filter (fun i ↦ threshold (û i) t ≠ threshold (u i) t)).card : ℝ)/(n:ℝ) ≤
      indicatorCdf u (t+δ)-indicatorCdf u (t-δ) := by
  unfold indicatorCdf
  rw [← sub_div,← Finset.sum_sub_distrib]
  exact div_le_div_of_nonneg_right (card_disagreements_le u û δ hδ hclose t) (Nat.cast_nonneg n)

/-- Section 4.2 of the paper (verifying (E3)): the change of the indicator process under a
perturbation of the ordering is a marked sum over the disagreeing indices,
bounded by `n^{-1/2}` times the sum of the absolute marks over that set. -/
theorem abs_indicatorProcess_sub_le (u û z : Fin n → ℝ) (t : ℝ) :
    |indicatorProcess û z t-indicatorProcess u z t| ≤
      (√(n:ℝ))⁻¹ *
        ∑ i ∈ Finset.univ.filter (fun i ↦ threshold (û i) t ≠ threshold (u i) t), |z i| := by
  simp only [indicatorProcess]
  rw [← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
  rw [Finset.sum_filter]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  by_cases hi : threshold (û i) t ≠ threshold (u i) t
  · rw [ite_eq_left hi,← sub_mul,abs_mul]
    apply mul_le_of_le_one_left (abs_nonneg _)
    unfold threshold
    split_ifs <;> norm_num
  · rw [ite_eq_right hi,not_not.mp hi,sub_self,abs_zero]

end Band

/-! ### Scale-only (E4) for the `O_S` processes (Section 4.2 of the paper, verifying (E4)) -/

section ScaleOnly

open BoundedProcesses PairedMatrixLimit StochasticBounds

variable {n : ℕ}

/-- The indicator process is linear in the marks. -/
theorem indicatorProcess_smul (u z : Fin n → ℝ) (c t : ℝ) :
    indicatorProcess u (c • z) t = c*indicatorProcess u z t := by
  simp only [indicatorProcess,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Section 4.2 of the paper (verifying (E4)): with `B̂ = B = Q`, the difference of the whitening
matrices is a scalar multiple of the oracle one. Lean's `0⁻¹ = 0` makes
this hold for every `sh`, only `σ ≠ 0` is used. -/
theorem scale_matrix_identity {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (σ sh : ℝ)
    (hσ : σ ≠ 0) :
    sh⁻¹ • Q-σ⁻¹ • Q = (σ/sh-1) • (σ⁻¹ • Q) := by
  rw [smul_smul,← sub_smul]
  congr 1
  have h : σ*σ⁻¹ = 1 := mul_inv_cancel₀ hσ
  rw [div_eq_mul_inv]
  linear_combination (-sh⁻¹) * h

/-- Section 4.2 of the paper (verifying (E4)): for `B̂ = B = Q` the covariance remainder
`n^{-1/2} a_t(û)ᵀ (sh⁻¹ Q − σ⁻¹ Q) r̂` equals
`(σ/sh − 1) · n^{-1/2} a_t(û)ᵀ σ⁻¹ Q r̂`; only the scale changes. -/
theorem scale_remainder_identity (Q : Matrix (Fin n) (Fin n) ℝ) (û r : Fin n → ℝ)
    (σ sh : ℝ) (hσ : σ ≠ 0) (t : ℝ) :
    indicatorProcess û ((sh⁻¹ • Q-σ⁻¹ • Q) *ᵥ r) t =
      (σ/sh-1)*indicatorProcess û ((σ⁻¹ • Q) *ᵥ r) t := by
  rw [scale_matrix_identity Q σ sh hσ,Matrix.smul_mulVec,indicatorProcess_smul]

/-- Section 4.2 of the paper (verifying (E4)): the same identity for the bounded paths, so the
supremum over `t` of the remainder is `|σ/sh − 1|` times the supremum of the
oracle-whitened projected process. -/
theorem scale_remainder_path_identity (Q : Matrix (Fin n) (Fin n) ℝ) (û r : Fin n → ℝ)
    (σ sh : ℝ) (hσ : σ ≠ 0) :
    indicatorSumPath û ((sh⁻¹ • Q-σ⁻¹ • Q) *ᵥ r) (√(n:ℝ))⁻¹ =
      (σ/sh-1) • indicatorSumPath û ((σ⁻¹ • Q) *ᵥ r) (√(n:ℝ))⁻¹ := by
  apply lp.ext
  funext t
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  change indicatorProcess û ((sh⁻¹ • Q-σ⁻¹ • Q) *ᵥ r) t =
    (σ/sh-1)*indicatorProcess û ((σ⁻¹ • Q) *ᵥ r) t
  exact scale_remainder_identity Q û r σ sh hσ t

/-- Section 4.2 of the paper (verifying (E4)): `sup_t |R_cov(t)| = |σ/sh − 1| · sup_t |n^{-1/2} a_t(û)ᵀ σ⁻¹ Q r̂|`. -/
theorem scale_remainder_norm (Q : Matrix (Fin n) (Fin n) ℝ) (û r : Fin n → ℝ)
    (σ sh : ℝ) (hσ : σ ≠ 0) :
    ‖indicatorSumPath û ((sh⁻¹ • Q-σ⁻¹ • Q) *ᵥ r) (√(n:ℝ))⁻¹‖ =
      |σ/sh-1| * ‖indicatorSumPath û ((σ⁻¹ • Q) *ᵥ r) (√(n:ℝ))⁻¹‖ := by
  rw [scale_remainder_path_identity Q û r σ sh hσ,norm_smul,Real.norm_eq_abs]

/-- Section 4.2 of the paper (verifying (E4)): "scale consistency and tightness of the
corresponding projected process then suffice" for (E4). If `sh_n/σ → 1` in
probability and the oracle-whitened projected paths are stochastically
bounded in the supremum norm, the covariance remainder is `o_p(1)` in the
supremum norm. -/
theorem scale_remainder_small {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (N : ℕ → ℕ)
    (Q : (k : ℕ) → Ω → Matrix (Fin (N k)) (Fin (N k)) ℝ)
    (û r : (k : ℕ) → Ω → Fin (N k) → ℝ)
    (σ : ℝ) (hσ : σ ≠ 0) (sh : ℕ → Ω → ℝ)
    (hscale : Small P (fun k ω ↦ σ/sh k ω-1))
    (hbdd : Bounded P (fun k ω ↦
      indicatorSumPath (û k ω) ((σ⁻¹ • Q k ω) *ᵥ r k ω) (√(N k:ℝ))⁻¹)) :
    Small P (fun k ω ↦
      indicatorSumPath (û k ω) (((sh k ω)⁻¹ • Q k ω-σ⁻¹ • Q k ω) *ᵥ r k ω) (√(N k:ℝ))⁻¹) := by
  have h := small_bilinear P (fun k ω ↦ σ/sh k ω-1)
    (fun k ω ↦ indicatorSumPath (û k ω) ((σ⁻¹ • Q k ω) *ᵥ r k ω) (√(N k:ℝ))⁻¹)
    (fun (c : ℝ) (f : BoundedPath ℝ) ↦ c • f) 1 zero_le_one
    (fun c f ↦ by rw [norm_smul,one_mul]) hscale hbdd
  apply small_of_norm_le P _ _ h
  intro k ω
  rw [scale_remainder_path_identity _ _ _ σ _ hσ]

end ScaleOnly

/-! ### `Q X = 0` sufficiency (Section 4.3 of the paper: `P X = 0` makes the GLS cross-covariance vanish; the paper now writes `P` for the projection `Q`) -/

section QXZero

open GeneralProjection LMMOracle GLSProjections GLSCovariance

variable {ι κ p : Type*} [Fintype ι] [Fintype κ] [Fintype p]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]

/-- Section 4.3 of the paper (`P X = 0` makes the GLS cross-covariance vanish): if `Q X = 0` then `Q M = 0` for the GLS hat
matrix `M = X J⁻¹ Xᵀ V⁻¹ = X · estimator X V`. -/
theorem residualMatrix_mul_hat_eq_zero (G : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (V : Matrix ι ι ℝ) (hQX : residualMatrix G*X = 0) :
    residualMatrix G*(X*estimator X V) = 0 := by
  rw [← Matrix.mul_assoc,hQX,Matrix.zero_mul]

/-- Section 4.3 of the paper (`P X = 0` makes the GLS cross-covariance vanish): `Q X = 0` (the fixed-effect span lies in the
combined random-effect span) is sufficient for the cross-covariance of
`GLSCovariance.basic_projected_gls_cross_covariance` to vanish. -/
theorem cross_covariance_eq_zero_of_QX (G : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (Λ ΛS : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (hΛS : ΛS.transpose = ΛS)
    (hX : Function.Injective X.mulVec)
    (hQX : residualMatrix G*X = 0) :
    residualMatrix G*residual X (relativeCovariance G Λ)*relativeCovariance G Λ*
      (fittedOrderingMap G X Λ ΛS).transpose = 0 := by
  rw [basic_projected_gls_cross_covariance G X Λ ΛS hΛ hΛS hX,
    residualMatrix_mul_hat_eq_zero G X _ hQX,Matrix.zero_mul,neg_zero]

end QXZero

/-! ### Lipschitz constant of the quintic weight (Section 4.2 of the paper, finite λ, Lipschitz constant `L_λ`) -/

section Quintic

open QuinticSmoothing SmoothSplice

/-- `|p'(z)| = 30 z²(1−z)² ≤ 15/8` on `[0,1]`, with equality at `z = 1/2`. -/
theorem abs_first_le (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1) : |first y| ≤ 15/8 := by
  have heq : first y = -30*(y*(1-y))^2 := by unfold first; ring
  have hprod0 : 0 ≤ y*(1-y) := mul_nonneg h0 (by linarith)
  have hprod1 : y*(1-y) ≤ 1/4 := by nlinarith [sq_nonneg (y-1/2)]
  rw [heq,abs_le]
  constructor <;> nlinarith

/-- The derivative of the base function is bounded by `15/8` everywhere. -/
theorem abs_baseFirst_le (y : ℝ) : |baseFirst y| ≤ 15/8 := by
  unfold baseFirst splice
  split_ifs with h0 h1
  · norm_num
  · exact abs_first_le y (le_of_not_ge h0) h1
  · norm_num

/-- The derivative of `σ_lam` is `lam p'(lam x)`. -/
theorem sigma_hasDerivAt (lam x : ℝ) :
    HasDerivAt (sigma lam) (lam*baseFirst (lam*x)) x := by
  have h := (base_hasDerivAt (lam*x)).comp x ((hasDerivAt_id x).const_mul lam)
  simp only [mul_one] at h
  exact h.congr_deriv (by ring)

/-- Section 4.2 of the paper (finite λ, Lipschitz constant `L_λ`): `L_lam = sup_x |σ_lam'(x)| ≤ 15lam/8`, the exact
supremum of `|lam p'(lam x)|` (attained at `lam x = 1/2`). -/
theorem abs_deriv_sigma_le (lam : ℝ) (hlam : 0 ≤ lam) (x : ℝ) :
    |deriv (sigma lam) x| ≤ 15*lam/8 := by
  rw [(sigma_hasDerivAt lam x).deriv,abs_mul,abs_of_nonneg hlam]
  calc
    lam*|baseFirst (lam*x)| ≤ lam*(15/8) :=
      mul_le_mul_of_nonneg_left (abs_baseFirst_le _) hlam
    _ = 15*lam/8 := by ring

/-- Section 4.2 of the paper (finite λ, Lipschitz constant `L_λ`): the quintic weight `σ_lam` is Lipschitz with
constant `L_lam = 15lam/8`. -/
theorem sigma_lipschitzWith (lam : ℝ) (hlam : 0 ≤ lam) :
    LipschitzWith (Real.toNNReal (15*lam/8)) (sigma lam) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x ↦ (sigma_hasDerivAt lam x).differentiableAt)
  intro x
  rw [← NNReal.coe_le_coe,coe_nnnorm,Real.norm_eq_abs,
    Real.coe_toNNReal _ (by positivity : (0:ℝ) ≤ 15*lam/8)]
  exact abs_deriv_sigma_le lam hlam x

/-- Section 4.2 of the paper (finite λ, Lipschitz constant `L_λ`), pointwise form: `|σ_lam(x) − σ_lam(y)| ≤ (15lam/8)|x − y|`. -/
theorem abs_sigma_sub_le (lam : ℝ) (hlam : 0 ≤ lam) (x y : ℝ) :
    |sigma lam x-sigma lam y| ≤ 15*lam/8*|x-y| := by
  have h := (sigma_lipschitzWith lam hlam).dist_le_mul x y
  rwa [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ (by positivity : (0:ℝ) ≤ 15*lam/8)] at h

/-- Section 4.2 of the paper (finite λ, Lipschitz constant `L_λ`): the uniform perturbation bound
`sup_t max_i |σ_lam(ûᵢ − t) − σ_lam(uᵢ − t)| ≤ L_lam max_i |ûᵢ − uᵢ|` with
`L_lam = 15lam/8`. -/
theorem sigma_perturbation_bound {n : ℕ} (lam : ℝ) (hlam : 0 ≤ lam)
    (u û : Fin n → ℝ) (δ : ℝ) (hclose : ∀ i, |û i-u i| ≤ δ) :
    ∀ t : ℝ, ∀ i, |sigma lam (û i-t)-sigma lam (u i-t)| ≤ 15*lam/8*δ := by
  intro t i
  calc
    |sigma lam (û i-t)-sigma lam (u i-t)| ≤ 15*lam/8*|(û i-t)-(u i-t)| :=
      abs_sigma_sub_le lam hlam _ _
    _ = 15*lam/8*|û i-u i| := by ring_nf
    _ ≤ 15*lam/8*δ := mul_le_mul_of_nonneg_left (hclose i) (by positivity)

end Quintic

end TextFacts
end ResidualProcesses
