import ResidualProcesses.GaussianLinear
import ResidualProcesses.CramerVonMises

/-! Exact finite-sample interpretation of the grouped cumulative-sum
implementation. All observations with the same ordering value enter together.
The vector stores the resulting value once per observation, so averaging its
squares retains the empirical measure's tie multiplicities. -/

open Finset
open scoped BigOperators

namespace ResidualProcesses
namespace TiedIndicatorStatistics

open GaussianLinear BoundedProcesses

/-- A deterministic row evaluator gives equal outputs on equal input rows.
The codomain is arbitrary: this congruence also applies to a fixed floating-point
evaluation order, without asserting its agreement with real arithmetic. -/
theorem rowEvaluation_equal {ι κ α γ : Type*} (X : ι → κ → α)
    (eval : (κ → α) → γ) (i j : ι) (h : ∀ k, X i k = X j k) :
    eval (X i) = eval (X j) := by
  exact congrArg eval (funext h)

/-- Mathematical specification of duplicate-only canonical evaluation. Unique
rows retain their existing value; repeated rows use a common row evaluator.
Exact row equality, not a tolerance on fitted values, defines the duplicates. -/
noncomputable def canonicalRowEvaluation {ι κ α γ : Type*}
    (X : ι → κ → α) (old : ι → γ) (eval : (κ → α) → γ) (i : ι) : γ := by
  classical
  exact if ∃ j, j ≠ i ∧ X j = X i then eval (X i) else old i

theorem canonicalRowEvaluation_unique {ι κ α γ : Type*}
    (X : ι → κ → α) (old : ι → γ) (eval : (κ → α) → γ) (i : ι)
    (h : ∀ j, X j = X i → j = i) :
    canonicalRowEvaluation X old eval i = old i := by
  classical
  have hn : ¬ ∃ j, j ≠ i ∧ X j = X i := by
    rintro ⟨j, hne, heq⟩
    exact hne (h j heq)
  simp [canonicalRowEvaluation, hn]

theorem canonicalRowEvaluation_duplicate {ι κ α γ : Type*}
    (X : ι → κ → α) (old : ι → γ) (eval : (κ → α) → γ) (i : ι)
    (h : ∃ j, j ≠ i ∧ X j = X i) :
    canonicalRowEvaluation X old eval i = eval (X i) := by
  classical
  simp [canonicalRowEvaluation, h]

/-- Canonical evaluation restores every structural tie, whatever values the
original batch evaluation assigned to its members. -/
theorem canonicalRowEvaluation_equal_rows {ι κ α γ : Type*}
    (X : ι → κ → α) (old : ι → γ) (eval : (κ → α) → γ)
    (i j : ι) (h : X i = X j) :
    canonicalRowEvaluation X old eval i = canonicalRowEvaluation X old eval j := by
  classical
  by_cases hij : i = j
  · subst j; rfl
  · rw [canonicalRowEvaluation_duplicate X old eval i ⟨j, Ne.symm hij, h.symm⟩,
        canonicalRowEvaluation_duplicate X old eval j ⟨i, hij, h⟩, h]

/-- If batch and row evaluations already agree, canonicalization changes no
value. In exact arithmetic, take both evaluations to be the linear predictor. -/
theorem canonicalRowEvaluation_eq_of_exact {ι κ α γ : Type*}
    (X : ι → κ → α) (old : ι → γ) (eval : (κ → α) → γ)
    (h : ∀ i, old i = eval (X i)) :
    canonicalRowEvaluation X old eval = old := by
  classical
  funext i
  unfold canonicalRowEvaluation
  split_ifs <;> simp [h]

theorem linearPredictor_equal_rows {n p : ℕ} (X : Fin n → Fin p → ℝ)
    (β : Fin p → ℝ) (i j : Fin n) (h : ∀ k, X i k = X j k) :
    (∑ k, X i k * β k) = ∑ k, X j k * β k := by
  exact rowEvaluation_equal X (fun row ↦ ∑ k, row k * β k) i j h

/-- A normalized weighted threshold path; residuals and normalization are
arbitrary, so this also covers each bootstrap draw and studentization. -/
noncomputable def thresholdProcess {n : ℕ} (c : ℝ) (u r : Fin n → ℝ) (t : ℝ) : ℝ :=
  c * ∑ j, threshold (u j) t * r j

/-- A weight constant on cells annihilates marks whose sum is zero in each
cell. In a saturated random design the cell indicators lie in the projected-out
design space; this is a genuinely zero statistic, not an atomless limit. -/
theorem cellwise_weighted_sum_zero {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (key : Fin n → κ) (r : Fin n → ℝ) (weight : κ → ℝ)
    (h : ∀ k, ∑ i ∈ univ.filter (fun i ↦ key i = k), r i = 0) :
    (∑ i, weight (key i) * r i) = 0 := by
  classical
  calc
    (∑ i, weight (key i) * r i) =
        ∑ i, ∑ k, if key i = k then weight k * r i else 0 := by simp
    _ = ∑ k, ∑ i, if key i = k then weight k * r i else 0 := sum_comm
    _ = ∑ k, weight k * ∑ i ∈ univ.filter (fun i ↦ key i = k), r i := by
      apply sum_congr rfl
      intro k _
      simp only [sum_filter, mul_sum]
      apply sum_congr rfl
      intro i _
      split_ifs <;> simp
    _ = 0 := by simp [h]

theorem thresholdProcess_zero_of_cell_sums {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (key : Fin n → κ) (value : κ → ℝ) (r : Fin n → ℝ) (c t : ℝ)
    (h : ∀ k, ∑ i ∈ univ.filter (fun i ↦ key i = k), r i = 0) :
    thresholdProcess c (value ∘ key) r t = 0 := by
  unfold thresholdProcess
  rw [show (∑ j, threshold ((value ∘ key) j) t * r j) = 0 from
    cellwise_weighted_sum_zero key r (fun k ↦ threshold (value k) t) h]
  simp

theorem smoothProcess_zero_of_cell_sums {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (key : Fin n → κ) (value : κ → ℝ) (r : Fin n → ℝ)
    (σ : ℝ → ℝ) (c t : ℝ)
    (h : ∀ k, ∑ i ∈ univ.filter (fun i ↦ key i = k), r i = 0) :
    c * (∑ i, σ (value (key i) - t) * r i) = 0 := by
  rw [cellwise_weighted_sum_zero key r (fun k ↦ σ (value k - t)) h, mul_zero]

/-- Last index with the same ordering value. Under `Monotone u`, this is the
last member of the sorted tie block, independently of residual values. -/
noncomputable def tieEnd {n : ℕ} (u : Fin n → ℝ) (i : Fin n) : Fin n := by
  classical
  exact (univ.filter (fun j ↦ u j = u i)).max' ⟨i, by simp⟩

theorem tieEnd_value {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    u (tieEnd u i) = u i := by
  classical
  unfold tieEnd
  exact (mem_filter.mp ((univ.filter (fun j ↦ u j = u i)).max'_mem _)).2

theorem le_tieEnd {n : ℕ} (u : Fin n → ℝ) (i j : Fin n) (h : u j = u i) :
    j ≤ tieEnd u i := by
  classical
  exact le_max' _ _ (by simp [h])

/-- Every threshold at an observed value is exactly a prefix ending after
the entire tie block. Strict ordering or distinct observations are not needed. -/
theorem threshold_iff_prefix {n : ℕ} (u : Fin n → ℝ) (hu : Monotone u)
    (i j : Fin n) : u j ≤ u i ↔ j ≤ tieEnd u i := by
  constructor
  · intro h
    by_contra hj
    have horder : tieEnd u i ≤ j := (not_le.mp hj).le
    have hval : u i ≤ u j := by simpa only [tieEnd_value] using hu horder
    exact hj (le_tieEnd u i j (le_antisymm h hval))
  · intro h
    simpa only [tieEnd_value] using hu h

/-- Exact arithmetic specification of the corrected cumulative reducer:
each sorted index receives the cumulative sum at its tie block's last index. -/
noncomputable def groupedPrefix {n : ℕ} (c : ℝ) (u r : Fin n → ℝ) (i : Fin n) : ℝ := by
  classical
  exact c * ∑ j ∈ univ.filter (fun j ↦ j ≤ tieEnd u i), r j

theorem groupedPrefix_eq_threshold {n : ℕ} (c : ℝ) (u r : Fin n → ℝ)
    (hu : Monotone u) (i : Fin n) :
    groupedPrefix c u r i = thresholdProcess c u r (u i) := by
  classical
  unfold groupedPrefix thresholdProcess
  congr 1
  rw [sum_filter]
  apply sum_congr rfl
  intro j _
  simp only [threshold, threshold_iff_prefix u hu i j]
  split_ifs <;> simp

theorem groupedPrefix_equal_on_ties {n : ℕ} (c : ℝ) (u r : Fin n → ℝ)
    (hu : Monotone u) (i j : Fin n) (h : u i = u j) :
    groupedPrefix c u r i = groupedPrefix c u r j := by
  rw [groupedPrefix_eq_threshold c u r hu, groupedPrefix_eq_threshold c u r hu, h]

/-- The weighted threshold path is unaffected by any simultaneous
permutation of the ordering and residual vectors. -/
theorem thresholdProcess_permutation {n : ℕ} (c : ℝ) (u r : Fin n → ℝ)
    (e : Equiv.Perm (Fin n)) (t : ℝ) :
    thresholdProcess c (u ∘ e) (r ∘ e) t = thresholdProcess c u r t := by
  unfold thresholdProcess
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

theorem thresholdProcess_empty {n : ℕ} (c : ℝ) (u r : Fin n → ℝ) :
    thresholdProcess c u r (patternRepresentative u none) = 0 := by
  classical
  simp [thresholdProcess, threshold, not_le.mpr (empty_representative_lt u _)]

theorem thresholdProcess_representative {n : ℕ} (c : ℝ) (u r : Fin n → ℝ) (t : ℝ) :
    ∃ i : Option (Fin n),
      thresholdProcess c u r (patternRepresentative u i) = thresholdProcess c u r t := by
  obtain ⟨i, hi⟩ := indicator_representative_exists u t
  refine ⟨i, ?_⟩
  unfold thresholdProcess
  congr 1
  apply sum_congr rfl
  intro j _
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hi
  exact congrArg (fun x : ℝ ↦ x * r j) hj

noncomputable def groupedValue {n : ℕ} (c : ℝ) (u r : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => 0
  | some i => thresholdProcess c u r (u i)

theorem groupedValue_eq_representative {n : ℕ} (c : ℝ) (u r : Fin n → ℝ)
    (i : Option (Fin n)) :
    groupedValue c u r i = thresholdProcess c u r (patternRepresentative u i) := by
  cases i with
  | none => exact (thresholdProcess_empty c u r).symm
  | some i => rfl

theorem thresholdProcess_bounded {n : ℕ} (c : ℝ) (u r : Fin n → ℝ) :
    BddAbove (Set.range (fun t ↦ |thresholdProcess c u r t|)) := by
  apply (Set.finite_range (fun i ↦ |groupedValue c u r i|)).bddAbove.mono
  rintro _ ⟨t, rfl⟩
  obtain ⟨i, hi⟩ := thresholdProcess_representative c u r t
  exact ⟨i, by dsimp; rw [groupedValue_eq_representative, hi]⟩

/-- KS is a finite maximum over the complete tie blocks and the empty
prefix. Intermediate prefixes inside a tie block are absent. -/
theorem ks_eq_grouped_max {n : ℕ} (c : ℝ) (u r : Fin n → ℝ) :
    (⨆ t : ℝ, |thresholdProcess c u r t|) =
      ⨆ i : Option (Fin n), |groupedValue c u r i| := by
  apply le_antisymm
  · apply ciSup_le
    intro t
    obtain ⟨i, hi⟩ := thresholdProcess_representative c u r t
    rw [← hi, ← groupedValue_eq_representative]
    exact le_ciSup (Set.finite_range
      (fun i : Option (Fin n) ↦ |groupedValue c u r i|)).bddAbove i
  · apply ciSup_le
    intro i
    rw [groupedValue_eq_representative]
    exact le_ciSup (thresholdProcess_bounded c u r) _

/-- Its literal sorted cumulative implementation has the same KS value. -/
theorem ks_eq_sorted_prefix_max {n : ℕ} (c : ℝ) (u r : Fin n → ℝ)
    (hu : Monotone u) :
    (⨆ t : ℝ, |thresholdProcess c u r t|) =
      ⨆ i : Option (Fin n), |i.elim 0 (groupedPrefix c u r)| := by
  rw [ks_eq_grouped_max]
  congr 1
  funext i
  cases i with
  | none => rfl
  | some i => simp only [groupedValue, Option.elim_some, groupedPrefix_eq_threshold c u r hu]

/-- Empirical CvM retains one square per observation, including repeats. -/
noncomputable def groupedCvm {n : ℕ} (c : ℝ) (u r : Fin n → ℝ) : ℝ :=
  (∑ i, (thresholdProcess c u r (u i)) ^ 2) / (n : ℝ)

theorem cvm_eq_sorted_prefix_average {n : ℕ} (c : ℝ) (u r : Fin n → ℝ)
    (hu : Monotone u) :
    groupedCvm c u r = (∑ i, (groupedPrefix c u r i) ^ 2) / (n : ℝ) := by
  simp only [groupedCvm, groupedPrefix_eq_threshold c u r hu]

/-- Reducing CvM to the distinct observed support requires multiplying
each squared endpoint by its tie multiplicity. -/
theorem cvm_eq_multiplicity_average {n : ℕ} (c : ℝ) (u r : Fin n → ℝ) :
    groupedCvm c u r =
      (∑ t ∈ univ.image u,
        ((univ.filter (fun i ↦ u i = t)).card : ℝ) * (thresholdProcess c u r t)^2) /
        (n : ℝ) := by
  classical
  unfold groupedCvm
  congr 1
  have h := sum_fiberwise_of_maps_to' (s := (univ : Finset (Fin n)))
    (t := univ.image u) (g := u) (fun i hi ↦ mem_image_of_mem u hi)
    (fun t ↦ (thresholdProcess c u r t)^2)
  simpa only [sum_const, nsmul_eq_mul] using h.symm

theorem groupedCvm_permutation {n : ℕ} (c : ℝ) (u r : Fin n → ℝ)
    (e : Equiv.Perm (Fin n)) :
    groupedCvm c (u ∘ e) (r ∘ e) = groupedCvm c u r := by
  unfold groupedCvm
  simp_rw [thresholdProcess_permutation]
  congr 1
  exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)

theorem ks_permutation {n : ℕ} (c : ℝ) (u r : Fin n → ℝ)
    (e : Equiv.Perm (Fin n)) :
    (⨆ t : ℝ, |thresholdProcess c (u ∘ e) (r ∘ e) t|) =
      ⨆ t : ℝ, |thresholdProcess c u r t| := by
  simp only [thresholdProcess_permutation]

/-- The finite weighted threshold path inhabits the very same bounded path
space used for the process-limit and statistic-transfer theorems. -/
noncomputable def weightedIndicatorPath {n : ℕ} (c : ℝ) (u r : Fin n → ℝ) :
    BoundedPath ℝ :=
  ⟨thresholdProcess c u r,
    memℓp_infty (by simpa only [Real.norm_eq_abs] using thresholdProcess_bounded c u r)⟩

theorem ks_eq_path_norm {n : ℕ} (c : ℝ) (u r : Fin n → ℝ) :
    (⨆ i : Option (Fin n), |groupedValue c u r i|) = ‖weightedIndicatorPath c u r‖ := by
  rw [← ks_eq_grouped_max, lp.norm_eq_ciSup]
  rfl

theorem cvm_eq_empirical_functional {n : ℕ} (c : ℝ) (u r : Fin n → ℝ) :
    groupedCvm c u r = CramerVonMises.cvmEmp u (weightedIndicatorPath c u r) := rfl

/-- Self-adjoint projection moves from coefficients to residuals: the
threshold sums computed from `Q z` are exactly the existing Gaussian
linear process. This is a deterministic identity for every `z`. -/
theorem thresholdProcess_eq_projected {n : ℕ} (u : Fin n → ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hsymm : ∀ x y, inner ℝ (Q x) y = inner ℝ x (Q y))
    (z : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    thresholdProcess (Real.sqrt (n : ℝ))⁻¹ u (fun i ↦ Q z i) t =
      linearProcess (projectedCoefficient u Q) (fun i (_ : Unit) ↦ z i) t () := by
  have hsum : (∑ i, threshold (u i) t * Q z i) =
      ∑ i, Q (indicatorVector u t) i * z i := by
    simpa [PiLp.inner_apply, RCLike.inner_apply, indicatorVector,
      mul_comm] using (hsymm (indicatorVector u t) z).symm
  unfold thresholdProcess
  rw [hsum, mul_sum]
  unfold linearProcess projectedCoefficient
  apply sum_congr rfl
  intro i _
  change _ = ((Real.sqrt (n : ℝ))⁻¹ * Q (indicatorVector u t) i) * z i
  ring

theorem weightedIndicatorPath_eq_projected_path {n : ℕ} (u : Fin n → ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hsymm : ∀ x y, inner ℝ (Q x) y = inner ℝ x (Q y))
    (z : EuclideanSpace ℝ (Fin n)) :
    weightedIndicatorPath (Real.sqrt (n : ℝ))⁻¹ u (fun i ↦ Q z i) =
      indicatorPath u Q (fun i (_ : Unit) ↦ z i) () := by
  ext t
  exact thresholdProcess_eq_projected u Q hsymm z t

theorem ks_eq_projected_path_norm {n : ℕ} (u : Fin n → ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hsymm : ∀ x y, inner ℝ (Q x) y = inner ℝ x (Q y))
    (z : EuclideanSpace ℝ (Fin n)) :
    (⨆ i : Option (Fin n), |groupedValue (Real.sqrt (n : ℝ))⁻¹ u (fun j ↦ Q z j) i|) =
      ‖indicatorPath u Q (fun i (_ : Unit) ↦ z i) ()‖ := by
  rw [ks_eq_path_norm, weightedIndicatorPath_eq_projected_path u Q hsymm z]

/-- Thus the corrected empirical CvM also equals the existing functional
of `indicatorPath`, not merely a new statistic with a similar formula. -/
theorem groupedCvm_eq_projected_functional {n : ℕ} (u : Fin n → ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hsymm : ∀ x y, inner ℝ (Q x) y = inner ℝ x (Q y))
    (z : EuclideanSpace ℝ (Fin n)) :
    groupedCvm (Real.sqrt (n : ℝ))⁻¹ u (fun i ↦ Q z i) =
      CramerVonMises.cvmEmp u (indicatorPath u Q (fun i (_ : Unit) ↦ z i) ()) := by
  unfold groupedCvm CramerVonMises.cvmEmp
  simp only [thresholdProcess_eq_projected u Q hsymm z, indicator_path_apply]

/-- A minimal exact counterexample to the old ungrouped reducer: opposite
residuals at the same ordering value give the identically zero process,
although the first ungrouped prefix has absolute value one. -/
theorem tied_opposite_residuals_counterexample :
    (⨆ t : ℝ, |thresholdProcess 1 (fun _ : Fin 2 ↦ 0) ![1, -1] t|) = 0 ∧
      |(![1, -1] : Fin 2 → ℝ) 0| = 1 := by
  have hzero (t : ℝ) : thresholdProcess 1 (fun _ : Fin 2 ↦ 0) ![1, -1] t = 0 := by
    simp [thresholdProcess, Fin.sum_univ_two]
  simp only [hzero, abs_zero, ciSup_const]
  norm_num

/-- The active forward smoothing window includes its own threshold. This
is a cardinality, not the number of additional future observations. -/
noncomputable def forwardWindow {n : ℕ} (u : Fin n → ℝ) (δ : ℝ) (i : Fin n) :
    Finset (Fin n) := by
  classical
  exact univ.filter (fun j ↦ i ≤ j ∧ u j - u i < δ)

/-- The prefix fast-path guard is valid precisely when no strict future
observation belongs to the active window. The anchor contributes one. -/
theorem forwardWindow_card_le_one_iff {n : ℕ} (u : Fin n → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (i : Fin n) :
    (forwardWindow u δ i).card ≤ 1 ↔ ∀ j, i < j → δ ≤ u j - u i := by
  classical
  constructor
  · intro h j hij
    by_contra hj
    have hself : i ∈ forwardWindow u δ i := by simp [forwardWindow, hδ]
    have hmem : j ∈ forwardWindow u δ i := by
      simp only [forwardWindow, mem_filter, mem_univ, true_and]
      exact ⟨hij.le, not_le.mp hj⟩
    have heq : i = j := (card_le_one.mp h) i hself j hmem
    exact (ne_of_lt hij) heq
  · intro h
    apply (card_le_card (s := forwardWindow u δ i) (t := {i}) ?_).trans (by simp)
    intro j hj
    have hji := (mem_filter.mp hj).2
    apply mem_singleton.mpr
    by_contra hne
    have hij : i < j := lt_of_le_of_ne hji.1 (Ne.symm hne)
    exact (not_lt_of_ge (h j hij)) hji.2

theorem future_in_window_forces_card_ge_two {n : ℕ} (u : Fin n → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (i j : Fin n) (hij : i < j) (hgap : u j - u i < δ) :
    2 ≤ (forwardWindow u δ i).card := by
  have hnot : ¬ (forwardWindow u δ i).card ≤ 1 := by
    intro h
    exact (not_lt_of_ge ((forwardWindow_card_le_one_iff u hδ i).mp h j hij)) hgap
  omega

/-- Generic finite-smoothing fast-path theorem. Every past weight is one;
every future weight is zero when the corrected window count is at most one.
The interior shape of the smoothing function does not enter this result. -/
theorem finite_smoothing_eq_prefix_of_singleton_windows {n : ℕ}
    (σ : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hleft : ∀ x, x ≤ 0 → σ x = 1) (hright : ∀ x, δ ≤ x → σ x = 0)
    (u r : Fin n → ℝ) (hu : Monotone u)
    (hwindow : ∀ i, (forwardWindow u δ i).card ≤ 1) (i : Fin n) :
    (∑ j, σ (u j - u i) * r j) = ∑ j ∈ univ.filter (fun j ↦ j ≤ i), r j := by
  classical
  rw [sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases hji : j ≤ i
  · rw [hleft _ (sub_nonpos.mpr (hu hji)), ite_eq_left hji, one_mul]
  · have hij : i < j := not_le.mp hji
    have hgap := (forwardWindow_card_le_one_iff u hδ i).mp (hwindow i) j hij
    rw [hright _ hgap, ite_eq_right hji, zero_mul]

end TiedIndicatorStatistics
end ResidualProcesses
