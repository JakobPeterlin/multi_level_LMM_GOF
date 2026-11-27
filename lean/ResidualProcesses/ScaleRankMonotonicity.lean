import ResidualProcesses.ScaleRankReference

/-! Shrinking only the primary row of a single GOF statistic cannot lower
its symmetrically calibrated within-test scale p-value. The result includes
ties and every fixed bootstrap size. -/
open Finset MeasureTheory ProbabilityTheory
set_option autoImplicit false
namespace ResidualProcesses
namespace ScaleRankMonotonicity
open DataDrivenRanks FiniteRankCalibration ScaleRankStability
variable {R J : Type*} [Fintype R] [Fintype J] [Nonempty J]

/-- Smaller primary statistics give larger primary marginal ranks. -/
theorem primary_marginal (A B : R → J → ℝ) (b₀ : R)
    (h₀ : ∀ j, A b₀ j ≤ B b₀ j) (hother : ∀ b, b≠b₀ → A b=B b) (j : J) :
    rank (fun b ↦ -B b j) b₀ ≤ rank (fun b ↦ -A b j) b₀ := by
  unfold rank
  apply Finset.card_le_card
  intro b hb
  simp only [mem_filter,mem_univ,true_and,neg_le_neg_iff] at hb ⊢
  by_cases h : b=b₀
  · subst b
    exact le_rfl
  · rw [hother b h]
    exact (h₀ j).trans hb

/-- Smaller primary statistics give smaller reference marginal ranks. -/
theorem reference_marginal (A B : R → J → ℝ) (b₀ : R)
    (h₀ : ∀ j, A b₀ j ≤ B b₀ j) (hother : ∀ b, b≠b₀ → A b=B b)
    (b : R) (hb : b≠b₀) (j : J) :
    rank (fun i ↦ -A i j) b ≤ rank (fun i ↦ -B i j) b := by
  unfold rank
  apply Finset.card_le_card
  intro i hi
  simp only [mem_filter,mem_univ,true_and,neg_le_neg_iff] at hi ⊢
  rw [hother b hb] at hi
  by_cases h : i=b₀
  · subst i
    exact hi.trans (h₀ j)
  · rwa [hother i h] at hi

theorem score_le (a b : J → ℝ) (h : ∀ j, a j ≤ b j) :
    univ.inf' univ_nonempty a ≤ univ.inf' univ_nonempty b := by
  apply Finset.le_inf'
  intro j hj
  exact (Finset.inf'_le _ hj).trans (h j)

/-- Both directions of marginal-rank change persist after taking the
minimum over smoothing scales within the same statistic. -/
theorem score_bounds (A B : R → J → ℝ) (b₀ : R)
    (h₀ : ∀ j, A b₀ j ≤ B b₀ j) (hother : ∀ b, b≠b₀ → A b=B b) :
    scaleScore B b₀ ≤ scaleScore A b₀ ∧ ∀ b, b≠b₀ → scaleScore A b ≤ scaleScore B b := by
  constructor
  · apply score_le
    intro j
    exact_mod_cast primary_marginal A B b₀ h₀ hother j
  · intro b hb
    apply score_le
    intro j
    exact_mod_cast reference_marginal A B b₀ h₀ hother b hb j

/-- Full symmetric scale-selection p-value monotonicity, including ties. -/
theorem rank_mono (A B : R → J → ℝ) (b₀ : R)
    (h₀ : ∀ j, A b₀ j ≤ B b₀ j) (hother : ∀ b, b≠b₀ → A b=B b) :
    rank (scaleScore B) b₀ ≤ rank (scaleScore A) b₀ := by
  obtain ⟨hp,hr⟩ := score_bounds A B b₀ h₀ hother
  unfold rank
  apply Finset.card_le_card
  intro b hb
  simp only [mem_filter,mem_univ,true_and] at hb ⊢
  by_cases h : b=b₀
  · subst b
    exact le_rfl
  · exact (hr b h).trans (hb.trans hp)

/-- With all reference rows unchanged, pointwise shrinking of the primary
can only remove rejection events for this one GOF test. -/
theorem array_rejection_subset (B k : ℕ) (x y : J → ℝ) (v : Fin B → J → ℝ)
    (hxy : ∀ j, x j ≤ y j) :
    rank (scaleScore (array B x v)) 0 ≤ k → rank (scaleScore (array B y v)) 0 ≤ k := by
  apply le_trans _
  apply rank_mono _ _ 0 hxy
  intro b hb
  revert hb
  refine Fin.cases ?_ (fun j hj ↦ rfl) b
  intro h
  exact False.elim (h rfl)

/-- The finite iid reference upper bound transfers to a coordinatewise
smaller coupled primary, for any finite scale collection and bootstrap size. -/
theorem conservative_product {D : Type*} [MeasurableSpace D]
    (ν : Measure D) [IsProbabilityMeasure ν] (X T : D → J → ℝ) (hT : Measurable T)
    (hatom : ∀ j, NullSingletonClass (ν.map (fun d ↦ T d j)))
    (hXT : ∀ d j, X d j ≤ T d j) (B k : ℕ) (hk : k ≤ B+1) :
    (B+1 : ℕ)*(ν.prod (Measure.pi (fun _ : Fin B ↦ ν))).real
      {z | rank (scaleScore (array B (X z.1) (fun b ↦ T (z.2 b)))) 0 ≤ k} ≤ (k : ℝ) := by
  have hh := (ScaleRankReference.product_reference_bounds ν T hT hatom B k hk).2
  apply le_trans _ hh
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply measureReal_mono
  · intro z hz
    exact array_rejection_subset B k (X z.1) (T z.1) (fun b ↦ T (z.2 b)) (hXT z.1) hz
  · finiteness
end ScaleRankMonotonicity
end ResidualProcesses
