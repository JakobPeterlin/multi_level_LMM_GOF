import Mathlib

/-! Finite-sample calibration of the data-driven scale of the Biometrika draft
(paper1_A, supplement Section S7, Lemmas S-exchangeable and S-ties).

For values `M : ι → ℝ` on a finite index set, the rank of `b` is the number of
indices with value at most `M b` (itself included).  The combined
Monte Carlo `p`-value of the min-`p` rule is `rank M 0 / (B+1)`.  We prove:

* at most `k` indices have rank at most `k` (so the rank-based `p`-value is
  super-uniform under exchangeability);
* if every tie class has at most `g` members, at least `k + 1 − g` indices
  have rank at most `k`;
* for the min-`p` rule, `M b = min_c p b c` with `b ↦ p b c` injective for
  each scale `c`, every tie class has at most `|C|` members;
* under exchangeability of the law of `M` (invariance under every
  permutation of the indices), `(k + 1 − g)/(B+1) ≤ P(rank M b₀ ≤ k) ≤ k/(B+1)`. -/

open Finset MeasureTheory
open scoped BigOperators ENNReal

namespace ResidualProcesses
namespace DataDrivenRanks

variable {ι : Type*} [Fintype ι]

/-- The rank of `b`: the number of indices whose value is at most `M b`. -/
noncomputable def rank (M : ι → ℝ) (b : ι) : ℕ := (univ.filter (fun b' ↦ M b' ≤ M b)).card

/-- The indices of rank at most `k`. -/
noncomputable def lowRanks (M : ι → ℝ) (k : ℕ) : Finset ι := univ.filter (fun b ↦ rank M b ≤ k)

theorem rank_pos (M : ι → ℝ) (b : ι) : 1 ≤ rank M b := by
  unfold rank
  apply Finset.card_pos.mpr
  exact ⟨b, by simp⟩

/-- **Upper bound**: at most `k` indices have rank at most `k`. -/
theorem card_lowRanks_le (M : ι → ℝ) (k : ℕ) : (lowRanks M k).card ≤ k := by
  by_cases hA : (lowRanks M k).Nonempty
  · obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image (lowRanks M k) M hA
    have hbk : rank M b ≤ k := by simpa [lowRanks] using hb
    have hsub : lowRanks M k ⊆ univ.filter (fun b' ↦ M b' ≤ M b) := by
      intro b' hb'
      simp only [mem_filter, mem_univ, true_and]
      exact hmax b' hb'
    exact (card_le_card hsub).trans hbk
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    simp

/-- The tie class of the value `v`. -/
noncomputable def tieClass (M : ι → ℝ) (v : ℝ) : Finset ι := univ.filter (fun b ↦ M b = v)

/-- **Lower bound with ties**: if every tie class has at most `g` members and
`k ≤ |ι|`, then at least `k + 1 − g` indices have rank at most `k`. -/
theorem card_lowRanks_ge [Nonempty ι] (M : ι → ℝ) (k g : ℕ) (hk : k ≤ Fintype.card ι)
    (hg : ∀ v, (tieClass M v).card ≤ g) :
    k + 1 ≤ (lowRanks M k).card + g := by
  classical
  have hg1 : 1 ≤ g := by
    have hb : (Classical.arbitrary ι) ∈ tieClass M (M (Classical.arbitrary ι)) := by
      simp [tieClass]
    have := (Finset.card_pos.mpr ⟨_, hb⟩).trans_le (hg _)
    omega
  by_cases hhigh : (univ.filter (fun b ↦ k < rank M b)).Nonempty
  · obtain ⟨b₀, hb₀, hmin⟩ := Finset.exists_min_image _ M hhigh
    have hb₀k : k < rank M b₀ := by simpa using hb₀
    -- every index with a strictly smaller value than `M b₀` has rank at most `k`
    have hsub : univ.filter (fun b ↦ M b < M b₀) ⊆ lowRanks M k := by
      intro b hb
      simp only [mem_filter, mem_univ, true_and] at hb
      simp only [lowRanks, mem_filter, mem_univ, true_and]
      by_contra hcon
      have hb' : b ∈ univ.filter (fun b ↦ k < rank M b) := by
        simp only [mem_filter, mem_univ, true_and]; omega
      have := hmin b hb'
      linarith
    -- the indices with value at most `M b₀` split into those below and the tie class
    have hsplit : (univ.filter (fun b' ↦ M b' ≤ M b₀)).card =
        (univ.filter (fun b ↦ M b < M b₀)).card + (tieClass M (M b₀)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext b
        simp only [mem_filter, mem_univ, true_and, mem_union, tieClass]
        constructor
        · intro h
          rcases lt_or_eq_of_le h with h' | h'
          · exact Or.inl h'
          · exact Or.inr h'
        · rintro (h | h)
          · exact h.le
          · exact h.le
      · rw [Finset.disjoint_left]
        intro b hb hb'
        simp only [mem_filter, mem_univ, true_and, tieClass] at hb hb'
        linarith
    have hrank : rank M b₀ = (univ.filter (fun b' ↦ M b' ≤ M b₀)).card := rfl
    have h1 := card_le_card hsub
    have h2 := hg (M b₀)
    omega
  · -- every index has rank at most `k`
    have hall : lowRanks M k = univ := by
      ext b
      simp only [lowRanks, mem_filter, mem_univ, true_and, iff_true]
      by_contra h
      exact hhigh ⟨b, by simp only [mem_filter, mem_univ, true_and]; omega⟩
    rw [hall, Finset.card_univ]
    omega

/-- **Tie classes of the min-`p` rule**: with `M b = min_{c ∈ C} p b c` and
`b ↦ p b c` injective for every `c`, every tie class has at most `|C|` members. -/
theorem tieClass_card_le_of_min {γ : Type*} (C : Finset γ) (hC : C.Nonempty)
    (p : ι → γ → ℝ) (hinj : ∀ c ∈ C, Function.Injective (fun b ↦ p b c)) (v : ℝ) :
    (tieClass (fun b ↦ C.inf' hC (p b)) v).card ≤ C.card := by
  classical
  -- to each index of the tie class assign a scale attaining its minimum
  have hattain : ∀ b, ∃ c ∈ C, C.inf' hC (p b) = p b c := fun b ↦
    Finset.exists_mem_eq_inf' hC (p b)
  choose f hfC hf using hattain
  apply Finset.card_le_card_of_injOn f
  · intro b _
    exact hfC b
  · intro b hb b' hb' hbb'
    simp only [coe_filter, tieClass, mem_univ, true_and, Set.mem_setOf_eq] at hb hb'
    have h1 : p b (f b) = v := by rw [← hf b]; exact hb
    have h2 : p b' (f b') = v := by rw [← hf b']; exact hb'
    have hc : f b = f b' := hbb'
    apply hinj (f b) (hfC b)
    show p b (f b) = p b' (f b)
    rw [h1, hc, h2]

/-! ### Exchangeability -/

/-- The rank of `b` is a measurable function of the value vector. -/
theorem measurable_rank [MeasurableSpace ι] (b : ι) :
    Measurable (fun M : ι → ℝ ↦ rank M b) := by
  have heq : (fun M : ι → ℝ ↦ rank M b) =
      fun M ↦ ∑ b', if M b' ≤ M b then 1 else 0 := by
    funext M
    unfold rank
    rw [Finset.card_filter]
  rw [heq]
  apply Finset.measurable_sum
  intro b' _
  exact Measurable.ite (measurableSet_le (measurable_pi_apply b') (measurable_pi_apply b))
    measurable_const measurable_const

theorem measurableSet_lowRank [MeasurableSpace ι] (b : ι) (k : ℕ) :
    MeasurableSet {M : ι → ℝ | rank M b ≤ k} :=
  measurableSet_le (measurable_rank b) measurable_const

/-- Relabelling the indices by a bijection relabels the ranks. -/
theorem rank_comp (M : ι → ℝ) (σ : Equiv.Perm ι) (b : ι) :
    rank (M ∘ σ) b = rank M (σ b) := by
  unfold rank
  apply Finset.card_bij (fun b' _ ↦ σ b')
  · intro b' hb'
    simpa using hb'
  · intro b₁ _ b₂ _ h
    exact σ.injective h
  · intro b' hb'
    refine ⟨σ.symm b', ?_, by simp⟩
    simpa using hb'

/-- **Exchangeable ranks**: if the law `μ` of the value vector is invariant
under every permutation of the indices, then for every `b₀` and `k`,
`(k + 1 − g) ≤ |ι| · μ{rank ≤ k} ≤ k`, where `g` bounds the tie classes
almost everywhere and `k ≤ |ι|`.  In particular the rank-based `p`-value
`rank/|ι|` is super-uniform: `μ{rank M b₀ ≤ k} ≤ k/|ι|`. -/
theorem exchangeable_rank_bounds [MeasurableSpace ι] [MeasurableSingletonClass ι] [Nonempty ι]
    (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ]
    (hex : ∀ σ : Equiv.Perm ι, μ.map (fun M ↦ M ∘ σ) = μ)
    (b₀ : ι) (k g : ℕ) (hk : k ≤ Fintype.card ι)
    (hg : ∀ᵐ M ∂μ, ∀ v, (tieClass M v).card ≤ g) :
    ((k : ℝ≥0∞) + 1) ≤ (Fintype.card ι : ℝ≥0∞) * μ {M | rank M b₀ ≤ k} + g ∧
      (Fintype.card ι : ℝ≥0∞) * μ {M | rank M b₀ ≤ k} ≤ k := by
  classical
  -- all indices have the same rank law
  have hsame : ∀ b, μ {M | rank M b ≤ k} = μ {M | rank M b₀ ≤ k} := by
    intro b
    have hmeas := measurableSet_lowRank (ι := ι) b₀ k
    have hmap := hex (Equiv.swap b₀ b)
    have hpre : (fun M : ι → ℝ ↦ M ∘ Equiv.swap b₀ b) ⁻¹' {M | rank M b₀ ≤ k} =
        {M | rank M b ≤ k} := by
      ext M
      simp only [Set.mem_preimage, Set.mem_setOf_eq, rank_comp, Equiv.swap_apply_left]
    have hm : Measurable (fun M : ι → ℝ ↦ M ∘ Equiv.swap b₀ b) :=
      measurable_pi_iff.mpr (fun b' ↦ measurable_pi_apply _)
    calc μ {M | rank M b ≤ k} = μ ((fun M : ι → ℝ ↦ M ∘ Equiv.swap b₀ b) ⁻¹' {M | rank M b₀ ≤ k}) := by
          rw [hpre]
      _ = (μ.map (fun M ↦ M ∘ Equiv.swap b₀ b)) {M | rank M b₀ ≤ k} := by
          rw [Measure.map_apply hm hmeas]
      _ = μ {M | rank M b₀ ≤ k} := by rw [hmap]
  -- the expected number of low ranks
  have hsum : ∑ b, μ {M | rank M b ≤ k} = ∫⁻ M, ((lowRanks M k).card : ℝ≥0∞) ∂μ := by
    have heq : ∀ M, ((lowRanks M k).card : ℝ≥0∞) =
        ∑ b, Set.indicator {M : ι → ℝ | rank M b ≤ k} (fun _ ↦ (1 : ℝ≥0∞)) M := by
      intro M
      unfold lowRanks
      rw [Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : rank M b ≤ k <;> simp [h]
    simp_rw [heq]
    rw [lintegral_finset_sum]
    · apply Finset.sum_congr rfl
      intro b _
      rw [lintegral_indicator_const (measurableSet_lowRank b k), one_mul]
    · intro b _
      exact measurable_const.indicator (measurableSet_lowRank b k)
  have hconst : ∑ b, μ {M | rank M b ≤ k} = (Fintype.card ι : ℝ≥0∞) * μ {M | rank M b₀ ≤ k} := by
    rw [Finset.sum_congr rfl (fun b _ ↦ hsame b)]
    simp
  constructor
  · -- lower bound: `k + 1 ≤ card (lowRanks M k) + g` almost everywhere
    have hae : ∀ᵐ M ∂μ, ((k : ℝ≥0∞) + 1) ≤ ((lowRanks M k).card : ℝ≥0∞) + g := by
      filter_upwards [hg] with M hM
      have := card_lowRanks_ge M k g hk hM
      exact_mod_cast this
    have hint : ∫⁻ M, ((k : ℝ≥0∞) + 1) ∂μ ≤ ∫⁻ M, (((lowRanks M k).card : ℝ≥0∞) + g) ∂μ :=
      lintegral_mono_ae hae
    rw [lintegral_const, lintegral_add_right _ measurable_const, lintegral_const] at hint
    simp only [measure_univ, mul_one] at hint
    rw [← hconst, hsum]
    exact hint
  · -- upper bound: `card (lowRanks M k) ≤ k` everywhere
    rw [← hconst, hsum]
    calc ∫⁻ M, ((lowRanks M k).card : ℝ≥0∞) ∂μ ≤ ∫⁻ M, (k : ℝ≥0∞) ∂μ := by
          apply lintegral_mono
          intro M
          exact Nat.cast_le.mpr (card_lowRanks_le M k)
      _ = k := by rw [lintegral_const, measure_univ, mul_one]

end DataDrivenRanks
end ResidualProcesses
