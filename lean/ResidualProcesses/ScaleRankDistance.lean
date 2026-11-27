import ResidualProcesses.ScaleRankReference

/-! Quantitative stability of the within-test scale rank under replacement
of its primary row. Integer rank spacing prevents a factor B loss after
normalisation, even when the reference count grows arbitrarily quickly. -/

open MeasureTheory ProbabilityTheory Finset

namespace ResidualProcesses
namespace ScaleRankDistance

open DataDrivenRanks FiniteRankCalibration ScaleRankStability

variable {R J : Type*} [Fintype R] [Fintype J] [Nonempty J]

/-- Difference of two finite event counts is bounded by the number of
changed indicators. -/
theorem count_difference (p q : R → Prop) [DecidablePred p] [DecidablePred q] :
    |((univ.filter p).card : ℝ)-(univ.filter q).card| ≤
      ((univ.filter (fun i ↦ p i ≠ q i)).card : ℝ) := by
  classical
  simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  by_cases hp : p i <;> by_cases hq : q i <;> simp [hp,hq]

/-- Finite minima inherit a common perturbation bound. -/
theorem inf_difference (a b : J → ℝ) (d : ℝ) (h : ∀ j, |a j-b j| ≤ d) :
    |univ.inf' univ_nonempty a-univ.inf' univ_nonempty b| ≤ d := by
  obtain ⟨i,hi,hei⟩ := Finset.exists_mem_eq_inf' univ_nonempty a
  obtain ⟨j,hj,hej⟩ := Finset.exists_mem_eq_inf' univ_nonempty b
  have h1 := Finset.inf'_le a hj
  have h2 := Finset.inf'_le b hi
  have h3 := abs_le.mp (h i)
  have h4 := abs_le.mp (h j)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Integer scores with fibres bounded by g have at most g(2d+1) rows
in a window of radius d. -/
theorem integer_window_count (f : R → ℕ) (g : ℕ)
    (hg : ∀ k, (univ.filter (fun i ↦ f i=k)).card ≤ g) (m d : ℕ) :
    (univ.filter (fun i ↦ |(f i : ℝ)-(m : ℝ)| ≤ d)).card ≤ g*(2*d+1) := by
  classical
  have hsub : univ.filter (fun i ↦ |(f i : ℝ)-(m : ℝ)| ≤ d) ⊆
      (Finset.Icc (m-d) (m+d)).biUnion (fun k ↦ univ.filter (fun i ↦ f i=k)) := by
    intro i hi
    have hh := abs_le.mp (show |(f i : ℝ)-(m : ℝ)| ≤ d by simpa using hi)
    have hlo : m ≤ f i+d := by exact_mod_cast (show (m : ℝ) ≤ f i+d by linarith)
    have hhi : f i ≤ m+d := by exact_mod_cast (show (f i : ℝ) ≤ m+d by linarith)
    apply Finset.mem_biUnion.mpr
    exact ⟨f i,Finset.mem_Icc.mpr ⟨by omega,hhi⟩,by simp⟩
  calc
    _ ≤ ((Finset.Icc (m-d) (m+d)).biUnion (fun k ↦ univ.filter (fun i ↦ f i=k))).card := card_le_card hsub
    _ ≤ ∑ k ∈ Finset.Icc (m-d) (m+d), (univ.filter (fun i ↦ f i=k)).card := card_biUnion_le
    _ ≤ ∑ _ ∈ Finset.Icc (m-d) (m+d), g := sum_le_sum (fun k hk ↦ hg k)
    _ = (Finset.Icc (m-d) (m+d)).card*g := by simp
    _ ≤ (2*d+1)*g := Nat.mul_le_mul_right _ (by rw [Nat.card_Icc]; omega)
    _ = _ := Nat.mul_comm _ _

/-- Every minimum marginal rank is an integer, with the already derived
finite-column bound on the size of each integer fibre. -/
theorem scale_score_integer (T : R → J → ℝ) : ∃ f : R → ℕ, ∀ b, scaleScore T b=(f b : ℝ) := by
  classical
  have hh b : ∃ k : ℕ, scaleScore T b=(k : ℝ) := by
    obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_inf' univ_nonempty
      (fun j ↦ (rank (fun b ↦ -T b j) b : ℝ))
    exact ⟨rank (fun b ↦ -T b j) b,he⟩
  choose f hf using hh
  exact ⟨f,hf⟩

/-- A perturbed primary score and uniformly perturbed reference scores
can change the final rank only inside one integer score window. -/
theorem rank_distance_integer (a : R → ℝ) (f : R → ℕ) (b₀ : R) (d g : ℕ)
    (hg : ∀ k, (univ.filter (fun i ↦ f i=k)).card ≤ g)
    (h0 : |a b₀-(f b₀ : ℝ)| ≤ d)
    (hr : ∀ i, i ≠ b₀ → |a i-(f i : ℝ)| ≤ 1) :
    |(rank a b₀ : ℝ)-(rank (fun i ↦ (f i : ℝ)) b₀ : ℝ)| ≤ g*(2*d+3) := by
  classical
  have hc := count_difference (fun i ↦ a i ≤ a b₀) (fun i ↦ (f i : ℝ) ≤ f b₀)
  have hsub : univ.filter (fun i ↦ (a i ≤ a b₀) ≠ ((f i : ℝ) ≤ f b₀)) ⊆
      univ.filter (fun i ↦ |(f i : ℝ)-(f b₀ : ℝ)| ≤ (d+1 : ℕ)) := by
    intro i hi
    have hh : (a i ≤ a b₀) ≠ ((f i : ℝ) ≤ f b₀) := by simpa using hi
    have hine : i ≠ b₀ := by intro he; subst i; exact hh (propext (by simp))
    have hri := abs_le.mp (hr i hine)
    have hh0 := abs_le.mp h0
    simp only [mem_filter,mem_univ,true_and]
    apply abs_le.mpr
    by_cases hle : (f i : ℝ) ≤ f b₀
    · have ha : ¬a i ≤ a b₀ := by intro he; exact hh (propext ⟨fun _ ↦ hle,fun _ ↦ he⟩)
      push_neg at ha
      constructor <;> push_cast <;> linarith
    · have ha : a i ≤ a b₀ := by
        by_contra he
        exact hh (propext ⟨fun h ↦ (he h).elim,fun h ↦ (hle h).elim⟩)
      push_neg at hle
      constructor <;> push_cast <;> linarith
  have hcard := (card_le_card hsub).trans (integer_window_count f g hg (f b₀) (d+1))
  have hcardR : ((univ.filter (fun i ↦ (a i ≤ a b₀) ≠ ((f i : ℝ) ≤ f b₀))).card : ℝ) ≤
      (g : ℝ)*(2*(d : ℝ)+3) := by exact_mod_cast (by omega :
        (univ.filter (fun i ↦ (a i ≤ a b₀) ≠ ((f i : ℝ) ≤ f b₀))).card ≤ g*(2*d+3))
  exact hc.trans hcardR

/-- The primary marginal rank is the usual plus-one count. -/
theorem primary_rank (B : ℕ) (x : J → ℝ) (v : Fin B → J → ℝ) (j : J) :
    rank (fun b ↦ -array B x v b j) 0=1+(univ.filter (fun b ↦ x j ≤ v b j)).card := by
  classical
  simp only [rank,Finset.card_filter,Fin.sum_univ_succ,array,Fin.cons_zero,Fin.cons_succ,neg_le_neg_iff,le_refl,ite_true]

/-- A reference marginal rank changes by at most one on replacing the
primary, regardless of how far that primary moved. -/
theorem reference_rank_distance (B : ℕ) (x y : J → ℝ) (v : Fin B → J → ℝ)
    (b : Fin B) (j : J) :
    |(rank (fun i ↦ -array B x v i j) b.succ : ℝ)-
      (rank (fun i ↦ -array B y v i j) b.succ : ℝ)| ≤ 1 := by
  classical
  simp only [rank,card_filter,Fin.sum_univ_succ,array,Fin.cons_zero,Fin.cons_succ,neg_le_neg_iff]
  by_cases hx : v b j ≤ x j <;> by_cases hy : v b j ≤ y j <;> simp [hx,hy]

/-- Primary marginal-rank changes are bounded by nearby reference rows
when the primary coupling error is small. -/
theorem primary_rank_distance (B : ℕ) (x y : J → ℝ) (v : Fin B → J → ℝ)
    (r : ℝ) (j : J) (he : |x j-y j| ≤ r) :
    |(rank (fun i ↦ -array B x v i j) 0 : ℝ)-
      (rank (fun i ↦ -array B y v i j) 0 : ℝ)| ≤
      ((univ.filter (fun b ↦ |y j-v b j| ≤ r)).card : ℝ) := by
  classical
  rw [primary_rank,primary_rank]
  push_cast
  have hc := count_difference (fun b ↦ x j ≤ v b j) (fun b ↦ y j ≤ v b j)
  have hsub : univ.filter (fun b ↦ (x j ≤ v b j) ≠ (y j ≤ v b j)) ⊆
      univ.filter (fun b ↦ |y j-v b j| ≤ r) := by
    intro b hb
    have hh : (x j ≤ v b j) ≠ (y j ≤ v b j) := by simpa using hb
    have hs := StatisticReplacement.changed_comparison_subset (fun _ : Unit ↦ x j)
      (fun _ ↦ y j) (fun _ ↦ v b j) r (a := ()) hh
    have hnear := hs.resolve_left (not_lt_of_ge he)
    simpa using hnear
  have hcard : ((univ.filter (fun b ↦ (x j ≤ v b j) ≠ (y j ≤ v b j))).card : ℝ) ≤
      (univ.filter (fun b ↦ |y j-v b j| ≤ r)).card := Nat.cast_le.mpr (card_le_card hsub)
  convert hc.trans hcard using 1 <;> congr 1 <;> ring

/-- The final unnormalised rank difference is controlled by the total
number of nearby reference coordinates. No independence across scales is
needed. The Gaussian reference's distinct marginal values supply hV. -/
theorem scale_rank_distance (B : ℕ) (x y : J → ℝ) (v : Fin B → J → ℝ)
    (hV : ∀ j, Function.Injective (fun b ↦ array B y v b j))
    (r : ℝ) (he : ∀ j, |x j-y j| ≤ r) :
    let d := ∑ j, (univ.filter (fun b ↦ |y j-v b j| ≤ r)).card
    |(rank (scaleScore (array B x v)) 0 : ℝ)-(rank (scaleScore (array B y v)) 0 : ℝ)| ≤
      (Fintype.card J : ℝ)*(2*(d : ℝ)+3) := by
  classical
  intro d
  obtain ⟨f,hf⟩ := scale_score_integer (array B y v)
  have hgf k : (univ.filter (fun i ↦ f i=k)).card ≤ Fintype.card J := by
    have ht := scale_score_ties (array B y v) hV (k : ℝ)
    simpa only [tieClass,hf,Nat.cast_inj] using ht
  have hzero : |scaleScore (array B x v) 0-(f 0 : ℝ)| ≤ d := by
    rw [← hf]
    apply inf_difference
    intro j
    have hh := primary_rank_distance B x y v r j (he j)
    apply hh.trans
    apply Nat.cast_le.mpr
    exact Finset.single_le_sum (f := fun j ↦ (univ.filter (fun b ↦ |y j-v b j| ≤ r)).card) (fun i hi ↦ Nat.zero_le _) (Finset.mem_univ j)
  have href i (hi : i ≠ 0) : |scaleScore (array B x v) i-(f i : ℝ)| ≤ 1 := by
    rw [← hf]
    refine Fin.cases (fun hh ↦ (hh rfl).elim) (fun b _ ↦ ?_) i hi
    exact inf_difference _ _ 1 (fun j ↦ reference_rank_distance B x y v b j)
  have hh := rank_distance_integer (scaleScore (array B x v)) f 0 d (Fintype.card J) hgf hzero href
  simpa only [← hf] using hh

end ScaleRankDistance
end ResidualProcesses
