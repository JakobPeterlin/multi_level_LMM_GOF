import ResidualProcesses.ScaleRankProbability

/-! Deterministic and probability bounds for power of smoothing-scale
selection within one GOF statistic. No selection across diagnostics is used. -/
open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
set_option autoImplicit false
namespace ResidualProcesses
namespace ScaleRankPower
open DataDrivenRanks FiniteRankCalibration ScaleRankStability ScaleRankProbability
variable {R J : Type*} [Fintype R] [Fintype J] [Nonempty J]

/-- At most J*k rows can have a minimum marginal rank at most k,
without continuity, independence or a no-ties premise. -/
theorem low_score_count (A : R → J → ℝ) (k : ℕ) :
    (univ.filter (fun b ↦ scaleScore A b ≤ (k : ℝ))).card ≤ Fintype.card J*k := by
  classical
  have hs : univ.filter (fun b ↦ scaleScore A b ≤ (k : ℝ)) ⊆
      univ.biUnion (fun j ↦ lowRanks (fun b ↦ -A b j) k) := by
    intro b hb
    obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_inf' univ_nonempty
      (fun j ↦ (rank (fun b ↦ -A b j) b : ℝ))
    have hk : rank (fun b ↦ -A b j) b ≤ k := by
      have hh : scaleScore A b ≤ (k : ℝ) := (mem_filter.mp hb).2
      change univ.inf' univ_nonempty _ ≤ (k : ℝ) at hh
      rw [he] at hh
      exact_mod_cast hh
    exact mem_biUnion.mpr ⟨j,hj,by simpa only [lowRanks,mem_filter,mem_univ,true_and] using hk⟩
  apply (card_le_card hs).trans
  apply (card_biUnion_le).trans
  calc
    (∑ j : J, (lowRanks (fun b ↦ -A b j) k).card) ≤ ∑ _j : J, k :=
      sum_le_sum (fun j hj ↦ card_lowRanks_le _ k)
    _ = _ := by simp

/-- One powerful scale suffices for the growing-reference-count rank bound. -/
theorem rank_le_marginal (A : R → J → ℝ) (b : R) (j : J) :
    rank (scaleScore A) b ≤ Fintype.card J*rank (fun i ↦ -A i j) b := by
  apply le_trans _ (low_score_count A (rank (fun i ↦ -A i j) b))
  apply card_le_card
  intro i hi
  simp only [rank,mem_filter,mem_univ,true_and] at hi ⊢
  exact hi.trans (Finset.inf'_le _ (mem_univ j))

/-- The actual plus-one marginal count is explicit, including ties. -/
theorem primary_count (B : ℕ) (x : J → ℝ) (v : Fin B → J → ℝ) (j : J) :
    rank (fun b ↦ -array B x v b j) 0=
      1+(univ.filter (fun b ↦ x j ≤ v b j)).card := by
  classical
  simp only [rank,card_filter,Fin.sum_univ_succ,array,Fin.cons_zero,Fin.cons_succ,
    neg_le_neg_iff,le_refl,ite_true]

/-- Exceedances of a large primary are bounded by reference tails at any
fixed cutoff, so no maximum over reference draws is needed. -/
theorem rank_cutoff (B : ℕ) (x : J → ℝ) (v : Fin B → J → ℝ)
    (j : J) (K : ℝ) (hx : K < x j) :
    rank (scaleScore (array B x v)) 0 ≤
      Fintype.card J*(1+(univ.filter (fun b ↦ K < v b j)).card) := by
  apply (rank_le_marginal _ 0 j).trans
  rw [primary_count]
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_left
  apply card_le_card
  intro b hb
  simp only [mem_filter,mem_univ,true_and] at hb ⊢
  exact hx.trans_le hb

/-- Power bound valid for arbitrary dependence among reference draws and
between the observed and reference statistics; only marginal tails enter. -/
theorem nonrejection_bound {D : Type*} [MeasurableSpace D]
    (P : Measure D) [IsProbabilityMeasure P] (B : ℕ)
    (X : D → J → ℝ) (V : D → Fin B → J → ℝ) (hV : Measurable V)
    (j : J) (K α η : ℝ) (hα : 0 < α) (hη : 0 ≤ η)
    (hVtail : ∀ b, P.real {z | K < V z b j} ≤ η) :
    P.real {z | α < (rank (scaleScore (array B (X z) (V z))) 0 : ℝ)/(B+1 : ℕ)} ≤
      P.real {z | X z j ≤ K}+(Fintype.card J : ℝ)*(1/(B+1 : ℕ)+η)/α := by
  classical
  let S := fun b : Fin B ↦ {z : D | K < V z b j}
  have hS b : MeasurableSet (S b) := by dsimp [S]; measurability
  let d := indicatorCount S
  obtain ⟨hdi,hde⟩ := indicator_count_integral P S hS
  have hdmean : (∫ z, d z ∂P) ≤ (B : ℝ)*η := by
    change (∫ z, indicatorCount S z ∂P) ≤ _
    rw [hde]
    exact (sum_le_sum (fun b hb ↦ hVtail b)).trans_eq (by simp)
  let f := fun z ↦ (Fintype.card J : ℝ)*(1+d z)/(B+1 : ℕ)
  have hfi : Integrable f P := ((integrable_const 1).add hdi).const_mul _ |>.div_const _
  have hN : (0 : ℝ)<(B+1 : ℕ) := by positivity
  have hfn z : 0 ≤ f z := by dsimp [f,d,indicatorCount]; positivity
  have hfmean : (∫ z, f z ∂P) ≤ (Fintype.card J : ℝ)*(1/(B+1 : ℕ)+η) := by
    dsimp only [f]
    rw [integral_div,integral_const_mul,integral_add (integrable_const 1) hdi]
    simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    apply (le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hdmean) (Nat.cast_nonneg _)) hN.le))
    apply (div_le_iff₀ hN).mpr
    have he : (1/(B+1 : ℕ)+η)*(B+1 : ℕ)=1+η*(B+1 : ℕ) := by field_simp
    rw [mul_assoc,he]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    push_cast
    nlinarith
  have htail : P.real {z | α ≤ f z} ≤ (Fintype.card J : ℝ)*(1/(B+1 : ℕ)+η)/α := by
    apply (le_div_iff₀ hα).mpr
    rw [mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hfn) hfi α).trans hfmean
  have hs : {z | α < (rank (scaleScore (array B (X z) (V z))) 0 : ℝ)/(B+1 : ℕ)} ⊆
      {z | X z j ≤ K} ∪ {z | α ≤ f z} := by
    intro z hz
    by_cases hx : X z j ≤ K
    · exact Or.inl hx
    apply Or.inr
    have hb := rank_cutoff B (X z) (V z) j K (lt_of_not_ge hx)
    have hbr : (rank (scaleScore (array B (X z) (V z))) 0 : ℝ) ≤
        (Fintype.card J : ℝ)*(1+d z) := by
      dsimp [d,indicatorCount,S]
      exact_mod_cast hb
    exact (hz.trans_le (div_le_div_of_nonneg_right hbr hN.le)).le
  exact (measureReal_mono hs (by finiteness)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl htail))
/-- A primary strictly larger than every reference at every retained
scale has the minimal possible final rank, including tied references. -/
theorem dominant_rank_one [DecidableEq R] (A : R → J → ℝ) (b₀ : R)
    (hdom : ∀ b, b≠b₀ → ∀ j, A b j < A b₀ j) :
    rank (scaleScore A) b₀=1 := by
  classical
  have hp j : rank (fun b ↦ -A b j) b₀=1 := by
    have he : univ.filter (fun b ↦ -A b j ≤ -A b₀ j)={b₀} := by
      ext b
      simp only [mem_filter,mem_univ,true_and,neg_le_neg_iff,mem_singleton]
      constructor
      · intro hb
        by_contra hh
        exact not_le_of_gt (hdom b hh j) hb
      · rintro rfl
        exact le_rfl
    rw [rank,he,card_singleton]
  have hs : scaleScore A b₀=1 := by simp [scaleScore,hp]
  have hr b (hb : b≠b₀) j : 2 ≤ rank (fun i ↦ -A i j) b := by
    have hsub : {b,b₀} ⊆ univ.filter (fun i ↦ -A i j ≤ -A b j) := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl
      · simp
      · simp only [mem_filter,mem_univ,true_and,neg_le_neg_iff]
        exact (hdom b hb j).le
    have hc := card_le_card hsub
    simpa only [card_pair hb,rank] using hc
  have hrs b (hb : b≠b₀) : (2 : ℝ) ≤ scaleScore A b := by
    apply Finset.le_inf'
    intro j hj
    exact_mod_cast hr b hb j
  have he : univ.filter (fun b ↦ scaleScore A b ≤ scaleScore A b₀)={b₀} := by
    ext b
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro h
      by_contra hb
      have hh := hrs b hb
      rw [hs] at h
      linarith
    · rintro rfl
      exact le_rfl
  rw [rank,he,card_singleton]

/-- A finite reference experiment fails to attain the minimal rank only
if some primary statistic is below the cutoff or some reference exceeds it. -/
theorem fixed_failure_bound {D : Type*} [MeasurableSpace D]
    (P : Measure D) [IsProbabilityMeasure P] (B : ℕ)
    (X : D → J → ℝ) (V : D → Fin B → J → ℝ) (K : ℝ) :
    P.real {z | rank (scaleScore (array B (X z) (V z))) 0≠1} ≤
      (∑ j, P.real {z | X z j ≤ K})+∑ i : Fin B × J, P.real {z | K < V z i.1 i.2} := by
  have hs : {z | rank (scaleScore (array B (X z) (V z))) 0≠1} ⊆
      {z | ∃ j, X z j ≤ K} ∪ {z | ∃ i : Fin B × J, K < V z i.1 i.2} := by
    intro z hz
    by_contra hh
    apply hz
    apply dominant_rank_one
    intro b hb j
    revert hb
    refine Fin.cases ?_ (fun i hi ↦ ?_) b
    · intro h
      exact False.elim (h rfl)
    · change V z i j < X z j
      have hX : K < X z j := lt_of_not_ge (fun h ↦ hh (Or.inl ⟨j,h⟩))
      have hV : V z i j ≤ K := le_of_not_gt (fun h ↦ hh (Or.inr ⟨(i,j),h⟩))
      exact hV.trans_lt hX
  have hleft : P.real {z | ∃ j, X z j ≤ K} ≤ ∑ j, P.real {z | X z j ≤ K} := by
    have he : {z | ∃ j, X z j ≤ K}=⋃ j, {z | X z j ≤ K} := by ext z; simp
    rw [he]
    exact measureReal_iUnion_fintype_le _
  have hright : P.real {z | ∃ i : Fin B × J, K < V z i.1 i.2} ≤
      ∑ i : Fin B × J, P.real {z | K < V z i.1 i.2} := by
    have he : {z | ∃ i : Fin B × J, K < V z i.1 i.2}=⋃ i : Fin B × J, {z | K < V z i.1 i.2} := by ext z; simp
    rw [he]
    exact measureReal_iUnion_fintype_le _
  exact (measureReal_mono hs (by finiteness)).trans
    ((measureReal_union_le _ _).trans (add_le_add hleft hright))

/-- With a fixed reference count, divergence of every retained scale and
tight reference marginals force the minimal attainable p-value. -/
theorem fixed_power {D : Type*} [MeasurableSpace D]
    (P : ℕ → Measure D) [∀ n, IsProbabilityMeasure (P n)] (B : ℕ)
    (X : ℕ → D → J → ℝ) (V : ℕ → D → Fin B → J → ℝ)
    (hdiv : ∀ j (K : ℝ), Tendsto (fun n ↦ (P n).real {z | X n z j ≤ K}) atTop (𝓝 0))
    (htight : ∀ η : ℝ, 0 < η → ∃ K : ℝ, ∀ᶠ n in atTop,
      ∀ b j, (P n).real {z | K < V n z b j} ≤ η) :
    Tendsto (fun n ↦ (P n).real {z | rank (scaleScore (array B (X n z) (V n z))) 0≠1})
      atTop (𝓝 0) := by
  have hJ : (0 : ℝ)<Fintype.card J := by exact_mod_cast Fintype.card_pos
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n ↦ ha.trans_le measureReal_nonneg)
  · intro ε hε
    let η := ε/(2*((B : ℝ)+1)*(Fintype.card J : ℝ))
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨K,hK⟩ := htight η hη
    have hd : Tendsto (fun n ↦ ∑ j, (P n).real {z | X n z j ≤ K}) atTop (𝓝 0) := by
      simpa only [sum_const_zero] using tendsto_finsetSum univ (fun j hj ↦ hdiv j K)
    have hd' := hd.eventually (gt_mem_nhds (show (0 : ℝ)<ε/2 by positivity))
    filter_upwards [hK,hd'] with n hn hd'
    have hb := fixed_failure_bound (P n) B (X n) (V n) K
    have ht : (∑ i : Fin B × J, (P n).real {z | K < V n z i.1 i.2}) ≤
        (B : ℝ)*(Fintype.card J : ℝ)*η := by
      apply (sum_le_sum (fun i hi ↦ hn i.1 i.2)).trans_eq
      simp [mul_assoc]
    have he : ((B : ℝ)+1)*(Fintype.card J : ℝ)*η=ε/2 := by dsimp [η]; field_simp
    have hm : (B : ℝ)*(Fintype.card J : ℝ)*η ≤ ε/2 := by
      rw [← he]
      have h := mul_nonneg hJ.le hη.le
      nlinarith
    linarith

/-- Divergence at one scale and uniformly tight reference marginals give
power for every growing B, without independence or a rate relating B to n.
The hypotheses concern the actual primary and reference statistics. -/
theorem growing_power {D : Type*} [MeasurableSpace D]
    (P : ℕ → Measure D) [∀ n, IsProbabilityMeasure (P n)]
    (B : ℕ → ℕ) (hB : Tendsto B atTop atTop)
    (X : ℕ → D → J → ℝ) (V : (n : ℕ) → D → Fin (B n) → J → ℝ)
    (hV : ∀ n, Measurable (V n)) (j : J)
    (hdiv : ∀ K : ℝ, Tendsto (fun n ↦ (P n).real {z | X n z j ≤ K}) atTop (𝓝 0))
    (htight : ∀ η : ℝ, 0 < η → ∃ K : ℝ, ∀ᶠ n in atTop,
      ∀ b, (P n).real {z | K < V n z b j} ≤ η)
    (α : ℝ) (hα : 0 < α) :
    Tendsto (fun n ↦ (P n).real {z |
      α < (rank (scaleScore (array (B n) (X n z) (V n z))) 0 : ℝ)/(B n+1 : ℕ)})
      atTop (𝓝 0) := by
  have hJ : (0 : ℝ)<Fintype.card J := by exact_mod_cast Fintype.card_pos
  have hN : Tendsto (fun n ↦ ((B n+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hB)
  have hi : Tendsto (fun n ↦ (1 : ℝ)/(B n+1 : ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n ↦ ha.trans_le (measureReal_nonneg))
  · intro ε hε
    let η := ε*α/(3*(Fintype.card J : ℝ))
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨K,hK⟩ := htight η hη
    have hd := (hdiv K).eventually (gt_mem_nhds (show (0 : ℝ)<ε/3 by positivity))
    have hi' := hi.eventually (gt_mem_nhds hη)
    filter_upwards [hK,hd,hi'] with n hn hd hi'
    have hb := nonrejection_bound (P n) (B n) (X n) (V n) (hV n) j K α η hα hη.le hn
    have he : (Fintype.card J : ℝ)*η=ε*α/3 := by dsimp [η]; field_simp
    have hsmall : (Fintype.card J : ℝ)*(1/(B n+1 : ℕ)+η)/α < 2*ε/3 := by
      apply (div_lt_iff₀ hα).mpr
      have hh := mul_lt_mul_of_pos_left hi' hJ
      rw [mul_add,he]
      nlinarith
    linarith

end ScaleRankPower
end ResidualProcesses
