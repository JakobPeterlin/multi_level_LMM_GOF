import ResidualProcesses.DataDrivenRanks
import ResidualProcesses.ConditionalDiagnosticAssembly

/-! Finite-sample rank calibration under actual iid sampling, including
permutation-equivariant calibration of scale choice within a single GOF test.
The product law supplies exchangeability; it is not an assumed conclusion. -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ResidualProcesses
namespace FiniteRankCalibration

open DataDrivenRanks

variable {r D : Type*} [Fintype r] [MeasurableSpace D]

/-- The iid row law is invariant under every row permutation. -/
theorem iid_exchangeable (ν : Measure D) [IsProbabilityMeasure ν] (σ : Equiv.Perm r) :
    (Measure.pi (fun _ : r ↦ ν)).map (fun z : r → D ↦ z ∘ σ)=
      Measure.pi (fun _ : r ↦ ν) := by
  have h := (measurePreserving_piCongrLeft (fun _ : r ↦ ν) σ.symm).map_eq
  have he : (MeasurableEquiv.piCongrLeft (fun _ : r ↦ D) σ.symm : (r → D) → r → D)=
      (fun z : r → D ↦ z ∘ σ) := by
    funext z i
    simp [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]
  rwa [he] at h

/-- A measurable, permutation-equivariant score calculated from all iid
rows remains exchangeable, even when that score is not computed rowwise. -/
theorem iid_score_exchangeable (ν : Measure D) [IsProbabilityMeasure ν]
    (score : (r → D) → r → ℝ) (hm : Measurable score)
    (heq : ∀ z (σ : Equiv.Perm r), score (z ∘ σ)=score z ∘ σ) (σ : Equiv.Perm r) :
    ((Measure.pi (fun _ : r ↦ ν)).map score).map (fun z : r → ℝ ↦ z ∘ σ)=
      (Measure.pi (fun _ : r ↦ ν)).map score := by
  have hp : Measurable (fun z : r → D ↦ z ∘ σ) := by fun_prop
  have hpr : Measurable (fun z : r → ℝ ↦ z ∘ σ) := by fun_prop
  rw [Measure.map_map hpr hm]
  have hf : (fun z : r → ℝ ↦ z ∘ σ) ∘ score=score ∘ (fun z : r → D ↦ z ∘ σ) := by
    funext z
    exact (heq z σ).symm
  rw [hf,← Measure.map_map hm hp,iid_exchangeable ν σ]

/-- Conservative exact finite-sample rank bound for any measurable
symmetric calibration of iid rows, allowing all ties. -/
theorem iid_rank_conservative [MeasurableSpace r] [MeasurableSingletonClass r] [Nonempty r]
    (ν : Measure D) [IsProbabilityMeasure ν]
    (score : (r → D) → r → ℝ) (hm : Measurable score)
    (heq : ∀ z (σ : Equiv.Perm r), score (z ∘ σ)=score z ∘ σ)
    (b₀ : r) (k : ℕ) (hk : k ≤ Fintype.card r) :
    (Fintype.card r : ℝ≥0∞) *
      (Measure.pi (fun _ : r ↦ ν)) {z | rank (score z) b₀ ≤ k} ≤ k := by
  let μ := (Measure.pi (fun _ : r ↦ ν)).map score
  haveI : IsProbabilityMeasure μ := ⟨by
    rw [Measure.map_apply hm MeasurableSet.univ]
    simp⟩
  have ht : ∀ᵐ M ∂μ, ∀ v, (tieClass M v).card ≤ Fintype.card r :=
    Filter.Eventually.of_forall (fun M v ↦ Finset.card_le_univ _)
  have h := (exchangeable_rank_bounds μ (iid_score_exchangeable ν score hm heq)
    b₀ k (Fintype.card r) hk ht).2
  change (Fintype.card r : ℝ≥0∞) *
    ((Measure.pi (fun _ : r ↦ ν)).map score) {M | rank M b₀ ≤ k} ≤ k at h
  rw [Measure.map_apply hm (measurableSet_lowRank b₀ k)] at h
  exact h

/-- Strictly ordered finite values have strictly ordered ranks. -/
theorem rank_strict (M : r → ℝ) (i j : r) (h : M i < M j) : rank M i < rank M j := by
  classical
  unfold rank
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_,?_⟩
  · intro b hb
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hb ⊢
    exact hb.trans h.le
  · intro he
    have hj : j ∈ univ.filter (fun b ↦ M b ≤ M j) := by simp
    rw [← he] at hj
    have hji : M j ≤ M i := by simpa using hj
    linarith

theorem rank_injective (M : r → ℝ) (hM : Function.Injective M) : Function.Injective (rank M) := by
  intro i j he
  apply hM
  rcases lt_trichotomy (M i) (M j) with h | h | h
  · have := rank_strict M i j h
    omega
  · exact h
  · have := rank_strict M j i h
    omega

variable {c : Type*} [Fintype c] [Nonempty c]

/-- Minimum marginal rank across smoothing scales of one test. The common
normalizing denominator does not affect the final rank. -/
noncomputable def scaleScore (T : r → c → ℝ) (b : r) : ℝ :=
  univ.inf' univ_nonempty (fun j ↦ (rank (fun b ↦ -T b j) b : ℝ))

theorem scale_score_equivariant (T : r → c → ℝ) (σ : Equiv.Perm r) :
    scaleScore (T ∘ σ)=scaleScore T ∘ σ := by
  funext b
  unfold scaleScore
  congr 1
  funext j
  exact congrArg (fun n : ℕ ↦ (n : ℝ)) (rank_comp (fun b ↦ -T b j) σ b)

theorem scale_score_measurable [MeasurableSpace r] : Measurable (scaleScore (r := r) (c := c)) := by
  classical
  apply Measurable.of_eval
  intro b
  have hmin : Continuous (fun z : c → ℝ ↦ univ.inf' univ_nonempty z) :=
    Continuous.finset_inf'_apply _ (fun j _ ↦ continuous_apply j)
  apply hmin.measurable.comp
  apply Measurable.of_eval
  intro j
  exact (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
    ((measurable_rank b).comp (show Measurable (fun T : r → c → ℝ ↦ fun i ↦ -T i j) by fun_prop))

/-- No more than the number of scales can tie after taking the minimum
of tie-free marginal rank columns. -/
theorem scale_score_ties (T : r → c → ℝ)
    (hT : ∀ j, Function.Injective (fun b ↦ T b j)) (v : ℝ) :
    (tieClass (scaleScore T) v).card ≤ Fintype.card c := by
  classical
  apply (tieClass_card_le_of_min univ univ_nonempty
    (fun b j ↦ (rank (fun b ↦ -T b j) b : ℝ)) ?_ v).trans_eq (Finset.card_univ)
  intro j hj
  exact Nat.cast_injective.comp (rank_injective _ (neg_injective.comp (hT j)))


/-- Two independent draws from an atomless scalar law cannot tie. -/
theorem diagonal_null (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    (μ.prod μ) {z : ℝ × ℝ | z.1=z.2}=0 := by
  apply Measure.measure_prod_null_of_ae_null (measurableSet_eq_fun measurable_fst measurable_snd)
  apply Filter.Eventually.of_forall
  intro x
  change μ {y : ℝ | x=y}=0
  have he : {y : ℝ | x=y}={x} := by ext y; simp [eq_comm]
  rw [he,measure_singleton]

/-- No ties among finitely many iid scalar statistics, derived from the
product sampling law and atomlessness of the statistic's pushforward. -/
theorem iid_statistic_injective (ν : Measure D) [IsProbabilityMeasure ν]
    (T : D → ℝ) (hT : Measurable T) [NullSingletonClass (ν.map T)] :
    ∀ᵐ z ∂Measure.pi (fun _ : r ↦ ν), Function.Injective (fun b ↦ T (z b)) := by
  haveI : IsProbabilityMeasure (ν.map T) := ⟨by rw [Measure.map_apply hT MeasurableSet.univ]; simp⟩
  have hi : iIndepFun (fun i (z : r → D) ↦ T (z i)) (Measure.pi (fun _ : r ↦ ν)) :=
    iIndepFun_pi (fun _ ↦ hT.aemeasurable)
  have hl : ∀ i : r, HasLaw (fun z : r → D ↦ T (z i)) (ν.map T) (Measure.pi (fun _ : r ↦ ν)) := by
    intro i
    refine ⟨(hT.comp (measurable_pi_apply i)).aemeasurable,?_⟩
    change Measure.map (T ∘ (fun z : r → D ↦ z i)) _=_
    rw [← Measure.map_map hT (measurable_pi_apply i),(measurePreserving_eval (fun _ : r ↦ ν) i).map_eq]
  have hp : ∀ i j : r, i ≠ j → ∀ᵐ z ∂Measure.pi (fun _ : r ↦ ν), T (z i) ≠ T (z j) := by
    intro i j hij
    have h := (hi.indepFun hij).hasLaw_prod (hl i) (hl j)
    have hn := diagonal_null (ν.map T)
    have hm : Measurable (fun z : r → D ↦ (T (z i),T (z j))) :=
      (hT.comp (measurable_pi_apply i)).prodMk (hT.comp (measurable_pi_apply j))
    rw [← h.map_eq,Measure.map_apply hm (measurableSet_eq_fun measurable_fst measurable_snd)] at hn
    apply mem_ae_iff.mpr
    have he : {z : r → D | T (z i) ≠ T (z j)}ᶜ=
        (fun z : r → D ↦ (T (z i),T (z j))) ⁻¹' {z : ℝ × ℝ | z.1=z.2} := by
      ext z
      change (¬¬T (z i)=T (z j)) ↔ T (z i)=T (z j)
      tauto
    rw [he]
    exact hn
  have hall : ∀ᵐ z ∂Measure.pi (fun _ : r ↦ ν), ∀ i j : r, i ≠ j → T (z i) ≠ T (z j) := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases hij : i=j
    · exact Filter.Eventually.of_forall (fun _ h ↦ (h hij).elim)
    · exact (hp i j hij).mono (fun _ h _ ↦ h)
  filter_upwards [hall] with z hz
  intro i j he
  by_contra hij
  exact hz i j hij he

/-- The realized size of a tie class is a measurable finite count. -/
theorem measurable_tie_size [MeasurableSpace r] (b : r) :
    Measurable (fun M : r → ℝ ↦ (tieClass M (M b)).card) := by
  classical
  have he : (fun M : r → ℝ ↦ (tieClass M (M b)).card)=
      (fun M : r → ℝ ↦ ∑ i : r, if M i=M b then (1 : ℕ) else 0) := by
    funext M
    simp only [tieClass,Finset.card_filter]
  rw [he]
  apply Finset.measurable_sum
  intro i hi
  exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply b))
    measurable_const measurable_const

theorem tie_bound_iff (M : r → ℝ) (g : ℕ) :
    (∀ v, (tieClass M v).card ≤ g) ↔ ∀ b, (tieClass M (M b)).card ≤ g := by
  constructor
  · exact fun h b ↦ h (M b)
  · intro h v
    by_cases hv : ∃ b, M b=v
    · obtain ⟨b,rfl⟩ := hv
      exact h b
    · have he : tieClass M v=∅ := by
        ext b
        simp only [tieClass,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
        exact fun hb ↦ hv ⟨b,hb⟩
      simp [he]

theorem measurableSet_tie_bound [MeasurableSpace r] (g : ℕ) :
    MeasurableSet {M : r → ℝ | ∀ v, (tieClass M v).card ≤ g} := by
  simp_rw [tie_bound_iff]
  have h : MeasurableSet (⋂ b : r, {M : r → ℝ | (tieClass M (M b)).card ≤ g}) :=
    MeasurableSet.iInter (fun b ↦ measurableSet_le (measurable_tie_size b) measurable_const)
  convert h using 1
  ext M
  simp

/-- The exact finite-reference rank interval for scale selection within
one test. Marginal atomlessness is enough; the scale columns may be dependent. -/
theorem iid_scale_rank_bounds [MeasurableSpace r] [MeasurableSingletonClass r] [Nonempty r]
    (ν : Measure D) [IsProbabilityMeasure ν]
    (T : D → c → ℝ) (hT : Measurable T)
    (hatom : ∀ j, NullSingletonClass (ν.map (fun d ↦ T d j)))
    (b₀ : r) (k : ℕ) (hk : k ≤ Fintype.card r) :
    let score := fun z : r → D ↦ scaleScore (fun b ↦ T (z b))
    ((k : ℝ≥0∞)+1) ≤ (Fintype.card r : ℝ≥0∞)*
      (Measure.pi (fun _ : r ↦ ν)) {z | rank (score z) b₀ ≤ k}+Fintype.card c ∧
    (Fintype.card r : ℝ≥0∞)*
      (Measure.pi (fun _ : r ↦ ν)) {z | rank (score z) b₀ ≤ k} ≤ k := by
  intro score
  have hmrows : Measurable (fun z : r → D ↦ fun b ↦ T (z b)) := by
    exact Measurable.of_eval (fun b ↦ hT.comp (measurable_pi_apply b))
  have hm : Measurable score := scale_score_measurable.comp hmrows
  have heq : ∀ z (σ : Equiv.Perm r), score (z ∘ σ)=score z ∘ σ :=
    fun z σ ↦ scale_score_equivariant (fun b ↦ T (z b)) σ
  let μ := (Measure.pi (fun _ : r ↦ ν)).map score
  haveI : IsProbabilityMeasure μ := ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp⟩
  have hrows : ∀ᵐ z ∂Measure.pi (fun _ : r ↦ ν), ∀ j, Function.Injective (fun b ↦ T (z b) j) := by
    apply ae_all_iff.mpr
    intro j
    haveI := hatom j
    exact iid_statistic_injective ν (fun d ↦ T d j) ((measurable_pi_apply j).comp hT)
  have ht : ∀ᵐ M ∂μ, ∀ v, (tieClass M v).card ≤ Fintype.card c := by
    apply (ae_map_iff hm.aemeasurable (measurableSet_tie_bound _)).mpr
    exact hrows.mono (fun z hz v ↦ scale_score_ties _ hz v)
  have h := exchangeable_rank_bounds μ (iid_score_exchangeable ν score hm heq)
    b₀ k (Fintype.card c) hk ht
  dsimp only [μ] at h
  rw [Measure.map_apply hm (measurableSet_lowRank b₀ k)] at h
  exact h


/-- The same scale-selection rank remains conservative with arbitrary ties;
this is the finite-sample ingredient for exact spherical calibration. -/
theorem iid_scale_rank_conservative [MeasurableSpace r] [MeasurableSingletonClass r] [Nonempty r]
    (ν : Measure D) [IsProbabilityMeasure ν]
    (T : D → c → ℝ) (hT : Measurable T)
    (b₀ : r) (k : ℕ) (hk : k ≤ Fintype.card r) :
    (Fintype.card r : ℝ≥0∞)*
      (Measure.pi (fun _ : r ↦ ν))
        {z | rank (scaleScore (fun b ↦ T (z b))) b₀ ≤ k} ≤ k := by
  have hmrows : Measurable (fun z : r → D ↦ fun b ↦ T (z b)) :=
    Measurable.of_eval (fun b ↦ hT.comp (measurable_pi_apply b))
  exact iid_rank_conservative ν _ (scale_score_measurable.comp hmrows)
    (fun z σ ↦ scale_score_equivariant (fun b ↦ T (z b)) σ) b₀ k hk


/-- Taking ranks preserves every weak comparison, including tied values. -/
theorem rank_le_iff (M : r → ℝ) (i j : r) : rank M i ≤ rank M j ↔ M i ≤ M j := by
  constructor
  · intro h
    by_contra hij
    exact (not_lt_of_ge h) (rank_strict M j i (lt_of_not_ge hij))
  · intro h
    apply Finset.card_le_card
    intro b hb
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hb ⊢
    exact hb.trans h

theorem rank_of_rank (M : r → ℝ) (b : r) :
    rank (fun i ↦ (rank M i : ℝ)) b=rank M b := by
  classical
  unfold rank at *
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Nat.cast_le]
  exact rank_le_iff M i b

/-- Exact ordinary single-column rank probability under iid continuous
sampling, stated without division to include every finite index type. -/
theorem iid_single_rank_exact [MeasurableSpace r] [MeasurableSingletonClass r] [Nonempty r]
    (ν : Measure D) [IsProbabilityMeasure ν]
    (T : D → ℝ) (hT : Measurable T) [NullSingletonClass (ν.map T)]
    (b₀ : r) (k : ℕ) (hk : k ≤ Fintype.card r) :
    (Fintype.card r : ℝ≥0∞)*(Measure.pi (fun _ : r ↦ ν))
      {z | rank (fun b ↦ -T (z b)) b₀ ≤ k}=k := by
  have ht : Measurable (fun d : D ↦ fun _ : Unit ↦ T d) := Measurable.of_eval (fun _ ↦ hT)
  have ha : ∀ j : Unit, NullSingletonClass (ν.map (fun d ↦ (fun _ : Unit ↦ T d) j)) :=
    fun _ ↦ inferInstance
  have h := iid_scale_rank_bounds ν (fun d : D ↦ fun _ : Unit ↦ T d) ht ha b₀ k hk
  have hs : ∀ z : r → D, scaleScore (fun b ↦ fun _ : Unit ↦ T (z b))=
      (fun b ↦ (rank (fun b ↦ -T (z b)) b : ℝ)) := by
    intro z
    funext b
    simp only [scaleScore,Finset.inf'_const]
  simp only [hs,rank_of_rank,Fintype.card_unique,Nat.cast_one] at h
  exact le_antisymm h.2 ((ENNReal.add_le_add_iff_right (by simp)).mp h.1)

/-- The full-array upper rank is exactly the implemented plus-one count. -/
theorem plus_one_count (B : ℕ) (T : Fin (B+1) → ℝ) :
    rank (fun b ↦ -T b) 0=1+
      (univ.filter (fun b : Fin B ↦ T 0 ≤ T b.succ)).card := by
  classical
  simp only [rank,Finset.card_filter,Fin.sum_univ_succ,neg_le_neg_iff,le_refl,ite_true]

end FiniteRankCalibration
end ResidualProcesses
