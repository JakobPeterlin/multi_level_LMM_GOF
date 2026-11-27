import Paper0.FKnown
import ResidualProcesses.GaussianContractionContinuity

/-! **Proposition `prop:F-perturbation`: perturbations of the oracle fixed-part test.**

Abstract part (`perturbation_agree`): if every row of a `(B+1) × J` array of statistics is within
`o_p(1)` of the corresponding row of an oracle array, and any two distinct oracle rows are
anti-concentrated in each column (`P(|T°_{aj} − T°_{bj}| ≤ η)` small for small `η`), then the
within-column order relations of the two arrays, hence their minimum-`p` scores and `p`-values,
agree with probability tending to one.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace P0
namespace FPerturbation

open ResidualProcesses DataDrivenRanks FiniteRankCalibration ProjectedLikelihood
  ProjectedStatisticKernel RandomLMMKernels GeneralProjection TildeCalibration

set_option linter.unusedSectionVars false

variable {J : Type*} [Fintype J] [Nonempty J]

/-- The minimum-`p` score depends only on the within-column order relations. -/
theorem scaleScore_congr {B : ℕ} (V V' : Fin (B+1) → J → ℝ)
    (h : ∀ a b j, V a j ≤ V b j ↔ V' a j ≤ V' b j) : scaleScore V = scaleScore V' := by
  funext b
  unfold scaleScore DataDrivenRanks.rank
  congr 1
  funext j
  congr 2
  apply Finset.filter_congr
  intro b' _
  simp only [neg_le_neg_iff]
  exact h b b' j

/-- A comparison is stable when the oracle gap exceeds the two perturbations. -/
theorem compare_stable (x y x' y' dx dy : ℝ) (hx : |x-x'| ≤ dx) (hy : |y-y'| ≤ dy)
    (hgap : dx+dy < |x'-y'|) : (x ≤ y ↔ x' ≤ y') := by
  rw [abs_le] at hx hy
  rcases lt_abs.mp hgap with h | h
  · constructor
    · intro hxy; linarith
    · intro hxy; linarith
  · constructor
    · intro hxy; linarith
    · intro hxy; linarith

/-- **Abstract perturbation step.** -/
theorem perturbation_agree {E : ℕ → Type*} [∀ n, MeasurableSpace (E n)] (B : ℕ)
    (Q : (n : ℕ) → Measure (E n)) (V V' : (n : ℕ) → E n → Fin (B+1) → J → ℝ)
    (hΔ : ∀ a (η : ℝ), 0 < η →
      Tendsto (fun n ↦ Q n {x | ∃ j, η < |V n x a j-V' n x a j|}) atTop (𝓝 0))
    (hanti : ∀ a b j, a ≠ b → ∀ γ : ℝ, 0 < γ → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop,
      Q n {x | |V' n x a j-V' n x b j| ≤ η} < ENNReal.ofReal γ) :
    Tendsto (fun n ↦ Q n {x | scaleScore (V n x) ≠ scaleScore (V' n x)}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  -- a real tolerance below `ε / (number of events)`
  let K : ℕ := Fintype.card (Fin (B+1) × Fin (B+1) × J)+(B+1)
  obtain ⟨γ,hγ,hγε⟩ : ∃ γ : ℝ, 0 < γ ∧ (K : ℝ≥0∞)*ENNReal.ofReal γ ≤ ε := by
    by_cases htop : ε = ∞
    · exact ⟨1,one_pos,by simp [htop]⟩
    · have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      refine ⟨ε.toReal/(K+1),by positivity,?_⟩
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
      calc ENNReal.ofReal ((K : ℝ)*(ε.toReal/(K+1))) ≤ ENNReal.ofReal ε.toReal := by
            apply ENNReal.ofReal_le_ofReal
            rw [mul_div_assoc']
            rw [div_le_iff₀ (by positivity)]
            nlinarith
        _ = ε := ENNReal.ofReal_toReal htop
  -- the anti-concentration widths, one per triple
  have hη : ∀ t : Fin (B+1) × Fin (B+1) × J, ∃ η : ℝ, 0 < η ∧
      (t.1 ≠ t.2.1 → ∀ᶠ n in atTop,
        Q n {x | |V' n x t.1 t.2.2-V' n x t.2.1 t.2.2| ≤ η} < ENNReal.ofReal γ) := by
    intro t
    by_cases h : t.1 = t.2.1
    · exact ⟨1,one_pos,fun h' ↦ (h' h).elim⟩
    · obtain ⟨η,hη,hev⟩ := hanti t.1 t.2.1 t.2.2 h γ hγ
      exact ⟨η,hη,fun _ ↦ hev⟩
  choose η hηpos hηev using hη
  let η0 : ℝ := Finset.univ.inf' Finset.univ_nonempty η
  have hη0 : 0 < η0 := by
    rw [Finset.lt_inf'_iff]
    exact fun t _ ↦ hηpos t
  have hη0le : ∀ t, η0 ≤ η t := fun t ↦ Finset.inf'_le _ (Finset.mem_univ t)
  -- eventually all events are small
  have hev1 : ∀ᶠ n in atTop, ∀ t : Fin (B+1) × Fin (B+1) × J, t.1 ≠ t.2.1 →
      Q n {x | |V' n x t.1 t.2.2-V' n x t.2.1 t.2.2| ≤ η t} < ENNReal.ofReal γ := by
    rw [Filter.eventually_all]
    intro t
    by_cases h : t.1 = t.2.1
    · exact Eventually.of_forall (fun _ h' ↦ (h' h).elim)
    · filter_upwards [hηev t h] with n hn _ using hn
  have hev2 : ∀ᶠ n in atTop, ∀ a : Fin (B+1),
      Q n {x | ∃ j, η0/2 < |V n x a j-V' n x a j|} < ENNReal.ofReal γ := by
    rw [Filter.eventually_all]
    intro a
    exact (hΔ a (η0/2) (by positivity)).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hγ))
  filter_upwards [hev1,hev2] with n h1 h2
  -- the inclusion
  let A : Fin (B+1) × Fin (B+1) × J → Set (E n) := fun t ↦
    if t.1 = t.2.1 then ∅ else {x | |V' n x t.1 t.2.2-V' n x t.2.1 t.2.2| ≤ η t}
  let D : Fin (B+1) → Set (E n) := fun a ↦ {x | ∃ j, η0/2 < |V n x a j-V' n x a j|}
  have hsub : {x | scaleScore (V n x) ≠ scaleScore (V' n x)} ⊆ (⋃ t, A t) ∪ ⋃ a, D a := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_union,Set.mem_iUnion,not_or,not_exists] at hnot
    obtain ⟨hA,hD⟩ := hnot
    apply hx
    apply scaleScore_congr
    intro a b j
    have hda : ∀ c, |V n x c j-V' n x c j| ≤ η0/2 := by
      intro c
      have := hD c
      simp only [D,Set.mem_ofPred_eq,not_exists,not_lt] at this
      exact this j
    by_cases hab : a = b
    · subst hab; simp
    · have hgap : η0/2+η0/2 < |V' n x a j-V' n x b j| := by
        have := hA (a,b,j)
        simp only [A,hab,ite_false,Set.mem_ofPred_eq,not_le] at this
        have := hη0le (a,b,j)
        linarith
      exact compare_stable _ _ _ _ _ _ (hda a) (hda b) hgap
  calc Q n {x | scaleScore (V n x) ≠ scaleScore (V' n x)}
      ≤ Q n ((⋃ t, A t) ∪ ⋃ a, D a) := measure_mono hsub
    _ ≤ Q n (⋃ t, A t)+Q n (⋃ a, D a) := measure_union_le _ _
    _ ≤ (∑ t, Q n (A t))+∑ a, Q n (D a) :=
        add_le_add (measure_iUnion_fintype_le _ _) (measure_iUnion_fintype_le _ _)
    _ ≤ (∑ _t : Fin (B+1) × Fin (B+1) × J, ENNReal.ofReal γ)+∑ _a : Fin (B+1), ENNReal.ofReal γ := by
        apply add_le_add
        · apply Finset.sum_le_sum
          intro t _
          by_cases h : t.1 = t.2.1
          · simp [A,h]
          · simp only [A,h,ite_false]
            exact (h1 t h).le
        · exact Finset.sum_le_sum (fun a _ ↦ (h2 a).le)
    _ = (K : ℝ≥0∞)*ENNReal.ofReal γ := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,K,Fintype.card_fin]
        push_cast
        ring
    _ ≤ ε := hγε


/-! ### The oracle fixed-part test -/

/-- Two distinct rows of an i.i.d. array are anti-concentrated when one row is. -/
theorem pair_band {D : Type*} [MeasurableSpace D] (ν : Measure D) [IsProbabilityMeasure ν]
    {B : ℕ} (f : D → ℝ) (hf : Measurable f) (a b : Fin (B+1)) (hab : a ≠ b) (r c : ℝ)
    (hc : ∀ x, ν.real {m | |f m-x| ≤ r} < c) :
    (Measure.pi (fun _ : Fin (B+1) ↦ ν)) {ms | |f (ms a)-f (ms b)| ≤ r} ≤ ENNReal.ofReal c := by
  let π := Measure.pi (fun _ : Fin (B+1) ↦ ν)
  have hind : IndepFun (fun ms : Fin (B+1) → D ↦ ms a) (fun ms ↦ ms b) π :=
    (iIndepFun_pi (μ := fun _ : Fin (B+1) ↦ ν) (X := fun _ ↦ id)
      (fun _ ↦ aemeasurable_id)).indepFun hab
  have hpair : π.map (fun ms ↦ (ms a,ms b)) = ν.prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply a).aemeasurable
      (measurable_pi_apply b).aemeasurable).mp hind,
      (measurePreserving_eval (fun _ : Fin (B+1) ↦ ν) a).map_eq,
      (measurePreserving_eval (fun _ : Fin (B+1) ↦ ν) b).map_eq]
  have hS : MeasurableSet {q : D × D | |f q.1-f q.2| ≤ r} :=
    measurableSet_le ((hf.comp measurable_fst).sub (hf.comp measurable_snd)).abs measurable_const
  have he : {ms : Fin (B+1) → D | |f (ms a)-f (ms b)| ≤ r} =
      (fun ms ↦ (ms a,ms b)) ⁻¹' {q : D × D | |f q.1-f q.2| ≤ r} := rfl
  change π {ms | |f (ms a)-f (ms b)| ≤ r} ≤ _
  rw [he,← Measure.map_apply ((measurable_pi_apply a).prodMk (measurable_pi_apply b)) hS,hpair,
    Measure.prod_apply_symm hS]
  calc ∫⁻ y, ν ((fun x ↦ (x,y)) ⁻¹' {q : D × D | |f q.1-f q.2| ≤ r}) ∂ν
      ≤ ∫⁻ _y, ENNReal.ofReal c ∂ν := by
        apply lintegral_mono
        intro y
        change ν {m | |f m-f y| ≤ r} ≤ _
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal (hc (f y)).le
    _ = ENNReal.ofReal c := by rw [lintegral_const,measure_univ,mul_one]

/-- An integral of a `[0, 1]`-valued function that is at most `c` off a set `S`. -/
theorem lintegral_le_of_bad {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (f : Ω → ℝ≥0∞) (c M : ℝ≥0∞) (S : Set Ω)
    (h1 : ∀ ω, f ω ≤ M) (hc : ∀ ω, ω ∉ S → f ω ≤ c) :
    ∫⁻ ω, f ω ∂P ≤ c+M*P S := by
  calc ∫⁻ ω, f ω ∂P ≤ ∫⁻ ω, (c+(toMeasurable P S).indicator (fun _ ↦ M) ω) ∂P := by
        apply lintegral_mono
        intro ω
        dsimp only
        by_cases hω : ω ∈ toMeasurable P S
        · rw [Set.indicator_of_mem hω]
          exact (h1 ω).trans le_add_self
        · rw [Set.indicator_of_notMem hω,add_zero]
          exact hc ω (fun h ↦ hω (subset_toMeasurable P S h))
    _ = c+M*P S := by
        rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
          lintegral_indicator_const (measurableSet_toMeasurable P S),measure_toMeasurable]

/-- The statistic map of the fixed-part test is jointly measurable in the ordering summary and
the marks. -/
theorem so_measurable {n : ℕ} (useCvM : Bool) (w : (Fin n → ℝ) → J → Fin n → Fin n → ℝ)
    (hw : Measurable w) :
    Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ fun c ↦ statistic useCvM (w q.1 c) q.2) := by
  have h := GeneralScaleKernel.reference_transform_measurable useCvM
    (fun _ : Fin n → ℝ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) measurable_const w hw
  simpa only [Matrix.one_mulVec] using h


/-- **The perturbation step for an oracle test with conditionally i.i.d. rows.** Abstract form:
the oracle summary `v`, the oracle primary marks `marks`, the secondary mark map `ρ` with
`law(ρ ξ) = ν`, and the statistic map `So` are arbitrary; the joint law `hjoint` (given `v`, the
`B + 1` mark vectors are i.i.d. `ν`) is the conclusion of `FKnown.F_known`, and the conditional
anti-concentration `hband` and atomlessness `hatom` are the conclusions of
`GaussianContractionContinuity.random_secondary_continuity` under (PN). -/
theorem oracle_perturbation {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)] (N : ℕ → ℕ) (B : ℕ)
    (v marks : (n : ℕ) → Ω → Fin (N n) → ℝ) (hmv : ∀ n, Measurable (v n))
    (hmm : ∀ n, Measurable (marks n))
    (ρ : (n : ℕ) → (Fin (N n) → ℝ) → Fin (N n) → ℝ) (hρ : ∀ n, Measurable (ρ n))
    (ν : (n : ℕ) → Measure (Fin (N n) → ℝ)) [∀ n, IsProbabilityMeasure (ν n)]
    (So : (n : ℕ) → (Fin (N n) → ℝ) → (Fin (N n) → ℝ) → J → ℝ)
    (hSo : ∀ n, Measurable (fun q : (Fin (N n) → ℝ) × (Fin (N n) → ℝ) ↦ So n q.1 q.2))
    (T0 : (n : ℕ) → Ω → J → ℝ) (Tsec : (n : ℕ) → Ω → (Fin (N n) → ℝ) → J → ℝ)
    (hjoint : ∀ n, ((P n).prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin (N n))))).map
      (fun x ↦ (v n x.1,(Fin.cons (marks n x.1) (fun b ↦ ρ n (x.2 b)) : Fin (B+1) → Fin (N n) → ℝ))) =
      ((P n).map (v n)).prod (Measure.pi (fun _ : Fin (B+1) ↦ ν n)))
    (hband : ∀ c (η γ : ℝ), 0 < η → 0 < γ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
      P n {ω | ∃ x : ℝ, η ≤ (ν n).real {m | |So n (v n ω) m c-x| ≤ r}} < ENNReal.ofReal γ)
    (hatom : Tendsto (fun n ↦ P n {ω | ∃ c, ¬NullSingletonClass ((ν n).map
      (fun m ↦ So n (v n ω) m c))}) atTop (𝓝 0))
    (hΔ0 : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P n {ω | ∃ c, η < |T0 n ω c-So n (v n ω) (marks n ω) c|})
      atTop (𝓝 0))
    (hΔ1 : ∀ η : ℝ, 0 < η → Tendsto (fun n ↦ ((P n).prod (standardNormalLaw (Fin (N n))))
      {x | ∃ c, η < |Tsec n x.1 x.2 c-So n (v n x.1) (ρ n x.2) c|}) atTop (𝓝 0)) :
    let Q := fun n ↦ (P n).prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin (N n))))
    let Vo := fun n (x : Ω × (Fin B → Fin (N n) → ℝ)) (b : Fin (B+1)) ↦
      So n (v n x.1) ((Fin.cons (marks n x.1) (fun b ↦ ρ n (x.2 b)) : Fin (B+1) → Fin (N n) → ℝ) b)
    let V := fun n (x : Ω × (Fin B → Fin (N n) → ℝ)) ↦
      (Fin.cons (T0 n x.1) (fun b ↦ Tsec n x.1 (x.2 b)) : Fin (B+1) → J → ℝ)
    Tendsto (fun n ↦ Q n {x | scaleScore (V n x) ≠ scaleScore (Vo n x)}) atTop (𝓝 0) ∧
    ∀ k : ℕ, k ≤ B+1 → ∀ γ : ℝ, 0 < γ → ∀ᶠ n in atTop,
      (k : ℝ)+1 ≤ (B+1 : ℕ)*(Q n).real {x | DataDrivenRanks.rank (scaleScore (V n x)) 0 ≤ k}+
        Fintype.card J+γ ∧
      (B+1 : ℕ)*(Q n).real {x | DataDrivenRanks.rank (scaleScore (V n x)) 0 ≤ k} ≤ (k : ℝ)+γ := by
  intro Q Vo V
  let π := fun n ↦ Measure.pi (fun _ : Fin (B+1) ↦ ν n)
  have hSoc : ∀ n c, Measurable (fun q : (Fin (N n) → ℝ) × (Fin (N n) → ℝ) ↦ So n q.1 q.2 c) :=
    fun n c ↦ (measurable_pi_apply c).comp (hSo n)
  have hcons : ∀ n, Measurable (fun q : (Fin (N n) → ℝ) × (Fin B → Fin (N n) → ℝ) ↦
      (Fin.cons q.1 q.2 : Fin (B+1) → Fin (N n) → ℝ)) := by
    intro n
    apply measurable_pi_iff.mpr
    intro b
    refine Fin.cases ?_ (fun j ↦ ?_) b
    · exact measurable_fst
    · exact (measurable_pi_apply j).comp measurable_snd
  have hρξ : ∀ n, Measurable (fun (ξs : Fin B → Fin (N n) → ℝ) b ↦ ρ n (ξs b)) :=
    fun n ↦ Measurable.of_eval (fun b ↦ (hρ n).comp (measurable_pi_apply b))
  have hg : ∀ n, Measurable (fun x : Ω × (Fin B → Fin (N n) → ℝ) ↦
      (v n x.1,(Fin.cons (marks n x.1) (fun b ↦ ρ n (x.2 b)) : Fin (B+1) → Fin (N n) → ℝ))) :=
    fun n ↦ ((hmv n).comp measurable_fst).prodMk
      ((hcons n).comp (((hmm n).comp measurable_fst).prodMk ((hρξ n).comp measurable_snd)))
  have hevent : ∀ n (S : Set ((Fin (N n) → ℝ) × (Fin (B+1) → Fin (N n) → ℝ))), MeasurableSet S →
      Q n ((fun x : Ω × (Fin B → Fin (N n) → ℝ) ↦ (v n x.1,
        (Fin.cons (marks n x.1) (fun b ↦ ρ n (x.2 b)) : Fin (B+1) → Fin (N n) → ℝ))) ⁻¹' S) =
      ∫⁻ ω, π n (Prod.mk (v n ω) ⁻¹' S) ∂(P n) := by
    intro n S hS
    rw [← Measure.map_apply (hg n) hS,hjoint n,Measure.prod_apply hS,
      lintegral_map (measurable_measure_prodMk_left hS) (hmv n)]
  -- rows
  have hrow : ∀ a (η : ℝ), 0 < η →
      Tendsto (fun n ↦ Q n {x | ∃ j, η < |V n x a j-Vo n x a j|}) atTop (𝓝 0) := by
    intro a η hη
    refine Fin.cases ?_ (fun b ↦ ?_) a
    · have hq : ∀ n, Q n {x : Ω × (Fin B → Fin (N n) → ℝ) | ∃ j, η < |V n x 0 j-Vo n x 0 j|} =
          P n {ω | ∃ c, η < |T0 n ω c-So n (v n ω) (marks n ω) c|} := by
        intro n
        have he0 : {x : Ω × (Fin B → Fin (N n) → ℝ) | ∃ j, η < |V n x 0 j-Vo n x 0 j|} =
            {ω | ∃ c, η < |T0 n ω c-So n (v n ω) (marks n ω) c|} ×ˢ Set.univ := by
          ext x
          simp only [V,Vo,Fin.cons_zero,Set.mem_ofPred_eq,Set.mem_prod,Set.mem_univ,and_true]
        rw [he0]
        exact (Measure.prod_prod _ _).trans (by rw [measure_univ,mul_one])
      simpa only [hq] using hΔ0 η hη
    · have hle : ∀ n, Q n {x | ∃ j, η < |V n x b.succ j-Vo n x b.succ j|} ≤
          ((P n).prod (standardNormalLaw (Fin (N n))))
            {x | ∃ c, η < |Tsec n x.1 x.2 c-So n (v n x.1) (ρ n x.2) c|} := by
        intro n
        have hf : Measurable (fun x : Ω × (Fin B → Fin (N n) → ℝ) ↦ (x.1,x.2 b)) :=
          measurable_fst.prodMk ((measurable_pi_apply b).comp measurable_snd)
        have hmap : (Q n).map (fun x ↦ (x.1,x.2 b)) =
            (P n).prod (standardNormalLaw (Fin (N n))) := by
          change ((P n).prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin (N n))))).map
            (Prod.map id (fun ξs : Fin B → Fin (N n) → ℝ ↦ ξs b)) = _
          rw [← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply b),Measure.map_id,
            (measurePreserving_eval (fun _ : Fin B ↦ standardNormalLaw (Fin (N n))) b).map_eq]
        have hset : {x : Ω × (Fin B → Fin (N n) → ℝ) | ∃ j, η < |V n x b.succ j-Vo n x b.succ j|} =
            (fun x ↦ (x.1,x.2 b)) ⁻¹'
              {x | ∃ c, η < |Tsec n x.1 x.2 c-So n (v n x.1) (ρ n x.2) c|} := by
          ext x
          simp only [V,Vo,Fin.cons_succ,Set.mem_ofPred_eq,Set.mem_preimage]
        rw [hset,← hmap]
        exact Measure.le_map_apply hf.aemeasurable _
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hΔ1 η hη)
        (fun _ ↦ zero_le) hle
  -- anti-concentration of distinct oracle rows
  have hanti : ∀ a b j, a ≠ b → ∀ γ : ℝ, 0 < γ → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop,
      Q n {x | |Vo n x a j-Vo n x b j| ≤ η} < ENNReal.ofReal γ := by
    intro a b j hab γ hγ
    obtain ⟨r,hr,hev⟩ := hband j (γ/2) (γ/2) (by positivity) (by positivity)
    refine ⟨r,hr,?_⟩
    filter_upwards [hev] with n hn
    let Sab : Set ((Fin (N n) → ℝ) × (Fin (B+1) → Fin (N n) → ℝ)) :=
      {q | |So n q.1 (q.2 a) j-So n q.1 (q.2 b) j| ≤ r}
    have hSab : MeasurableSet Sab := by
      apply measurableSet_le _ measurable_const
      exact ((hSoc n j).comp (measurable_fst.prodMk ((measurable_pi_apply a).comp measurable_snd))
        |>.sub ((hSoc n j).comp (measurable_fst.prodMk
          ((measurable_pi_apply b).comp measurable_snd)))).abs
    have h1 : Q n {x | |Vo n x a j-Vo n x b j| ≤ r} = ∫⁻ ω, π n (Prod.mk (v n ω) ⁻¹' Sab) ∂(P n) :=
      hevent n Sab hSab
    rw [h1]
    let Bad : Set Ω := {ω | ∃ x : ℝ, γ/2 ≤ (ν n).real {m | |So n (v n ω) m j-x| ≤ r}}
    have hgoodω : ∀ ω, ω ∉ Bad → π n (Prod.mk (v n ω) ⁻¹' Sab) ≤ ENNReal.ofReal (γ/2) := by
      intro ω hω
      have hfm : Measurable (fun m : Fin (N n) → ℝ ↦ So n (v n ω) m j) :=
        (hSoc n j).comp (measurable_const.prodMk measurable_id)
      apply pair_band (ν n) (fun m ↦ So n (v n ω) m j) hfm a b hab r (γ/2)
      intro x
      by_contra hc
      exact hω ⟨x,not_lt.mp hc⟩
    have hb := lintegral_le_of_bad (P n) (fun ω ↦ π n (Prod.mk (v n ω) ⁻¹' Sab))
      (ENNReal.ofReal (γ/2)) 1 Bad (fun ω ↦ prob_le_one (μ := π n)) hgoodω
    rw [one_mul] at hb
    have hsum : ENNReal.ofReal (γ/2)+P n Bad < ENNReal.ofReal γ := by
      have h2 : ENNReal.ofReal γ = ENNReal.ofReal (γ/2)+ENNReal.ofReal (γ/2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf
      rw [h2]
      exact ENNReal.add_lt_add_left ENNReal.ofReal_ne_top hn
    exact lt_of_le_of_lt hb hsum
  have hagree := perturbation_agree B Q V Vo hrow hanti
  refine ⟨hagree,?_⟩
  intro k hk γ hγ
  let A := fun n ↦ {ω | ∃ c, ¬NullSingletonClass ((ν n).map (fun m ↦ So n (v n ω) m c))}
  -- the oracle bounds, conditionally on `v`, from the i.i.d. rows with atomless marginals
  have horacle : ∀ n, ((B+1 : ℕ) : ℝ≥0∞)*Q n {x | DataDrivenRanks.rank (scaleScore (Vo n x)) 0 ≤ k} ≤
        k+((B+1 : ℕ) : ℝ≥0∞)*P n (A n) ∧
      (k : ℝ≥0∞)+1 ≤ ((B+1 : ℕ) : ℝ≥0∞)*Q n {x | DataDrivenRanks.rank (scaleScore (Vo n x)) 0 ≤ k}+
        Fintype.card J+((k : ℝ≥0∞)+1)*P n (A n) := by
    intro n
    let Sk : Set ((Fin (N n) → ℝ) × (Fin (B+1) → Fin (N n) → ℝ)) :=
      {q | DataDrivenRanks.rank (scaleScore (fun b ↦ So n q.1 (q.2 b))) 0 ≤ k}
    have hrows : Measurable (fun q : (Fin (N n) → ℝ) × (Fin (B+1) → Fin (N n) → ℝ) ↦
        fun b ↦ So n q.1 (q.2 b)) :=
      Measurable.of_eval (fun b ↦ (hSo n).comp (measurable_fst.prodMk
        ((measurable_pi_apply b).comp measurable_snd)))
    have hSk : MeasurableSet Sk :=
      measurableSet_le ((measurable_rank 0).comp (scale_score_measurable.comp hrows)) measurable_const
    have h1 : Q n {x | DataDrivenRanks.rank (scaleScore (Vo n x)) 0 ≤ k} =
        ∫⁻ ω, π n (Prod.mk (v n ω) ⁻¹' Sk) ∂(P n) := hevent n Sk hSk
    have hf : Measurable (fun ω ↦ π n (Prod.mk (v n ω) ⁻¹' Sk)) :=
      (measurable_measure_prodMk_left hSk).comp (hmv n)
    have hgood : ∀ ω, ω ∉ A n → ((k : ℝ≥0∞)+1 ≤ ((B+1 : ℕ) : ℝ≥0∞)*π n (Prod.mk (v n ω) ⁻¹' Sk)+
        Fintype.card J ∧ ((B+1 : ℕ) : ℝ≥0∞)*π n (Prod.mk (v n ω) ⁻¹' Sk) ≤ k) := by
      intro ω hω
      have hat : ∀ c, NullSingletonClass ((ν n).map (fun m ↦ So n (v n ω) m c)) := by
        intro c
        by_contra hc
        exact hω ⟨c,hc⟩
      have hb := iid_scale_rank_bounds (r := Fin (B+1)) (ν n) (fun m ↦ So n (v n ω) m)
        ((hSo n).comp (measurable_const.prodMk measurable_id)) hat 0 k (by simpa using hk)
      simp only [Fintype.card_fin] at hb
      exact hb
    constructor
    · rw [h1,← lintegral_const_mul _ hf]
      have hbound : ∀ ω, ((B+1 : ℕ) : ℝ≥0∞)*π n (Prod.mk (v n ω) ⁻¹' Sk) ≤ ((B+1 : ℕ) : ℝ≥0∞) := by
        intro ω
        calc ((B+1 : ℕ) : ℝ≥0∞)*π n (Prod.mk (v n ω) ⁻¹' Sk) ≤ ((B+1 : ℕ) : ℝ≥0∞)*1 := by
              gcongr
              exact prob_le_one (μ := π n)
          _ = _ := mul_one _
      exact lintegral_le_of_bad (P n) (fun ω ↦ ((B+1 : ℕ) : ℝ≥0∞)*π n (Prod.mk (v n ω) ⁻¹' Sk))
        (k : ℝ≥0∞) ((B+1 : ℕ) : ℝ≥0∞) (A n) hbound (fun ω hω ↦ (hgood ω hω).2)
    · rw [h1,← lintegral_const_mul _ hf]
      have hind : Measurable ((toMeasurable (P n) (A n)).indicator (fun _ : Ω ↦ (k : ℝ≥0∞)+1)) :=
        measurable_const.indicator (measurableSet_toMeasurable _ _)
      have hint : ∫⁻ ω, (((B+1 : ℕ) : ℝ≥0∞)*π n (Prod.mk (v n ω) ⁻¹' Sk)+Fintype.card J+
          (toMeasurable (P n) (A n)).indicator (fun _ ↦ (k : ℝ≥0∞)+1) ω) ∂(P n) =
          ∫⁻ ω, ((B+1 : ℕ) : ℝ≥0∞)*π n (Prod.mk (v n ω) ⁻¹' Sk) ∂(P n)+Fintype.card J+
            ((k : ℝ≥0∞)+1)*P n (A n) := by
        rw [lintegral_add_right _ hind,lintegral_add_right _ measurable_const,lintegral_const,
          measure_univ,mul_one,lintegral_indicator_const (measurableSet_toMeasurable _ _),
          measure_toMeasurable]
      rw [← hint]
      calc (k : ℝ≥0∞)+1 = ∫⁻ _ω, ((k : ℝ≥0∞)+1) ∂(P n) := by
            rw [lintegral_const,measure_univ,mul_one]
        _ ≤ _ := by
            apply lintegral_mono
            intro ω
            dsimp only
            by_cases hω : ω ∈ toMeasurable (P n) (A n)
            · rw [Set.indicator_of_mem hω]
              exact le_add_self
            · rw [Set.indicator_of_notMem hω,add_zero]
              exact (hgood ω (fun h ↦ hω (subset_toMeasurable _ _ h))).1
  -- the fitted rank event differs from the oracle one only where the scores differ
  have hsub1 : ∀ n, {x | DataDrivenRanks.rank (scaleScore (V n x)) 0 ≤ k} ⊆
      {x | DataDrivenRanks.rank (scaleScore (Vo n x)) 0 ≤ k} ∪
        {x | scaleScore (V n x) ≠ scaleScore (Vo n x)} := by
    intro n x hx
    by_cases h : scaleScore (V n x) = scaleScore (Vo n x)
    · left
      simpa only [Set.mem_ofPred_eq,h] using hx
    · exact Or.inr h
  have hsub2 : ∀ n, {x | DataDrivenRanks.rank (scaleScore (Vo n x)) 0 ≤ k} ⊆
      {x | DataDrivenRanks.rank (scaleScore (V n x)) 0 ≤ k} ∪
        {x | scaleScore (V n x) ≠ scaleScore (Vo n x)} := by
    intro n x hx
    by_cases h : scaleScore (V n x) = scaleScore (Vo n x)
    · left
      simpa only [Set.mem_ofPred_eq,h] using hx
    · exact Or.inr h
  -- the error terms vanish
  have hD := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hagree
  have hA := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hatom
  simp only [ENNReal.toReal_zero] at hD hA
  have hsmall : ∀ᶠ n in atTop, ((B+2 : ℕ) : ℝ)*((Q n {x | scaleScore (V n x) ≠ scaleScore (Vo n x)}).toReal+
      (P n (A n)).toReal) < γ := by
    have h := (hD.add hA).const_mul ((B+2 : ℕ) : ℝ)
    simp only [add_zero,mul_zero] at h
    exact h.eventually (gt_mem_nhds hγ)
  filter_upwards [hsmall] with n hn
  obtain ⟨hup,hlow⟩ := horacle n
  set d := (Q n {x | scaleScore (V n x) ≠ scaleScore (Vo n x)}).toReal with hd
  set s0 := (P n (A n)).toReal with hs0
  set a := (Q n).real {x | DataDrivenRanks.rank (scaleScore (V n x)) 0 ≤ k} with ha
  set o := (Q n).real {x | DataDrivenRanks.rank (scaleScore (Vo n x)) 0 ≤ k} with ho
  have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
  have hs00 : 0 ≤ s0 := ENNReal.toReal_nonneg
  have hao : a ≤ o+d := (measureReal_mono (hsub1 n)).trans (measureReal_union_le _ _)
  have hoa : o ≤ a+d := (measureReal_mono (hsub2 n)).trans (measureReal_union_le _ _)
  have hup' : ((B+1 : ℕ) : ℝ)*o ≤ k+((B+1 : ℕ) : ℝ)*s0 := by
    have := ENNReal.toReal_mono (by finiteness) hup
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at this
    simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast] at this
    exact this
  have hlow' : (k : ℝ)+1 ≤ ((B+1 : ℕ) : ℝ)*o+Fintype.card J+((k : ℝ)+1)*s0 := by
    have := ENNReal.toReal_mono (by finiteness) hlow
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness)] at this
    simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_add,ENNReal.toReal_one,
      ne_eq,ENNReal.natCast_ne_top,not_false_eq_true,ENNReal.one_ne_top] at this
    exact this
  have hkB : (k : ℝ)+1 ≤ ((B+2 : ℕ) : ℝ) := by
    have : (k : ℝ) ≤ ((B+1 : ℕ) : ℝ) := by exact_mod_cast hk
    push_cast at this ⊢
    linarith
  have hB1 : ((B+1 : ℕ) : ℝ) ≤ ((B+2 : ℕ) : ℝ) := by push_cast; linarith
  have hB0 : (0 : ℝ) ≤ ((B+1 : ℕ) : ℝ) := by positivity
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hoa hB0, mul_nonneg hB0 hd0,
      mul_le_mul_of_nonneg_right hkB hs00, mul_le_mul_of_nonneg_right hB1 hd0]
  · nlinarith [mul_le_mul_of_nonneg_left hao hB0, mul_le_mul_of_nonneg_right hB1 hs00,
      mul_le_mul_of_nonneg_right hB1 hd0]


/-- **Proposition `prop:F-perturbation`, formal for fixed `B`.** The oracle test is the fixed-part
test with the true covariance (`FKnown.F_known`): orderings and scales `w` are functions of
`v = H V^{-1/2} y` (in particular of `β̂(V)`), marks `(I − H) e` and `(I − H) ξ_b`, statistic
`statistic useCvM` (grid KS or root CvM) per column. The fitted test has an arbitrary primary
statistic vector `T0` and arbitrary secondary statistic vectors `Tsec(·, ξ_b)`, coupled to the
oracle ones through the same draws. Hypotheses: `Δ_0 → 0` and `Δ_1 → 0` in probability (for one
draw; the product structure gives every `b`), and the oracle nondegeneracy (PN). Conclusions:
the minimum-`p` scores, hence the single-column and the minimum-`p` values, of the fitted and the
oracle tests agree with probability tending to one; and the fitted test satisfies the bounds of
`prop:finite-rank-main` up to any `γ > 0` eventually: `k + 1 − J ≤ (B+1)·P(rank ≤ k) ≤ k` for every
`k ≤ B + 1` (for one column, the level `⌊α(B+1)⌋/(B+1)` in the limit). -/
theorem F_perturbation {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (N p : ℕ → ℕ) (hN : ∀ n, 0 < N n)
    (X : (n : ℕ) → Matrix (Fin (N n)) (Fin (p n)) ℝ)
    (Wh Vr : (n : ℕ) → Matrix (Fin (N n)) (Fin (N n)) ℝ) (hWV : ∀ n, Wh n*Vr n = 1)
    (β : (n : ℕ) → Fin (p n) → ℝ) (σ : ℕ → ℝ) (hσ : ∀ n, σ n ≠ 0)
    (e : (n : ℕ) → Ω → Fin (N n) → ℝ) (hme : ∀ n, Measurable (e n))
    (he : ∀ n, HasLaw (e n) (standardNormalLaw (Fin (N n))) (P n))
    (useCvM : Bool)
    (w : (n : ℕ) → (Fin (N n) → ℝ) → J → Fin (N n) → Fin (N n) → ℝ) (hw : ∀ n, Measurable (w n))
    (hw01 : ∀ n u c t i, 0 ≤ w n u c t i ∧ w n u c t i ≤ 1)
    (ho : ∀ n u c s t, (∀ i, w n u c s i ≤ w n u c t i) ∨ (∀ i, w n u c t i ≤ w n u c s i))
    (T0 : (n : ℕ) → Ω → J → ℝ) (Tsec : (n : ℕ) → Ω → (Fin (N n) → ℝ) → J → ℝ) (B : ℕ) :
    let R := fun n ↦ noiseProjection (Wh n*X n) (noFixed (N n))
    let H := fun n ↦ meanProjection (Wh n*X n) (noFixed (N n))
    let y := fun n ω ↦ X n *ᵥ β n+σ n • (Vr n *ᵥ e n ω)
    let v := fun n ω ↦ H n *ᵥ (Wh n *ᵥ y n ω)
    let marks := fun n ω ↦ (σ n)⁻¹ • (R n *ᵥ (Wh n *ᵥ y n ω))
    let So := fun n (u m : Fin (N n) → ℝ) (c : J) ↦ statistic useCvM (w n u c) m
    let Q := fun n ↦ (P n).prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin (N n))))
    let Vo := fun n (x : Ω × (Fin B → Fin (N n) → ℝ)) (b : Fin (B+1)) ↦
      So n (v n x.1) ((Fin.cons (marks n x.1) (fun b ↦ R n *ᵥ x.2 b) : Fin (B+1) → Fin (N n) → ℝ) b)
    let V := fun n (x : Ω × (Fin B → Fin (N n) → ℝ)) ↦
      (Fin.cons (T0 n x.1) (fun b ↦ Tsec n x.1 (x.2 b)) : Fin (B+1) → J → ℝ)
    (∀ η : ℝ, 0 < η → Tendsto (fun n ↦ P n {ω | ∃ c, η < |T0 n ω c-So n (v n ω) (marks n ω) c|})
      atTop (𝓝 0)) →
    (∀ η : ℝ, 0 < η → Tendsto (fun n ↦ ((P n).prod (standardNormalLaw (Fin (N n))))
      {x | ∃ c, η < |Tsec n x.1 x.2 c-So n (v n x.1) (R n *ᵥ x.2) c|}) atTop (𝓝 0)) →
    (∀ c γ, 0 < γ → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      P n {ω | ¬Nondegenerate useCvM (Matrix.fromCols (Wh n*X n) (noFixed (N n))) (w n (v n ω) c) δ}
        < ENNReal.ofReal γ) →
    Tendsto (fun n ↦ Q n {x | scaleScore (V n x) ≠ scaleScore (Vo n x)}) atTop (𝓝 0) ∧
    ∀ k : ℕ, k ≤ B+1 → ∀ γ : ℝ, 0 < γ → ∀ᶠ n in atTop,
      (k : ℝ)+1 ≤ (B+1 : ℕ)*(Q n).real {x | DataDrivenRanks.rank (scaleScore (V n x)) 0 ≤ k}+
        Fintype.card J+γ ∧
      (B+1 : ℕ)*(Q n).real {x | DataDrivenRanks.rank (scaleScore (V n x)) 0 ≤ k} ≤ (k : ℝ)+γ := by
  intro R H y v marks So Q Vo V hΔ0 hΔ1 hPN
  let ν := fun n ↦ (standardNormalLaw (Fin (N n))).map (fun z ↦ R n *ᵥ z)
  have hνp : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦ by dsimp only [ν]; infer_instance
  have hmy : ∀ n, Measurable (y n) := fun n ↦ by
    have := hme n
    dsimp only [y]
    fun_prop
  have hmv : ∀ n, Measurable (v n) := fun n ↦ by
    have := hmy n
    dsimp only [v]
    fun_prop
  have hmm : ∀ n, Measurable (marks n) := fun n ↦ by
    have := hmy n
    dsimp only [marks]
    fun_prop
  have hRm : ∀ n, Measurable (fun z : Fin (N n) → ℝ ↦ R n *ᵥ z) := fun n ↦ by fun_prop
  have hSo : ∀ n, Measurable (fun q : (Fin (N n) → ℝ) × (Fin (N n) → ℝ) ↦ So n q.1 q.2) :=
    fun n ↦ so_measurable useCvM (w n) (hw n)
  have hSoc : ∀ n c, Measurable (fun q : (Fin (N n) → ℝ) × (Fin (N n) → ℝ) ↦ So n q.1 q.2 c) :=
    fun n c ↦ (measurable_pi_apply c).comp (hSo n)
  have hSou : ∀ n (u : Fin (N n) → ℝ) c, Measurable (fun m ↦ So n u m c) :=
    fun n u c ↦ fixed_statistic_measurable useCvM (w n u c)
  have hjoint : ∀ n, ((P n).prod (Measure.pi (fun _ : Fin B ↦ standardNormalLaw (Fin (N n))))).map
      (fun x ↦ (v n x.1,(Fin.cons (marks n x.1) (fun b ↦ R n *ᵥ x.2 b) : Fin (B+1) → Fin (N n) → ℝ))) =
      ((P n).map (v n)).prod (Measure.pi (fun _ : Fin (B+1) ↦ ν n)) := fun n ↦
    (FKnown.F_known (J := J) (P n) (X n) (Wh n) (Vr n) (hWV n) (β n) (σ n) (hσ n) (e n) (hme n)
      (he n) (fun q ↦ So n q.1 q.2) (hSo n) B).2.2.1
  have hcore : ∀ n, (R n*(R n).transpose-
      residualMatrix (Matrix.fromCols (Wh n*X n) (noFixed (N n)))).PosSemidef := by
    intro n
    change (residualMatrix (Matrix.fromCols (Wh n*X n) (noFixed (N n)))*
      (residualMatrix (Matrix.fromCols (Wh n*X n) (noFixed (N n)))).transpose-
      residualMatrix (Matrix.fromCols (Wh n*X n) (noFixed (N n)))).PosSemidef
    rw [residual_matrix_symmetric,residual_matrix_idempotent,sub_self]
    exact Matrix.PosSemidef.zero
  have hcont := fun c : J ↦
    GaussianContractionContinuity.random_secondary_continuity P N hN useCvM
      (fun n ↦ Fin (p n) ⊕ Fin 0) (fun n _ ↦ Matrix.fromCols (Wh n*X n) (noFixed (N n)))
      (fun n _ ↦ R n) (fun n _ ↦ noise_projection_le_one (Wh n*X n)) (fun n _ ↦ hcore n)
      (fun n ω ↦ w n (v n ω) c) (fun n ω t i ↦ hw01 n (v n ω) c t i)
      (fun n ω s t ↦ ho n (v n ω) c s t) (hPN c)
  -- transport the statements about the draws `ξ` to the mark law `ν`
  have hreal : ∀ n ω c (x r : ℝ), (ν n).real {m | |So n (v n ω) m c-x| ≤ r} =
      (standardNormalLaw (Fin (N n))).real {z | |statistic useCvM (w n (v n ω) c) (R n *ᵥ z)-x| ≤ r} := by
    intro n ω c x r
    have hset : MeasurableSet {m : Fin (N n) → ℝ | |So n (v n ω) m c-x| ≤ r} :=
      measurableSet_le ((hSou n (v n ω) c).sub measurable_const).abs measurable_const
    rw [Measure.real,Measure.map_apply (hRm n) hset]
    rfl
  have hmapc : ∀ n ω c, (ν n).map (fun m ↦ So n (v n ω) m c) =
      (standardNormalLaw (Fin (N n))).map (fun z ↦ statistic useCvM (w n (v n ω) c) (R n *ᵥ z)) := by
    intro n ω c
    have hf : Measurable (fun m : Fin (N n) → ℝ ↦ So n (v n ω) m c) := hSou n (v n ω) c
    dsimp only [ν]
    rw [Measure.map_map hf (hRm n)]
    rfl
  have hband : ∀ c (η γ : ℝ), 0 < η → 0 < γ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
      P n {ω | ∃ x : ℝ, η ≤ (ν n).real {m | |So n (v n ω) m c-x| ≤ r}} < ENNReal.ofReal γ := by
    intro c η γ hη hγ
    obtain ⟨r,hr,hev⟩ := (hcont c).1 η γ hη hγ
    refine ⟨r,hr,?_⟩
    filter_upwards [hev] with n hn
    simpa only [hreal] using hn
  have hatom : Tendsto (fun n ↦ P n {ω | ∃ c, ¬NullSingletonClass ((ν n).map
      (fun m ↦ So n (v n ω) m c))}) atTop (𝓝 0) := by
    have hs := tendsto_finsetSum Finset.univ (fun c _ ↦ (hcont c).2)
    simp only [Finset.sum_const_zero] at hs
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ ↦ bot_le)
    intro n
    have he : {ω | ∃ c, ¬NullSingletonClass ((ν n).map (fun m ↦ So n (v n ω) m c))} =
        ⋃ c, {ω | ¬NullSingletonClass ((standardNormalLaw (Fin (N n))).map
          (fun z ↦ statistic useCvM (w n (v n ω) c) (R n *ᵥ z)))} := by
      ext ω
      simp only [hmapc,Set.mem_ofPred_eq,Set.mem_iUnion]
    dsimp only at ⊢
    rw [he]
    exact measure_iUnion_fintype_le (P n) _
  exact oracle_perturbation P N B v marks hmv hmm (fun n z ↦ R n *ᵥ z) hRm ν So hSo T0 Tsec
    hjoint hband hatom hΔ0 hΔ1

end FPerturbation
end P0
