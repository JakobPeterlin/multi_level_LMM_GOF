import Paper0.MinimumRankConsistency

/-! Finite-sample calibration for random signs on invariant units. The
finite sign calculation is shared with the companion study. This module
contains the argument used by Paper 0, with its own verified imports. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped ENNReal
namespace P0.SignRanks
open ResidualProcesses DataDrivenRanks FiniteRankCalibration
set_option linter.unusedSectionVars false

/-- The law of a random sign, `(δ₋₁ + δ₁)/2`. -/
noncomputable def rad : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (-1) + Measure.dirac 1)

instance : IsProbabilityMeasure rad := by
  constructor
  simp only [rad, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [← two_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem rad_singleton {s : ℝ} (hs : s = 1 ∨ s = -1) : rad {s} = 2⁻¹ := by
  rcases hs with rfl | rfl
  · simp [rad, Measure.dirac_apply', Set.indicator]
    norm_num
  · simp [rad, Measure.dirac_apply', Set.indicator]
    norm_num

/-- A random sign takes the values `±1` almost surely. -/
theorem rad_support : rad {x : ℝ | ¬(x = 1 ∨ x = -1)} = 0 := by
  have hm : MeasurableSet {x : ℝ | ¬(x = 1 ∨ x = -1)} :=
    ((measurableSet_singleton 1).union (measurableSet_singleton (-1))).compl
  simp only [rad, Measure.smul_apply, Measure.add_apply, smul_eq_mul,
    Measure.dirac_apply' _ hm, Set.indicator, Set.mem_ofPred_eq]
  norm_num

/-- `ξ ↦ sξ` preserves the law of a random sign for `s = ±1`. -/
theorem rad_map_mul {s : ℝ} (hs : s = 1 ∨ s = -1) : rad.map (fun x ↦ s * x) = rad := by
  have hm : Measurable (fun x : ℝ ↦ s * x) := by fun_prop
  have h1 : (Measure.dirac (-1 : ℝ)).map (fun x ↦ s * x) = Measure.dirac (s * -1) :=
    Measure.map_dirac' hm _
  have h2 : (Measure.dirac (1 : ℝ)).map (fun x ↦ s * x) = Measure.dirac (s * 1) :=
    Measure.map_dirac' hm _
  rw [rad, Measure.map_smul _ hm.aemeasurable, Measure.map_add _ _ hm, h1, h2]
  rcases hs with rfl | rfl
  · norm_num
  · norm_num [add_comm]

theorem rad_integral_id : ∫ x, x ∂rad = 0 := by
  simp only [rad]
  rw [integral_smul_measure, integral_add_measure (integrable_dirac enorm_lt_top)
    (integrable_dirac enorm_lt_top), integral_dirac, integral_dirac]
  norm_num

theorem rad_integral_sq : ∫ x, x ^ 2 ∂rad = 1 := by
  simp only [rad]
  rw [integral_smul_measure, integral_add_measure (integrable_dirac enorm_lt_top)
    (integrable_dirac enorm_lt_top), integral_dirac, integral_dirac]
  norm_num

/-- The law of `m` independent random signs. -/
noncomputable abbrev signs (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ ↦ rad)

variable {m : ℕ}

/-- A sign vector has all coordinates `±1` almost surely. -/
theorem signs_ae : ∀ᵐ x ∂(signs m), ∀ U, x U = 1 ∨ x U = -1 := by
  rw [ae_all_iff]
  intro U
  rw [ae_iff]
  exact Measure.pi_eval_preimage_null (fun _ ↦ rad) rad_support

/-- Coordinatewise multiplication by a fixed sign vector preserves the law of the signs. -/
theorem signs_map_mul (D : Fin m → ℝ) (hD : ∀ U, D U = 1 ∨ D U = -1) :
    MeasurePreserving (fun x U ↦ D U * x U) (signs m) (signs m) :=
  measurePreserving_pi (fun _ ↦ rad) (fun _ ↦ rad)
    (fun U ↦ ⟨by fun_prop, rad_map_mul (hD U)⟩)

/-- `P(ξ^±_U = s for all U ∈ S) = 2^{-|S|}`. -/
theorem signs_const_on (S : Finset (Fin m)) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    MeasurableSet {x : Fin m → ℝ | ∀ U ∈ S, x U = s} ∧
      (signs m).real {x | ∀ U ∈ S, x U = s} = (1 / 2 : ℝ) ^ S.card := by
  classical
  have hset : {x : Fin m → ℝ | ∀ U ∈ S, x U = s} =
      Set.univ.pi (fun U ↦ if U ∈ S then {s} else Set.univ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h U
      by_cases hU : U ∈ S
      · simp only [hU, ↓reduceIte, Set.mem_singleton_iff]; exact h U hU
      · simp only [hU, ↓reduceIte, Set.mem_univ]
    · intro h U hU
      have := h U
      simp only [hU, ↓reduceIte, Set.mem_singleton_iff] at this
      exact this
  have hmeas : MeasurableSet (Set.univ.pi (fun U : Fin m ↦ if U ∈ S then ({s} : Set ℝ) else Set.univ)) :=
    MeasurableSet.univ_pi (fun U ↦ by split_ifs <;> simp)
  refine ⟨hset ▸ hmeas, ?_⟩
  rw [Measure.real, hset, Measure.pi_pi]
  have hU : ∀ U, rad (if U ∈ S then {s} else Set.univ) = if U ∈ S then 2⁻¹ else 1 := by
    intro U
    split_ifs
    · exact rad_singleton hs
    · exact measure_univ
  simp_rw [hU]
  rw [Finset.prod_ite_mem univ S, Finset.univ_inter, Finset.prod_const, ENNReal.toReal_pow,
    ENNReal.toReal_inv]
  norm_num

/-- `P(the signs on S are all equal) = 2^{1-|S|}` for a nonempty set `S` of units. -/
theorem signs_equal_on (S : Finset (Fin m)) (hS : S.Nonempty) :
    MeasurableSet ({x : Fin m → ℝ | ∀ U ∈ S, x U = 1} ∪ {x | ∀ U ∈ S, x U = -1}) ∧
    (signs m).real ({x : Fin m → ℝ | ∀ U ∈ S, x U = 1} ∪ {x | ∀ U ∈ S, x U = -1}) =
      2 * (1 / 2 : ℝ) ^ S.card := by
  obtain ⟨h1m, h1⟩ := signs_const_on S (Or.inl rfl)
  obtain ⟨h2m, h2⟩ := signs_const_on S (Or.inr rfl)
  refine ⟨h1m.union h2m, ?_⟩
  have hdisj : Disjoint {x : Fin m → ℝ | ∀ U ∈ S, x U = 1} {x | ∀ U ∈ S, x U = -1} := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    obtain ⟨U, hU⟩ := hS
    have := (hx1 U hU).symm.trans (hx2 U hU)
    norm_num at this
  rw [measureReal_union hdisj h2m, h1, h2]
  ring


variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Minimum attainable upper tail. For an even statistic, `p^±_∞ ≥ 2^{1-m}`:
the draws `±1` reproduce the primary statistic. -/
theorem signs_floor (hm : 0 < m) (T : E → ℝ) (hT : ∀ w, T (-w) = T w) (ψ : Fin m → E) :
    2 * (1 / 2 : ℝ) ^ m ≤ (signs m).real {x | T (∑ U, ψ U) ≤ T (∑ U, x U • ψ U)} := by
  have hS : (univ : Finset (Fin m)).Nonempty := univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  obtain ⟨-, h⟩ := signs_equal_on (univ : Finset (Fin m)) hS
  rw [card_univ, Fintype.card_fin] at h
  rw [← h]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  simp only [Set.mem_union, Set.mem_ofPred_eq, mem_univ, true_implies] at hx ⊢
  rcases hx with h1 | h1
  · simp [h1]
  · simp only [h1, neg_smul, one_smul, Finset.sum_neg_distrib, hT, le_refl]

variable {Y V : Type*} [MeasurableSpace Y] [MeasurableSpace V] {m : ℕ}

/-- A sign vector: all coordinates are `±1`. -/
def IsSign (D : Fin m → ℝ) : Prop := ∀ U, D U = 1 ∨ D U = -1

/-- The rows of statistics for the multiplier vectors `u b`. -/
def rows {N : ℕ} (stat : (Fin m → ℝ) → Y → V) (y : Y) (u : Fin N → Fin m → ℝ) : Fin N → V :=
  fun b ↦ stat (u b) y

/-- The multiplier vectors of the test: `1` for the primary row, then the `B` draws. -/
def withOne {B : ℕ} (x : Fin B → Fin m → ℝ) : Fin (B + 1) → Fin m → ℝ :=
  Fin.cons (fun _ ↦ 1) x

theorem cons_measurable {B : ℕ} :
    Measurable (fun p : (Fin m → ℝ) × (Fin B → Fin m → ℝ) ↦
      (Fin.cons p.1 p.2 : Fin (B + 1) → Fin m → ℝ)) := by
  refine measurable_pi_iff.mpr (fun b ↦ ?_)
  refine Fin.cases ?_ (fun j ↦ ?_) b
  · simp only [Fin.cons_zero]; exact measurable_fst
  · simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd

theorem withOne_measurable {B : ℕ} : Measurable (withOne (m := m) (B := B)) :=
  cons_measurable.comp (measurable_const.prodMk measurable_id)

theorem rows_measurable {N : ℕ} {stat : (Fin m → ℝ) → Y → V}
    (hstat : Measurable (fun p : (Fin m → ℝ) × Y ↦ stat p.1 p.2)) :
    Measurable (fun p : Y × (Fin N → Fin m → ℝ) ↦ rows stat p.1 p.2) := by
  refine measurable_pi_iff.mpr (fun b ↦ ?_)
  have : Measurable (fun p : Y × (Fin N → Fin m → ℝ) ↦ (p.2 b, p.1)) := by fun_prop
  exact hstat.comp this

/-- Coordinatewise multiplication of the draws by a sign vector preserves their law. -/
theorem draws_map_mul {B : ℕ} (D : Fin m → ℝ) (hD : IsSign D) :
    MeasurePreserving (fun (x : Fin B → Fin m → ℝ) b U ↦ D U * x b U)
      (Measure.pi fun _ : Fin B ↦ signs m) (Measure.pi fun _ : Fin B ↦ signs m) :=
  measurePreserving_pi (fun _ ↦ signs m) (fun _ ↦ signs m)
    (fun _ ↦ signs_map_mul D hD)

/-- `B + 1` independent sign vectors split into the first one and the others. -/
theorem split_lintegral {B : ℕ} (f : (Fin (B + 1) → Fin m → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ u, f u ∂(Measure.pi fun _ : Fin (B + 1) ↦ signs m) =
      ∫⁻ D, ∫⁻ x, f (Fin.cons D x) ∂(Measure.pi fun _ : Fin B ↦ signs m) ∂(signs m) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (B + 1) ↦ signs m) 0
  have hmp' := hmp.symm
  rw [← hmp'.lintegral_comp hf, lintegral_prod (fun z ↦ f ((MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (B + 1) ↦ Fin m → ℝ) 0).symm z)) (hf.comp (MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (B + 1) ↦ Fin m → ℝ) 0).symm.measurable).aemeasurable]
  congr 1
  funext D
  congr 1
  funext x
  congr 1
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.insertNth_zero']

section Swap

variable (ν : Measure Y) [IsProbabilityMeasure ν] (act : (Fin m → ℝ) → Y → Y)
  (stat : (Fin m → ℝ) → Y → V)

/-- **Re-rooting the primary row.** On an invariant event `A`, the rows formed from
the multiplier vectors `(1, x_1, …, x_B)` have the law of the rows formed from `B + 1`
independent sign vectors. -/
theorem law_swap {B : ℕ} (hinv : ∀ D, IsSign D → MeasurePreserving (act D) ν ν)
    (hstat : Measurable (fun p : (Fin m → ℝ) × Y ↦ stat p.1 p.2))
    (hcov : ∀ D x y, IsSign D → stat x (act D y) = stat (fun U ↦ D U * x U) y)
    {A : Set Y} (hA : MeasurableSet A) (hAinv : ∀ D, IsSign D → act D ⁻¹' A = A)
    {Q : Set (Fin (B + 1) → V)} (hQ : MeasurableSet Q) :
    (ν.prod (Measure.pi fun _ : Fin B ↦ signs m))
        {p | p.1 ∈ A ∧ rows stat p.1 (withOne p.2) ∈ Q} =
      (ν.prod (Measure.pi fun _ : Fin (B + 1) ↦ signs m))
        {p | p.1 ∈ A ∧ rows stat p.1 p.2 ∈ Q} := by
  set πB := Measure.pi fun _ : Fin B ↦ signs m with hπB
  set πB1 := Measure.pi fun _ : Fin (B + 1) ↦ signs m with hπB1
  have hrows := rows_measurable (N := B + 1) hstat
  -- the measurable sets involved
  have hS2 : MeasurableSet {q : (Y × (Fin m → ℝ)) × (Fin B → Fin m → ℝ) |
      rows stat q.1.1 (Fin.cons q.1.2 q.2) ∈ Q} := by
    refine hQ.preimage (hrows.comp (measurable_fst.comp measurable_fst |>.prodMk ?_))
    exact cons_measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  -- `H y D = πB {x | rows y (cons D x) ∈ Q}`
  set H : Y × (Fin m → ℝ) → ℝ≥0∞ := fun q ↦ πB {x | rows stat q.1 (Fin.cons q.2 x) ∈ Q} with hH
  have hHm : Measurable H := measurable_measure_prodMk_left hS2
  set h : Y → ℝ≥0∞ := fun y ↦ πB {x | rows stat y (withOne x) ∈ Q} with hh
  have hhm : Measurable h := by
    have : h = fun y ↦ H (y, fun _ ↦ 1) := by
      funext y; simp only [hh, hH, withOne]
    rw [this]
    exact hHm.comp (measurable_id.prodMk measurable_const)
  -- the left side as an integral
  have hL : (ν.prod πB) {p | p.1 ∈ A ∧ rows stat p.1 (withOne p.2) ∈ Q} =
      ∫⁻ y, A.indicator h y ∂ν := by
    have hmeas : MeasurableSet {p : Y × (Fin B → Fin m → ℝ) |
        p.1 ∈ A ∧ rows stat p.1 (withOne p.2) ∈ Q} :=
      (measurable_fst hA).inter (hQ.preimage (hrows.comp
        (measurable_fst.prodMk (withOne_measurable.comp measurable_snd))))
    rw [Measure.prod_apply hmeas]
    congr 1
    funext y
    by_cases hy : y ∈ A
    · simp [hy, Set.indicator_of_mem, hh]
    · simp [hy]
  have hR : (ν.prod πB1) {p | p.1 ∈ A ∧ rows stat p.1 p.2 ∈ Q} =
      ∫⁻ y, A.indicator (fun y ↦ πB1 {u | rows stat y u ∈ Q}) y ∂ν := by
    have hmeas : MeasurableSet {p : Y × (Fin (B + 1) → Fin m → ℝ) |
        p.1 ∈ A ∧ rows stat p.1 p.2 ∈ Q} :=
      (measurable_fst hA).inter (hQ.preimage hrows)
    rw [Measure.prod_apply hmeas]
    congr 1
    funext y
    by_cases hy : y ∈ A
    · simp [hy, Set.indicator_of_mem]
    · simp [hy]
  -- for every sign vector `D`, the left side equals `∫ 1_A H(·, D)`
  have hD : ∀ D, IsSign D → ∫⁻ y, A.indicator h y ∂ν = ∫⁻ y, A.indicator (fun y ↦ H (y, D)) y ∂ν := by
    intro D hDs
    rw [← (hinv D hDs).lintegral_comp ((hhm.indicator hA))]
    congr 1
    funext y
    have hmem : act D y ∈ A ↔ y ∈ A := by
      constructor
      · intro h1; rw [← hAinv D hDs]; exact h1
      · intro h1; rw [← hAinv D hDs] at h1; exact h1
    by_cases hy : y ∈ A
    · rw [Set.indicator_of_mem (hmem.mpr hy), Set.indicator_of_mem hy]
      simp only [hh, hH]
      have hpre : {x : Fin B → Fin m → ℝ | rows stat (act D y) (withOne x) ∈ Q} =
          (fun (x : Fin B → Fin m → ℝ) b U ↦ D U * x b U) ⁻¹'
            {x | rows stat y (Fin.cons D x) ∈ Q} := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_preimage]
        have : rows stat (act D y) (withOne x) = rows stat y (Fin.cons D (fun b U ↦ D U * x b U)) := by
          funext b
          simp only [rows]
          rw [hcov D _ y hDs]
          congr 1
          funext U
          refine Fin.cases ?_ (fun j ↦ ?_) b
          · simp [withOne]
          · simp [withOne]
        rw [this]
      rw [hpre]
      exact (draws_map_mul D hDs).measure_preimage
        (hQ.preimage (hrows.comp (measurable_const.prodMk
          (cons_measurable.comp (measurable_const.prodMk measurable_id))))).nullMeasurableSet
    · rw [Set.indicator_of_notMem (fun h1 ↦ hy (hmem.mp h1)), Set.indicator_of_notMem hy]
  -- average over `D`
  have havg : ∫⁻ y, A.indicator h y ∂ν =
      ∫⁻ D, ∫⁻ y, A.indicator (fun y ↦ H (y, D)) y ∂ν ∂(signs m) := by
    have hae : ∀ᵐ D ∂(signs m), ∫⁻ y, A.indicator h y ∂ν =
        ∫⁻ y, A.indicator (fun y ↦ H (y, D)) y ∂ν := by
      filter_upwards [signs_ae] with D hDs
      exact hD D hDs
    rw [← lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  have hjoint : Measurable (fun q : (Fin m → ℝ) × Y ↦ A.indicator (fun y ↦ H (y, q.1)) q.2) := by
    have : (fun q : (Fin m → ℝ) × Y ↦ A.indicator (fun y ↦ H (y, q.1)) q.2) =
        (fun q : (Fin m → ℝ) × Y ↦ (A.indicator (fun _ ↦ (1 : ℝ≥0∞)) q.2) * H (q.2, q.1)) := by
      funext q
      by_cases hq : q.2 ∈ A <;> simp [hq]
    rw [this]
    exact ((measurable_const.indicator hA).comp measurable_snd).mul
      (hHm.comp (measurable_snd.prodMk measurable_fst))
  rw [hL, hR, havg, lintegral_lintegral_swap hjoint.aemeasurable]
  congr 1
  funext y
  by_cases hy : y ∈ A
  · simp only [Set.indicator_of_mem hy, hH]
    have hset : MeasurableSet {u : Fin (B + 1) → Fin m → ℝ | rows stat y u ∈ Q} :=
      hQ.preimage (hrows.comp (measurable_const.prodMk measurable_id))
    rw [← lintegral_indicator_one hset, split_lintegral _ (measurable_one.indicator hset)]
    congr 1
    funext D
    have hs' : MeasurableSet {x : Fin B → Fin m → ℝ | rows stat y (Fin.cons D x) ∈ Q} :=
      hset.preimage (cons_measurable.comp (measurable_const.prodMk measurable_id))
    rw [← lintegral_indicator_one hs']
    rfl
  · simp only [Set.indicator_of_notMem hy, lintegral_zero]

/-- Conditional rank bound. For a measurable permutation-equivariant score of the
rows (the negated statistics for one statistic, the minimum-`p` score `scaleScore` over the
scales) and every invariant event `A`, `(B+1) P(A ∩ {rank of the primary row ≤ k}) ≤ k P(A)`. -/
theorem exch_bound {B : ℕ} (hinv : ∀ D, IsSign D → MeasurePreserving (act D) ν ν)
    (hstat : Measurable (fun p : (Fin m → ℝ) × Y ↦ stat p.1 p.2))
    (hcov : ∀ D x y, IsSign D → stat x (act D y) = stat (fun U ↦ D U * x U) y)
    {A : Set Y} (hA : MeasurableSet A) (hAinv : ∀ D, IsSign D → act D ⁻¹' A = A)
    (score : (Fin (B + 1) → V) → Fin (B + 1) → ℝ) (hscore : Measurable score)
    (hequiv : ∀ z (σ : Equiv.Perm (Fin (B + 1))), score (z ∘ σ) = score z ∘ σ)
    (k : ℕ) (hk : k ≤ B + 1) :
    ((B : ℝ≥0∞) + 1) * (ν.prod (Measure.pi fun _ : Fin B ↦ signs m))
        {p | p.1 ∈ A ∧ rank (score (rows stat p.1 (withOne p.2))) 0 ≤ k} ≤ k * ν A := by
  have hQ : MeasurableSet {z : Fin (B + 1) → V | rank (score z) 0 ≤ k} :=
    measurableSet_le ((measurable_rank 0).comp hscore) measurable_const
  have hswap := law_swap ν act stat hinv hstat hcov hA hAinv hQ
  simp only [Set.mem_ofPred_eq] at hswap
  rw [hswap]
  have hrows := rows_measurable (N := B + 1) hstat
  have hmeas : MeasurableSet {p : Y × (Fin (B + 1) → Fin m → ℝ) |
      p.1 ∈ A ∧ rank (score (rows stat p.1 p.2)) 0 ≤ k} :=
    (measurable_fst hA).inter (hQ.preimage hrows)
  rw [Measure.prod_apply hmeas, ← lintegral_const_mul _ (measurable_measure_prodMk_left hmeas),
    ← lintegral_indicator_const hA]
  refine lintegral_mono (fun y ↦ ?_)
  by_cases hy : y ∈ A
  · rw [Set.indicator_of_mem hy]
    have hpre : Prod.mk y ⁻¹' {p : Y × (Fin (B + 1) → Fin m → ℝ) |
        p.1 ∈ A ∧ rank (score (rows stat p.1 p.2)) 0 ≤ k} =
        {u | rank ((fun z ↦ score (rows stat y z)) u) 0 ≤ k} := by
      ext u; simp [hy]
    rw [hpre]
    have hm : Measurable (fun z : Fin (B + 1) → Fin m → ℝ ↦ score (rows stat y z)) :=
      hscore.comp (hrows.comp (measurable_const.prodMk measurable_id))
    have heq : ∀ (z : Fin (B + 1) → Fin m → ℝ) (σ : Equiv.Perm (Fin (B + 1))),
        score (rows stat y (z ∘ σ)) = score (rows stat y z) ∘ σ := by
      intro z σ
      rw [← hequiv]
      rfl
    have h := iid_rank_conservative (signs m) (fun z ↦ score (rows stat y z)) hm heq 0 k
      (by simpa using hk)
    simp only [Fintype.card_fin] at h
    push_cast at h
    exact h
  · have hpre : Prod.mk y ⁻¹' {p : Y × (Fin (B + 1) → Fin m → ℝ) |
        p.1 ∈ A ∧ rank (score (rows stat p.1 p.2)) 0 ≤ k} = ∅ := by
      ext u; simp [hy]
    rw [hpre, measure_empty, mul_zero]
    exact zero_le

/-- The rows of the test with one statistic per row: the primary statistic, then the
secondary ones. -/
theorem rows_withOne {B : ℕ} (y : Y) (x : Fin B → Fin m → ℝ) :
    rows stat y (withOne x) = Fin.cons (stat (fun _ ↦ 1) y) (fun b ↦ stat (x b) y) := by
  funext b
  refine Fin.cases ?_ (fun j ↦ ?_) b <;> simp [rows, withOne]

theorem exch_minp {B : ℕ} {J : Type*} [Fintype J] [Nonempty J] (stat : (Fin m → ℝ) → Y → J → ℝ)
    (hinv : ∀ D, IsSign D → MeasurePreserving (act D) ν ν)
    (hstat : Measurable (fun p : (Fin m → ℝ) × Y ↦ stat p.1 p.2))
    (hcov : ∀ D x y, IsSign D → stat x (act D y) = stat (fun U ↦ D U * x U) y)
    {A : Set Y} (hA : MeasurableSet A) (hAinv : ∀ D, IsSign D → act D ⁻¹' A = A)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ((B : ℝ≥0∞) + 1) * (ν.prod (Measure.pi fun _ : Fin B ↦ signs m))
        {p | p.1 ∈ A ∧ ScaleRankLaw.pvalue B (stat (fun _ ↦ 1) p.1, fun b ↦ stat (p.2 b) p.1) ≤ α} ≤
      ⌊α * ((B : ℝ) + 1)⌋₊ * ν A := by
  set k := ⌊α * ((B : ℝ) + 1)⌋₊ with hkdef
  have hk : k ≤ B + 1 := Nat.floor_le_of_le (by push_cast; nlinarith)
  have h := exch_bound ν act stat hinv hstat hcov hA hAinv scaleScore scale_score_measurable
    (fun z σ ↦ scale_score_equivariant z σ) k hk
  refine le_trans (le_of_eq ?_) h
  congr 2
  ext p
  simp only [Set.mem_ofPred_eq]
  refine and_congr Iff.rfl ?_
  rw [WeakRankCalibration.pvalue_le_iff B hα0]
  simp only [ScaleRankLaw.rejection, Set.mem_ofPred_eq, ScaleRankStability.array, rows_withOne]
  have : ⌊α * ((B + 1 : ℕ) : ℝ)⌋₊ = k := by push_cast; rfl
  rw [this]

end Swap
end P0.SignRanks
