import Paper0.SmoothOracleModulus
import Paper0.StudentisedPath
import Paper0.ConditionalFit
import ResidualProcesses.ConditionalFiniteUnion

/-! The finite family of smooth columns lives on a disjoint union of copies
of the compact threshold interval. Each column uses the same observations.
The interval is affinely parametrised by [0,1]. -/
open Filter Topology Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal BoundedContinuousFunction
namespace P0.SmoothFamily
open ResidualProcesses QuinticSmoothing ScoreEnvelope ProjectedScore OraclePath

abbrev Time := Set.Icc (0:ℝ) 1
variable {J : Type*} [MetricSpace J] [Fintype J] [Nonempty J]

omit [Nonempty J] in
theorem separate : ∃ d : ℝ, 0<d ∧ ∀ i j : J, dist i j ≤ d → i=j := by
  have pair (i j : J) : ∀ᶠ k : ℕ in atTop, dist i j ≤ 1/((k:ℝ)+1) → i=j := by
    by_cases hij : i=j
    · exact Eventually.of_forall fun _ _ ↦ hij
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually
      (gt_mem_nhds (dist_pos.mpr hij))] with k hk h
    exact False.elim (hk.not_ge h)
  obtain ⟨k,hk⟩ := (Filter.eventually_all.mpr (fun i ↦ Filter.eventually_all.mpr (pair i))).exists
  exact ⟨_, by positivity, hk⟩

noncomputable def weights {n : ℕ} (v : J → Fin n → ℝ) (l : J → ℝ) (t : J × Time) (i : Fin n) : ℝ :=
  base (v t.1 i + l t.1 * t.2.val)

noncomputable def coordinate {n : ℕ} (r : Fin n → ℝ) (v : J → Fin n → ℝ) (l : J → ℝ) :
    C(J × Time, ℝ) where
  toFun t := score r (weights v l t)
  continuous_toFun := by
    unfold score weights
    apply continuous_finsetSum; intro i _
    exact (base_contDiff.continuous.comp (((continuous_of_discreteTopology (f:=fun j ↦ v j i)).comp continuous_fst).add
      (((continuous_of_discreteTopology (f:=l)).comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)))).mul continuous_const

omit [MetricSpace J] [Fintype J] [Nonempty J] in
theorem norms {n : ℕ} (v : J → Fin n → ℝ) (l : J → ℝ) (t : J × Time) (i : Fin n) :
    |weights v l t i| ≤ 1 := by
  unfold weights; rw [abs_of_nonneg (base_bounds _).1]; exact (base_bounds _).2

variable {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
  {Ω : Type*} [MeasurableSpace Ω]

omit [Nonempty J] in
theorem measurable_coordinate
    (G : (n : ℕ) → Matrix (Fin n) (κ n) ℝ) (e : (n : ℕ) → Ω → Fin n → ℝ)
    (hm : ∀ n i, Measurable (fun ω ↦ e n ω i))
    (v : (n : ℕ) → J → Fin n → ℝ) (l : ℕ → J → ℝ) (n : ℕ) :
    Measurable (fun ω ↦ coordinate (marks (G n) (e n ω)) (v n) (l n)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  change Measurable (fun ω ↦ score (marks (G n) (e n ω)) (weights (v n) (l n) t))
  simp_rw [ProjectedScore.swap]; unfold score
  exact (Finset.measurable_sum _ (fun i _ ↦ (hm n i).const_mul _)).const_mul _

theorem equicontinuity (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (G : (n : ℕ) → Matrix (Fin n) (κ n) ℝ) (e : (n : ℕ) → Ω → Fin n → ℝ)
    (h2 : ∀ n i, MemLp (fun ω ↦ e n ω i) 2 (P n))
    (iso : ∀ n i j, (∫ ω, e n ω i*e n ω j ∂P n) = if i=j then 1 else 0)
    (v : (n : ℕ) → J → Fin n → ℝ) (l : ℕ → J → ℝ) {L : ℝ} (hL : 0≤L)
    (hl : ∀ n j, |l n j| ≤ L) {ε η : ℝ} (hε : 0<ε) (hη : 0<η) :
    ∃ δ>0, ∀ᶠ n in atTop, P n {ω | ∃ s t : J × Time, dist s t ≤ δ ∧
      ε < |score (marks (G n) (e n ω)) (weights (v n) (l n) s) -
           score (marks (G n) (e n ω)) (weights (v n) (l n) t)|} < ENNReal.ofReal η := by
  classical
  obtain ⟨d,hd,sep⟩ := separate (J:=J)
  let C := 30*L+2*(360*L*L)
  let m : ℝ := Fintype.card J
  have hm : 0 < m := by dsimp [m]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card J)
  have hC : 0≤C := by dsimp [C]; positivity
  let δ := min d (η*ε/(2*m*(C+1)))
  have hd' : 0<δ := lt_min hd (by positivity)
  refine ⟨δ,hd',Eventually.of_forall fun n ↦ ?_⟩
  let A := fun (j : J) ↦ {ω | ∃ s ∈ Set.Icc (0:ℝ) 1, ∃ t ∈ Set.Icc (0:ℝ) 1,
    |s-t| ≤ δ ∧ ε < |SmoothOracleModulus.path (marks (G n) (e n ω)) (v n j) (l n j) s -
      SmoothOracleModulus.path (marks (G n) (e n ω)) (v n j) (l n j) t|}
  have bounds j : P n (A j) ≤ ENNReal.ofReal (δ*C/ε) := by
    apply (SmoothOracleModulus.modulus (G n) (e n) (h2 n) (iso n) (v n j) (l n j) δ ε hd'.le hε).trans
    apply ENNReal.ofReal_le_ofReal; dsimp [C]; gcongr <;> apply hl
  apply lt_of_le_of_lt ((measure_mono (t:=⋃ j,A j) ?_).trans (measure_iUnion_fintype_le _ _)) ?_
  · rintro ω ⟨⟨j,s⟩,⟨k,t⟩,hk,h⟩
    rw [Prod.dist_eq] at hk
    obtain rfl := sep j k ((le_max_left _ _).trans (hk.trans (min_le_left _ _)))
    exact Set.mem_iUnion.mpr ⟨j,s.val,s.property,t.val,t.property,(le_max_right _ _).trans hk,h⟩
  · apply lt_of_le_of_lt (sum_le_sum (fun j _ ↦ bounds j))
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ div_nonneg (mul_nonneg hd'.le hC) hε.le)]
    apply (ENNReal.ofReal_lt_ofReal_iff hη).mpr
    simp only [sum_const,card_univ,nsmul_eq_mul]
    change m*(δ*C/ε) < η
    have hδ := (le_div_iff₀ (by positivity : 0<2*m*(C+1))).mp (min_le_right d (η*ε/(2*m*(C+1))))
    rw [← mul_div_assoc,div_lt_iff₀ hε]; nlinarith [mul_pos hd' hm,mul_nonneg (mul_nonneg hd'.le hm.le) hC]

end P0.SmoothFamily
