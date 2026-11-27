import ResidualProcesses.TightFiniteLimits
import ResidualProcesses.StochasticBounds
import ResidualProcesses.PrimaryCorrection

/-! Joint processes over finitely many smoothing scales (Corollary `cor:data-driven-minp`(a)).

For `m = |J|` scales and a threshold index set `I`, the vector `(W_j)_{j ∈ J}` of processes
in `ℓ^∞(I)` (with the maximum of the supremum norms) is identified isometrically with one
bounded path on the joint index set `J × I`.  The joint index is the type synonym
`JointIndex J I`; a joint path `x` has scale-`j` slice `slice j x ∈ ℓ^∞(I)`, and a vector of
paths is assembled by `join`.

This file proves the deterministic and measure-theoretic facts behind the written proof
"component tightness implies tightness of a finite product":

* `norm_le_iff`, `lt_dist_iff`: the joint supremum norm is the maximum of the slice norms;
* `finiteApproximation_of_slices`: deterministic finite approximation (the metric-free
  asymptotic tightness criterion of `TightFiniteLimits`) of every slice gives it for the
  joint path (union of the slice nets, union bound);
* `tight_of_coordinates`, `tight_of_slices`, `tight_vec_of_slices`: tightness of every
  slice law gives tightness of the joint law (finite product of compacts);
* `small_of_slices`, `small_vec_of_slices`: negligibility of every slice gives joint
  negligibility;
* the pseudometric on `JointIndex J I` (`2^{|J|}` times the threshold distance within a
  scale, plus `2` across scales), its total boundedness and the transfer of uniform
  continuity, used for the conditional (secondary) argument. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace JointScaleIndex

open BoundedProcesses TightFiniteLimits PrimaryCorrection StochasticBounds

/-- The joint index set of finitely many scales: a scale `j` and a threshold `s`.  A type
synonym of `J × I`, so that it can carry its own pseudometric. -/
def JointIndex (J I : Type*) : Type _ := J × I

namespace JointIndex

variable {J I : Type*}

/-- Threshold `s` at scale `j`. -/
def mk (j : J) (s : I) : JointIndex J I := (j, s)

/-- The scale of a joint index. -/
def scale (p : JointIndex J I) : J := Prod.fst (p : J × I)

/-- The threshold of a joint index. -/
def point (p : JointIndex J I) : I := Prod.snd (p : J × I)

@[simp] theorem scale_mk (j : J) (s : I) : scale (mk j s) = j := rfl

@[simp] theorem point_mk (j : J) (s : I) : point (mk j s) = s := rfl

@[simp] theorem mk_scale_point (p : JointIndex J I) : mk (scale p) (point p) = p := rfl

theorem ext {p q : JointIndex J I} (h1 : scale p = scale q) (h2 : point p = point q) :
    p = q := Prod.ext h1 h2

instance [Nonempty J] [Nonempty I] : Nonempty (JointIndex J I) :=
  ⟨mk (Classical.arbitrary J) (Classical.arbitrary I)⟩

end JointIndex

open JointIndex

section Paths

variable {J I : Type*}

/-- The scale-`j` slice of a joint path. -/
noncomputable def slice (j : J) (x : BoundedPath (JointIndex J I)) : BoundedPath I :=
  precompose (mk j) x

theorem slice_apply (j : J) (x : BoundedPath (JointIndex J I)) (s : I) :
    slice j x s = x (mk j s) := rfl

/-- The slice as a continuous linear contraction. -/
noncomputable def sliceCLM (j : J) : BoundedPath (JointIndex J I) →L[ℝ] BoundedPath I :=
  precomposeCLM (mk j)

theorem sliceCLM_apply (j : J) (x : BoundedPath (JointIndex J I)) :
    sliceCLM j x = slice j x := rfl

theorem slice_continuous (j : J) : Continuous (slice (I := I) j) :=
  (sliceCLM (I := I) j).continuous

theorem slice_sub (j : J) (x y : BoundedPath (JointIndex J I)) :
    slice j (x - y) = slice j x - slice j y :=
  (sliceCLM j).map_sub x y

theorem slice_add (j : J) (x y : BoundedPath (JointIndex J I)) :
    slice j (x + y) = slice j x + slice j y :=
  (sliceCLM j).map_add x y

theorem norm_slice_le (j : J) (x : BoundedPath (JointIndex J I)) : ‖slice j x‖ ≤ ‖x‖ :=
  precompose_norm_le _ _

theorem slice_correction {q : Type*} [Fintype q] (j : J) (A : q → BoundedPath (JointIndex J I))
    (τ : q → ℝ) : slice j (correction A τ) = correction (fun i ↦ slice j (A i)) τ := by
  ext s
  rw [slice_apply, correction_apply, correction_apply]
  rfl

variable [Fintype J]

/-- Assemble a vector of paths, one per scale, into a joint path. -/
noncomputable def join (x : J → BoundedPath I) : BoundedPath (JointIndex J I) :=
  ⟨fun p ↦ x (scale p) (point p), memℓp_infty ⟨‖x‖, by
    rintro _ ⟨p, rfl⟩
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (x (scale p)) (point p)).trans
      (norm_le_pi_norm x (scale p))⟩⟩

theorem join_apply (x : J → BoundedPath I) (p : JointIndex J I) :
    join x p = x (scale p) (point p) := rfl

@[simp] theorem slice_join (x : J → BoundedPath I) (j : J) : slice j (join x) = x j := by
  ext s
  rfl

@[simp] theorem join_slice (x : BoundedPath (JointIndex J I)) :
    join (fun j ↦ slice j x) = x := by
  ext p
  rfl

theorem norm_join_le (x : J → BoundedPath I) : ‖join x‖ ≤ ‖x‖ := by
  apply lp.norm_le_of_forall_le (norm_nonneg x)
  intro p
  exact (lp.norm_apply_le_norm ENNReal.top_ne_zero (x (scale p)) (point p)).trans
    (norm_le_pi_norm x (scale p))

/-- `join` as a continuous linear contraction. -/
noncomputable def joinCLM : (J → BoundedPath I) →L[ℝ] BoundedPath (JointIndex J I) :=
  LinearMap.mkContinuous
    { toFun := join
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
    1 (fun x ↦ by
      change ‖join x‖ ≤ 1 * ‖x‖
      simpa only [one_mul] using norm_join_le x)

theorem joinCLM_apply (x : J → BoundedPath I) : joinCLM x = join x := rfl

theorem join_continuous : Continuous (join (J := J) (I := I)) :=
  (joinCLM (J := J) (I := I)).continuous

theorem join_sub (x y : J → BoundedPath I) : join (x - y) = join x - join y :=
  (joinCLM (J := J) (I := I)).map_sub x y

theorem join_sub' (x y : J → BoundedPath I) :
    join (fun j ↦ x j - y j) = join x - join y :=
  join_sub x y

theorem join_add' (x y : J → BoundedPath I) :
    join (fun j ↦ x j + y j) = join x + join y :=
  (joinCLM (J := J) (I := I)).map_add x y

theorem join_correction {q : Type*} [Fintype q] (A : J → q → BoundedPath I) (τ : q → ℝ) :
    join (fun j ↦ correction (A j) τ) = correction (fun i ↦ join (fun j ↦ A j i)) τ := by
  ext p
  rw [join_apply, correction_apply, correction_apply]
  rfl

omit [Fintype J] in
/-- The joint supremum norm is controlled by the slice norms. -/
theorem norm_le_iff {x : BoundedPath (JointIndex J I)} {c : ℝ} (hc : 0 ≤ c) :
    ‖x‖ ≤ c ↔ ∀ j, ‖slice j x‖ ≤ c := by
  constructor
  · intro h j
    exact (norm_slice_le j x).trans h
  · intro h
    apply lp.norm_le_of_forall_le hc
    intro p
    have hp := lp.norm_apply_le_norm ENNReal.top_ne_zero (slice (scale p) x) (point p)
    exact hp.trans (h (scale p))

omit [Fintype J] in
theorem lt_norm_iff {x : BoundedPath (JointIndex J I)} {c : ℝ} (hc : 0 ≤ c) :
    c < ‖x‖ ↔ ∃ j, c < ‖slice j x‖ := by
  have h := not_congr (norm_le_iff (x := x) hc)
  simpa only [not_le, not_forall] using h

theorem norm_join (x : J → BoundedPath I) : ‖join x‖ = ‖x‖ := by
  apply le_antisymm (norm_join_le x)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  simpa only [slice_join] using norm_slice_le j (join x)

omit [Fintype J] in
theorem lt_dist_iff {x y : BoundedPath (JointIndex J I)} {c : ℝ} (hc : 0 ≤ c) :
    c < dist x y ↔ ∃ j, c < dist (slice j x) (slice j y) := by
  rw [dist_eq_norm, lt_norm_iff hc]
  simp only [slice_sub, dist_eq_norm]

omit [Fintype J] in
theorem dist_slice_le (j : J) (x y : BoundedPath (JointIndex J I)) :
    dist (slice j x) (slice j y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← slice_sub]
  exact norm_slice_le j _

/-- Coordinates of a joint path assembled from measurable coordinates are measurable. -/
theorem join_coord_measurable {Ω : Type*} [MeasurableSpace Ω] (X : J → Ω → BoundedPath I)
    (hX : ∀ j s, Measurable (fun ω ↦ X j ω s)) (p : JointIndex J I) :
    Measurable (fun ω ↦ join (fun j ↦ X j ω) p) :=
  hX (scale p) (point p)

end Paths

section Approximation

variable {J I : Type*} [Fintype J]

/-- The joint net map assembled from one net map per scale. -/
def jointNet (π : J → I → I) (p : JointIndex J I) : JointIndex J I :=
  mk (scale p) (π (scale p) (point p))

omit [Fintype J] in
theorem slice_precompose_jointNet (π : J → I → I) (x : BoundedPath (JointIndex J I)) (j : J) :
    slice j (precompose (jointNet π) x) = precompose (π j) (slice j x) := by
  ext s
  rfl

/-- **Component finite approximation implies joint finite approximation.**  The joint net
is the union of the slice nets and the exceptional probabilities add up. -/
theorem finiteApproximation_of_slices {Ω : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω)
    (X : ℕ → Ω → BoundedPath (JointIndex J I))
    (h : ∀ j, FiniteApproximation P (fun n ω ↦ slice j (X n ω))) : FiniteApproximation P X := by
  classical
  intro ε η hε hη
  set m : ℕ := Fintype.card J with hm
  have hη' : 0 < η / (m + 1) := by positivity
  choose S π hπ hev using fun j ↦ h j ε (η / (m + 1)) hε hη'
  refine ⟨Finset.univ.biUnion (fun j ↦ (S j).image (mk j)), jointNet π, ?_, ?_⟩
  · intro p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨scale p, π (scale p) (point p), hπ _ _, rfl⟩
  · filter_upwards [Filter.eventually_all.mpr hev] with n hn
    calc P n {ω | ε < dist (X n ω) (precompose (jointNet π) (X n ω))}
        ≤ P n (⋃ j, {ω | ε < dist (slice j (X n ω)) (precompose (π j) (slice j (X n ω)))}) := by
          apply measure_mono
          intro ω hω
          obtain ⟨j, hj⟩ := (lt_dist_iff hε.le).mp hω
          rw [slice_precompose_jointNet] at hj
          exact Set.mem_iUnion.mpr ⟨j, hj⟩
      _ ≤ ∑ j, P n {ω | ε < dist (slice j (X n ω)) (precompose (π j) (slice j (X n ω)))} :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _j : J, ENNReal.ofReal (η / (m + 1)) :=
          Finset.sum_le_sum (fun j _ ↦ (hn j).le)
      _ = ENNReal.ofReal (m * (η / (m + 1))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
      _ < ENNReal.ofReal η := by
          apply (ENNReal.ofReal_lt_ofReal_iff hη).mpr
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith

end Approximation

section Tightness

variable {J : Type*} [Fintype J]

/-- **Component tightness implies tightness of a finite product**, in a form that covers
every space homeomorphic to a finite product: if the coordinates `F j` are measurable and
`G` is a continuous left inverse of `x ↦ (F j x)_j`, tightness of every coordinate law
gives tightness of the law. -/
theorem tight_of_coordinates {E X : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [TopologicalSpace X] [MeasurableSpace X]
    (F : J → E → X) (hF : ∀ j, Measurable (F j)) (G : (J → X) → E) (hG : Continuous G)
    (hGF : ∀ x, G (fun j ↦ F j x) = x) (μ : Measure E)
    (ht : ∀ j, IsTightMeasureSet {μ.map (F j)}) : IsTightMeasureSet {μ} := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  set m : ℕ := Fintype.card J with hm
  have hm1 : ((m : ℝ≥0∞) + 1) ≠ 0 := by positivity
  have hm2 : ((m : ℝ≥0∞) + 1) ≠ ⊤ := by finiteness
  have hδ : 0 < ε / (m + 1) := ENNReal.div_pos_iff.mpr ⟨hε.ne', hm2⟩
  choose K hK hKμ using fun j ↦
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (ht j)) _ hδ
  refine ⟨G '' Set.univ.pi K, (isCompact_univ_pi hK).image hG, ?_⟩
  rintro μ' rfl
  calc μ' (G '' Set.univ.pi K)ᶜ ≤ μ' (⋃ j, F j ⁻¹' (K j)ᶜ) := by
        apply measure_mono
        intro x hx
        by_contra hcon
        simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_compl_iff, not_exists,
          not_not] at hcon
        exact hx ⟨fun j ↦ F j x, fun j _ ↦ hcon j, hGF x⟩
    _ ≤ ∑ j, μ' (F j ⁻¹' (K j)ᶜ) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ j, (μ'.map (F j)) (K j)ᶜ :=
        Finset.sum_le_sum (fun j _ ↦ Measure.le_map_apply (hF j).aemeasurable _)
    _ ≤ ∑ _j : J, ε / (m + 1) :=
        Finset.sum_le_sum (fun j _ ↦ hKμ j _ (Set.mem_singleton _))
    _ = m * (ε / (m + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((m : ℝ≥0∞) + 1) * (ε / (m + 1)) := by gcongr; exact le_self_add
    _ = ε := ENNReal.mul_div_cancel hm1 hm2

variable {I : Type*}

/-- **Joint tightness from slice tightness** for a measurable joint path. -/
theorem tight_of_slices [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    [MeasurableSpace (BoundedPath (JointIndex J I))] [BorelSpace (BoundedPath (JointIndex J I))]
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (Y : Ω → BoundedPath (JointIndex J I))
    (hY : Measurable Y) (ht : ∀ j, IsTightMeasureSet {Q.map (fun ω ↦ slice j (Y ω))}) :
    IsTightMeasureSet {Q.map Y} := by
  apply tight_of_coordinates (fun j x ↦ slice j x) (fun j ↦ (slice_continuous j).measurable)
    join join_continuous join_slice
  intro j
  rw [Measure.map_map (slice_continuous j).measurable hY]
  exact ht j

/-- **Joint tightness from slice tightness** for a measurable vector of joint paths (the
coefficient functions `A`). -/
theorem tight_vec_of_slices {q : Type*} [Fintype q]
    [MeasurableSpace (q → BoundedPath I)] [BorelSpace (q → BoundedPath I)]
    [MeasurableSpace (q → BoundedPath (JointIndex J I))]
    [BorelSpace (q → BoundedPath (JointIndex J I))]
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) (A : Ω → q → BoundedPath (JointIndex J I))
    (hA : Measurable A) (ht : ∀ j, IsTightMeasureSet {Q.map (fun ω i ↦ slice j (A ω i))}) :
    IsTightMeasureSet {Q.map A} := by
  have hFc (j : J) : Continuous (fun (a : q → BoundedPath (JointIndex J I)) (i : q) ↦
      slice j (a i)) :=
    continuous_pi (fun i ↦ (slice_continuous j).comp (continuous_apply i))
  have hGc : Continuous (fun (b : J → q → BoundedPath I) (i : q) ↦ join (fun j ↦ b j i)) :=
    continuous_pi (fun i ↦ join_continuous.comp
      (continuous_pi (fun j ↦ (continuous_apply i).comp (continuous_apply j))))
  apply tight_of_coordinates (X := q → BoundedPath I) (fun j a i ↦ slice j (a i))
    (fun j ↦ (hFc j).measurable)
    (fun (b : J → q → BoundedPath I) i ↦ join (fun j ↦ b j i)) hGc
    (fun a ↦ by funext i; exact join_slice (a i))
  intro j
  rw [Measure.map_map (hFc j).measurable hA]
  exact ht j

end Tightness

section Smallness

variable {J I : Type*} [Fintype J] {Ω : Type*} [MeasurableSpace Ω]

/-- **Joint negligibility from slice negligibility.** -/
theorem small_of_slices (P : ℕ → Measure Ω) (X : ℕ → Ω → BoundedPath (JointIndex J I))
    (h : ∀ j, Small P (fun n ω ↦ slice j (X n ω))) : Small P X := by
  intro ε hε
  have hsum : Tendsto (fun n ↦ ∑ j, P n {ω | ε < ‖slice j (X n ω)‖}) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun j _ ↦ h j ε hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    (fun n ↦ ?_)
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le _ _)
  intro ω hω
  obtain ⟨j, hj⟩ := (lt_norm_iff hε.le).mp hω
  exact Set.mem_iUnion.mpr ⟨j, hj⟩

/-- **Joint negligibility from slice negligibility**, for vectors of joint paths. -/
theorem small_vec_of_slices {q : Type*} [Fintype q] (P : ℕ → Measure Ω)
    (X : ℕ → Ω → q → BoundedPath (JointIndex J I))
    (h : ∀ j, Small P (fun n ω i ↦ slice j (X n ω i))) : Small P X := by
  intro ε hε
  have hsum : Tendsto (fun n ↦ ∑ j, P n {ω | ε < ‖fun i ↦ slice j (X n ω i)‖}) atTop
      (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun j _ ↦ h j ε hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    (fun n ↦ ?_)
  refine (measure_mono ?_).trans (measure_iUnion_fintype_le _ _)
  intro ω hω
  have hω' : ε < ‖X n ω‖ := hω
  obtain ⟨i, hi⟩ : ∃ i, ε < ‖X n ω i‖ := by
    by_contra hcon
    push Not at hcon
    exact absurd ((pi_norm_le_iff_of_nonneg hε.le).mpr hcon) (not_le.mpr hω')
  obtain ⟨j, hj⟩ := (lt_norm_iff hε.le).mp hi
  exact Set.mem_iUnion.mpr ⟨j, hj.trans_le (norm_le_pi_norm (fun i ↦ slice j (X n ω i)) i)⟩

end Smallness

section Metric

variable {J I : Type*} [Fintype J] [PseudoMetricSpace I]

open Classical in
/-- The cross-scale term of the joint distance: `0` within a scale, `2` across scales. -/
noncomputable def crossTerm (j k : J) : ℝ := if j = k then 0 else 2

omit [Fintype J] in
theorem crossTerm_of_eq {j k : J} (h : j = k) : crossTerm j k = 0 := by
  simp [crossTerm, h]

omit [Fintype J] in
theorem crossTerm_of_ne {j k : J} (h : j ≠ k) : crossTerm j k = 2 := by
  simp [crossTerm, h]

omit [Fintype J] in
theorem crossTerm_nonneg (j k : J) : 0 ≤ crossTerm j k := by
  by_cases h : j = k
  · rw [crossTerm_of_eq h]
  · rw [crossTerm_of_ne h]; norm_num

omit [Fintype J] in
theorem crossTerm_comm (j k : J) : crossTerm j k = crossTerm k j := by
  by_cases h : j = k
  · rw [crossTerm_of_eq h, crossTerm_of_eq h.symm]
  · rw [crossTerm_of_ne h, crossTerm_of_ne (Ne.symm h)]

omit [Fintype J] in
theorem crossTerm_triangle (j k l : J) : crossTerm j l ≤ crossTerm j k + crossTerm k l := by
  by_cases h1 : j = l
  · rw [crossTerm_of_eq h1]
    linarith [crossTerm_nonneg j k, crossTerm_nonneg k l]
  · rw [crossTerm_of_ne h1]
    by_cases h2 : j = k
    · rw [crossTerm_of_eq h2, crossTerm_of_ne (fun h ↦ h1 (h2.trans h))]
      norm_num
    · rw [crossTerm_of_ne h2]
      linarith [crossTerm_nonneg k l]

/-- The distance on the joint index: `2^{|J|} d(s,t)` within a scale, plus `2` across
scales. -/
noncomputable def jointDist (p q : JointIndex J I) : ℝ :=
  (2:ℝ) ^ (Fintype.card J) * dist (point p) (point q) + crossTerm (scale p) (scale q)

noncomputable instance : PseudoMetricSpace (JointIndex J I) where
  dist := jointDist
  dist_self p := by simp [jointDist, crossTerm_of_eq]
  dist_comm p q := by
    simp only [jointDist, dist_comm (point p) (point q), crossTerm_comm (scale p)]
  dist_triangle p q r := by
    simp only [jointDist]
    have h1 := dist_triangle (point p) (point q) (point r)
    have h2 := crossTerm_triangle (scale p) (scale q) (scale r)
    have hc : (0:ℝ) ≤ (2:ℝ) ^ (Fintype.card J) := by positivity
    nlinarith

theorem dist_eq (p q : JointIndex J I) :
    dist p q = (2:ℝ) ^ (Fintype.card J) * dist (point p) (point q) +
      crossTerm (scale p) (scale q) := rfl

theorem dist_mk_same (j : J) (s t : I) :
    dist (mk j s : JointIndex J I) (mk j t) = (2:ℝ) ^ (Fintype.card J) * dist s t := by
  rw [dist_eq, scale_mk, scale_mk, point_mk, point_mk, crossTerm_of_eq rfl, add_zero]

/-- Points at distance less than `2` lie at the same scale. -/
theorem scale_eq_of_dist_lt {p q : JointIndex J I} (h : dist p q < 2) : scale p = scale q := by
  by_contra hne
  rw [dist_eq, crossTerm_of_ne hne] at h
  have : 0 ≤ (2:ℝ) ^ (Fintype.card J) * dist (point p) (point q) := by positivity
  linarith

theorem dist_point_le {p q : JointIndex J I} :
    (2:ℝ) ^ (Fintype.card J) * dist (point p) (point q) ≤ dist p q := by
  rw [dist_eq]
  linarith [crossTerm_nonneg (scale p) (scale q)]

/-- Total boundedness of the threshold index gives total boundedness of the joint index. -/
theorem totallyBounded_univ (htot : TotallyBounded (Set.univ : Set I)) :
    TotallyBounded (Set.univ : Set (JointIndex J I)) := by
  rw [Metric.totallyBounded_iff] at htot ⊢
  intro ε hε
  set c : ℝ := (2:ℝ) ^ (Fintype.card J) with hc
  have hcpos : 0 < c := by positivity
  obtain ⟨T, hT, hcov⟩ := htot (ε / c) (by positivity)
  refine ⟨(fun z : J × I ↦ (mk z.1 z.2 : JointIndex J I)) '' (Set.univ ×ˢ T),
    (Set.finite_univ.prod hT).image _, ?_⟩
  intro p _
  have hp := hcov (Set.mem_univ (point p))
  simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at hp
  obtain ⟨t, ht, hpt⟩ := hp
  refine Set.mem_iUnion₂.mpr ⟨mk (scale p) t, ⟨(scale p, t), ⟨Set.mem_univ _, ht⟩, rfl⟩, ?_⟩
  rw [Metric.mem_ball]
  have he : dist p (mk (scale p) t) = c * dist (point p) t := by
    calc dist p (mk (scale p) t) = dist (mk (scale p) (point p) : JointIndex J I)
          (mk (scale p) t) := rfl
      _ = c * dist (point p) t := dist_mk_same _ _ _
  rw [he]
  calc c * dist (point p) t < c * (ε / c) := mul_lt_mul_of_pos_left hpt hcpos
    _ = ε := by field_simp

/-- A positive lower bound for finitely many positive numbers. -/
theorem exists_pos_le_finite (f : J → ℝ) (hf : ∀ j, 0 < f j) : ∃ δ, 0 < δ ∧ ∀ j, δ ≤ f j := by
  by_cases hJ : Nonempty J
  · obtain ⟨j₀, hj₀⟩ := Finite.exists_min f
    exact ⟨f j₀, hf j₀, hj₀⟩
  · exact ⟨1, one_pos, fun j ↦ absurd ⟨j⟩ hJ⟩

/-- **Uniform continuity of a joint path from uniform continuity of its slices.** -/
theorem uniformContinuous_of_slices (x : BoundedPath (JointIndex J I))
    (h : ∀ j, UniformContinuous (fun s ↦ slice j x s)) : UniformContinuous (fun p ↦ x p) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have hj (j : J) := Metric.uniformContinuous_iff.mp (h j) ε hε
  choose δs hδs hδsx using hj
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_finite δs hδs
  set c : ℝ := (2:ℝ) ^ (Fintype.card J) with hc
  have hcpos : 0 < c := by positivity
  refine ⟨min 2 (c * δ), lt_min two_pos (by positivity), ?_⟩
  intro a b hab
  have hscale : scale a = scale b := scale_eq_of_dist_lt (hab.trans_le (min_le_left _ _))
  have hpt : dist (point a) (point b) < δs (scale a) := by
    have h1 : c * dist (point a) (point b) < c * δ :=
      (dist_point_le (p := a) (q := b)).trans_lt (hab.trans_le (min_le_right _ _))
    exact ((mul_lt_mul_iff_of_pos_left hcpos).mp h1).trans_le (hδle _)
  have hres := hδsx (scale a) hpt
  have hb : b = mk (scale a) (point b) := by rw [hscale]; rfl
  rw [hb]
  exact hres

end Metric

end JointScaleIndex
end ResidualProcesses
