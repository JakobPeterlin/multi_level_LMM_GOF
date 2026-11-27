import Paper0.SmoothPathApproximation

/-! Joint smooth columns. A single finite mesh approximates all columns;
the bound for each path law is the mesh width times the expected sum of the
column Lipschitz constants. -/
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal
namespace P0.SmoothMeshBound
open ResidualProcesses BoundedProcesses ContinuousPaths RadialGeneral
  SmoothFamily SmoothPathApproximation
variable {N : ℕ} {J F A : Type*} [MetricSpace J] [Fintype J] [Nonempty J]
    [Fintype F] [MeasurableSpace A]
    [MeasurableSpace (BoundedPath (J × Time))] [BorelSpace (BoundedPath (J × Time))]

noncomputable def path (v : J → Fin N → ℝ) (l : J → ℝ) (r : Fin N → ℝ) :=
  toBounded (coordinate r v l)
noncomputable def slopeSum (v : J → Fin N → ℝ) (l : J → ℝ) (r : Fin N → ℝ) :=
  ∑ j, bound (v j) (l j) r
def evaluate (f : BoundedPath (J × Time)) (grid : F → Time) : J × F → ℝ := fun t ↦ f (t.1,grid t.2)

theorem measurable_path (r : A → Fin N → ℝ) (v : A → J → Fin N → ℝ) (l : A → J → ℝ)
    (mr : Measurable r) (mv : Measurable v) (ml : Measurable l) :
    Measurable (fun x ↦ path (v x) (l x) (r x)) := by
  apply to_bounded_isometry.continuous.measurable.comp
  apply ContinuousMap.measurable_iff_eval.mpr; intro t
  change Measurable (fun x ↦ ∑ i, QuinticSmoothing.base (v x t.1 i+l x t.1*t.2.val)*r x i)
  exact Finset.measurable_sum _ (fun i _ ↦ (QuinticSmoothing.base_contDiff.continuous.measurable.comp
    ((((measurable_pi_apply i).comp ((measurable_pi_apply t.1).comp mv))).add (((measurable_pi_apply t.1).comp ml).mul_const _))).mul
    ((measurable_pi_apply i).comp mr))

theorem bound_pos (v : J → Fin N → ℝ) (l : J → ℝ) (r : Fin N → ℝ) : 0 ≤ slopeSum v l r := by
  apply sum_nonneg; intro j _; unfold bound ScoreEnvelope.envelope; positivity

theorem expected (P : Measure A) [IsProbabilityMeasure P] (r : A → Fin N → ℝ) (v : J → Fin N → ℝ) (l : J → ℝ)
    (hr : ∀ i, Integrable (fun x ↦ r x i) P)
    (mom : ∀ a : Fin N → ℝ, ∀ b≥0, (∀ i, |a i|≤b) → (∫ x, |ScoreEnvelope.score (r x) a| ∂P)≤b)
    {L : ℝ} (hl : ∀ j, |l j|≤L) :
    Integrable (fun x ↦ slopeSum v l (r x)) P ∧
    (∫ x,slopeSum v l (r x) ∂P)≤(Fintype.card J:ℝ)*(30*L+2*(360*L*L)) := by
  have hL : 0≤L := (abs_nonneg _).trans (hl (Classical.arbitrary J))
  have h j := expectation P r hr mom (v j) (l j)
  refine ⟨integrable_finsetSum _ (fun j _ ↦ (h j).1),?_⟩
  unfold slopeSum; rw [integral_finsetSum _ (fun j _ ↦ (h j).1)]
  calc _ ≤ ∑ _ : J, (30*L+2*(360*L*L)) := by
         apply sum_le_sum; intro j _
         apply (h j).2.trans; gcongr <;> exact hl _
       _ = _ := by simp [mul_add]

theorem gap (P : Measure A) [IsProbabilityMeasure P] (r : A → Fin N → ℝ) (mr : Measurable r)
    (v : J → Fin N → ℝ) (l : J → ℝ) (grid : F → Time) (choose : Time → F)
    {δ : ℝ} (hd : 0≤δ) (near : ∀ t, |t.val-(grid (choose t)).val|≤δ)
    (integr : Integrable (fun x ↦ slopeSum v l (r x)) P) :
    let X := fun x ↦ path v l (r x)
    let V := fun x ↦ evaluate (X x) grid
    blDistance (P.map X) ((P.map V).map (embedFinite (fun t : J × Time ↦ (t.1, choose t.2)))) ≤
      δ*∫ x,slopeSum v l (r x) ∂P := by
  let X := fun x ↦ path v l (r x)
  let V := fun x ↦ evaluate (X x) grid
  let idx := fun t : J × Time ↦ (t.1,choose t.2)
  have mx : Measurable X := measurable_path r (fun _ ↦ v) (fun _ ↦ l) mr measurable_const measurable_const
  have mv : Measurable V := measurable_pi_iff.mpr (fun t ↦ ((lp.evalCLM ℝ (fun _ : J × Time ↦ ℝ) ∞ (t.1,grid t.2)).continuous.measurable.comp mx))
  have me : Measurable (embedFinite idx) := (embedFiniteCLM idx).continuous.measurable
  dsimp only
  change blDistance (P.map X) ((P.map V).map (embedFinite idx)) ≤ _
  rw [Measure.map_map me mv,←integral_const_mul]
  apply coupling P _ _ mx (me.comp mv) _ (integr.const_mul δ)
  intro x
  apply (path_dist_le_iff _ _ (mul_nonneg hd (bound_pos v l (r x)))).mpr
  intro t
  change |SmoothOracleModulus.path (r x) (v t.1) (l t.1) t.2.val-
    SmoothOracleModulus.path (r x) (v t.1) (l t.1) (grid (choose t.2)).val| ≤ _
  have hj : bound (v t.1) (l t.1) (r x) ≤ slopeSum v l (r x) :=
    single_le_sum (f:=fun j ↦ bound (v j) (l j) (r x))
      (fun j _ ↦ by unfold bound ScoreEnvelope.envelope; positivity) (mem_univ t.1)
  exact (slope _ _ _ t.2 (grid (choose t.2))).trans
    ((mul_le_mul hj (near t.2) (abs_nonneg _) (bound_pos v l (r x))).trans_eq (mul_comm _ _))

theorem triangle {B : Type*} [MeasurableSpace B] (P : Measure A) [IsProbabilityMeasure P]
    (Q : Measure B) [IsProbabilityMeasure Q] (r : A → Fin N → ℝ) (s : B → Fin N → ℝ)
    (mr : Measurable r) (ms : Measurable s) (v : J → Fin N → ℝ) (l : J → ℝ)
    (grid : F → Time) (idx : Time → F) {δ : ℝ} (hd : 0≤δ) (near : ∀ t, |t.val-(grid (idx t)).val|≤δ)
    (ip : Integrable (fun x ↦ slopeSum v l (r x)) P) (iq : Integrable (fun x ↦ slopeSum v l (s x)) Q) :
    let X := fun x ↦ path v l (r x)
    let Y := fun x ↦ path v l (s x)
    blDistance (P.map X) (Q.map Y) ≤
      blDistance (P.map (fun x ↦ evaluate (X x) grid)) (Q.map (fun x ↦ evaluate (Y x) grid)) +
        δ*((∫ x,slopeSum v l (r x) ∂P)+(∫ x,slopeSum v l (s x) ∂Q)) := by
  dsimp only
  let X := fun x ↦ path v l (r x)
  let Y := fun x ↦ path v l (s x)
  let U := P.map (fun x ↦ evaluate (X x) grid)
  let V := Q.map (fun x ↦ evaluate (Y x) grid)
  let emb := embedFinite (fun t : J × Time ↦ (t.1,idx t.2))
  have lip : LipschitzWith 1 emb := LipschitzWith.of_dist_le_mul (fun x y ↦ by
    simp only [NNReal.coe_one,one_mul,dist_eq_norm]; exact embed_finite_norm_le _ (x-y))
  have mX := measurable_path r (fun _ ↦ v) (fun _ ↦ l) mr measurable_const measurable_const
  have mY := measurable_path s (fun _ ↦ v) (fun _ ↦ l) ms measurable_const measurable_const
  have ev : Measurable (fun f : BoundedPath (J × Time) ↦ evaluate f grid) :=
    measurable_pi_iff.mpr (fun t ↦ (lp.evalCLM ℝ (fun _ : J × Time ↦ ℝ) ∞ (t.1,grid t.2)).continuous.measurable)
  letI : IsProbabilityMeasure U := (Measure.isProbabilityMeasure_map_iff (ev.comp mX).aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure V := (Measure.isProbabilityMeasure_map_iff (ev.comp mY).aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (Q.map Y) := (Measure.isProbabilityMeasure_map_iff mY.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff mX.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (U.map emb) := (Measure.isProbabilityMeasure_map_iff lip.continuous.measurable.aemeasurable).mpr inferInstance
  letI : IsProbabilityMeasure (V.map emb) := (Measure.isProbabilityMeasure_map_iff lip.continuous.measurable.aemeasurable).mpr inferInstance
  have first := gap P r mr v l grid idx hd near ip
  have last := gap Q s ms v l grid idx hd near iq
  change blDistance (P.map X) (U.map emb) ≤ _ at first
  change blDistance (Q.map Y) (V.map emb) ≤ _ at last
  change blDistance (P.map X) (Q.map Y) ≤ blDistance U V+_
  rw [ProfileMultiplier.blDistance_comm (Q.map Y)] at last
  linarith [blDistance_triangle (P.map X) (U.map emb) (Q.map Y),blDistance_triangle (U.map emb) (V.map emb) (Q.map Y),blDistance_map_le U V emb lip]
end P0.SmoothMeshBound
