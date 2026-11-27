import ResidualProcesses.UniformCDFError
import Mathlib.MeasureTheory.Measure.Stieltjes

/-! Rational witnesses for right-continuous suprema, including the
ordered-pair supremum in the ordering-distribution condition of `prop:O3-sufficient`(a). -/

open MeasureTheory ProbabilityTheory Filter Topology

namespace ResidualProcesses
namespace RightContinuousSuprema

abbrev OrderedPair (K : Type*) [LE K] := {q : K × K // q.1 ≤ q.2}

instance {K : Type*} [Preorder K] [Zero K] : Nonempty (OrderedPair K) :=
  ⟨⟨(0,0),le_rfl⟩⟩

theorem right_rational_ordered_approximation (s t : ℝ) (hst : s ≤ t) :
    ∃ q : ℕ → OrderedPair ℚ,
      (∀ n, s ≤ (q n).val.1 ∧ t ≤ (q n).val.2) ∧
      Tendsto (fun n ↦ ((q n).val.1:ℝ)) atTop (𝓝 s) ∧
      Tendsto (fun n ↦ ((q n).val.2:ℝ)) atTop (𝓝 t) := by
  have hrat : Monotone (fun q : ℚ ↦ (q:ℝ)) := by
    intro x y hxy
    change (x:ℝ) ≤ (y:ℝ)
    exact_mod_cast hxy
  obtain ⟨a,_,ha,hla⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto hrat s
  obtain ⟨b,_,hb,hlb⟩ := Rat.denseRange_cast.exists_seq_strictAnti_tendsto hrat t
  refine ⟨fun n ↦ ⟨(a n,max (a n) (b n)),le_max_left _ _⟩,?_,hla,?_⟩
  · intro n
    refine ⟨(ha n).le,?_⟩
    exact (hb n).le.trans (by exact_mod_cast le_max_right (a n) (b n))
  · simpa only [Rat.cast_max,max_eq_right hst,Function.comp_def] using hla.max hlb

theorem stieltjes_right_limit (F : StieltjesFunction ℝ) (t : ℝ) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 t)) (ht : ∀ n, t ≤ r n) :
    Tendsto (fun n ↦ F (r n)) atTop (𝓝 (F t)) :=
  (F.right_continuous t).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hr,Eventually.of_forall ht⟩)

noncomputable def pairSup (f : ℝ → ℝ → ℝ) : ℝ :=
  ⨆ q : OrderedPair ℝ, f q.val.1 q.val.2

theorem pair_sup_eq_rational (f : ℝ → ℝ → ℝ)
    (hb : BddAbove (Set.range (fun q : OrderedPair ℝ ↦ f q.val.1 q.val.2)))
    (hr : ∀ s t (a b : ℕ → ℝ), Tendsto a atTop (𝓝 s) → Tendsto b atTop (𝓝 t) →
      (∀ n, s ≤ a n) → (∀ n, t ≤ b n) →
      Tendsto (fun n ↦ f (a n) (b n)) atTop (𝓝 (f s t))) :
    pairSup f = ⨆ q : OrderedPair ℚ, f q.val.1 q.val.2 := by
  have hbq : BddAbove (Set.range (fun q : OrderedPair ℚ ↦ f q.val.1 q.val.2)) := by
    rcases hb with ⟨B,hB⟩
    refine ⟨B,?_⟩
    rintro _ ⟨q,rfl⟩
    exact hB ⟨⟨(q.val.1,q.val.2),by dsimp; exact_mod_cast q.property⟩,rfl⟩
  apply le_antisymm
  · apply ciSup_le
    intro q
    obtain ⟨r,hbelow,hs,ht⟩ := right_rational_ordered_approximation q.val.1 q.val.2 q.property
    apply le_of_tendsto (hr _ _ _ _ hs ht (fun n ↦ (hbelow n).1) (fun n ↦ (hbelow n).2))
    exact Eventually.of_forall (fun n ↦ le_ciSup hbq (r n))
  · apply ciSup_le
    intro q
    exact le_ciSup hb ⟨(q.val.1,q.val.2),by dsimp; exact_mod_cast q.property⟩

theorem pair_sup_measurable {Ω : Type*} [MeasurableSpace Ω]
    (f : Ω → ℝ → ℝ → ℝ) (hm : ∀ s t, Measurable (fun ω ↦ f ω s t))
    (hb : ∀ ω, BddAbove (Set.range (fun q : OrderedPair ℝ ↦ f ω q.val.1 q.val.2)))
    (hr : ∀ ω s t (a b : ℕ → ℝ), Tendsto a atTop (𝓝 s) → Tendsto b atTop (𝓝 t) →
      (∀ n, s ≤ a n) → (∀ n, t ≤ b n) →
      Tendsto (fun n ↦ f ω (a n) (b n)) atTop (𝓝 (f ω s t))) :
    Measurable (fun ω ↦ pairSup (f ω)) := by
  simp_rw [pair_sup_eq_rational _ (hb _) (hr _)]
  exact Measurable.iSup (fun q ↦ hm q.val.1 q.val.2)

theorem error_measurable {Ω : Type*} [MeasurableSpace Ω]
    (F G : Ω → StieltjesFunction ℝ)
    (hmF : ∀ t, Measurable (fun ω ↦ F ω t)) (hmG : ∀ t, Measurable (fun ω ↦ G ω t))
    (hF : ∀ ω t, 0 ≤ F ω t ∧ F ω t ≤ 1) (hG : ∀ ω t, 0 ≤ G ω t ∧ G ω t ≤ 1) :
    Measurable (fun ω ↦ UniformCDFError.error (F ω) (G ω)) := by
  apply measurable_of_Ioi
  intro ε
  change MeasurableSet {ω | ε < UniformCDFError.error (F ω) (G ω)}
  simp only [UniformCDFError.error,lt_ciSup_iff (UniformCDFError.error_bounded _ _ (hF _) (hG _))]
  apply UniformCDFError.right_limit_event_measurable
  · intro t
    exact continuous_abs.measurable.comp ((hmF t).sub (hmG t))
  · intro ω t r hr htr
    exact ((stieltjes_right_limit (F ω) t r hr htr).sub
      (stieltjes_right_limit (G ω) t r hr htr)).abs

end RightContinuousSuprema
end ResidualProcesses
