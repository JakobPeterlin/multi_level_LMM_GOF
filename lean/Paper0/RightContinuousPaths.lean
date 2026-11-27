import Paper0.ConditionalLawDistance
import Paper0.MixedColumnModulus

/-! A countable determining set for distances between the realised paths in
Theorem 6. The endpoint is included, and indicators use the weak threshold
inequality, so a jump is read from its right-hand side. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace P0.RightContinuousPaths
open ResidualProcesses BoundedProcesses ContinuousPaths SmoothFamily
abbrev RationalTime := {r : ℚ // (r:ℝ) ∈ Icc 0 1}
def time (r : RationalTime) : Time := ⟨(r.val:ℝ),r.property⟩
instance : Nonempty RationalTime := ⟨⟨0, by norm_num⟩⟩
theorem from_right (t : Time) : ∃ q : ℕ → RationalTime,
    Tendsto (fun n ↦ time (q n)) atTop (𝓝[Ici t] t) := by
  by_cases ht : t.val=1
  · let one : RationalTime := ⟨1,by norm_num⟩
    have e : time one=t := Subtype.ext (by simpa [time,one] using ht.symm)
    exact ⟨fun _ ↦ one,by simp only [e]; exact tendsto_const_nhdsWithin (le_rfl : t≤t)⟩
  have hlt : t.val<1 := lt_of_le_of_ne t.property.2 ht
  let d (n : ℕ) := 1/((n:ℝ)+1)
  have hp n : 0<d n := by dsimp [d]; positivity
  choose r low high using fun n ↦ exists_rat_btwn (lt_min hlt (lt_add_of_pos_right t.val (hp n)))
  let q (n : ℕ) : RationalTime := ⟨r n,t.property.1.trans (low n).le,((high n).trans_le (min_le_left ..)).le⟩
  refine ⟨q,tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall (fun n ↦ (low n).le))⟩
  apply tendsto_subtype_rng.mpr
  have cv : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using (tendsto_const_nhds (x:=t.val)).add cv)
    (fun n ↦ (low n).le) (fun n ↦ ((high n).trans_le (min_le_right ..)).le)

variable {J : Type*} [Nonempty J]
def Regular (f : BoundedPath (J × Time)) : Prop :=
  ∀ j t, ContinuousWithinAt (fun s ↦ f (j,s)) (Ici t) t

theorem norming (f g : BoundedPath (J × Time)) (hf : Regular f) (hg : Regular g) :
    dist f g = ⨆ a : J × RationalTime, |f (a.1,time a.2)-g (a.1,time a.2)| := by
  let h := fun a : J × RationalTime ↦ |f (a.1,time a.2)-g (a.1,time a.2)|
  have bound : ∀ a, h a ≤ dist f g := fun a ↦ (path_dist_le_iff f g dist_nonneg).mp le_rfl _
  have hb : BddAbove (range h) := ⟨_,by rintro _ ⟨a,rfl⟩; exact bound a⟩
  change dist f g = ⨆ a, h a
  apply le_antisymm _ (ciSup_le bound)
  apply (path_dist_le_iff f g ((abs_nonneg _).trans (le_ciSup hb (Classical.arbitrary (J × RationalTime))))).mpr
  rintro ⟨j,t⟩
  obtain ⟨q,cv⟩ := from_right t
  exact le_of_tendsto' ((((hf j t).tendsto.comp cv).sub ((hg j t).tendsto.comp cv)).abs)
    (fun n ↦ le_ciSup hb (j,q n))

omit [Nonempty J] in
theorem continuous_regular [MetricSpace J] [CompactSpace J] (f : C(J × Time,ℝ)) : Regular (toBounded f) :=
  fun _ _ ↦ (f.continuous.comp (continuous_const.prodMk continuous_id)).continuousWithinAt

/-- The indicator of a weak lower cut is right-continuous even at a tied
ordering value or the right endpoint of the interval. -/
theorem indicator_regular (u : ℝ) (t : Time) :
    ContinuousWithinAt (fun s : Time ↦ if u ≤ s.val then (1:ℝ) else 0) (Ici t) t := by
  by_cases le : u≤t.val
  · apply (continuousWithinAt_const (b:=(1:ℝ))).congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ite_eq_left (le.trans hs)
    · exact ite_eq_left le
  · have lt := lt_of_not_ge le
    apply (continuousWithinAt_const (b:=(0:ℝ))).congr_of_eventuallyEq
    · filter_upwards [(continuous_subtype_val.continuousAt.eventually (gt_mem_nhds lt)).filter_mono nhdsWithin_le_nhds] with s hs
      exact ite_eq_right (not_le.mpr hs)
    · exact ite_eq_right le

omit [Nonempty J] in
theorem finite_sum {N : Type*} [Fintype N] (v : J × Time → N → ℝ) (a : N → ℝ)
    (f : BoundedPath (J × Time)) (eqn : ∀ p, f p=∑ i, v p i*a i)
    (h : ∀ i j t, ContinuousWithinAt (fun s ↦ v (j,s) i) (Ici t) t) : Regular f := by
  intro j t; simp_rw [eqn]; exact tendsto_finsetSum _ (fun i _ ↦ (h i j t).tendsto.mul_const (a i))

/-- Measurability in the data of the actual BL distance, including when
the indicator ordering has continuously distributed jump locations. -/
theorem measurable_comparison [MetricSpace J] [Fintype J]
    [MeasurableSpace (BoundedPath (J × Time))] [BorelSpace (BoundedPath (J × Time))]
    {Ω A : Type*} [MeasurableSpace Ω] [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] [SecondCountableTopology A] [Nonempty A]
    (P : Kernel Ω A) [IsMarkovKernel P] (L : Kernel Ω C(J × Time,ℝ)) [IsMarkovKernel L]
    (X : Ω → A → BoundedPath (J × Time)) (cx : ∀ x, Continuous (X x))
    (hx : ∀ x z, Regular (X x z)) (mx : ∀ j q, Measurable (fun z : Ω × A ↦ X z.1 z.2 (j,time q))) :
    Measurable (fun x ↦ RadialGeneral.blDistance ((P x).map (X x)) ((L x).map toBounded)) := by
  let v (i : J × RationalTime) (f : BoundedPath (J × Time)) := f (i.1,time i.2)
  apply ConditionalLawDistance.from_coordinates P L X (fun _ ↦ toBounded) cx
    (fun _ ↦ to_bounded_isometry.continuous) v (fun i ↦ mx i.1 i.2)
    (fun i ↦ (continuous_eval_const (i.1,time i.2)).measurable.comp measurable_snd)
  intro x f hf g hg
  have reg (h : BoundedPath (J × Time)) (hm : h∈range (X x) ∪ range toBounded) : Regular h := by
    rcases hm with ⟨a,rfl⟩|⟨b,rfl⟩
    · exact hx x a
    · exact continuous_regular b
  exact norming f g (reg f hf) (reg g hg)

end P0.RightContinuousPaths
