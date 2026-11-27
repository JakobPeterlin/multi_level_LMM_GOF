import Paper0.RandomPathKernel
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Measurability of the distance between conditional laws on bounded paths.
On each data set both laws have separable support. The supports may vary with
the data, including the locations of jumps in indicator paths. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace P0.ConditionalLawDistance
open ResidualProcesses RadialGeneral
variable {E : Type*} [PseudoMetricSpace E]
abbrev Code := List (ℕ × ℚ)

noncomputable def test (u : ℕ → E) : Code → E → ℝ
  | [] => fun _ ↦ 1
  | (i,r)::xs => fun x ↦ min (max (-1) ((r:ℝ)+dist x (u i))) (test u xs x)

theorem lipschitz (u : ℕ → E) (s : Code) : LipschitzWith 1 (test u s) := by
  induction s with
  | nil => exact (LipschitzWith.const 1).weaken zero_le_one
  | cons a s ih =>
    rcases a with ⟨i,r⟩
    have h : LipschitzWith 1 (fun x ↦ (r:ℝ)+dist x (u i)) := by
      refine lipschitzWith_iff_dist_le_mul.mpr (fun x y ↦ ?_)
      simpa only [dist_add_left,one_mul,NNReal.coe_one] using (LipschitzWith.dist_left (u i)).dist_le_mul x y
    simpa only [test,max_self] using (h.const_max (-1)).min ih

theorem bounded (u : ℕ → E) (s : Code) (x : E) : |test u s x|≤1 := by
  induction s with
  | nil => norm_num [test]
  | cons a s ih =>
    exact abs_le.mpr ⟨le_min (le_max_left ..) (abs_le.mp ih).1,(min_le_right ..).trans (abs_le.mp ih).2⟩

private theorem upper (u : ℕ → E) (s : Code) (f : BLClass E)
    (hq : ∀ a∈s, f.1 (u a.1)≤(a.2:ℝ)) (x : E) : f.1 x≤test u s x := by
  induction s with
  | nil => exact (abs_le.mp (f.2.2 x)).2
  | cons a s ih =>
    have h := f.2.1.dist_le_mul x (u a.1)
    rw [Real.dist_eq,NNReal.coe_one,one_mul] at h
    exact le_min (le_trans (by linarith [(abs_le.mp h).2,hq a (.head _)]) (le_max_right ..))
      (ih (fun b hb ↦ hq b (.tail _ hb)))

private theorem at_center (u : ℕ → E) {s : Code} {a : ℕ × ℚ} (h : a∈s) (x : E) :
    test u s x ≤ max (-1) ((a.2:ℝ)+dist x (u a.1)) := by
  induction s with
  | nil => simp at h
  | cons c s ih =>
    rcases List.mem_cons.mp h with rfl|hm
    · exact min_le_left ..
    · exact (min_le_right ..).trans (ih hm)

/-- Every bounded Lipschitz test is a pointwise limit of coded tests on
the closure of the same countable set for both laws. -/
theorem approximate (u : ℕ → E) (f : BLClass E) :
    ∃ s : ℕ → Code, ∀ x ∈ closure (range u), Tendsto (fun n ↦ test u (s n) x) atTop (𝓝 (f.1 x)) := by
  let d (n : ℕ) := 1/((n:ℝ)+1)
  have hp n : 0 < d n := by dsimp [d]; positivity
  choose q hq hq' using fun n i ↦ exists_rat_btwn (lt_add_of_pos_right (f.1 (u i)) (hp n))
  let s (n : ℕ) : Code := List.ofFn (fun i : Fin n ↦ (i.val,q n i.val))
  refine ⟨s,fun x hx ↦ Metric.tendsto_nhds.mpr (fun ε he ↦ ?_)⟩
  obtain ⟨_,⟨i,rfl⟩,near⟩ := Metric.mem_closure_iff.mp hx (ε/4) (by positivity)
  have cv : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop i, cv.eventually (gt_mem_nhds (show 0<ε/4 by positivity))] with n hn hd
  have ub := upper u (s n) f (by
    intro a ha; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha; exact (hq n j.val).le) x
  have lb := at_center u (s:=s n) (a:=(i,q n i)) (List.mem_ofFn.mpr ⟨⟨i,hn⟩,rfl⟩) x
  have fl := f.2.1.dist_le_mul x (u i)
  rw [NNReal.coe_one,one_mul,Real.dist_eq] at fl
  have nn := (abs_le.mp (f.2.2 (u i))).1
  change test u (s n) x ≤ max (-1) ((q n i:ℝ)+dist x (u i)) at lb
  rw [max_eq_right (by linarith [hq n i,(dist_nonneg : 0 ≤ dist x (u i))])] at lb
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ub)]
  linarith [hq' n i,(abs_le.mp fl).1]

variable [MeasurableSpace E] [OpensMeasurableSpace E]
theorem countable_distance (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (u : ℕ → E) (m : ∀ᵐ x ∂μ, x ∈ closure (range u)) (n : ∀ᵐ x ∂ν, x ∈ closure (range u)) :
    blDistance μ ν = ⨆ s : Code, |(∫ x, test u s x ∂μ)-∫ x, test u s x ∂ν| := by
  let F (s : Code) : BLClass E := ⟨test u s,lipschitz u s,bounded u s⟩
  have up : BddAbove (range (fun s : Code ↦ |(∫ x, test u s x ∂μ)-∫ x, test u s x ∂ν|)) :=
    ⟨blDistance μ ν,fun _ ⟨s,hs⟩ ↦ hs ▸ le_blDistance μ ν (F s)⟩
  apply le_antisymm _ (ciSup_le (fun s ↦ le_blDistance μ ν (F s)))
  have := blClass_nonempty (E:=E)
  apply ciSup_le; intro f
  obtain ⟨s,cv⟩ := approximate u f
  have conv (P : Measure E) [IsProbabilityMeasure P] (h : ∀ᵐ x ∂P, x∈closure (range u)) :
      Tendsto (fun k ↦ ∫ x, test u (s k) x ∂P) atTop (𝓝 (∫ x, f.1 x ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1:ℝ))
    · exact fun k ↦ (lipschitz u _).continuous.measurable.aestronglyMeasurable
    · exact integrable_const _
    · exact fun k ↦ ae_of_all _ (fun x ↦ bounded u _ x)
    · exact h.mono cv
  exact le_of_tendsto' ((conv μ m).sub (conv ν n)).abs (fun k ↦ le_ciSup up (s k))

section Kernels
variable {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
private theorem test_measurable (u : Ω → ℕ → E) (X : Ω → A → E)
    (h : ∀ i, Measurable (fun z : Ω × A ↦ dist (X z.1 z.2) (u z.1 i))) (s : Code) :
    Measurable (fun z : Ω × A ↦ test (u z.1) s (X z.1 z.2)) := by
  induction s with
  | nil => exact measurable_const
  | cons a s ih =>
    rcases a with ⟨i,r⟩
    exact (measurable_const.max (measurable_const.add (h i))).min ih

theorem measurable_distance (P : Kernel Ω A) [IsMarkovKernel P] (Q : Kernel Ω B) [IsMarkovKernel Q]
    (X : Ω → A → E) (Y : Ω → B → E) (mx : ∀ x, Measurable (X x)) (my : ∀ x, Measurable (Y x))
    (u : Ω → ℕ → E)
    (hx : ∀ x a, X x a ∈ closure (range (u x))) (hy : ∀ x b, Y x b ∈ closure (range (u x)))
    (dx : ∀ i, Measurable (fun z : Ω × A ↦ dist (X z.1 z.2) (u z.1 i)))
    (dy : ∀ i, Measurable (fun z : Ω × B ↦ dist (Y z.1 z.2) (u z.1 i))) :
    Measurable (fun x ↦ blDistance ((P x).map (X x)) ((Q x).map (Y x))) := by
  let F (s : Code) (x : Ω) := |(∫ a, test (u x) s (X x a) ∂P x)-∫ b, test (u x) s (Y x b) ∂Q x|
  have mF s : Measurable (F s) :=
    ((test_measurable u X dx s).stronglyMeasurable.integral_kernel_prod_right'.measurable.sub
      (test_measurable u Y dy s).stronglyMeasurable.integral_kernel_prod_right'.measurable).abs
  suffices eq : (fun x ↦ ⨆ s, F s x) = (fun x ↦ blDistance ((P x).map (X x)) ((Q x).map (Y x))) by
    rw [← eq]; exact Measurable.iSup mF
  funext x
  have : IsProbabilityMeasure ((P x).map (X x)) := (Measure.isProbabilityMeasure_map_iff (mx x).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ((Q x).map (Y x)) := (Measure.isProbabilityMeasure_map_iff (my x).aemeasurable).mpr inferInstance
  rw [countable_distance _ _ (u x) ((ae_map_iff (mx x).aemeasurable isClosed_closure.measurableSet).mpr (ae_of_all _ (hx x)))
    ((ae_map_iff (my x).aemeasurable isClosed_closure.measurableSet).mpr (ae_of_all _ (hy x)))]
  apply iSup_congr; intro s; unfold F
  rw [integral_map (mx x).aemeasurable (lipschitz (u x) s).continuous.measurable.aestronglyMeasurable,integral_map (my x).aemeasurable (lipschitz (u x) s).continuous.measurable.aestronglyMeasurable]

/-- A pair of continuous draw maps can have a different separable support
at every fit. Countably many threshold evaluations suffice when they recover
the supremum distance on the two images. -/
theorem from_coordinates [BorelSpace E] [TopologicalSpace A] [OpensMeasurableSpace A] [SecondCountableTopology A] [Nonempty A]
    [TopologicalSpace B] [OpensMeasurableSpace B] [SecondCountableTopology B] [Nonempty B]
    {I : Type*} [Countable I] [Nonempty I]
    (P : Kernel Ω A) [IsMarkovKernel P] (Q : Kernel Ω B) [IsMarkovKernel Q]
    (X : Ω → A → E) (Y : Ω → B → E) (cx : ∀ x, Continuous (X x)) (cy : ∀ x, Continuous (Y x))
    (val : I → E → ℝ)
    (coordX : ∀ i, Measurable (fun z : Ω × A ↦ val i (X z.1 z.2)))
    (coordY : ∀ i, Measurable (fun z : Ω × B ↦ val i (Y z.1 z.2)))
    (norming : ∀ x, ∀ v ∈ range (X x) ∪ range (Y x), ∀ w ∈ range (X x) ∪ range (Y x),
      dist v w = ⨆ i, |val i v-val i w|) :
    Measurable (fun x ↦ blDistance ((P x).map (X x)) ((Q x).map (Y x))) := by
  classical
  obtain ⟨a,ha⟩ := TopologicalSpace.exists_dense_seq A
  obtain ⟨b,hb⟩ := TopologicalSpace.exists_dense_seq B
  let p := Equiv.natSumNatEquivNat
  let u (x : Ω) (k : ℕ) := Sum.elim (X x ∘ a) (Y x ∘ b) (p.symm k)
  have ua x i : u x (p (.inl i)) = X x (a i) := by simp [u]
  have ub x i : u x (p (.inr i)) = Y x (b i) := by simp [u]
  have ax x : X x '' range a ⊆ range (u x) := by
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨_,ua x i⟩
  have by' x : Y x '' range b ⊆ range (u x) := by
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨_,ub x i⟩
  have mem x k : u x k ∈ range (X x) ∪ range (Y x) := by
    obtain ⟨k,rfl⟩ := p.surjective k; cases k with
    | inl i => exact Or.inl ⟨_,(ua x i).symm⟩
    | inr i => exact Or.inr ⟨_,(ub x i).symm⟩
  have obs (i : I) k : Measurable (fun x ↦ val i (u x k)) := by
    obtain ⟨k,rfl⟩ := p.surjective k; cases k with
    | inl j => simp_rw [ua]; exact (coordX i).comp (measurable_id.prodMk measurable_const)
    | inr j => simp_rw [ub]; exact (coordY i).comp (measurable_id.prodMk measurable_const)
  apply measurable_distance P Q X Y (fun x ↦ (cx x).measurable) (fun x ↦ (cy x).measurable) u
    (fun x z ↦ closure_mono (ax x) ((cx x).range_subset_closure_image_dense ha ⟨z,rfl⟩))
    (fun x z ↦ closure_mono (by' x) ((cy x).range_subset_closure_image_dense hb ⟨z,rfl⟩))
  · intro k; simp_rw [norming _ _ (Or.inl (mem_range_self _)) _ (mem _ k)]
    exact Measurable.iSup (fun i ↦ ((coordX i).sub ((obs i k).comp measurable_fst)).abs)
  · intro k; simp_rw [norming _ _ (Or.inr (mem_range_self _)) _ (mem _ k)]
    exact Measurable.iSup (fun i ↦ ((coordY i).sub ((obs i k).comp measurable_fst)).abs)

end Kernels
end P0.ConditionalLawDistance
