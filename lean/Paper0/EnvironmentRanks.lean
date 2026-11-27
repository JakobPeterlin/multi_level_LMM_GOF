import Paper0.ProfileMultiplier
import ResidualProcesses.WeakRankCalibration

/-! Minimum ranks in a common random environment. The two input laws may
converge in probability to a random law and may differ at every finite n. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped BoundedContinuousFunction ENNReal
namespace P0.EnvironmentRanks
open ResidualProcesses RadialGeneral
variable {J Ω : Type*} [Fintype J] [Nonempty J] [MeasurableSpace Ω]
abbrev Law (J : Type*) [Fintype J] := ProbabilityMeasure (J → ℝ)

noncomputable def reject (B : ℕ) (α : ℝ) (p l : Law J) : ℝ :=
  (((p : Measure (J → ℝ))).prod (Measure.pi (fun _ : Fin B ↦ (l : Measure (J → ℝ))))).real
    {z | ScaleRankLaw.pvalue B z ≤ α}

theorem deterministic {p l : ℕ → Law J} {q : Law J} (hp : Tendsto p atTop (𝓝 q))
    (hl : Tendsto l atTop (𝓝 q)) (hc : ∀ j, Continuous (PValues.cdfReal
      ((q : Measure (J → ℝ)).map (fun x ↦ x j)))) {α : ℝ} (ha : 0<α) (ha' : α<1) :
    (∀ B, Tendsto (fun n ↦ reject B α (p n) (l n)) atTop (𝓝 (reject B α q q))) ∧
    ∀ B : ℕ → ℕ, Tendsto B atTop atTop →
      Tendsto (fun n ↦ reject (B n) α (p n) (l n)) atTop (𝓝 α) := by
  let P := fun n ↦ (p n : Measure (J → ℝ))
  let L := fun n ↦ Kernel.const (J → ℝ) (l n : Measure (J → ℝ))
  have sec (ε : ℝ) (hε : 0<ε) : Tendsto (fun n ↦ P n {ω |
      ∃ h : (J → ℝ) →ᵇ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ y, h y ∂(L n ω)) - ∫ y, h y ∂(q:Measure (J → ℝ))|}) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(ProfileMultiplier.bl_tendsto_of_weak l q hl).eventually (gt_mem_nhds hε)] with n hn
    have hem : {ω | ∃ h : (J → ℝ) →ᵇ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ y, h y ∂(L n ω)) - ∫ y, h y ∂(q:Measure (J → ℝ))|} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ω ⟨h,h1,h2,h3⟩
      exact (hn.trans_le' (le_blDistance _ _ ⟨h,h1,h2⟩)).not_gt (by simpa [L] using h3)
    rw [hem, measure_empty]
  have rows n B : VectorReferenceKernel.rows (L n) B =
      Kernel.const (J → ℝ) (Measure.pi (fun _ : Fin B ↦ (l n : Measure (J → ℝ)))) := by
    ext1 x; rw [VectorReferenceKernel.rows_apply]; rfl
  have prim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hp
  constructor
  · intro B
    have h := (WeakRankCalibration.minp_fixed P (fun _ ↦ id) (fun _ ↦ measurable_id) L
      (q:Measure (J → ℝ)) prim sec hc B ha ha').1
    simpa only [rows,Measure.compProd_const,id_eq,reject,P] using h
  · intro B hb
    have h := WeakRankCalibration.minp_growing P (fun _ ↦ id) (fun _ ↦ measurable_id) L
      (q:Measure (J → ℝ)) prim sec hc B hb ha ha'
    simpa only [rows,Measure.compProd_const,id_eq,reject,P] using h

/-- Two converging weak laws can be localized along the same subsequence. -/
theorem transfer {E : Type*} [PseudoEMetricSpace E] (ν : Measure Ω) [IsFiniteMeasure ν]
    {p l : ℕ → Ω → E} {q : Ω → E} (hp : TendstoInMeasure ν p atTop q)
    (hl : TendstoInMeasure ν l atTop q) (g : ℕ → Ω → ℝ) (out : Ω → ℝ)
    (hm : ∀ n, AEStronglyMeasurable (g n) ν)
    (h : ∀ᵐ ω ∂ν, ∀ ns : ℕ → ℕ, StrictMono ns →
      Tendsto (fun i ↦ p (ns i) ω) atTop (𝓝 (q ω)) →
      Tendsto (fun i ↦ l (ns i) ω) atTop (𝓝 (q ω)) →
      Tendsto (fun i ↦ g (ns i) ω) atTop (𝓝 (out ω))) :
    TendstoInMeasure ν g atTop out := by
  apply (exists_seq_tendstoInMeasure_atTop_iff hm).mpr
  intro ns hs
  obtain ⟨m,hmon,hp'⟩ := (hp.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨k,hk,hl'⟩ := (hl.comp (hs.comp hmon).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨m ∘ k,hmon.comp hk,?_⟩
  filter_upwards [hp',hl',h] with ω h1 h2 h3
  exact h3 _ (hs.comp (hmon.comp hk)) (h1.comp hk.tendsto_atTop) h2

theorem random_limits (ν : Measure Ω) [IsProbabilityMeasure ν] (p l : ℕ → Ω → Law J) (q : Ω → Law J)
    (hp : TendstoInMeasure ν (fun n ω ↦ LevyProkhorov.ofMeasure (p n ω)) atTop
      (fun ω ↦ LevyProkhorov.ofMeasure (q ω)))
    (hl : TendstoInMeasure ν (fun n ω ↦ LevyProkhorov.ofMeasure (l n ω)) atTop
      (fun ω ↦ LevyProkhorov.ofMeasure (q ω)))
    (hc : ∀ᵐ ω ∂ν, ∀ j, Continuous (PValues.cdfReal
      ((q ω : Measure (J → ℝ)).map (fun x ↦ x j))))
    {α : ℝ} (ha : 0<α) (ha' : α<1)
    (hm : ∀ n B, AEStronglyMeasurable (fun ω ↦ reject B α (p n ω) (l n ω)) ν) :
    (∀ B, TendstoInMeasure ν (fun n ω ↦ reject B α (p n ω) (l n ω)) atTop
      (fun ω ↦ reject B α (q ω) (q ω))) ∧
    ∀ B : ℕ → ℕ, Tendsto B atTop atTop →
      TendstoInMeasure ν (fun n ω ↦ reject (B n) α (p n ω) (l n ω)) atTop (fun _ ↦ α) := by
  constructor
  · intro B
    apply transfer ν hp hl _ _ (fun n ↦ hm n B)
    filter_upwards [hc] with ω hh ns hs h1 h2
    have cv := LevyProkhorov.continuous_toMeasure_probabilityMeasure (Ω := J → ℝ)
    exact (deterministic ((cv.tendsto _).comp h1) ((cv.tendsto _).comp h2) hh ha ha').1 B
  · intro B hB
    apply transfer ν hp hl _ _ (fun n ↦ hm n (B n))
    filter_upwards [hc] with ω hh ns hs h1 h2
    have cv := LevyProkhorov.continuous_toMeasure_probabilityMeasure (Ω := J → ℝ)
    exact (deterministic ((cv.tendsto _).comp h1) ((cv.tendsto _).comp h2) hh ha ha').2
      (B ∘ ns) (hB.comp hs.tendsto_atTop)
end P0.EnvironmentRanks
