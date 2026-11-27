import Paper0.GridLawTransfer
import Paper0.GridRoot

/-! Statistics on random grids in Theorem 6. Conditional process laws
need only converge in bounded-Lipschitz distance on the bounded-path space.
Both the limit law and the limiting grid may depend on the data environment. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal BoundedContinuousFunction
namespace P0.RandomGridLaws
open ResidualProcesses RadialGeneral BoundedProcesses ContinuousPaths
variable {E D A Ω : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetricSpace D] [MeasurableSpace D] [BorelSpace D] [Nonempty D] [SecondCountableTopology D]
  [PseudoMetricSpace A] [MeasurableSpace Ω]

theorem statistic (ν : Measure Ω) [IsProbabilityMeasure ν] (p : ℕ → Ω → ProbabilityMeasure E) (q : Ω → ProbabilityMeasure E)
    (g : ℕ → Ω → A) (g₀ : Ω → A) (F : A → E → D) (lip : ∀ a, LipschitzWith 1 (F a))
    (regular : ∀ᵐ z ∂ν, ∀ᵐ w ∂(q z:Measure E), ContinuousAt (fun a ↦ F a w) (g₀ z))
    (paths : TendstoInMeasure ν (fun n z ↦ blDistance (p n z:Measure E) (q z:Measure E)) atTop (fun _ ↦ 0))
    (grid : TendstoInMeasure ν g atTop g₀)
    (meas : ∀ n, AEStronglyMeasurable (fun z ↦ LevyProkhorov.ofMeasure ((p n z).map (F (g n z)))) ν) :
    TendstoInMeasure ν (fun n z ↦ LevyProkhorov.ofMeasure ((p n z).map (F (g n z)))) atTop
      (fun z ↦ LevyProkhorov.ofMeasure ((q z).map (F (g₀ z)))) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff meas).mpr
  intro s hs
  obtain ⟨u,hu,pu⟩ := (paths.comp hs.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨v,hv,gv⟩ := (grid.comp (hs.comp hu).tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨u ∘ v,hu.comp hv,?_⟩
  filter_upwards [regular,pu,gv] with z reg pz gz
  have law := GridLawTransfer.deterministic (fun i ↦ p (s (u (v i))) z) (q z) (pz.comp hv.tendsto_atTop)
    (fun i ↦ F (g (s (u (v i))) z)) (F (g₀ z)) (fun _ ↦ lip _) (lip _).continuous.measurable
    (reg.mono (fun w hw ↦ hw.tendsto.comp gz))
  exact (LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto _).comp law

variable {T : Type*} [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
/-- Continuity in the fitted measure at every bounded continuous limit path. -/
theorem root_grid (w : BoundedPath T) (hw : Continuous (fun t ↦ w t)) :
    Continuous (fun Q : ProbabilityMeasure T ↦ GridRoot.stat Q w) := by
  let f : T →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun t ↦ w t) hw ‖w‖
    (fun t ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero w t)
  have h := GridMaps.rootCvm (T:=T)
  have eq (Q : ProbabilityMeasure T) : GridRoot.stat Q w = Real.sqrt (∫ t, f t ^ 2 ∂(Q:Measure T)) :=
    GridRoot.evaluates Q w hw.measurable
  simp_rw [eq]
  exact h.comp (continuous_const.prodMk continuous_id)

open TopologicalSpace

noncomputable def ks (K : NonemptyCompacts T) (w : BoundedPath T) := sSup ((fun t ↦ |w t|) '' (K:Set T))

omit [MeasurableSpace T] [BorelSpace T] in
theorem ks_lipschitz (K : NonemptyCompacts T) : LipschitzWith 1 (ks K) := by
  have sd (w : BoundedPath T) : BddAbove ((fun t ↦ |w t|) '' (K:Set T)) :=
    ⟨‖w‖,fun _ ⟨t,_,h⟩ ↦ h ▸ CramerVonMises.abs_apply_le_norm w t⟩
  have one (w v : BoundedPath T) : ks K w ≤ ks K v+dist w v := by
    apply csSup_le (K.nonempty.image _)
    rintro _ ⟨t,ht,rfl⟩
    have hv := le_csSup (sd v) (Set.mem_image_of_mem (fun i ↦ |v i|) ht)
    have d := CramerVonMises.abs_apply_le_norm (w-v) t
    have e : |w t-v t|≤dist w v := by simpa [dist_eq_norm,lp.coeFn_sub] using d
    change |v t| ≤ ks K v at hv
    linarith [abs_sub_abs_le_abs_sub (w t) (v t)]
  apply LipschitzWith.mk_one; intro w v
  rw [Real.dist_eq,abs_le]
  have h := one v w; rw [dist_comm v w] at h
  constructor <;> linarith [one w v]

omit [MeasurableSpace T] [BorelSpace T] in
theorem ks_grid (w : BoundedPath T) (hw : Continuous (fun t ↦ w t)) :
    Continuous (fun K : NonemptyCompacts T ↦ ks K w) := by
  let f : T →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun t ↦ w t) hw ‖w‖
    (fun t ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero w t)
  exact (GridMaps.ks (T:=T)).comp ((continuous_const (y:=f)).prodMk continuous_id)

end P0.RandomGridLaws
