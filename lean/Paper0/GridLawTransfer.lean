import Paper0.EnvironmentRanks
import Paper0.GridMaps
import Paper0.ConditionalLawDistance

/-! Conditional path laws imply joint statistic laws for changing grids.
Only the limit paths need to be continuous in the threshold. -/
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace P0.GridLawTransfer
open ResidualProcesses RadialGeneral
variable {E D A Ω : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetricSpace D] [MeasurableSpace D] [BorelSpace D] [Nonempty D]
  [PseudoMetricSpace A] [MeasurableSpace Ω]

theorem deterministic (p : ℕ → ProbabilityMeasure E) (q : ProbabilityMeasure E)
    (gap : Tendsto (fun n ↦ blDistance (p n:Measure E) (q:Measure E)) atTop (𝓝 0))
    (F : ℕ → E → D) (G : E → D) (lip : ∀ n, LipschitzWith 1 (F n)) (mG : Measurable G)
    (lim : ∀ᵐ x ∂(q:Measure E), Tendsto (fun n ↦ F n x) atTop (𝓝 (G x))) :
    Tendsto (fun n ↦ (p n).map (F n)) atTop (𝓝 (q.map G)) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨C,hC⟩ ⟨L,hL⟩
  let o : D := Classical.choice inferInstance
  obtain ⟨hM,hl,hb⟩ := normalized_test f C hC L hL o
  let M := max C (L:ℝ)+1
  let g : BLClass D := ⟨fun x ↦ (f x-f o)/M,hl,hb⟩
  let gn (n : ℕ) : BLClass E := ⟨g.1 ∘ F n,by simpa using g.2.1.comp (lip n),fun x ↦ g.2.2 _⟩
  have diff : Tendsto (fun n ↦ (∫ x, (gn n).1 x ∂(p n:Measure E))-∫ x, (gn n).1 x ∂(q:Measure E)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ gap
    exact Eventually.of_forall (fun n ↦ le_blDistance (p n:Measure E) (q:Measure E) (gn n))
  have cv : Tendsto (fun n ↦ ∫ x, (gn n).1 x ∂(q:Measure E)) atTop (𝓝 (∫ x, g.1 (G x) ∂(q:Measure E))) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ (1:ℝ))
    · exact fun n ↦ (gn n).2.1.continuous.measurable.aestronglyMeasurable
    · exact integrable_const _
    · exact fun n ↦ ae_of_all _ (gn n).2.2
    · exact lim.mono (fun x hx ↦ (g.2.1.continuous.tendsto _).comp hx)
  have unscale (μ : ProbabilityMeasure E) (H : E → D) (mH : Measurable H) :
      (∫ y, f y ∂(μ.map H : Measure D))=M*(∫ x, g.1 (H x) ∂(μ:Measure E))+f o := by
    change (∫ y, f y ∂(μ:Measure E).map H)=_
    rw [integral_map mH.aemeasurable hL.continuous.measurable.aestronglyMeasurable]
    have int : Integrable (fun x ↦ f (H x)) (μ:Measure E) := by
      apply Integrable.of_bound (hL.continuous.measurable.comp mH).aestronglyMeasurable (C+|f o|)
      apply ae_of_all; intro x
      change ‖f (H x)‖ ≤ C+|f o|
      have b := hC (H x) o
      rw [Real.dist_eq] at b
      simpa only [Real.norm_eq_abs] using (norm_le_norm_sub_add (f (H x)) (f o)).trans (add_le_add b le_rfl)
    change _ = M*(∫ x, (f (H x)-f o)/M ∂(μ:Measure E))+f o
    rw [integral_div,integral_sub int (integrable_const _),integral_const]
    simp only [probReal_univ,one_smul]; field_simp [show M≠0 from hM.ne']; ring
  simp_rw [fun n ↦ unscale (p n) (F n) (lip n).continuous.measurable,unscale q G mG]
  simpa [gn,Function.comp_def] using ((diff.add cv).const_mul M).add_const (f o)
end P0.GridLawTransfer
