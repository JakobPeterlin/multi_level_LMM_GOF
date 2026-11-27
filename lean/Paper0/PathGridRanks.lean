import Paper0.RandomGridLaws
import Paper0.EnvironmentRanks

/-! Ranks from a common conditional process limit and random fitted grids.
The fixed-draw limit averages the independent-row rejection probability
over the fitting summaries. When the number of draws grows the limit is
the nominal level, for any finite joint family of statistic columns. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace P0.PathGridRanks
open ResidualProcesses RadialGeneral EnvironmentRanks
variable {Ω J E A : Type*} [MeasurableSpace Ω] [Fintype J] [Nonempty J]
  [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [PseudoMetricSpace A]

theorem mean (ν : Measure Ω) [IsProbabilityMeasure ν] (u : ℕ → Ω → ℝ) (v : Ω → ℝ)
    (m : ∀ n, AEStronglyMeasurable (u n) ν) (bounds : ∀ n z, |u n z|≤1)
    (cv : TendstoInMeasure ν u atTop v) :
    Tendsto (fun n ↦ ∫ z,u n z ∂ν) atTop (𝓝 (∫ z,v z ∂ν)) := by
  apply Filter.tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨l,hl,h⟩ := (cv.comp hs).exists_seq_tendsto_ae
  refine ⟨l,?_⟩
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun _ ↦ m _) (integrable_const _)
    (fun n ↦ ae_of_all _ (fun z ↦ by simpa only [Real.norm_eq_abs] using bounds _ z)) h

theorem calibration (ν : Measure Ω) [IsProbabilityMeasure ν] (p l : ℕ → Ω → ProbabilityMeasure E) (q : Ω → ProbabilityMeasure E)
    (g : ℕ → Ω → A) (g₀ : Ω → A) (F : A → E → J → ℝ) (lip : ∀ a, LipschitzWith 1 (F a))
    (regular : ∀ᵐ z ∂ν, ∀ᵐ w ∂(q z:Measure E), ContinuousAt (fun a ↦ F a w) (g₀ z))
    (primary : TendstoInMeasure ν (fun n z ↦ blDistance (p n z:Measure E) (q z:Measure E)) atTop (fun _ ↦ 0))
    (secondary : TendstoInMeasure ν (fun n z ↦ blDistance (l n z:Measure E) (q z:Measure E)) atTop (fun _ ↦ 0))
    (grid : TendstoInMeasure ν g atTop g₀)
    (mp : ∀ n, AEStronglyMeasurable (fun z ↦ LevyProkhorov.ofMeasure ((p n z).map (F (g n z)))) ν)
    (ml : ∀ n, AEStronglyMeasurable (fun z ↦ LevyProkhorov.ofMeasure ((l n z).map (F (g n z)))) ν)
    (cdf : ∀ᵐ z ∂ν, ∀ j, Continuous (PValues.cdfReal
      (((q z).map (F (g₀ z)) : Measure (J → ℝ)).map (fun w ↦ w j))))
    {α : ℝ} (ha : 0<α) (ha' : α<1)
    (mr : ∀ n B, AEStronglyMeasurable (fun z ↦ reject B α ((p n z).map (F (g n z))) ((l n z).map (F (g n z)))) ν) :
    let rate := fun n B ↦ ∫ z,reject B α ((p n z).map (F (g n z))) ((l n z).map (F (g n z))) ∂ν
    (∀ B, Tendsto (fun n ↦ rate n B) atTop (𝓝 (∫ z,reject B α ((q z).map (F (g₀ z))) ((q z).map (F (g₀ z))) ∂ν))) ∧
    ∀ B : ℕ → ℕ, Tendsto B atTop atTop → Tendsto (fun n ↦ rate n (B n)) atTop (𝓝 α) := by
  intro rate
  let p' := fun n z ↦ (p n z).map (F (g n z))
  let l' := fun n z ↦ (l n z).map (F (g n z))
  let q' := fun z ↦ (q z).map (F (g₀ z))
  have pc := RandomGridLaws.statistic ν p q g g₀ F lip regular primary grid mp
  have sc := RandomGridLaws.statistic ν l q g g₀ F lip regular secondary grid ml
  have limits := random_limits ν p' l' q' pc sc cdf ha ha' mr
  have bound n B z : |reject B α (p' n z) (l' n z)|≤1 := by
    unfold reject
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  constructor
  · intro B
    exact mean ν _ _ (fun n ↦ mr n B) (fun n ↦ bound n B) (limits.1 B)
  · intro B hb
    simpa only [integral_const,probReal_univ,one_smul] using
      mean ν _ _ (fun n ↦ mr n (B n)) (fun n ↦ bound n (B n)) (limits.2 B hb)
end P0.PathGridRanks
