import Paper0.PathGridRanks

/-! Averaging over the fitting summaries in Theorem 6. Bounded-Lipschitz
tests identify the unconditional Gaussian mixture. The finite-draw rank
bounds hold after averaging even when the realised law varies. -/
open MeasureTheory ProbabilityTheory Filter Topology Set
namespace P0.ConditionalMixture
open ResidualProcesses RadialGeneral
variable {E Ω J : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [Fintype J] [Nonempty J]

theorem test (ν : Measure Ω) [IsProbabilityMeasure ν] (p : ℕ → Ω → Measure E) (q : Ω → Measure E)
    [∀ n z, IsProbabilityMeasure (p n z)] [∀ z,IsProbabilityMeasure (q z)]
    (cv : TendstoInMeasure ν (fun n z ↦ blDistance (p n z) (q z)) atTop (fun _ ↦ 0))
    (f : BLClass E) (m : ∀ n, AEStronglyMeasurable (fun z ↦ ∫ x,f.1 x ∂p n z) ν) :
    Tendsto (fun n ↦ ∫ z,∫ x,f.1 x ∂p n z ∂ν) atTop (𝓝 (∫ z,∫ x,f.1 x ∂q z ∂ν)) := by
  have bound (μ : Measure E) [IsProbabilityMeasure μ] : |∫ x,f.1 x ∂μ|≤1 := by
    apply abs_integral_le_integral_abs.trans
    exact (integral_mono_of_nonneg (ae_of_all _ (fun x ↦ abs_nonneg _)) (integrable_const (1:ℝ))
      (ae_of_all _ f.2.2)).trans_eq (by simp)
  apply PathGridRanks.mean ν _ _ m (fun n z ↦ bound (p n z))
  apply tendstoInMeasure_iff_dist.mpr
  intro ε he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ((tendstoInMeasure_iff_dist.mp cv) ε he)
    (fun _ ↦ zero_le)
  intro n; apply measure_mono; intro z hz
  have le := le_blDistance (p n z) (q z) f
  change ε≤dist _ 0
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (blDistance_nonneg _ _)]
  exact hz.trans le

theorem fixed_bounds (ν : Measure Ω) [IsProbabilityMeasure ν] (q : Ω → EnvironmentRanks.Law J)
    (hc : ∀ᵐ z ∂ν, ∀ j, Continuous (PValues.cdfReal ((q z:Measure (J → ℝ)).map (fun x ↦ x j))))
    (B : ℕ) {α : ℝ} (ha : 0<α) (ha' : α<1)
    (m : AEStronglyMeasurable (fun z ↦ EnvironmentRanks.reject B α (q z) (q z)) ν) :
    let rate := ∫ z,EnvironmentRanks.reject B α (q z) (q z) ∂ν
    max 0 ((⌊α*(B+1:ℕ)⌋₊:ℝ)+1-Fintype.card J)/(B+1:ℕ)≤rate ∧ rate≤(⌊α*(B+1:ℕ)⌋₊:ℝ)/(B+1:ℕ) := by
  intro rate
  have integrable := Integrable.of_bound m 1 (ae_of_all _ (fun z ↦ by
    change |EnvironmentRanks.reject B α (q z) (q z)|≤1
    unfold EnvironmentRanks.reject; rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one))
  have bounds := hc.mono (fun z hz ↦ (WeakRankCalibration.minp_fixed
    (fun _ ↦ (q z:Measure (J → ℝ))) (fun _ ↦ id) (fun _ ↦ measurable_id) (fun _ ↦ Kernel.const _ (q z:Measure (J → ℝ)))
    (q z:Measure (J → ℝ)) (fun _ ↦ tendsto_const_nhds) (fun ε he ↦ by
      simp [Kernel.const_apply,not_lt_of_ge he.le]) hz B ha ha').2)
  exact ⟨by simpa using integral_mono_ae (integrable_const _) integrable (bounds.mono (fun _ h ↦ h.1)),
    by simpa using integral_mono_ae integrable (integrable_const _) (bounds.mono (fun _ h ↦ h.2))⟩
end P0.ConditionalMixture
