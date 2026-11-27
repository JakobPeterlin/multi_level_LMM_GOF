import ResidualProcesses.CenteredReplacement

/-! The paired indicator process is equicontinuous for the compact
cdf-pair index. All stochastic bounds follow from the sampling law. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace PairedEquicontinuity

noncomputable def indexPair (μ : ℝ) (v : ℝ≥0) (β t : ℝ) :
    BrownianProperties.Time × BrownianProperties.Time :=
  (PairedFiniteLimits.normalTime μ v (t-β),PairedFiniteLimits.normalTime μ v (t+β))

theorem index_pair_distance (μ : ℝ) (v : ℝ≥0) (β s t : ℝ) :
    dist (indexPair μ v β s) (indexPair μ v β t) =
      max |cdf (gaussianReal μ v) (s-β)-cdf (gaussianReal μ v) (t-β)|
        |cdf (gaussianReal μ v) (s+β)-cdf (gaussianReal μ v) (t+β)| := by
  rfl

theorem population_decomposition {E Ω : Type*}
    (C : ℕ → E → ℝ) (η : ℕ → Ω → ℝ)
    (μ : ℝ) (v : ℝ≥0) (β : ℝ) (n : ℕ) (p : E × Ω) (t : ℝ) :
    EmpiricalCentering.populationCentered (fun i (p : E × Ω) ↦ C i p.1)
      (fun i (p : E × Ω) ↦ η i p.2) μ v β n p t =
      (MarkedEquicontinuity.markedCDF C η n p (t-β)-
        MarkedEquicontinuity.markedCDF C η n p (t+β)-
        EmpiricalCentering.rootMean η n p.2*PairedFiniteLimits.indicatorMean μ v β t)/2 := by
  have hh (c : ℝ) : Paired.h β t c = threshold c (t-β)-threshold c (t+β) := by
    simp [Paired.h,threshold,le_sub_iff_add_le]
  dsimp [EmpiricalCentering.populationCentered,PairedFiniteLimits.centeredWeight,
    MarkedEquicontinuity.markedCDF,EmpiricalCentering.rootMean]
  simp only [hh,mul_div,mul_sub]
  simp_rw [mul_comm (η _ _) (threshold _ _)]
  simp only [← sum_div,sum_sub_distrib,← sum_mul]
  ring

/-- Population-centered paired indicators are asymptotically
uniformly equicontinuous in their two cdf times. -/
theorem population_equicontinuity
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) (P : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (C : ℕ → E → ℝ) (η : ℕ → Ω → ℝ)
    (hC : ∀ i, Measurable (C i)) (hη : ∀ i, Measurable (η i))
    (hiC : Pairwise (fun i j ↦ IndepFun (C i) (C j) ν))
    (hdC : ∀ i, IdentDistrib (C i) (C 0) ν ν)
    (hiη : iIndepFun η P) (hηLaw : ∀ i, HasLaw (η i) (gaussianReal 0 1) P)
    (μ : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (hCLaw : HasLaw (C 0) (gaussianReal μ v) ν)
    (β : ℝ) {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      ν.prod P {p | ∃ s t : ℝ, dist (indexPair μ v β s) (indexPair μ v β t) ≤ δ ∧
        ε < |EmpiricalCentering.populationCentered (fun i (p : E × Ω) ↦ C i p.1)
          (fun i (p : E × Ω) ↦ η i p.2) μ v β n p s-
        EmpiricalCentering.populationCentered (fun i (p : E × Ω) ↦ C i p.1)
          (fun i (p : E × Ω) ↦ η i p.2) μ v β n p t|} < ENNReal.ofReal γ := by
  obtain ⟨a,ha,hm⟩ := MarkedEquicontinuity.gaussian_marked_cdf_equicontinuity
    ν P C η hC hη hiC hdC hiη hηLaw μ v hv hCLaw
    (show 0 < ε/2 by positivity) (show 0 < γ/2 by positivity)
  obtain ⟨M,hM,hmean⟩ := CenteredReplacement.product_root_mean_tight ν P η hη hiη hηLaw
    (γ/2) (by positivity)
  let δ := min (a^2) (ε/(2*M))
  have hδ : 0 < δ := lt_min (sq_pos_of_pos ha) (by positivity)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hm,hmean] with n hn hmn
  let G := cdf (gaussianReal μ v)
  let Z := MarkedEquicontinuity.markedCDF C η n
  have hsub : {p | ∃ s t : ℝ, dist (indexPair μ v β s) (indexPair μ v β t) ≤ δ ∧
      ε < |EmpiricalCentering.populationCentered (fun i (p : E × Ω) ↦ C i p.1)
        (fun i (p : E × Ω) ↦ η i p.2) μ v β n p s-
      EmpiricalCentering.populationCentered (fun i (p : E × Ω) ↦ C i p.1)
        (fun i (p : E × Ω) ↦ η i p.2) μ v β n p t|} ⊆
      {p | ∃ s t : ℝ, √|G s-G t| ≤ a ∧ ε/2 < |Z p s-Z p t|} ∪
      {p | M ≤ |EmpiricalCentering.rootMean η n p.2|} := by
    rintro p ⟨s,t,hst,ht⟩
    by_cases hbad : ∃ u w : ℝ, √|G u-G w| ≤ a ∧ ε/2 < |Z p u-Z p w|
    · exact Or.inl hbad
    by_cases hmean : M ≤ |EmpiricalCentering.rootMean η n p.2|
    · exact Or.inr hmean
    have hmean' : |EmpiricalCentering.rootMean η n p.2| ≤ M := (lt_of_not_ge hmean).le
    rw [index_pair_distance] at hst
    have hl : |G (s-β)-G (t-β)| ≤ δ := (le_max_left _ _).trans hst
    have hr : |G (s+β)-G (t+β)| ≤ δ := (le_max_right _ _).trans hst
    have hleft : |Z p (s-β)-Z p (t-β)| ≤ ε/2 := by
      by_contra h
      exact hbad ⟨s-β,t-β,(Real.sqrt_le_left ha.le).mpr (hl.trans (min_le_left _ _)),
        lt_of_not_ge h⟩
    have hright : |Z p (s+β)-Z p (t+β)| ≤ ε/2 := by
      by_contra h
      exact hbad ⟨s+β,t+β,(Real.sqrt_le_left ha.le).mpr (hr.trans (min_le_left _ _)),
        lt_of_not_ge h⟩
    have hH : |PairedFiniteLimits.indicatorMean μ v β s-
        PairedFiniteLimits.indicatorMean μ v β t| ≤ 2*δ := by
      have hl' := abs_le.mp hl
      have hr' := abs_le.mp hr
      apply abs_le.mpr
      dsimp [PairedFiniteLimits.indicatorMean,G] at *
      constructor <;> linarith
    have hMd : M*δ ≤ ε/2 := by
      have h := (le_div_iff₀ (show 0 < 2*M by positivity)).mp (min_le_right (a^2) (ε/(2*M)))
      dsimp [δ]
      nlinarith
    have hterm : |EmpiricalCentering.rootMean η n p.2*
        (PairedFiniteLimits.indicatorMean μ v β s-PairedFiniteLimits.indicatorMean μ v β t)| ≤ ε := by
      rw [abs_mul]
      exact (mul_le_mul hmean' hH (abs_nonneg _) hM.le).trans (by nlinarith)
    have hL := abs_le.mp hleft
    have hR := abs_le.mp hright
    have hT := abs_le.mp hterm
    simp only [population_decomposition] at ht
    change ε < |(Z p (s-β)-Z p (s+β)-_)/2-(Z p (t-β)-Z p (t+β)-_)/2| at ht
    have hb : |(Z p (s-β)-Z p (s+β)-EmpiricalCentering.rootMean η n p.2*
        PairedFiniteLimits.indicatorMean μ v β s)/2-
        (Z p (t-β)-Z p (t+β)-EmpiricalCentering.rootMean η n p.2*
        PairedFiniteLimits.indicatorMean μ v β t)/2| ≤ ε := by
      apply abs_le.mpr
      constructor <;> nlinarith
    exact (not_lt_of_ge hb ht).elim
  calc
    _ ≤ _ := (measure_mono hsub).trans (measure_union_le _ _)
    _ < ENNReal.ofReal (γ/2)+ENNReal.ofReal (γ/2) := ENNReal.add_lt_add hn hmn
    _ = ENNReal.ofReal γ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end PairedEquicontinuity
end ResidualProcesses
