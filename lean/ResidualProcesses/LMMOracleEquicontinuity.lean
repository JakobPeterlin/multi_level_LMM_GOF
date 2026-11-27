import ResidualProcesses.LMMIndicatorOracle

/-! Global indicator equicontinuity for the original Gaussian LMM with
arbitrary fixed designs, including increasing observation and random-effect
dimensions. Only the O3 covariance comparison is an asymptotic input. -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped Real

namespace ResidualProcesses
namespace LMMOracleEquicontinuity

open LMMIndicatorOracle LMMConditionalLaw LMMOracle GaussianMatrixTransforms GeneralProjection

/-- Outer-probability comparison on the original sample space. The
deterministic metric need not be measurable as a function of its indices. -/
theorem outer_modulus_comparison
    {Ω T : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : Ω → T → T → ℝ) (X : T → Ω → ℝ)
    (d : T → T → ℝ) (hd : ∀ s t, 0 ≤ d s t) (ζ : Ω → ℝ)
    (hcmp : ∀ᵐ ω ∂P, ∀ s t, (ρ ω s t)^2 ≤ (d s t)^2+ζ ω)
    (r b : ℝ) (hr : 0 < r) :
    P {ω | ∃ s t, d s t ≤ r/2 ∧ b < |X s ω-X t ω|} ≤
      P {ω | (r/2)^2 < ζ ω}+
        P {ω | ∃ s t, ρ ω s t ≤ r ∧ b < |X s ω-X t ω|} := by
  apply (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hcmp] with ω hω
  rintro ⟨s,t,hst,hval⟩
  by_cases he : (r/2)^2 < ζ ω
  · exact Or.inl he
  · apply Or.inr
    refine ⟨s,t,?_,hval⟩
    have hz : ζ ω ≤ (r/2)^2 := le_of_not_gt he
    have hsquare := pow_le_pow_left₀ (hd s t) hst 2
    have hc := hω s t
    nlinarith

theorem original_comparison_metric_bound
    {n : ℕ} {κ Ω : Type*} [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (R : Ω → Fin n → ℝ) (hmR : Measurable R) (hR : HasGaussianLaw R P)
    (hmean : ∀ i, (∫ ω, R ω i ∂P) = 0)
    (G : Matrix (Fin n) κ ℝ) (Λ ΛS : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef)
    (hΛS : ΛS.transpose = ΛS) (σ : ℝ) (hσ : σ ≠ 0) (μ : Fin n → ℝ)
    (hcov : covarianceMatrix R P = σ^2 • relativeCovariance G Λ)
    (d : ℝ → ℝ → ℝ) (hd : ∀ s t, 0 ≤ d s t) (ζ : Ω → ℝ)
    (hcmp : ∀ ω s t,
      (canonicalMetric G (μ+predictor G Λ ΛS *ᵥ R ω) s t)^2 ≤ (d s t)^2+ζ ω) (K : ℕ) :
    let U := fun ω ↦ μ+predictor G Λ ΛS *ᵥ R ω
    let E := fun ω ↦ (σ⁻¹ • residualMatrix G) *ᵥ R ω
    P {ω | ∃ s t : ℝ, d s t ≤ (1/(2:ℝ)^K)/2 ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K <
        |indicatorProcess (U ω) (E ω) s-indicatorProcess (U ω) (E ω) t|} ≤
      P {ω | ((1/(2:ℝ)^K)/2)^2 < ζ ω}+ENNReal.ofReal (60/(2:ℝ)^K) := by
  intro U E
  exact (outer_modulus_comparison P (fun ω ↦ canonicalMetric G (U ω))
    (fun t ω ↦ indicatorProcess (U ω) (E ω) t) d hd ζ
      (Eventually.of_forall hcmp) _ _ (by positivity)).trans
      (add_le_add (le_refl _)
        (original_oracle_modulus R hmR hR hmean G Λ ΛS hΛ hΛS σ hσ μ hcov K))

/-- Fixed designs may change freely with the sample index, and both
dimensions may grow. Gaussian sampling plus O3 imply global stochastic
equicontinuity for the actual oracle statistic on the whole real line. -/
theorem original_array_equicontinuity
    {Ω : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω) [∀ m, IsProbabilityMeasure (P m)]
    (N J : ℕ → ℕ) (G : ∀ m, Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Λ ΛS : ∀ m, Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (hΛ : ∀ m, (Λ m).PosSemidef) (hΛS : ∀ m, (ΛS m).transpose = ΛS m)
    (σ : ℕ → ℝ) (hσ : ∀ m, σ m ≠ 0) (μ : ∀ m, Fin (N m) → ℝ)
    (R : ∀ m, Ω → Fin (N m) → ℝ) (hmR : ∀ m, Measurable (R m))
    (hR : ∀ m, HasGaussianLaw (R m) (P m))
    (hmean : ∀ m i, (∫ ω, R m ω i ∂P m) = 0)
    (hcov : ∀ m, covarianceMatrix (R m) (P m) = (σ m)^2 • relativeCovariance (G m) (Λ m))
    (d : ℝ → ℝ → ℝ) (hd : ∀ s t, 0 ≤ d s t) (ζ : ℕ → Ω → ℝ)
    (hcmp : ∀ m ω s t,
      (canonicalMetric (G m) (μ m+predictor (G m) (Λ m) (ΛS m) *ᵥ R m ω) s t)^2 ≤
        (d s t)^2+ζ m ω)
    (hζ : ∀ r : ℝ, 0 < r → Tendsto (fun m ↦ P m {ω | r < ζ m ω}) atTop (𝓝 0))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    let U := fun m ω ↦ μ m+predictor (G m) (Λ m) (ΛS m) *ᵥ R m ω
    let E := fun m ω ↦ ((σ m)⁻¹ • residualMatrix (G m)) *ᵥ R m ω
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in atTop,
      P m {ω | ∃ s t : ℝ, d s t ≤ δ ∧
        ε < |indicatorProcess (U m ω) (E m ω) s-indicatorProcess (U m ω) (E m ω) t|} <
          ENNReal.ofReal η := by
  intro U E
  have hηhalf : 0 < η/2 := by positivity
  obtain ⟨K,hb,hp⟩ := GaussianChaining.exists_modulus_scale hε hηhalf
  rw [GaussianChaining.modulus_budget_eq] at hb
  rw [GaussianChaining.modulus_failure_eq] at hp
  let δ := (1/(2:ℝ)^K)/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,?_⟩
  have htail := (hζ (δ^2) (sq_pos_of_pos hδ)).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hηhalf))
  filter_upwards [htail] with m hm
  have hbound := original_comparison_metric_bound (R m) (hmR m) (hR m) (hmean m)
    (G m) (Λ m) (ΛS m) (hΛ m) (hΛS m) (σ m) (hσ m) (μ m) (hcov m)
    d hd (ζ m) (hcmp m) K
  have hsub : {ω | ∃ s t : ℝ, d s t ≤ δ ∧
      ε < |indicatorProcess (U m ω) (E m ω) s-indicatorProcess (U m ω) (E m ω) t|} ⊆
      {ω | ∃ s t : ℝ, d s t ≤ δ ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K <
        |indicatorProcess (U m ω) (E m ω) s-indicatorProcess (U m ω) (E m ω) t|} := by
    rintro ω ⟨s,t,hst,hval⟩
    exact ⟨s,t,hst,hb.trans hval⟩
  calc
    _ ≤ P m {ω | δ^2 < ζ m ω}+ENNReal.ofReal (60/(2:ℝ)^K) :=
      (measure_mono hsub).trans hbound
    _ < ENNReal.ofReal (η/2)+ENNReal.ofReal (η/2) := ENNReal.add_lt_add hm hp
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add hηhalf.le hηhalf.le]
      congr 1
      ring

end LMMOracleEquicontinuity
end ResidualProcesses
