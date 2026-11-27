import ResidualProcesses.RandomLMMOracle

/-! Global O3 equicontinuity of the original indicator oracle under
joint random-design/outcome sampling, without fixed-rank assumptions. -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped Real

namespace ResidualProcesses
namespace RandomLMMEquicontinuity

open RandomLMMOracle LMMOracle LMMIndicatorOracle GaussianMatrixTransforms

theorem array_equicontinuity_of_modulus
    {A T : Type*} [MeasurableSpace A] (P : ℕ → Measure A)
    (ρ : ℕ → A → T → T → ℝ) (X : ℕ → T → A → ℝ)
    (hmod : ∀ m K : ℕ, P m {a | ∃ s t, ρ m a s t ≤ 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K < |X m s a-X m t a|} ≤ ENNReal.ofReal (60/(2:ℝ)^K))
    (d : T → T → ℝ) (hd : ∀ s t, 0 ≤ d s t) (ζ : ℕ → A → ℝ)
    (hcmp : ∀ m, ∀ᵐ a ∂P m, ∀ s t, (ρ m a s t)^2 ≤ (d s t)^2+ζ m a)
    (hζ : ∀ r : ℝ, 0 < r → Tendsto (fun m ↦ P m {a | r < ζ m a}) atTop (𝓝 0))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in atTop,
      P m {a | ∃ s t : T, d s t ≤ δ ∧ ε < |X m s a-X m t a|} < ENNReal.ofReal η := by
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
  have hbound := (LMMOracleEquicontinuity.outer_modulus_comparison (P m) (ρ m) (X m)
    d hd (ζ m) (hcmp m) (1/(2:ℝ)^K) ((96*(K:ℝ)+160)/(2:ℝ)^K) (by positivity)).trans
      (add_le_add (le_refl _) (hmod m K))
  have hsub : {a | ∃ s t : T, d s t ≤ δ ∧ ε < |X m s a-X m t a|} ⊆
      {a | ∃ s t : T, d s t ≤ δ ∧ (96*(K:ℝ)+160)/(2:ℝ)^K < |X m s a-X m t a|} := by
    rintro a ⟨s,t,hst,hval⟩
    exact ⟨s,t,hst,hb.trans hval⟩
  calc
    _ ≤ P m {a | δ^2 < ζ m a}+ENNReal.ofReal (60/(2:ℝ)^K) :=
      (measure_mono hsub).trans hbound
    _ < ENNReal.ofReal (η/2)+ENNReal.ofReal (η/2) := ENNReal.add_lt_add hm hp
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add hηhalf.le hηhalf.le]
      congr 1
      ring

/-- The original random-design oracle satisfies the paper's global
equicontinuity conclusion. Its conditional Gaussian representation,
projection measurability, and modulus bound are derived by the preceding
modules; they are not extra assumptions of this theorem. -/
theorem original_random_array_equicontinuity
    {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : ℕ → Measure E) [∀ m, IsProbabilityMeasure (ν m)]
    (η : ℕ → Kernel E Ω) [∀ m, IsMarkovKernel (η m)] (N J : ℕ → ℕ)
    (G : ∀ m, E → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Λ ΛS : ∀ m, E → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σ : ℕ → E → ℝ) (μ : ∀ m, E → Fin (N m) → ℝ)
    (R : ∀ m, E × Ω → Fin (N m) → ℝ)
    (hG : ∀ m, Measurable (G m)) (hΛ : ∀ m, Measurable (Λ m))
    (hΛS : ∀ m, Measurable (ΛS m)) (hσ : ∀ m, Measurable (σ m))
    (hμ : ∀ m, Measurable (μ m)) (hmR : ∀ m, Measurable (R m))
    (hmodel : ∀ m, ∀ᵐ e ∂ν m,
      (Λ m e).PosSemidef ∧ (ΛS m e).transpose = ΛS m e ∧ σ m e ≠ 0 ∧
      HasGaussianLaw (fun ω ↦ R m (e,ω)) (η m e) ∧
      (∀ i, (∫ ω, R m (e,ω) i ∂η m e) = 0) ∧
      covarianceMatrix (fun ω ↦ R m (e,ω)) (η m e) =
        (σ m e)^2 • relativeCovariance (G m e) (Λ m e))
    (d : ℝ → ℝ → ℝ) (hd : ∀ s t, 0 ≤ d s t) (ζ : ℕ → E × Ω → ℝ)
    (hcmp : ∀ m p s t,
      (canonicalMetric (G m p.1) (ordering (G m) (Λ m) (ΛS m) (μ m) (R m) p) s t)^2 ≤
        (d s t)^2+ζ m p)
    (hζ : ∀ r : ℝ, 0 < r → Tendsto (fun m ↦ (ν m ⊗ₘ η m) {p | r < ζ m p}) atTop (𝓝 0))
    {ε δ₀ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ₀) :
    let U := fun m ↦ ordering (G m) (Λ m) (ΛS m) (μ m) (R m)
    let Z := fun m ↦ marks (G m) (σ m) (R m)
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m in atTop,
      (ν m ⊗ₘ η m) {p | ∃ s t : ℝ, d s t ≤ δ ∧
        ε < |indicatorProcess (U m p) (Z m p) s-indicatorProcess (U m p) (Z m p) t|} <
          ENNReal.ofReal δ₀ := by
  intro U Z
  exact array_equicontinuity_of_modulus (fun m ↦ ν m ⊗ₘ η m)
    (fun m p ↦ canonicalMetric (G m p.1) (U m p))
    (fun m t p ↦ indicatorProcess (U m p) (Z m p) t)
    (fun m K ↦ random_design_modulus (ν m) (η m) (G m) (Λ m) (ΛS m) (σ m) (μ m) (R m)
      (hG m) (hΛ m) (hΛS m) (hσ m) (hμ m) (hmR m) (hmodel m) K)
    d hd ζ (fun m ↦ Eventually.of_forall (hcmp m)) hζ hε hδ₀

end RandomLMMEquicontinuity
end ResidualProcesses
