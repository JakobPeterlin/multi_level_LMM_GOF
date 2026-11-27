import ResidualProcesses.GaussianChaining
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Conditional Gaussian chaining and transfer from a random covariance
semimetric to a deterministic comparison metric. The conditional law is an
actual Markov kernel; its probability bound is integrated, not assumed. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped BigOperators NNReal ENNReal

namespace ResidualProcesses
namespace ConditionalModulus

variable {E Ω T : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
  [Fintype T] [Nonempty T]
  {ν : Measure E} [IsProbabilityMeasure ν]
  (κ : Kernel E Ω) [IsMarkovKernel κ]

omit [Nonempty T] in
/-- A finite maximum with measurable coefficients defines a measurable
joint event, including when its covariance semimetric is random. -/
theorem finite_modulus_measurable
    (X : T → E × Ω → ℝ) (hX : ∀ t, Measurable (X t))
    (ρ : E → T → T → ℝ) (hρ : ∀ s t, Measurable (fun e ↦ ρ e s t))
    (r b : ℝ) :
      MeasurableSet {p : E × Ω | ∃ s t, ρ p.1 s t ≤ r ∧ b < |X s p-X t p|} := by
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro s
  apply MeasurableSet.iUnion
  intro t
  exact (measurableSet_le ((hρ s t).comp measurable_fst) measurable_const).inter
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp ((hX s).sub (hX t))))

/-- Integrate the uniform Gaussian modulus under a genuine conditional
law. No independence between the environment and the process is needed. -/
theorem joint_gaussian_modulus
    (F : E → T → ℝ) (h0 : ∀ e t, 0 ≤ F e t) (h1 : ∀ e t, F e t ≤ 1)
    (ρ : E → T → T → ℝ) (hmρ : ∀ s t, Measurable (fun e ↦ ρ e s t))
    (hρ0 : ∀ e s t, 0 ≤ ρ e s t) (hρsym : ∀ e s t, ρ e s t = ρ e t s)
    (hρtri : ∀ e s t u, ρ e s u ≤ ρ e s t+ρ e t u)
    (hdom : ∀ e s t, (ρ e s t)^2 ≤ |F e s-F e t|)
    (X : T → E × Ω → ℝ) (hmX : ∀ t, Measurable (X t))
    (hX : ∀ e s t, HasSubgaussianMGF (fun ω ↦ X s (e,ω)-X t (e,ω))
      (Real.toNNReal ((ρ e s t)^2)) (κ e)) (K : ℕ) :
    (ν ⊗ₘ κ) {p | ∃ s t, ρ p.1 s t ≤ GaussianChaining.dyadicRadius K ∧
      2*GaussianChaining.chainBudget K+2*GaussianChaining.dyadicBudget K <
        |X s p-X t p|} ≤
      GaussianChaining.chainFailure K+ENNReal.ofReal (20*(1/2:ℝ)^K) := by
  rw [Measure.compProd_apply (finite_modulus_measurable X hmX ρ hmρ _ _)]
  calc
    _ ≤ ∫⁻ _e, (GaussianChaining.chainFailure K+
        ENNReal.ofReal (20*(1/2:ℝ)^K)) ∂ν := by
      apply lintegral_mono
      intro e
      exact GaussianChaining.finite_gaussian_modulus (F e) (h0 e) (h1 e)
        (ρ e) (hρ0 e) (hρsym e) (hρtri e) (hdom e)
        (fun t ω ↦ X t (e,ω)) (hX e) K
    _ = _ := by simp

/-- Transfer any canonical modulus bound on a kernel probability space.
The comparison event may be nonmeasurable: monotonicity of the outer
measure suffices, because the two events bounding it have known measures. -/
theorem outer_comparison_transfer {J : Type*}
    (ρ : E → J → J → ℝ) (X : J → E × Ω → ℝ)
    (d : J → J → ℝ) (hd0 : ∀ s t, 0 ≤ d s t)
    (ζ : E → ℝ) (hmζ : Measurable ζ)
    (hcmp : ∀ e s t, (ρ e s t)^2 ≤ (d s t)^2+ζ e)
    {r b : ℝ} (hr : 0 < r) {q : ℝ≥0∞}
    (hbound : (ν ⊗ₘ κ) {p | ∃ s t, ρ p.1 s t ≤ r ∧ b < |X s p-X t p|} ≤ q) :
    (ν ⊗ₘ κ) {p | ∃ s t, d s t ≤ r/2 ∧ b < |X s p-X t p|} ≤
      ν {e | (r/2)^2 < ζ e}+q := by
  let A := {e | (r/2)^2 < ζ e}
  let B := {p : E × Ω | ∃ s t, ρ p.1 s t ≤ r ∧ b < |X s p-X t p|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hmζ
  have hsub : {p : E × Ω | ∃ s t, d s t ≤ r/2 ∧ b < |X s p-X t p|} ⊆
      (A ×ˢ Set.univ) ∪ B := by
    rintro p ⟨s,t,hst,hval⟩
    by_cases ha : p.1 ∈ A
    · exact Or.inl ⟨ha,Set.mem_univ _⟩
    · apply Or.inr
      refine ⟨s,t,?_,hval⟩
      have hz : ζ p.1 ≤ (r/2)^2 := le_of_not_gt ha
      have hsquare : (d s t)^2 ≤ (r/2)^2 := pow_le_pow_left₀ (hd0 s t) hst 2
      have hc := hcmp p.1 s t
      nlinarith
  have hAprod : (ν ⊗ₘ κ) (A ×ˢ Set.univ) = ν A := by
    rw [Measure.compProd_apply_prod hA MeasurableSet.univ]
    simp
  calc
    _ ≤ (ν ⊗ₘ κ) ((A ×ˢ Set.univ) ∪ B) := measure_mono hsub
    _ ≤ (ν ⊗ₘ κ) (A ×ˢ Set.univ)+(ν ⊗ₘ κ) B := measure_union_le _ _
    _ ≤ _ := by rw [hAprod]; exact add_le_add (le_refl _) hbound

/-- Transfer the conditional bound to a deterministic metric on a
high-probability event. The probability of the exceptional environment is
retained explicitly, so convergence is never included among the premises. -/
theorem comparison_metric_bound
    (F : E → T → ℝ) (h0 : ∀ e t, 0 ≤ F e t) (h1 : ∀ e t, F e t ≤ 1)
    (ρ : E → T → T → ℝ) (hmρ : ∀ s t, Measurable (fun e ↦ ρ e s t))
    (hρ0 : ∀ e s t, 0 ≤ ρ e s t) (hρsym : ∀ e s t, ρ e s t = ρ e t s)
    (hρtri : ∀ e s t u, ρ e s u ≤ ρ e s t+ρ e t u)
    (hdom : ∀ e s t, (ρ e s t)^2 ≤ |F e s-F e t|)
    (X : T → E × Ω → ℝ) (hmX : ∀ t, Measurable (X t))
    (hX : ∀ e s t, HasSubgaussianMGF (fun ω ↦ X s (e,ω)-X t (e,ω))
      (Real.toNNReal ((ρ e s t)^2)) (κ e))
    (d : T → T → ℝ) (hd0 : ∀ s t, 0 ≤ d s t)
    (ζ : E → ℝ) (hmζ : Measurable ζ)
    (hcmp : ∀ e s t, (ρ e s t)^2 ≤ (d s t)^2+ζ e)
    (K : ℕ) :
    (ν ⊗ₘ κ) {p | ∃ s t, d s t ≤ GaussianChaining.dyadicRadius K/2 ∧
      2*GaussianChaining.chainBudget K+2*GaussianChaining.dyadicBudget K <
        |X s p-X t p|} ≤
      ν {e | (GaussianChaining.dyadicRadius K/2)^2 < ζ e}+
        (GaussianChaining.chainFailure K+ENNReal.ofReal (20*(1/2:ℝ)^K)) := by
  let r := GaussianChaining.dyadicRadius K
  let b := 2*GaussianChaining.chainBudget K+2*GaussianChaining.dyadicBudget K
  let A := {e | (r/2)^2 < ζ e}
  let B := {p : E × Ω | ∃ s t, ρ p.1 s t ≤ r ∧ b < |X s p-X t p|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hmζ
  have hsub : {p : E × Ω | ∃ s t, d s t ≤ r/2 ∧ b < |X s p-X t p|} ⊆
      (A ×ˢ Set.univ) ∪ B := by
    rintro p ⟨s,t,hst,hval⟩
    by_cases ha : p.1 ∈ A
    · exact Or.inl ⟨ha,Set.mem_univ _⟩
    · apply Or.inr
      refine ⟨s,t,?_,hval⟩
      have hz : ζ p.1 ≤ (r/2)^2 := le_of_not_gt ha
      have hsquare : (d s t)^2 ≤ (r/2)^2 := pow_le_pow_left₀ (hd0 s t) hst 2
      have hr : 0 < r := GaussianChaining.dyadic_radius_pos K
      have hc := hcmp p.1 s t
      nlinarith
  have hAprod : (ν ⊗ₘ κ) (A ×ˢ Set.univ) = ν A := by
    rw [Measure.compProd_apply_prod hA MeasurableSet.univ]
    simp
  have hB := joint_gaussian_modulus (ν := ν) κ F h0 h1 ρ hmρ hρ0 hρsym hρtri hdom X hmX hX K
  calc
    _ ≤ (ν ⊗ₘ κ) ((A ×ˢ Set.univ) ∪ B) := measure_mono hsub
    _ ≤ (ν ⊗ₘ κ) (A ×ˢ Set.univ)+(ν ⊗ₘ κ) B := measure_union_le _ _
    _ ≤ _ := by rw [hAprod]; exact add_le_add (le_refl _) hB

/-- Asymptotic equicontinuity for triangular arrays with growing finite
index sets. The radius is uniform in `n`. Only the covariance error tends
to zero as an input; the process modulus conclusion is derived. -/
theorem triangular_array_equicontinuity
    {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
    (νn : ℕ → Measure E) [∀ n, IsProbabilityMeasure (νn n)]
    (κn : ℕ → Kernel E Ω) [∀ n, IsMarkovKernel (κn n)]
    (F : ∀ n, E → I n → ℝ)
    (h0 : ∀ n e t, 0 ≤ F n e t) (h1 : ∀ n e t, F n e t ≤ 1)
    (ρ : ∀ n, E → I n → I n → ℝ)
    (hmρ : ∀ n s t, Measurable (fun e ↦ ρ n e s t))
    (hρ0 : ∀ n e s t, 0 ≤ ρ n e s t)
    (hρsym : ∀ n e s t, ρ n e s t = ρ n e t s)
    (hρtri : ∀ n e s t u, ρ n e s u ≤ ρ n e s t+ρ n e t u)
    (hdom : ∀ n e s t, (ρ n e s t)^2 ≤ |F n e s-F n e t|)
    (X : ∀ n, I n → E × Ω → ℝ) (hmX : ∀ n t, Measurable (X n t))
    (hX : ∀ n e s t, HasSubgaussianMGF (fun ω ↦ X n s (e,ω)-X n t (e,ω))
      (Real.toNNReal ((ρ n e s t)^2)) (κn n e))
    (d : ∀ n, I n → I n → ℝ) (hd0 : ∀ n s t, 0 ≤ d n s t)
    (ζ : ℕ → E → ℝ) (hmζ : ∀ n, Measurable (ζ n))
    (hcmp : ∀ n e s t, (ρ n e s t)^2 ≤ (d n s t)^2+ζ n e)
    (hζ : ∀ r : ℝ, 0 < r →
      Tendsto (fun n ↦ νn n {e | r < ζ n e}) atTop (𝓝 0))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      (νn n ⊗ₘ κn n) {p | ∃ s t, d n s t ≤ δ ∧ ε < |X n s p-X n t p|} <
        ENNReal.ofReal η := by
  have hηhalf : 0 < η/2 := by positivity
  obtain ⟨K,hb,hp⟩ := GaussianChaining.exists_modulus_scale hε hηhalf
  let δ := GaussianChaining.dyadicRadius K/2
  have hδ : 0 < δ := half_pos (GaussianChaining.dyadic_radius_pos K)
  refine ⟨δ,hδ,?_⟩
  have htail := (hζ (δ^2) (sq_pos_of_pos hδ)).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hηhalf))
  filter_upwards [htail] with n hn
  have hsub : {p : E × Ω | ∃ s t, d n s t ≤ δ ∧ ε < |X n s p-X n t p|} ⊆
      {p : E × Ω | ∃ s t, d n s t ≤ δ ∧
        2*GaussianChaining.chainBudget K+2*GaussianChaining.dyadicBudget K <
          |X n s p-X n t p|} := by
    rintro p ⟨s,t,hst,hval⟩
    exact ⟨s,t,hst,hb.trans hval⟩
  have hbound := comparison_metric_bound (ν := νn n) (κn n) (F n) (h0 n) (h1 n)
    (ρ n) (hmρ n) (hρ0 n) (hρsym n) (hρtri n) (hdom n)
    (X n) (hmX n) (hX n) (d n) (hd0 n) (ζ n) (hmζ n) (hcmp n) K
  calc
    _ ≤ νn n {e | δ^2 < ζ n e}+
        (GaussianChaining.chainFailure K+ENNReal.ofReal (20*(1/2:ℝ)^K)) :=
      (measure_mono hsub).trans hbound
    _ < ENNReal.ofReal (η/2)+ENNReal.ofReal (η/2) := ENNReal.add_lt_add hn hp
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add hηhalf.le hηhalf.le]
      congr 1
      ring

end ConditionalModulus
end ResidualProcesses
