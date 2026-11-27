import ResidualProcesses.SmoothCDFRegularity
import ResidualProcesses.OrderingSubMeasurability
import ResidualProcesses.SmoothWhitening
import ResidualProcesses.LMMFiniteIndicators
import ResidualProcesses.SecondarySmooth

/-! Three unnumbered claims of the running text.

1. The smooth ordering conditions (Proposition `prop:O3-sufficient` for
   finite λ, parts (a)–(e); part (d) is the statement that (O1) alone implies
   (O3-L) for finite λ): the generic
   ordering-distribution theorems of `OrderingDomination` and
   `OrderingSubMeasurability` are instantiated with the smoothed ordering
   cdf `F_{n,lam} = SmoothWeights.mean w (u n ω)` and the canonical smooth
   semimetrics of the `O_S` process (`SmoothMatrices.canonicalMetric`) and of
   the `F` process (`SmoothWhitening.metric`). The abstract domination
   hypothesis `hρ` is discharged by the universal smooth modulus.

2. The indicator reduction (Section 2.2 of the paper, Weights): with the
   weight `σ_∞(x) = 1{x ≤ 0}` the smooth formulas are literally the indicator
   definitions.

3. The BLUP level-sum identity (Section 2.1 of the paper, the BLUP identity
   `H_{n,S} e_n = Σ_{l∈S} Z_{n,l} b̃_{n,l}`; the paper now writes `Z_n` for
   the random-effect design and `e_n` for the raw residual): with the combined
   design `G_n = [G_{n,1} ⋯ G_{n,L}]` and block-diagonal covariance, the
   fitted contribution `H_{n,S} r_n` is `∑_{l ∈ S} G_{n,l} b̃_{n,l}` with
   `b̃_{n,l} = Λ_{n,l} G_{n,l}ᵀ V_n⁻¹ r_n`. -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace SmoothInstances

open SmoothWeights OrderingDomination OrderingSubMeasurability OrderingLocalization
open GeneralProjection LMMOracle GaussianLinear

/-! ### 1. Smooth ordering conditions (`prop:O3-sufficient` for finite λ) -/

section SmoothOrdering

variable {Ω : Type*} [MeasurableSpace Ω]
variable {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]

/-- **Proposition `prop:O3-sufficient`(a) for finite λ** (the
ordering-distribution condition ⇒ (O3)) for the `O_S` process: the excess of
the smoothed ordering cdf `F_{n,lam}` in the ordering-distribution condition
of `prop:O3-sufficient`(a) vanishing in probability gives (O3) for the
canonical projected semimetric, with
`ρ_{0,lam}(s,t) = {C |F_{0,lam}(t) − F_{0,lam}(s)|^α}^{1/2}` (a totally bounded
semimetric for `0 < α ≤ 2`, built inside `GlobalDomination`). -/
theorem smooth_ordering_condition_implies_global_projected
    (P : ℕ → Measure Ω) (w : Weight) (N : ℕ → ℕ)
    (G : (n : ℕ) → Ω → Matrix (Fin (N n)) (κ n) ℝ)
    (u : (n : ℕ) → Ω → Fin (N n) → ℝ) (hu : ∀ n, Measurable (u n))
    (F0 : StieltjesFunction ℝ) (C α : ℝ) (hC : 0 < C) (hα : 0 < α) (hα2 : α ≤ 2)
    (hF0 : ∀ t, 0 ≤ F0 t ∧ F0 t ≤ 1)
    (hlim : StochasticBounds.Small P (fun n ω ↦ excess (mean w (u n ω)) F0 C α)) :
    GlobalDomination P (fun n ω ↦ SmoothMatrices.canonicalMetric w (G n ω) (u n ω)) :=
  ordering_condition_implies_global P (fun n ω ↦ stieltjes w (u n ω)) F0 C α hC hα hα2
    (fun n ω ↦ mean_bounds w (u n ω)) hF0 (fun n ↦ mean_measurable w (u n) (hu n)) hlim _
    (fun n ω ↦ SmoothMatrices.canonical_metric_domination w (G n ω) (u n ω))

/-- **Proposition `prop:O3-sufficient`(a) for finite λ** (the
ordering-distribution condition ⇒ (O3)) for the `F` process, with the
whitened smooth semimetric. -/
theorem smooth_ordering_condition_implies_global_whitened
    (P : ℕ → Measure Ω) (w : Weight) (N : ℕ → ℕ)
    (u : (n : ℕ) → Ω → Fin (N n) → ℝ) (hu : ∀ n, Measurable (u n))
    (F0 : StieltjesFunction ℝ) (C α : ℝ) (hC : 0 < C) (hα : 0 < α) (hα2 : α ≤ 2)
    (hF0 : ∀ t, 0 ≤ F0 t ∧ F0 t ≤ 1)
    (hlim : StochasticBounds.Small P (fun n ω ↦ excess (mean w (u n ω)) F0 C α)) :
    GlobalDomination P (fun n ω ↦ SmoothWhitening.metric w (u n ω)) :=
  ordering_condition_implies_global P (fun n ω ↦ stieltjes w (u n ω)) F0 C α hC hα hα2
    (fun n ω ↦ mean_bounds w (u n ω)) hF0 (fun n ↦ mean_measurable w (u n) (hu n)) hlim _
    (fun n ω ↦ SmoothWhitening.metric_domination w (u n ω))

/-- **Proposition `prop:O3-sufficient`(a), deterministic case, for finite λ**:
if `F_lam` in (O1) is deterministic then (O1) implies the
ordering-distribution condition of `prop:O3-sufficient`(a) and hence (O3)
with `F_{0,lam} = F_lam`, `C = α = 1`, for the
`O_S` process. Only the uniform convergence in probability of the smoothed
ordering cdf `F_{n,lam}` to the deterministic `F_lam` is assumed. -/
theorem smooth_deterministic_ordering_limit_projected
    (P : ℕ → Measure Ω) (w : Weight) (N : ℕ → ℕ)
    (G : (n : ℕ) → Ω → Matrix (Fin (N n)) (κ n) ℝ)
    (u : (n : ℕ) → Ω → Fin (N n) → ℝ) (hu : ∀ n, Measurable (u n))
    (Flam : StieltjesFunction ℝ) (hFlam : ∀ t, 0 ≤ Flam t ∧ Flam t ≤ 1)
    (hlim : StochasticBounds.Small P
      (fun n ω ↦ UniformCDFError.error (mean w (u n ω)) Flam)) :
    GlobalDomination P (fun n ω ↦ SmoothMatrices.canonicalMetric w (G n ω) (u n ω)) :=
  deterministic_ordering_limit P (fun n ω ↦ stieltjes w (u n ω)) Flam
    (fun n ω ↦ mean_bounds w (u n ω)) hFlam (fun n ↦ mean_measurable w (u n) (hu n)) hlim _
    (fun n ω ↦ SmoothMatrices.canonical_metric_domination w (G n ω) (u n ω))

/-- **Proposition `prop:O3-sufficient`(a), deterministic case, for finite λ**:
deterministic `F_lam` in (O1) gives (O3) for the `F` process. -/
theorem smooth_deterministic_ordering_limit_whitened
    (P : ℕ → Measure Ω) (w : Weight) (N : ℕ → ℕ)
    (u : (n : ℕ) → Ω → Fin (N n) → ℝ) (hu : ∀ n, Measurable (u n))
    (Flam : StieltjesFunction ℝ) (hFlam : ∀ t, 0 ≤ Flam t ∧ Flam t ≤ 1)
    (hlim : StochasticBounds.Small P
      (fun n ω ↦ UniformCDFError.error (mean w (u n ω)) Flam)) :
    GlobalDomination P (fun n ω ↦ SmoothWhitening.metric w (u n ω)) :=
  deterministic_ordering_limit P (fun n ω ↦ stieltjes w (u n ω)) Flam
    (fun n ω ↦ mean_bounds w (u n ω)) hFlam (fun n ↦ mean_measurable w (u n) (hu n)) hlim _
    (fun n ω ↦ SmoothWhitening.metric_domination w (u n ω))

/-- **Proposition `prop:O3-sufficient`(a) for finite λ** for the `O_S`
process: the smoothed ordering cdf converges uniformly in probability to a
random limit `G` dominated by a fixed envelope; the excess in the
ordering-distribution condition of `prop:O3-sufficient`(a) is measurable for
the ordering/design σ-algebra `𝓕 n` and (O3) holds. -/
theorem smooth_dominated_random_limit_projected
    (P : ℕ → Measure Ω) (𝓕 : ℕ → MeasurableSpace Ω) (w : Weight) (N : ℕ → ℕ)
    (G : (n : ℕ) → Ω → Matrix (Fin (N n)) (κ n) ℝ)
    (u : (n : ℕ) → Ω → Fin (N n) → ℝ) (hu𝓕 : ∀ n, Measurable[𝓕 n] (u n))
    (Glim : Ω → StieltjesFunction ℝ) (F0 : StieltjesFunction ℝ)
    (C α : ℝ) (hC : 0 < C) (hα : 0 < α) (hα2 : α ≤ 2)
    (hG : ∀ ω t, 0 ≤ Glim ω t ∧ Glim ω t ≤ 1) (hF0 : ∀ t, 0 ≤ F0 t ∧ F0 t ≤ 1)
    (hlim : StochasticBounds.Small P
      (fun n ω ↦ UniformCDFError.error (mean w (u n ω)) (Glim ω)))
    (hdom : ∀ n, ∀ᵐ ω ∂P n, ∀ s t, s ≤ t → Glim ω t-Glim ω s ≤ C*|F0 t-F0 s|^α) :
    StochasticBounds.Small P (fun n ω ↦ excess (mean w (u n ω)) F0 C α) ∧
    (∀ n, Measurable[𝓕 n] (fun ω ↦ excess (mean w (u n ω)) F0 C α)) ∧
    GlobalDominationSub P 𝓕 (fun n ω ↦ SmoothMatrices.canonicalMetric w (G n ω) (u n ω)) :=
  dominated_random_limit_sub P 𝓕 (fun n ω ↦ stieltjes w (u n ω)) Glim F0 C α hC hα hα2
    (fun n ω ↦ mean_bounds w (u n ω)) hG hF0
    (fun n t ↦ by let _ := 𝓕 n; exact mean_measurable w (u n) (hu𝓕 n) t) hlim hdom _
    (fun n ω ↦ SmoothMatrices.canonical_metric_domination w (G n ω) (u n ω))

/-- **Proposition `prop:O3-sufficient`(a) for finite λ** for the `F`
process. -/
theorem smooth_dominated_random_limit_whitened
    (P : ℕ → Measure Ω) (𝓕 : ℕ → MeasurableSpace Ω) (w : Weight) (N : ℕ → ℕ)
    (u : (n : ℕ) → Ω → Fin (N n) → ℝ) (hu𝓕 : ∀ n, Measurable[𝓕 n] (u n))
    (Glim : Ω → StieltjesFunction ℝ) (F0 : StieltjesFunction ℝ)
    (C α : ℝ) (hC : 0 < C) (hα : 0 < α) (hα2 : α ≤ 2)
    (hG : ∀ ω t, 0 ≤ Glim ω t ∧ Glim ω t ≤ 1) (hF0 : ∀ t, 0 ≤ F0 t ∧ F0 t ≤ 1)
    (hlim : StochasticBounds.Small P
      (fun n ω ↦ UniformCDFError.error (mean w (u n ω)) (Glim ω)))
    (hdom : ∀ n, ∀ᵐ ω ∂P n, ∀ s t, s ≤ t → Glim ω t-Glim ω s ≤ C*|F0 t-F0 s|^α) :
    StochasticBounds.Small P (fun n ω ↦ excess (mean w (u n ω)) F0 C α) ∧
    (∀ n, Measurable[𝓕 n] (fun ω ↦ excess (mean w (u n ω)) F0 C α)) ∧
    GlobalDominationSub P 𝓕 (fun n ω ↦ SmoothWhitening.metric w (u n ω)) :=
  dominated_random_limit_sub P 𝓕 (fun n ω ↦ stieltjes w (u n ω)) Glim F0 C α hC hα hα2
    (fun n ω ↦ mean_bounds w (u n ω)) hG hF0
    (fun n t ↦ by let _ := 𝓕 n; exact mean_measurable w (u n) (hu𝓕 n) t) hlim hdom _
    (fun n ω ↦ SmoothWhitening.metric_domination w (u n ω))

/-- **Proposition `prop:O3-sufficient`(b) for finite λ** for the `O_S`
process: a compact environment parameter with an envelope on each compact
set gives (O3-L) for the canonical projected smooth semimetric. -/
theorem smooth_compact_environment_localization_projected
    {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (P : ℕ → Measure Ω) (𝓕 : ℕ → MeasurableSpace Ω) (θ : ℕ → Ω → Θ)
    (hmθ : ∀ n, Measurable[𝓕 n] (θ n))
    (hcontain : ∀ γ : ℝ, 0 < γ → ∃ C : Set Θ, IsCompact C ∧
      limsup (fun n ↦ P n {ω | θ n ω ∉ C}) atTop ≤ ENNReal.ofReal γ)
    (w : Weight) (N : ℕ → ℕ)
    (G : (n : ℕ) → Ω → Matrix (Fin (N n)) (κ n) ℝ)
    (u : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (Glim : Θ → StieltjesFunction ℝ)
    (hG : ∀ e t, 0 ≤ Glim e t ∧ Glim e t ≤ 1)
    (hmΔ : ∀ n, Measurable[𝓕 n]
      (fun ω ↦ UniformCDFError.error (mean w (u n ω)) (Glim (θ n ω))))
    (hΔ : StochasticBounds.Small P
      (fun n ω ↦ UniformCDFError.error (mean w (u n ω)) (Glim (θ n ω))))
    (henv : ∀ C : Set Θ, IsCompact C →
      ∃ (F0 : StieltjesFunction ℝ) (c α : ℝ), 0 < c ∧ 0 < α ∧ α ≤ 2 ∧
        (∀ t, 0 ≤ F0 t ∧ F0 t ≤ 1) ∧
        ∀ e ∈ C, ∀ s t, s ≤ t → Glim e t-Glim e s ≤ c*|F0 t-F0 s|^α) :
    LocalizedDominationSub P 𝓕
      (fun n ω ↦ SmoothMatrices.canonicalMetric w (G n ω) (u n ω)) :=
  compact_environment_localization_sub P 𝓕 θ hmθ hcontain
    (fun n ω ↦ stieltjes w (u n ω)) Glim (fun n ω ↦ mean_bounds w (u n ω)) hG hmΔ hΔ henv _
    (fun n ω ↦ SmoothMatrices.canonical_metric_domination w (G n ω) (u n ω))

/-- **Proposition `prop:O3-sufficient`(b) for finite λ** for the `F`
process. -/
theorem smooth_compact_environment_localization_whitened
    {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (P : ℕ → Measure Ω) (𝓕 : ℕ → MeasurableSpace Ω) (θ : ℕ → Ω → Θ)
    (hmθ : ∀ n, Measurable[𝓕 n] (θ n))
    (hcontain : ∀ γ : ℝ, 0 < γ → ∃ C : Set Θ, IsCompact C ∧
      limsup (fun n ↦ P n {ω | θ n ω ∉ C}) atTop ≤ ENNReal.ofReal γ)
    (w : Weight) (N : ℕ → ℕ)
    (u : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (Glim : Θ → StieltjesFunction ℝ)
    (hG : ∀ e t, 0 ≤ Glim e t ∧ Glim e t ≤ 1)
    (hmΔ : ∀ n, Measurable[𝓕 n]
      (fun ω ↦ UniformCDFError.error (mean w (u n ω)) (Glim (θ n ω))))
    (hΔ : StochasticBounds.Small P
      (fun n ω ↦ UniformCDFError.error (mean w (u n ω)) (Glim (θ n ω))))
    (henv : ∀ C : Set Θ, IsCompact C →
      ∃ (F0 : StieltjesFunction ℝ) (c α : ℝ), 0 < c ∧ 0 < α ∧ α ≤ 2 ∧
        (∀ t, 0 ≤ F0 t ∧ F0 t ≤ 1) ∧
        ∀ e ∈ C, ∀ s t, s ≤ t → Glim e t-Glim e s ≤ c*|F0 t-F0 s|^α) :
    LocalizedDominationSub P 𝓕 (fun n ω ↦ SmoothWhitening.metric w (u n ω)) :=
  compact_environment_localization_sub P 𝓕 θ hmθ hcontain
    (fun n ω ↦ stieltjes w (u n ω)) Glim (fun n ω ↦ mean_bounds w (u n ω)) hG hmΔ hΔ henv _
    (fun n ω ↦ SmoothWhitening.metric_domination w (u n ω))

/-- **Proposition `prop:O3-sufficient`(c) for finite λ** for the `O_S`
process. The
almost-sure continuity of the random limit is not assumed: every smoothed
ordering cdf is continuous, so its uniform limit in probability is almost
surely continuous (`SmoothCDFRegularity.uniform_limit_continuous_ae`). -/
theorem smooth_continuous_random_limit_localization_projected
    (P : Measure Ω) [IsProbabilityMeasure P] (w : Weight) (N : ℕ → ℕ)
    (G : (n : ℕ) → Ω → Matrix (Fin (N n)) (κ n) ℝ)
    (u : (n : ℕ) → Ω → Fin (N n) → ℝ) (hu : ∀ n, Measurable (u n))
    (𝓕 : ℕ → MeasurableSpace Ω) (hu𝓕 : ∀ n, Measurable[𝓕 n] (u n))
    (Glim : Ω → StieltjesFunction ℝ)
    (hG : ∀ ω t, 0 ≤ Glim ω t ∧ Glim ω t ≤ 1)
    (hmG : ∀ t, Measurable (fun ω ↦ Glim ω t))
    (hbot : ∀ ω, Tendsto (fun t ↦ Glim ω t) atBot (𝓝 0))
    (htop : ∀ ω, Tendsto (fun t ↦ Glim ω t) atTop (𝓝 1))
    (hΔ : StochasticBounds.Small (fun _ ↦ P)
      (fun n ω ↦ UniformCDFError.error (mean w (u n ω)) (Glim ω))) :
    LocalizedDominationSub (fun _ ↦ P) 𝓕
      (fun n ω ↦ SmoothMatrices.canonicalMetric w (G n ω) (u n ω)) :=
  continuous_random_limit_localization_sub P (fun n ω ↦ stieltjes w (u n ω)) Glim
    (fun n ω ↦ mean_bounds w (u n ω)) hG (fun n ↦ mean_measurable w (u n) (hu n)) 𝓕
    (fun n t ↦ by let _ := 𝓕 n; exact mean_measurable w (u n) (hu𝓕 n) t) hmG
    (SmoothCDFRegularity.uniform_limit_continuous_ae P (fun n ω ↦ mean w (u n ω))
      (fun ω t ↦ Glim ω t) (fun n ω ↦ mean_bounds w (u n ω)) hG
      (fun n ω ↦ mean_continuous w (u n ω)) hΔ)
    hbot htop hΔ _
    (fun n ω ↦ SmoothMatrices.canonical_metric_domination w (G n ω) (u n ω))

/-- **Proposition `prop:O3-sufficient`(c) for finite λ** for the `F`
process. -/
theorem smooth_continuous_random_limit_localization_whitened
    (P : Measure Ω) [IsProbabilityMeasure P] (w : Weight) (N : ℕ → ℕ)
    (u : (n : ℕ) → Ω → Fin (N n) → ℝ) (hu : ∀ n, Measurable (u n))
    (𝓕 : ℕ → MeasurableSpace Ω) (hu𝓕 : ∀ n, Measurable[𝓕 n] (u n))
    (Glim : Ω → StieltjesFunction ℝ)
    (hG : ∀ ω t, 0 ≤ Glim ω t ∧ Glim ω t ≤ 1)
    (hmG : ∀ t, Measurable (fun ω ↦ Glim ω t))
    (hbot : ∀ ω, Tendsto (fun t ↦ Glim ω t) atBot (𝓝 0))
    (htop : ∀ ω, Tendsto (fun t ↦ Glim ω t) atTop (𝓝 1))
    (hΔ : StochasticBounds.Small (fun _ ↦ P)
      (fun n ω ↦ UniformCDFError.error (mean w (u n ω)) (Glim ω))) :
    LocalizedDominationSub (fun _ ↦ P) 𝓕 (fun n ω ↦ SmoothWhitening.metric w (u n ω)) :=
  continuous_random_limit_localization_sub P (fun n ω ↦ stieltjes w (u n ω)) Glim
    (fun n ω ↦ mean_bounds w (u n ω)) hG (fun n ↦ mean_measurable w (u n) (hu n)) 𝓕
    (fun n t ↦ by let _ := 𝓕 n; exact mean_measurable w (u n) (hu𝓕 n) t) hmG
    (SmoothCDFRegularity.uniform_limit_continuous_ae P (fun n ω ↦ mean w (u n ω))
      (fun ω t ↦ Glim ω t) (fun n ω ↦ mean_bounds w (u n ω)) hG
      (fun n ω ↦ mean_continuous w (u n ω)) hΔ)
    hbot htop hΔ _
    (fun n ω ↦ SmoothWhitening.metric_domination w (u n ω))

/-- The smooth projected covariance kernel
`K_{n,lam}(s,t) = n⁻¹ s_{lam,s}(u)ᵀ Q_n s_{lam,t}(u)` of the `O_S` process. -/
noncomputable def projectedKernel {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (w : Weight) (G : Matrix (Fin n) κ ℝ) (u : Fin n → ℝ) (s t : ℝ) : ℝ :=
  ((fun i ↦ w (u i-s)) ⬝ᵥ (residualMatrix G *ᵥ (fun i ↦ w (u i-t))))/(n:ℝ)

/-- The smooth whitened covariance kernel
`K_{n,lam}(s,t) = n⁻¹ s_{lam,s}(u)ᵀ s_{lam,t}(u)` of the `F` process. -/
noncomputable def whitenedKernel {n : ℕ} (w : Weight) (u : Fin n → ℝ) (s t : ℝ) : ℝ :=
  ((fun i ↦ w (u i-s)) ⬝ᵥ (fun i ↦ w (u i-t)))/(n:ℝ)

/-- The canonical projected smooth semimetric is the kernel semimetric
`ρ_K²(s,t) = K(s,s) + K(t,t) − 2K(s,t)` (`prop:O3-sufficient`(e)). -/
theorem projected_metric_kernel {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (w : Weight) (G : Matrix (Fin n) κ ℝ) (u : Fin n → ℝ) (s t : ℝ) :
    (SmoothMatrices.canonicalMetric w G u s t)^2 =
      projectedKernel w G u s s+projectedKernel w G u t t-2*projectedKernel w G u s t := by
  rw [SmoothMatrices.canonical_metric_matrix]
  unfold projectedKernel
  rw [SecondarySmooth.vector_gram_semimetric _ (residual_matrix_symmetric G)]
  rfl

/-- The whitened smooth semimetric is the kernel semimetric of the
whitened kernel (`prop:O3-sufficient`(e)). -/
theorem whitened_metric_kernel {n : ℕ} (w : Weight) (u : Fin n → ℝ) (s t : ℝ) :
    (SmoothWhitening.metric w u s t)^2 =
      whitenedKernel w u s s+whitenedKernel w u t t-2*whitenedKernel w u s t := by
  have hm : (SmoothWhitening.metric w u s t)^2 =
      ((fun i ↦ w (u i-s)-w (u i-t)) ⬝ᵥ
        ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ (fun i ↦ w (u i-s)-w (u i-t))))/(n:ℝ) := by
    unfold SmoothWhitening.metric coefficient
    rw [dist_eq_norm,← smul_sub,← map_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n),ContinuousLinearMap.id_apply,Matrix.one_mulVec,
      div_eq_mul_inv,mul_comm]
    have hdiff : vector w u s-vector w u t =
        WithLp.toLp 2 (fun i ↦ w (u i-s)-w (u i-t)) := rfl
    rw [hdiff,EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct,sq]
  rw [hm]
  unfold whitenedKernel
  have hg := SecondarySmooth.vector_gram_semimetric (1 : Matrix (Fin n) (Fin n) ℝ)
    Matrix.transpose_one (fun i ↦ w (u i-s)) (fun i ↦ w (u i-t))
  simp only [Matrix.one_mulVec] at hg
  rw [Matrix.one_mulVec,hg]
  rfl

/-- **Proposition `prop:O3-sufficient`(e) for finite λ** for the `O_S`
process: a uniform error `δ n` between the smooth projected kernel and a
limit kernel `L` dominated by a deterministic totally bounded semimetric
gives (O3) with `ζ n = 4 δ n`. -/
theorem smooth_uniform_kernel_ae_domination_projected
    (P : ℕ → Measure Ω) (𝓕 : ℕ → MeasurableSpace Ω) (d : PseudoMetricSpace ℝ)
    (htot : @TotallyBounded ℝ d.toUniformSpace Set.univ)
    (w : Weight) (N : ℕ → ℕ)
    (G : (n : ℕ) → Ω → Matrix (Fin (N n)) (κ n) ℝ)
    (u : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (L : Ω → ℝ → ℝ → ℝ)
    (δ : ℕ → Ω → ℝ) (hδ0 : ∀ n ω, 0 ≤ δ n ω) (hmδ : ∀ n, Measurable[𝓕 n] (δ n))
    (hδ : StochasticBounds.Small P δ)
    (herr : ∀ n, ∀ᵐ ω ∂P n, ∀ s t,
      |projectedKernel w (G n ω) (u n ω) s t-L ω s t| ≤ δ n ω)
    (hlimit : ∀ n, ∀ᵐ ω ∂P n, ∀ s t,
      L ω s s+L ω t t-2*L ω s t ≤ (@dist ℝ d.toDist s t)^2) :
    @TotallyBounded ℝ d.toUniformSpace Set.univ ∧
      (∀ n ω, 0 ≤ 4*δ n ω) ∧ (∀ n, Measurable[𝓕 n] (fun ω ↦ 4*δ n ω)) ∧
      StochasticBounds.Small P (fun n ω ↦ 4*δ n ω) ∧
      ∀ n, ∀ᵐ ω ∂P n, ∀ s t,
        (SmoothMatrices.canonicalMetric w (G n ω) (u n ω) s t)^2 ≤
          (@dist ℝ d.toDist s t)^2+4*δ n ω :=
  uniform_kernel_ae_domination_sub P 𝓕 d htot
    (fun n ω ↦ projectedKernel w (G n ω) (u n ω)) L δ hδ0 hmδ hδ herr hlimit _
    (fun n ω s t ↦ projected_metric_kernel w (G n ω) (u n ω) s t)

/-- **Proposition `prop:O3-sufficient`(e) for finite λ** for the `F`
process. -/
theorem smooth_uniform_kernel_ae_domination_whitened
    (P : ℕ → Measure Ω) (𝓕 : ℕ → MeasurableSpace Ω) (d : PseudoMetricSpace ℝ)
    (htot : @TotallyBounded ℝ d.toUniformSpace Set.univ)
    (w : Weight) (N : ℕ → ℕ)
    (u : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (L : Ω → ℝ → ℝ → ℝ)
    (δ : ℕ → Ω → ℝ) (hδ0 : ∀ n ω, 0 ≤ δ n ω) (hmδ : ∀ n, Measurable[𝓕 n] (δ n))
    (hδ : StochasticBounds.Small P δ)
    (herr : ∀ n, ∀ᵐ ω ∂P n, ∀ s t, |whitenedKernel w (u n ω) s t-L ω s t| ≤ δ n ω)
    (hlimit : ∀ n, ∀ᵐ ω ∂P n, ∀ s t,
      L ω s s+L ω t t-2*L ω s t ≤ (@dist ℝ d.toDist s t)^2) :
    @TotallyBounded ℝ d.toUniformSpace Set.univ ∧
      (∀ n ω, 0 ≤ 4*δ n ω) ∧ (∀ n, Measurable[𝓕 n] (fun ω ↦ 4*δ n ω)) ∧
      StochasticBounds.Small P (fun n ω ↦ 4*δ n ω) ∧
      ∀ n, ∀ᵐ ω ∂P n, ∀ s t,
        (SmoothWhitening.metric w (u n ω) s t)^2 ≤ (@dist ℝ d.toDist s t)^2+4*δ n ω :=
  uniform_kernel_ae_domination_sub P 𝓕 d htot
    (fun n ω ↦ whitenedKernel w (u n ω)) L δ hδ0 hmδ hδ herr hlimit _
    (fun n ω s t ↦ whitened_metric_kernel w (u n ω) s t)

end SmoothOrdering

/-! ### 2. The indicator weight reduction (Section 2.2 of the paper, Weights) -/

section IndicatorReduction

variable {n : ℕ}

/-- The indicator weight `σ_∞(x) = 1{x ≤ 0}` (Section 2.2 of the paper,
Weights). -/
noncomputable def indicatorWeight (x : ℝ) : ℝ := if x ≤ 0 then 1 else 0

/-- The raw weight matrix `n^{-1/2} σ(u_i − t_j)` for an arbitrary scalar
weight `σ`. -/
noncomputable def rawWeights {I : Type*} (σ : ℝ → ℝ) (u : Fin n → ℝ) (t : I → ℝ) :
    Matrix I (Fin n) ℝ := fun j i ↦ (Real.sqrt (n:ℝ))⁻¹*σ (u i-t j)

/-- The raw ordering cdf `n⁻¹ ∑ σ(u_i − t)`. -/
noncomputable def rawMean (σ : ℝ → ℝ) (u : Fin n → ℝ) (t : ℝ) : ℝ :=
  (∑ i, σ (u i-t))/(n:ℝ)

/-- The raw weight vector `s_t(u) = (σ(u_1 − t), …, σ(u_n − t))`. -/
noncomputable def rawVector (σ : ℝ → ℝ) (u : Fin n → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ σ (u i-t))

/-- The raw normalized projected coefficient vector `n^{-1/2} Q s_t(u)`. -/
noncomputable def rawCoefficient (σ : ℝ → ℝ) (u : Fin n → ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) := (Real.sqrt (n:ℝ))⁻¹ • Q (rawVector σ u t)

/-- The raw process `n^{-1/2} s_t(u)ᵀ z`. -/
noncomputable def rawProcess (σ : ℝ → ℝ) (u z : Fin n → ℝ) (t : ℝ) : ℝ :=
  (Real.sqrt (n:ℝ))⁻¹ * ∑ i, σ (u i-t)*z i

/-- The raw canonical projected semimetric. -/
noncomputable def rawMetric {κ : Type*} [Fintype κ] [DecidableEq κ]
    (σ : ℝ → ℝ) (G : Matrix (Fin n) κ ℝ) (u : Fin n → ℝ) (s t : ℝ) : ℝ :=
  dist (rawCoefficient σ u (residualProjection G) s) (rawCoefficient σ u (residualProjection G) t)

/-- The raw canonical whitened semimetric. -/
noncomputable def rawWhitenedMetric (σ : ℝ → ℝ) (u : Fin n → ℝ) (s t : ℝ) : ℝ :=
  dist (rawCoefficient σ u (ContinuousLinearMap.id ℝ _) s)
    (rawCoefficient σ u (ContinuousLinearMap.id ℝ _) t)

/-- The raw fitted secondary kernel `n⁻¹ s_s(u)ᵀ B V Bᵀ s_t(u)`. -/
noncomputable def rawSecondaryKernel (σ : ℝ → ℝ) (B V : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) (s t : ℝ) : ℝ :=
  ((fun i ↦ σ (u i-s)) ⬝ᵥ ((B*V*B.transpose) *ᵥ (fun i ↦ σ (u i-t))))/(n:ℝ)

/-- `σ_∞(x − t) = 1{x ≤ t}`. -/
theorem indicator_weight_threshold (x t : ℝ) : indicatorWeight (x-t) = threshold x t := by
  unfold indicatorWeight threshold
  simp only [sub_nonpos]

/-- The weight vector `s_{∞,t}(u)` is the indicator vector `a_t(u)` (now
`σ_∞(v, t)` in the paper; Section 2.2 of the paper, Weights). -/
theorem indicator_weight_fun (u : Fin n → ℝ) (t : ℝ) :
    (fun i ↦ indicatorWeight (u i-t)) = fun i ↦ threshold (u i) t := by
  funext i
  exact indicator_weight_threshold (u i) t

/-! Every smooth `Weight` enters the smooth definitions through the raw
formulas: the following identities are all definitional. -/

theorem raw_weights_weight {I : Type*} (w : Weight) (u : Fin n → ℝ) (t : I → ℝ) :
    rawWeights w u t = SmoothMatrices.weights w u t := rfl

theorem raw_mean_weight (w : Weight) (u : Fin n → ℝ) (t : ℝ) :
    rawMean w u t = mean w u t := rfl

theorem raw_vector_weight (w : Weight) (u : Fin n → ℝ) (t : ℝ) :
    rawVector w u t = vector w u t := rfl

theorem raw_coefficient_weight (w : Weight) (u : Fin n → ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    rawCoefficient w u Q t = coefficient w u Q t := rfl

theorem raw_process_weight (w : Weight) (u z : Fin n → ℝ) (t : ℝ) :
    rawProcess w u z t = process w u z t := rfl

theorem raw_metric_weight {κ : Type*} [Fintype κ] [DecidableEq κ]
    (w : Weight) (G : Matrix (Fin n) κ ℝ) (u : Fin n → ℝ) (s t : ℝ) :
    rawMetric w G u s t = SmoothMatrices.canonicalMetric w G u s t := rfl

theorem raw_whitened_metric_weight (w : Weight) (u : Fin n → ℝ) (s t : ℝ) :
    rawWhitenedMetric w u s t = SmoothWhitening.metric w u s t := rfl

theorem raw_secondary_kernel_weight (w : Weight) (B V : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) (s t : ℝ) :
    rawSecondaryKernel w B V u s t = SecondarySmooth.smoothSecondaryKernel w B V u s t := rfl

/-! Substituting the indicator `σ_∞` in the same formulas gives the
indicator definitions exactly (Section 2.2 of the paper, Weights: with
`σ_∞(x) = 1{x ≤ 0}` the definitions reduce to the indicator processes). -/

/-- The smooth weight matrix with `σ_∞` is the indicator weight matrix. -/
theorem raw_weights_indicator {I : Type*} (u : Fin n → ℝ) (t : I → ℝ) :
    rawWeights indicatorWeight u t = LMMFiniteIndicators.indicatorWeights u t := by
  ext j i
  simp only [rawWeights,LMMFiniteIndicators.indicatorWeights,indicator_weight_threshold]

/-- The smooth ordering cdf with `σ_∞` is the empirical indicator cdf. -/
theorem raw_mean_indicator (u : Fin n → ℝ) (t : ℝ) :
    rawMean indicatorWeight u t = indicatorCdf u t := by
  simp only [rawMean,indicatorCdf,indicator_weight_threshold]

/-- The smooth weight vector with `σ_∞` is the indicator vector. -/
theorem raw_vector_indicator (u : Fin n → ℝ) (t : ℝ) :
    rawVector indicatorWeight u t = indicatorVector u t := by
  simp only [rawVector,indicatorVector,indicator_weight_threshold]

/-- The smooth coefficient vector with `σ_∞` is the projected indicator
coefficient. -/
theorem raw_coefficient_indicator (u : Fin n → ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    rawCoefficient indicatorWeight u Q t = projectedCoefficient u Q t := by
  simp only [rawCoefficient,projectedCoefficient,raw_vector_indicator]

/-- The smooth process with `σ_∞` is the indicator process
`n^{-1/2} a_t(u)ᵀ z` (paper eq. `eq:oracle-process`). -/
theorem raw_process_indicator (u z : Fin n → ℝ) (t : ℝ) :
    rawProcess indicatorWeight u z t = LMMIndicatorOracle.indicatorProcess u z t := by
  simp only [rawProcess,LMMIndicatorOracle.indicatorProcess,indicator_weight_threshold]

/-- The smooth canonical projected semimetric with `σ_∞` is the indicator
canonical semimetric. -/
theorem raw_metric_indicator {κ : Type*} [Fintype κ] [DecidableEq κ]
    (G : Matrix (Fin n) κ ℝ) (u : Fin n → ℝ) (s t : ℝ) :
    rawMetric indicatorWeight G u s t = LMMIndicatorOracle.canonicalMetric G u s t := by
  simp only [rawMetric,LMMIndicatorOracle.canonicalMetric,raw_coefficient_indicator]

/-- The smooth fitted secondary kernel with `σ_∞` is the indicator
secondary kernel. -/
theorem raw_secondary_kernel_indicator (B V : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) (s t : ℝ) :
    rawSecondaryKernel indicatorWeight B V u s t =
      SecondaryProcesses.secondaryKernel B V u s t := by
  simp only [rawSecondaryKernel,SecondaryProcesses.secondaryKernel,indicator_weight_threshold]

/-- The reduction as an equality of functions: the map `w ↦ (u, z, t) ↦
n^{-1/2} ∑ w(u_i − t) z_i` evaluated at `σ_∞` is the indicator process, and
at any smooth weight `w` it is the smooth process. -/
theorem process_reduction :
    (fun (σ : ℝ → ℝ) (u z : Fin n → ℝ) (t : ℝ) ↦ (Real.sqrt (n:ℝ))⁻¹ * ∑ i, σ (u i-t)*z i)
      indicatorWeight = LMMIndicatorOracle.indicatorProcess (n := n) ∧
    ∀ w : Weight,
      (fun (σ : ℝ → ℝ) (u z : Fin n → ℝ) (t : ℝ) ↦ (Real.sqrt (n:ℝ))⁻¹ * ∑ i, σ (u i-t)*z i)
        w = process (n := n) w := by
  refine ⟨?_,fun w ↦ rfl⟩
  funext u z t
  exact raw_process_indicator u z t

end IndicatorReduction

/-! ### 3. The BLUP level-sum identity (Section 2.1 of the paper) -/

section LevelSum

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L]
variable {κ : L → Type*} [∀ l, Fintype (κ l)]

/-- The combined random-effect design `G_n = [G_{n,1} ⋯ G_{n,L}]`, indexed by
the sigma type of level-wise columns. -/
def stackedDesign (Gl : (l : L) → Matrix ι (κ l) ℝ) : Matrix ι (Σ l, κ l) ℝ :=
  Matrix.of fun i p ↦ Gl p.1 i p.2

/-- The block-diagonal random-effect covariance `Λ_n = diag(Λ_{n,1}, …, Λ_{n,L})`. -/
def levelCovariance (Λl : (l : L) → Matrix (κ l) (κ l) ℝ) :
    Matrix (Σ l, κ l) (Σ l, κ l) ℝ := Matrix.blockDiagonal' Λl

/-- The covariance with the blocks of the levels outside `S` set to zero. -/
def selectedCovariance (Λl : (l : L) → Matrix (κ l) (κ l) ℝ) (S : Finset L) :
    Matrix (Σ l, κ l) (Σ l, κ l) ℝ :=
  Matrix.blockDiagonal' (fun l ↦ if l ∈ S then Λl l else 0)

omit [Fintype ι] [DecidableEq ι] [Fintype L] [DecidableEq L] [∀ l, Fintype (κ l)] in
theorem stacked_design_apply (Gl : (l : L) → Matrix ι (κ l) ℝ) (i : ι) (l : L) (k : κ l) :
    stackedDesign Gl i ⟨l,k⟩ = Gl l i k := rfl

omit [DecidableEq ι] [Fintype L] [DecidableEq L] [∀ l, Fintype (κ l)] in
/-- `G_nᵀ y` has level-`l` block `G_{n,l}ᵀ y`. -/
theorem stacked_transpose_mulVec (Gl : (l : L) → Matrix ι (κ l) ℝ) (y : ι → ℝ)
    (l : L) (k : κ l) :
    ((stackedDesign Gl).transpose *ᵥ y) ⟨l,k⟩ = ((Gl l).transpose *ᵥ y) k := by
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,stackedDesign,Matrix.of_apply]

omit [Fintype ι] [DecidableEq ι] [DecidableEq L] in
/-- `G_n z = ∑_l G_{n,l} z_l` for a level-blocked vector `z`. -/
theorem stacked_mulVec (Gl : (l : L) → Matrix ι (κ l) ℝ) (z : (Σ l, κ l) → ℝ) :
    stackedDesign Gl *ᵥ z = ∑ l, Gl l *ᵥ (fun k ↦ z ⟨l,k⟩) := by
  funext i
  simp only [Matrix.mulVec,dotProduct,stackedDesign,Matrix.of_apply,Finset.sum_apply]
  rw [Fintype.sum_sigma]

/-- A block-diagonal matrix acts levelwise. -/
theorem block_diagonal_mulVec (M : (l : L) → Matrix (κ l) (κ l) ℝ) (x : (Σ l, κ l) → ℝ)
    (l : L) (k : κ l) :
    (Matrix.blockDiagonal' M *ᵥ x) ⟨l,k⟩ = (M l *ᵥ (fun k' ↦ x ⟨l,k'⟩)) k := by
  simp only [Matrix.mulVec,dotProduct]
  rw [Fintype.sum_sigma,Finset.sum_eq_single l]
  · simp only [Matrix.blockDiagonal'_apply_eq]
  · intro l' _ hl'
    apply Finset.sum_eq_zero
    intro k' _
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hl'),zero_mul]
  · intro h
    exact absurd (Finset.mem_univ l) h

/-- **Section 2.1 of the paper, the BLUP identity
`H_{n,S} e_n = Σ_{l∈S} Z_{n,l} b̃_{n,l}`** (in the paper's current notation
`Z_n`, `e_n` for the design `G_n` and residual `r_n` below). With
`b̃_{n,l} = Λ_{n,l} G_{n,l}ᵀ V_n⁻¹ r_n`, the
fitted contribution of the levels in `S` is
`H_{n,S} r_n = ∑_{l ∈ S} G_{n,l} b̃_{n,l}`, where
`H_{n,S} = G_n Λ_{n,S} G_nᵀ V_n⁻¹` is `LMMOracle.predictor` for the combined
design and `V_n = I + G_n Λ_n G_nᵀ`. -/
theorem predictor_level_sum (Gl : (l : L) → Matrix ι (κ l) ℝ)
    (Λl : (l : L) → Matrix (κ l) (κ l) ℝ) (S : Finset L) (r : ι → ℝ) :
    predictor (stackedDesign Gl) (levelCovariance Λl) (selectedCovariance Λl S) *ᵥ r =
      ∑ l ∈ S, Gl l *ᵥ (Λl l *ᵥ ((Gl l).transpose *ᵥ
        ((relativeCovariance (stackedDesign Gl) (levelCovariance Λl))⁻¹ *ᵥ r))) := by
  set y := (relativeCovariance (stackedDesign Gl) (levelCovariance Λl))⁻¹ *ᵥ r with hy
  have h1 : predictor (stackedDesign Gl) (levelCovariance Λl) (selectedCovariance Λl S) *ᵥ r =
      stackedDesign Gl *ᵥ (selectedCovariance Λl S *ᵥ ((stackedDesign Gl).transpose *ᵥ y)) := by
    simp only [predictor,contribution,Matrix.mulVec_mulVec,Matrix.mul_assoc,hy]
  have h2 : ∀ l, (fun k ↦ (selectedCovariance Λl S *ᵥ ((stackedDesign Gl).transpose *ᵥ y)) ⟨l,k⟩) =
      if l ∈ S then Λl l *ᵥ ((Gl l).transpose *ᵥ y) else 0 := by
    intro l
    funext k
    rw [selectedCovariance,block_diagonal_mulVec]
    have hb : (fun k' ↦ ((stackedDesign Gl).transpose *ᵥ y) ⟨l,k'⟩) = (Gl l).transpose *ᵥ y := by
      funext k'
      exact stacked_transpose_mulVec Gl y l k'
    rw [hb]
    split_ifs
    · rfl
    · simp only [Matrix.zero_mulVec,Pi.zero_apply]
  rw [h1,stacked_mulVec]
  rw [Finset.sum_congr rfl (fun l _ ↦ by
    rw [h2 l,apply_ite (fun v ↦ Gl l *ᵥ v),Matrix.mulVec_zero])]
  rw [Finset.sum_ite_mem,Finset.univ_inter]

/-- The contribution of the block-diagonal covariance is the level sum
`G_n Λ_n G_nᵀ = ∑_l G_{n,l} Λ_{n,l} G_{n,l}ᵀ`. -/
theorem contribution_level_sum (Gl : (l : L) → Matrix ι (κ l) ℝ)
    (Λl : (l : L) → Matrix (κ l) (κ l) ℝ) :
    contribution (stackedDesign Gl) (levelCovariance Λl) =
      ∑ l, Gl l*Λl l*(Gl l).transpose := by
  have hv : ∀ v : ι → ℝ, contribution (stackedDesign Gl) (levelCovariance Λl) *ᵥ v =
      (∑ l, Gl l*Λl l*(Gl l).transpose) *ᵥ v := by
    intro v
    rw [Matrix.sum_mulVec,contribution,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
      stacked_mulVec]
    apply Finset.sum_congr rfl
    intro l _
    have hb : (fun k ↦ (levelCovariance Λl *ᵥ ((stackedDesign Gl).transpose *ᵥ v)) ⟨l,k⟩) =
        Λl l *ᵥ ((Gl l).transpose *ᵥ v) := by
      funext k
      rw [levelCovariance,block_diagonal_mulVec]
      exact congrArg (fun z ↦ (Λl l *ᵥ z) k) (funext fun k' ↦ stacked_transpose_mulVec Gl v l k')
    rw [hb,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  ext i j
  have h := congrFun (hv (Pi.single j 1)) i
  simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using h

/-- `V_n = I + ∑_l G_{n,l} Λ_{n,l} G_{n,l}ᵀ` (Section 2.1 of the paper, the
block-diagonal covariance behind the BLUP identity). -/
theorem relative_covariance_level_sum (Gl : (l : L) → Matrix ι (κ l) ℝ)
    (Λl : (l : L) → Matrix (κ l) (κ l) ℝ) :
    relativeCovariance (stackedDesign Gl) (levelCovariance Λl) =
      1+∑ l, Gl l*Λl l*(Gl l).transpose := by
  rw [relativeCovariance,contribution_level_sum]

end LevelSum

end SmoothInstances
end ResidualProcesses
