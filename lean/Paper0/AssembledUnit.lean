import Paper0.ProfileRanks

/-! Proposition `prop:unit` (sections/unit-reference.tex), second assertion, at
the generality of the printed statement.

The scores `a n ω g` of the units `g` are arbitrary measurable vectors on a
fixed finite grid `ι` of thresholds and columns.  The hypotheses are the three
printed ones: the primary vector tends in law to `N(0,K)`, the Gram matrix of
the scores tends to `K` in probability, and the largest score tends to zero in
probability.  No independence or moment condition on the scores is assumed
(`P0.ProfileRanks.rank_calibration` assumes independent rows with fourth
moments; that is the setting of Theorem `thm:whole-profile`). -/
open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped BigOperators ENNReal
namespace P0.AssembledUnit
open ResidualProcesses WeakRankFiniteGrid WeakRankContinuity WeakRankJoint FiniteGaussianLaws
open LikelihoodPrediction (Converges)
open ProfileMultiplier ProfileRanks

variable {Ω ι S M : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  [Fintype S] [Nonempty S] [Fintype M]
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

/-- **Proposition `prop:unit`, rank conclusions, statistics with data-dependent
parameters.**

`a n ω g` is the score vector of unit `g` (at stage `n` there are `n` units, as
in `P0.ProfileMultiplier.multiplier_conditionalBL`), `Y n` the vector of the
primary process, `μ` the law of the multipliers (mean zero, variance one) and
`multiplierKernel μ (a n) (ha n)` the conditional law of the unit-multiplier
vector `∑_g ξ_g a n ω g` given the data.  The statistics are a continuous map
`Ψ` of the grid vector and of parameters `W n` computed from the data, with
`W n → π` in probability (the masses of the grid points for root CvM), and
each limiting statistic has an atomless law.

Conclusions, those of `ResidualProcesses.WeakRankFiniteGrid.stat_calibration`:
the primary statistics converge in law, the conditional law of the secondary
statistics converges to the same limit in probability, the minimum-`p` test
with `B` draws has a limiting rejection probability inside the finite-rank
interval, and with a growing number of draws its level tends to `α`.

Combines `P0.ProfileMultiplier.multiplier_conditionalBL` (first assertion of
the Proposition), `P0.ProfileRanks.multiplierKernel_apply` and
`ResidualProcesses.WeakRankFiniteGrid.stat_calibration`. -/
theorem unit_stat_calibration (hμ0 : ∫ x, x ∂μ = 0) (hμ2 : ∫ x, x^2 ∂μ = 1)
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (K : Matrix ι ι ℝ) (hK : K.PosSemidef)
    (a : (n : ℕ) → Ω → Fin n → ι → ℝ) (ha : ∀ n g i, Measurable (fun ω ↦ a n ω g i))
    (Y : ℕ → Ω → ι → ℝ) (hY : ∀ n, Measurable (Y n))
    (hprim : LawConverges P Y (centeredLaw K))
    (hcov : ∀ i j, Converges P (fun n ω ↦ ∑ g, a n ω g i * a n ω g j) (K i j))
    (hmax : ∀ i, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ P n {ω | ∃ g, δ ≤ |a n ω g i|}) atTop (𝓝 0))
    (Ψ : (M → ℝ) × (ι → ℝ) → (S → ℝ)) (hΨ : Continuous Ψ) (π : M → ℝ)
    (hatom : ∀ s, NullSingletonClass ((centeredLaw K).map (fun y ↦ Ψ (π, y) s)))
    (W : ℕ → Ω → M → ℝ) (hW : ∀ n, Measurable (W n))
    (hWπ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω | ε < dist (W n ω) π}) atTop (𝓝 0)) :
    LawConverges P (fun n ω ↦ Ψ (W n ω, Y n ω)) ((centeredLaw K).map (fun y ↦ Ψ (π, y))) ∧
    ConditionalContinuity P
      (fun n ω ↦ (multiplierKernel μ (a n) (ha n) ω).map (fun y ↦ Ψ (W n ω, y)))
      ((centeredLaw K).map (fun y ↦ Ψ (π, y))) ∧
    (∀ (B : ℕ) (α : ℝ), 0 < α → α < 1 →
      Tendsto (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (multiplierKernel μ (a n) (ha n)) B).real
          {z | ScaleRankLaw.pvalue B (Ψ (W n z.1, Y n z.1), fun b ↦ Ψ (W n z.1, z.2 b)) ≤ α})
        atTop (𝓝 ((productLaw ((centeredLaw K).map (fun y ↦ Ψ (π, y))) B).real
          {z | ScaleRankLaw.pvalue B z ≤ α})) ∧
      max 0 ((⌊α * (B+1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card S) / (B+1 : ℕ) ≤
        (productLaw ((centeredLaw K).map (fun y ↦ Ψ (π, y))) B).real
          {z | ScaleRankLaw.pvalue B z ≤ α} ∧
      (productLaw ((centeredLaw K).map (fun y ↦ Ψ (π, y))) B).real
          {z | ScaleRankLaw.pvalue B z ≤ α} ≤ (⌊α * (B+1 : ℕ)⌋₊ : ℝ) / (B+1 : ℕ)) ∧
    (∀ B : ℕ → ℕ, Tendsto B atTop atTop → ∀ α : ℝ, 0 < α → α < 1 →
      Tendsto (fun n ↦
          (P n ⊗ₘ VectorReferenceKernel.rows (multiplierKernel μ (a n) (ha n)) (B n)).real
          {z | ScaleRankLaw.pvalue (B n) (Ψ (W n z.1, Y n z.1), fun b ↦ Ψ (W n z.1, z.2 b)) ≤ α})
        atTop (𝓝 α)) := by
  have hsec : ConditionalBL P (fun n ω ↦ multiplierKernel μ (a n) (ha n) ω) (centeredLaw K) := by
    have h := multiplier_conditionalBL μ hμ0 hμ2 P K hK a hcov hmax
    simpa only [multiplierKernel_apply] using h
  exact stat_calibration Ψ hΨ (centeredLaw K) π hatom P Y hY W hW hWπ
    (fun n ↦ multiplierKernel μ (a n) (ha n)) hprim hsec

/-- **Proposition `prop:unit`, rank conclusions.**

The printed statement: scores `a n ω g` on a fixed finite grid, primary vector
`Y n` with limit `N(0,K)`, Gram matrix of the scores tending to `K` in
probability, largest score tending to zero in probability, multipliers iid with
mean zero and variance one, and statistics `T` that are continuous in the grid
vector with atomless limiting marginals.  Then the minimum-`p` test over the
columns of `T`, with `B` secondary vectors drawn from the unit-multiplier law
given the data, has a limiting rejection probability `p` inside the finite-rank
interval, and with `B n → ∞` draws its rejection probability tends to `α`.

This is `unit_stat_calibration` without data-dependent parameters. -/
theorem unit_rank_calibration (hμ0 : ∫ x, x ∂μ = 0) (hμ2 : ∫ x, x^2 ∂μ = 1)
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (K : Matrix ι ι ℝ) (hK : K.PosSemidef)
    (a : (n : ℕ) → Ω → Fin n → ι → ℝ) (ha : ∀ n g i, Measurable (fun ω ↦ a n ω g i))
    (Y : ℕ → Ω → ι → ℝ) (hY : ∀ n, Measurable (Y n))
    (hprim : LawConverges P Y (centeredLaw K))
    (hcov : ∀ i j, Converges P (fun n ω ↦ ∑ g, a n ω g i * a n ω g j) (K i j))
    (hmax : ∀ i, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ P n {ω | ∃ g, δ ≤ |a n ω g i|}) atTop (𝓝 0))
    (T : (ι → ℝ) → (S → ℝ)) (hT : Continuous T)
    (hatom : ∀ s, NullSingletonClass ((centeredLaw K).map (fun x ↦ T x s))) :
    (∀ (B : ℕ) (α : ℝ), 0 < α → α < 1 → ∃ p : ℝ,
      max 0 ((⌊α * (B+1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card S) / (B+1 : ℕ) ≤ p ∧
      p ≤ (⌊α * (B+1 : ℕ)⌋₊ : ℝ) / (B+1 : ℕ) ∧
      Tendsto (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (multiplierKernel μ (a n) (ha n)) B).real
        {z | ScaleRankLaw.pvalue B (T (Y n z.1), fun b ↦ T (z.2 b)) ≤ α})
        atTop (𝓝 p)) ∧
    (∀ B : ℕ → ℕ, Tendsto B atTop atTop → ∀ α : ℝ, 0 < α → α < 1 →
      Tendsto (fun n ↦
        (P n ⊗ₘ VectorReferenceKernel.rows (multiplierKernel μ (a n) (ha n)) (B n)).real
        {z | ScaleRankLaw.pvalue (B n) (T (Y n z.1), fun b ↦ T (z.2 b)) ≤ α})
        atTop (𝓝 α)) := by
  let weights : Unit → ℝ := 0
  have hw : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ P n {_ω : Ω | ε < dist weights weights}) atTop (𝓝 0) := by
    intro ε hε
    simp [not_lt_of_ge hε.le]
  obtain ⟨_, _, fixed, growing⟩ := unit_stat_calibration μ hμ0 hμ2 P K hK a ha Y hY hprim hcov hmax
    (fun z : (Unit → ℝ) × (ι → ℝ) ↦ T z.2) (hT.comp continuous_snd) weights hatom
    (fun _ _ ↦ weights) (fun _ ↦ measurable_const) hw
  refine ⟨?_, growing⟩
  intro B α hα hα'
  obtain ⟨hlim, hlo, hup⟩ := fixed B α hα hα'
  exact ⟨_, hlo, hup, hlim⟩

/-- **Proposition `prop:unit`, rank conclusions, with the primary vector equal
to the sum of the scores** (the scores sum to the primary path).  The printed
primary limit is then a hypothesis on `∑_g a n ω g`, and its measurability
follows from that of the scores.  A special case of `unit_rank_calibration`. -/
theorem unit_rank_calibration_sum (hμ0 : ∫ x, x ∂μ = 0) (hμ2 : ∫ x, x^2 ∂μ = 1)
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (K : Matrix ι ι ℝ) (hK : K.PosSemidef)
    (a : (n : ℕ) → Ω → Fin n → ι → ℝ) (ha : ∀ n g i, Measurable (fun ω ↦ a n ω g i))
    (hprim : LawConverges P (fun n ω i ↦ ∑ g, a n ω g i) (centeredLaw K))
    (hcov : ∀ i j, Converges P (fun n ω ↦ ∑ g, a n ω g i * a n ω g j) (K i j))
    (hmax : ∀ i, ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ P n {ω | ∃ g, δ ≤ |a n ω g i|}) atTop (𝓝 0))
    (T : (ι → ℝ) → (S → ℝ)) (hT : Continuous T)
    (hatom : ∀ s, NullSingletonClass ((centeredLaw K).map (fun x ↦ T x s))) :
    (∀ (B : ℕ) (α : ℝ), 0 < α → α < 1 → ∃ p : ℝ,
      max 0 ((⌊α * (B+1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card S) / (B+1 : ℕ) ≤ p ∧
      p ≤ (⌊α * (B+1 : ℕ)⌋₊ : ℝ) / (B+1 : ℕ) ∧
      Tendsto (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (multiplierKernel μ (a n) (ha n)) B).real
        {z | ScaleRankLaw.pvalue B (T (fun i ↦ ∑ g, a n z.1 g i), fun b ↦ T (z.2 b)) ≤ α})
        atTop (𝓝 p)) ∧
    (∀ B : ℕ → ℕ, Tendsto B atTop atTop → ∀ α : ℝ, 0 < α → α < 1 →
      Tendsto (fun n ↦
        (P n ⊗ₘ VectorReferenceKernel.rows (multiplierKernel μ (a n) (ha n)) (B n)).real
        {z | ScaleRankLaw.pvalue (B n) (T (fun i ↦ ∑ g, a n z.1 g i), fun b ↦ T (z.2 b)) ≤ α})
        atTop (𝓝 α)) :=
  unit_rank_calibration μ hμ0 hμ2 P K hK a ha (fun n ω i ↦ ∑ g, a n ω g i)
    (fun n ↦ Measurable.of_eval (fun i ↦ Finset.measurable_sum _ (fun g _ ↦ ha n g i)))
    hprim hcov hmax T hT hatom

end P0.AssembledUnit
