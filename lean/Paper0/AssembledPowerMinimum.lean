import Paper0.OrderedPower
import Paper0.AssembledPowerMultipliers

/-! **The minimum-`p` rule** (sections/si-detection.tex, paragraph "The minimum-`p` rule"
after the proof of Theorem `thm:power`): if the conditions of Theorem `thm:power` hold for
one column (for a root CvM column, the integrated signal conditions), then
`Pr(p̂_min ≤ α) → 1` for fixed `B` with `J ≤ α(B+1)`.

`P0.MinimumRankConsistency.power` derives this from a hypothesis `detects` (the
conditional probability that a secondary statistic of the detecting column reaches the
primary one tends to zero in probability); no theorem derived `detects` from (P1)–(P3)
for the actual draws.  The theorems below take the printed conditions for one column,
obtain `detects` from the first conclusion of `P0.OrderedPower.ks` (Gaussian draws and
rotations, KS), `P0.AssembledPowerMultipliers.units_ks` (unit multipliers and, through
them, fresh draws, KS) or `P0.AssembledPowerMultipliers.units_cvm` (root CvM), and apply
`P0.MinimumRankConsistency.power`.  The other columns are arbitrary statistics `t`, `s`
of the data and of the same draws; `ht`, `hs` say which column is the detecting one. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal
namespace P0.AssembledPowerMinimum
open ResidualProcesses BoundedProcesses ProjectedLikelihood RandomLMMKernels
  GaussianSubspaces OrderedGaussianBound TildeCalibration ProjectedConsistency ScaleRankLaw
  MultiplierConsistency AssembledPowerMultipliers
variable {Ω J T K : Type*} [MeasurableSpace Ω] [Fintype K] [Nonempty K]

/-- **Minimum-`p` consistency, detecting KS column with Gaussian draws or rotations.**
Column `j0` is the KS statistic of `P0.OrderedPower.ks` and satisfies (P1)–(P3); `t n x`
and `s n x a` are the primary and secondary statistic vectors over the `K` columns
(measurable, the inputs of `P0.MinimumRankConsistency.power`).  Conclusion:
`Pr(p̂_min ≤ α) → 1` over data and draws when `|K|/(B+1) ≤ α`.

Combines `P0.OrderedPower.ks` (first conclusion) and `P0.MinimumRankConsistency.power`. -/
theorem gaussian_ks [Fintype J] (P : Measure Ω) [IsProbabilityMeasure P] (N k : ℕ → ℕ)
    (W : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (w : (n : ℕ) → Ω → J × T → Fin (N n) → ℝ) (hw : ∀ n x t i, 0≤w n x t i ∧ w n x t i≤1)
    (order : ∀ n, Ω → J → Fin (N n) ≃ Fin (N n)) (sort : ∀ n x j t, Antitone (w n x (j,t) ∘ order n x j))
    (rank : ∀ᶠ n in atTop, 0<noiseDimension (W n) (noFixed (N n))) (rotation : Bool)
    (large : Tendsto N atTop atTop)
    (obs oracle : ℕ → Ω → BoundedPath (J × T)) (mean : ℕ → Ω → J × T → ℝ) (tn : ℕ → Ω → J × T)
    (c : ℝ) (hc : 0<c)
    (P1 : Tendsto (fun n ↦ P {x | |mean n x (tn n x)| < c}) atTop (𝓝 0))
    (P2 : ∀ ε>0, Tendsto (fun n ↦ P {x | ε < |oracle n x (tn n x)/Real.sqrt (N n)-mean n x (tn n x)|}) atTop (𝓝 0))
    (P3 : ∀ ε>0, Tendsto (fun n ↦ P {x | ε < ‖obs n x-oracle n x‖/Real.sqrt (N n)}) atTop (𝓝 0))
    (t : ℕ → Ω → K → ℝ) (s : (n : ℕ) → Ω → (Fin (N n) → ℝ) → K → ℝ)
    (mt : ∀ n, Measurable (t n)) (ms : ∀ n, Measurable fun z : Ω × (Fin (N n) → ℝ) ↦ s n z.1 z.2)
    (j0 : K) (ht : ∀ n x, t n x j0 = ‖obs n x‖)
    (hs : ∀ n x a, s n x a j0 = ‖paths (w n x) (hw n x) (marks rotation (W n) a)‖)
    (B : ℕ) (α : ℝ) (level : (Fintype.card K:ℝ)/(B+1:ℕ) ≤ α) :
    Tendsto (fun n ↦ (P.prod (Measure.pi fun _ : Fin B ↦ standardNormalLaw (Fin (N n)))).real
      {z | pvalue B (t n z.1,fun b ↦ s n z.1 (z.2 b)) ≤ α}) atTop (𝓝 1) := by
  have mo n : Measurable fun x ↦ ‖obs n x‖ := by
    convert (measurable_pi_apply j0).comp (mt n) using 1; funext x; exact (ht n x).symm
  have ms' n : Measurable fun z : Ω × (Fin (N n) → ℝ) ↦
      ‖paths (w n z.1) (hw n z.1) (marks rotation (W n) z.2)‖ := by
    convert (measurable_pi_apply j0).comp (ms n) using 1; funext z; exact (hs n z.1 z.2).symm
  obtain ⟨h,-⟩ := OrderedPower.ks P N k W w hw order sort rank rotation large obs oracle mean tn c hc
    P1 P2 P3 mo ms' 0 1 (by norm_num)
  apply MinimumRankConsistency.power P _ t s mt ms j0 _ B α level
  intro ε he
  simp only [ht,hs]
  exact h ε he

/-- **Minimum-`p` consistency, detecting KS column with unit multipliers** (fresh draws are
the units `freshUnits` with `g ≡ 1`).  Column `j0` is the KS statistic of
`P0.AssembledPowerMultipliers.units_ks` and satisfies its hypotheses (P1)–(P3) and
`max_U ‖g_U‖² log²(2n) = o_p(n)`.  Conclusion: `Pr(p̂_min ≤ α) → 1` when `|K|/(B+1) ≤ α`.

Combines `P0.AssembledPowerMultipliers.units_ks` (first conclusion) and
`P0.MinimumRankConsistency.power`. -/
theorem units_ks_minp (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ) (large : Tendsto N atTop atTop)
    {L U : ℕ → Type*} [∀ n, Fintype (L n)] [∀ n, DecidableEq (L n)]
    [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)] {I : ∀ n, U n → Type*} [∀ n j, Fintype (I n j)]
    (G : ∀ n, Ω → Matrix (Fin (N n)) (L n) ℝ) (unit : ∀ n, Ω → (Σ j, I n j) ≃ Fin (N n))
    (g : ∀ n, Ω → Fin (N n) → ℝ)
    (w : ℕ → Ω → T → ℕ → ℝ) (hw : ∀ n x t i, 0 ≤ w n x t i ∧ w n x t i ≤ 1)
    (sorted : ∀ n x t, Antitone (w n x t))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (mean0 : ∫ y, y ∂μ = 0) (var1 : ∫ y, y^2 ∂μ = 1)
    (obs oracle : ℕ → Ω → BoundedPath T) (mean : ℕ → Ω → T → ℝ) (tn : ℕ → Ω → T)
    (c : ℝ) (hc : 0<c)
    (P1 : Tendsto (fun n ↦ P {x | |mean n x (tn n x)| < c}) atTop (𝓝 0))
    (P2 : ∀ ε>0, Tendsto (fun n ↦ P {x | ε < |oracle n x (tn n x)/Real.sqrt (N n)-mean n x (tn n x)|}) atTop (𝓝 0))
    (P3 : ∀ ε>0, Tendsto (fun n ↦ P {x | ε < ‖obs n x-oracle n x‖/Real.sqrt (N n)}) atTop (𝓝 0))
    (units : ∀ ε>0, Tendsto (fun n ↦ P {x | ε <
      unitEnergy (unit n x) (g n x)*Real.log (2*(N n:ℝ))^2/(N n)}) atTop (𝓝 0))
    (t : ℕ → Ω → K → ℝ) (s : (n : ℕ) → Ω → (U n → ℝ) → K → ℝ)
    (mt : ∀ n, Measurable (t n)) (ms : ∀ n, Measurable fun z : Ω × (U n → ℝ) ↦ s n z.1 z.2)
    (j0 : K) (ht : ∀ n x, t n x j0 = ‖obs n x‖)
    (hs : ∀ n x a, s n x a j0 = ‖secondary (G n x) (unit n x) (g n x) (fun a ↦ a) (w n x) (hw n x) a‖)
    (B : ℕ) (α : ℝ) (level : (Fintype.card K:ℝ)/(B+1:ℕ) ≤ α) :
    Tendsto (fun n ↦ (P.prod (Measure.pi fun _ : Fin B ↦ Measure.pi fun _ : U n ↦ μ)).real
      {z | pvalue B (t n z.1,fun b ↦ s n z.1 (z.2 b)) ≤ α}) atTop (𝓝 1) := by
  have mo n : Measurable fun x ↦ ‖obs n x‖ := by
    convert (measurable_pi_apply j0).comp (mt n) using 1; funext x; exact (ht n x).symm
  have ms' n : Measurable fun z : Ω × (U n → ℝ) ↦
      ‖secondary (G n z.1) (unit n z.1) (g n z.1) (fun a ↦ a) (w n z.1) (hw n z.1) z.2‖ := by
    convert (measurable_pi_apply j0).comp (ms n) using 1; funext z; exact (hs n z.1 z.2).symm
  obtain ⟨h,-⟩ := units_ks P N large G unit g w hw sorted μ mean0 var1 obs oracle mean tn c hc
    P1 P2 P3 units mo ms' 0 1 (by norm_num)
  apply MinimumRankConsistency.power P (fun n ↦ Measure.pi fun _ : U n ↦ μ) t s mt ms j0 _ B α level
  intro ε he
  simp only [ht,hs]
  exact h ε he

/-- **Minimum-`p` consistency, detecting root CvM column with unit multipliers** (fresh
draws as `freshUnits`).  Column `j0` is the root CvM statistic of
`P0.AssembledPowerMultipliers.units_cvm` and satisfies its hypotheses (integrated signal,
uniform concentration, (P3), `max_U ‖g_U‖² = o_p(n)`).  Conclusion:
`Pr(p̂_min ≤ α) → 1` when `|K|/(B+1) ≤ α`.

Combines `P0.AssembledPowerMultipliers.units_cvm` (first conclusion) and
`P0.MinimumRankConsistency.power`. -/
theorem units_cvm_minp [MeasurableSpace T] (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ)
    (large : Tendsto N atTop atTop)
    {L U : ℕ → Type*} [∀ n, Fintype (L n)] [∀ n, DecidableEq (L n)]
    [∀ n, Fintype (U n)] [∀ n, DecidableEq (U n)] {I : ∀ n, U n → Type*} [∀ n j, Fintype (I n j)]
    (G : ∀ n, Ω → Matrix (Fin (N n)) (L n) ℝ) (unit : ∀ n, Ω → (Σ j, I n j) ≃ Fin (N n))
    (g : ∀ n, Ω → Fin (N n) → ℝ)
    (w : ℕ → Ω → T → ℕ → ℝ) (hw : ∀ n x t i, 0 ≤ w n x t i ∧ w n x t i ≤ 1)
    (mw : ∀ n x i, Measurable fun t ↦ w n x t i)
    (Qt : ℕ → Ω → Measure T) [∀ n x, IsProbabilityMeasure (Qt n x)]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (mean0 : ∫ y, y ∂μ = 0) (var1 : ∫ y, y^2 ∂μ = 1)
    (obs oracle : ℕ → Ω → BoundedPath T) (mean : ℕ → Ω → T → ℝ)
    (hobs : ∀ n x, AEStronglyMeasurable (fun t ↦ obs n x t) (Qt n x))
    (hmean : ∀ n x, MemLp (mean n x) 2 (Qt n x))
    (c : ℝ) (hc : 0<c)
    (signal : Tendsto (fun n ↦ P {x | (∫ t, (mean n x t)^2 ∂Qt n x) < c}) atTop (𝓝 0))
    (concentration : ∀ ε>0, Tendsto (fun n ↦ P {x | ∃ t,
      ε < |oracle n x t/Real.sqrt (N n)-mean n x t|}) atTop (𝓝 0))
    (P3 : ∀ ε>0, Tendsto (fun n ↦ P {x | ε < ‖obs n x-oracle n x‖/Real.sqrt (N n)}) atTop (𝓝 0))
    (units : ∀ ε>0, Tendsto (fun n ↦ P {x | ε < unitEnergy (unit n x) (g n x)/(N n)}) atTop (𝓝 0))
    (t : ℕ → Ω → K → ℝ) (s : (n : ℕ) → Ω → (U n → ℝ) → K → ℝ)
    (mt : ∀ n, Measurable (t n)) (ms : ∀ n, Measurable fun z : Ω × (U n → ℝ) ↦ s n z.1 z.2)
    (j0 : K) (ht : ∀ n x, t n x j0 = IntegratedSignal.root (Qt n x) (fun t ↦ obs n x t))
    (hs : ∀ n x a, s n x a j0 = IntegratedSignal.root (Qt n x)
      (fun t ↦ secondary (G n x) (unit n x) (g n x) (fun a ↦ a) (w n x) (hw n x) a t))
    (B : ℕ) (α : ℝ) (level : (Fintype.card K:ℝ)/(B+1:ℕ) ≤ α) :
    Tendsto (fun n ↦ (P.prod (Measure.pi fun _ : Fin B ↦ Measure.pi fun _ : U n ↦ μ)).real
      {z | pvalue B (t n z.1,fun b ↦ s n z.1 (z.2 b)) ≤ α}) atTop (𝓝 1) := by
  have mo n : Measurable fun x ↦ IntegratedSignal.root (Qt n x) (fun t ↦ obs n x t) := by
    convert (measurable_pi_apply j0).comp (mt n) using 1; funext x; exact (ht n x).symm
  have ms' n : Measurable fun z : Ω × (U n → ℝ) ↦ IntegratedSignal.root (Qt n z.1)
      (fun t ↦ secondary (G n z.1) (unit n z.1) (g n z.1) (fun a ↦ a) (w n z.1) (hw n z.1) z.2 t) := by
    convert (measurable_pi_apply j0).comp (ms n) using 1; funext z; exact (hs n z.1 z.2).symm
  obtain ⟨h,-⟩ := units_cvm P N large G unit g w hw mw Qt μ mean0 var1 obs oracle mean hobs hmean
    c hc signal concentration P3 units mo ms' 0 1 (by norm_num)
  apply MinimumRankConsistency.power P (fun n ↦ Measure.pi fun _ : U n ↦ μ) t s mt ms j0 _ B α level
  intro ε he
  simp only [ht,hs]
  exact h ε he

end P0.AssembledPowerMinimum
