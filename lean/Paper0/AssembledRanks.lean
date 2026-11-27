import ResidualProcesses.WeakRankCalibration

/-! **Supplementary Proposition `prop:joint-statistic-ranks`, part (a)**
(sections/si-proofs.tex), assembled under the printed hypotheses.

Setting, as in `ResidualProcesses.WeakRankJoint`: the data `ω` of sample size
`n` have law `P n`; `X n ω ∈ ℝ^J` is the observed vector `T_{n,0}`; given the
data, the `B` secondary vectors are independent with common conditional law
`L n ω`.  The experiment is `P n ⊗ₘ rows (L n) B`.

Printed hypotheses of the proposition used by part (a):
* `hprim`: `T_{n,0} ⇝ T ∼ Q` (bounded continuous test functions);
* `hsec`: `L_n` converges in probability, in bounded-Lipschitz distance, to
  the deterministic law `Q = 𝓛(T)`.

(The continuity of the marginal distribution functions is not needed for part
(a) and is not assumed.)

The library proves the two steps separately:
`WeakRankCalibration.hypotheses_continuity` turns the printed hypotheses into
convergence on `Q`-continuity sets, and `WeakRankJoint.joint_tendsto` derives
the joint weak limit from the continuity-set forms.  The theorems below state
their composition. -/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace P0.AssembledRanks

open ResidualProcesses ResidualProcesses.WeakRankContinuity ResidualProcesses.WeakRankJoint
  ResidualProcesses.WeakRankCalibration

variable {Ω : Type*} [MeasurableSpace Ω] {J : Type*} [Fintype J]

/-- **Proposition `prop:joint-statistic-ranks`(a).**  For fixed `B`, under the
printed hypotheses (`T_{n,0} ⇝ T ∼ Q`; the conditional law `L_n` of a secondary
vector converges to `Q` in bounded-Lipschitz distance, in probability), the
joint law of the `B + 1` rows converges weakly to the law of `B + 1`
independent copies of `T`.

Combines `ResidualProcesses.WeakRankCalibration.hypotheses_continuity` with
`ResidualProcesses.WeakRankJoint.joint_tendsto`. -/
theorem joint_rows_tendsto (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → J → ℝ) (hX : ∀ n, Measurable (X n))
    (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q]
    (hprim : ∀ f : (J → ℝ) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ ω, f (X n ω) ∂P n) atTop (𝓝 (∫ x, f x ∂Q)))
    (hsec : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω |
      ∃ h : (J → ℝ) →ᵇ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ y, h y ∂(L n ω)) - ∫ y, h y ∂Q|}) atTop (𝓝 0))
    (B : ℕ) :
    Tendsto (fun n ↦ jointProb P X L B n) atTop (𝓝 (limitProb (productLaw Q B))) := by
  obtain ⟨hp, hs⟩ := hypotheses_continuity P X hX L Q hprim hsec
  exact joint_tendsto P X hX L Q hp hs B

/-- **Proposition `prop:joint-statistic-ranks`(a), explicit form.**  The same
statement with the definitions unfolded: for every bounded continuous function
`g` of the `B + 1` rows, its expectation under the actual experiment
`P n ⊗ₘ rows (L n) B` (primary row `X n ω`, then `B` conditionally independent
secondary rows) converges to its expectation under `Q ⊗ Q^{⊗B}`, the law of
`B + 1` independent copies of `T ∼ Q`.

Combines `joint_rows_tendsto` (hence `hypotheses_continuity` and
`joint_tendsto`) with Mathlib's characterisation of weak convergence of
probability measures by bounded continuous test functions. -/
theorem joint_rows_integral_tendsto (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → J → ℝ) (hX : ∀ n, Measurable (X n))
    (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (Q : Measure (J → ℝ)) [IsProbabilityMeasure Q]
    (hprim : ∀ f : (J → ℝ) →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ ω, f (X n ω) ∂P n) atTop (𝓝 (∫ x, f x ∂Q)))
    (hsec : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω |
      ∃ h : (J → ℝ) →ᵇ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ y, h y ∂(L n ω)) - ∫ y, h y ∂Q|}) atTop (𝓝 0))
    (B : ℕ) (g : ((J → ℝ) × (Fin B → J → ℝ)) →ᵇ ℝ) :
    Tendsto (fun n ↦ ∫ z, g (X n z.1, z.2) ∂(P n ⊗ₘ VectorReferenceKernel.rows (L n) B)) atTop
      (𝓝 (∫ z, g z ∂(Q.prod (Measure.pi (fun _ : Fin B ↦ Q))))) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (joint_rows_tendsto P X hX L Q hprim hsec B)) g
  refine h.congr (fun n ↦ ?_)
  change ∫ z, g z ∂((experiment P L B n).map (fun z ↦ (X n z.1, z.2))) = _
  rw [integral_map (pair_measurable (X n) (hX n) B).aemeasurable
    g.continuous.aestronglyMeasurable]
  rfl

end P0.AssembledRanks
