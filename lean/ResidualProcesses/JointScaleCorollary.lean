import ResidualProcesses.JointScaleStatistics

/-! **Corollary `cor:data-driven-minp`**, assembly with deterministic limits.

Proposition `prop:pvalues`, which the corollary assumes, restricts to deterministic limits
(trivial `𝒰`): the limiting kernel and coefficient `A` are deterministic.  Then

* `secondary_joint_deterministic`: `JointScaleSecondary.secondary_joint` with trivial `𝒰`;
  the conditional limit law of the vector of secondary processes is the law of
  `𝔾 − Aᵀ T` under the limit measure;
* `minp_fixed_of_joint_limits`, `minp_growing_of_joint_limits`: the primary limit `Z` of
  `JointScalePrimary.estimated_joint_of_oracle_limits` (or of the smooth instances), which is
  almost surely `𝔾 − Aᵀ T`, and the conditional secondary limit `𝔾 − Aᵀ T` are "the same
  joint limit"; with 1-Lipschitz per-scale statistics and continuous limiting marginal cdfs
  this gives the minimum-`p` conclusions of parts (b) and (c). -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ResidualProcesses
namespace JointScaleCorollary

open BoundedProcesses PrimaryCorrection StochasticBounds OuterWeakConvergence
open JointScaleIndex JointScaleIndex.JointIndex JointScaleStatistics

section Deterministic

variable {Ω Ω' I J p : Type*} {Ξ : ℕ → Type*} [MeasurableSpace Ω] [∀ n, MeasurableSpace (Ξ n)]
  [MeasurableSpace Ω'] [PseudoMetricSpace I] [Nonempty I] [Fintype J] [Nonempty J] [Fintype p]
  [MeasurableSpace (BoundedPath (JointIndex J I))] [BorelSpace (BoundedPath (JointIndex J I))]
  [MeasurableSpace (p → BoundedPath (JointIndex J I))]
  [BorelSpace (p → BoundedPath (JointIndex J I))]

/-- **Joint secondary processes, deterministic limit.**  `secondary_joint` with trivial `𝒰`:
the conditional law of the vector of secondary processes converges, in bounded-Lipschitz
distance and in outer probability, to the law of `𝔾 − A₀ᵀ T` under `Q'`, with a deterministic
limiting coefficient `A₀`. -/
theorem secondary_joint_deterministic (htot : TotallyBounded (Set.univ : Set I))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (G : Ω' → BoundedPath (JointIndex J I)) (Tl : Ω' → p → ℝ)
    (A0 : p → BoundedPath (JointIndex J I)) (hG : Measurable G) (hTl : Measurable Tl)
    (Wlead : J → (n : ℕ) → Ω → Ξ n → BoundedPath I) (Ssharp Tsharp : (n : ℕ) → Ω → Ξ n → p → ℝ)
    (Ahat : J → ℕ → Ω → p → BoundedPath I)
    (hW : ∀ n ω, Measurable (fun ξ ↦ join (fun j ↦ Wlead j n ω ξ)))
    (hS : ∀ n ω, Measurable (Ssharp n ω)) (hT : ∀ n ω, Measurable (Tsharp n ω))
    (ρhat : J → ℕ → Ω → I → I → ℝ) (ζhat : J → ℕ → Ω → ℝ) (Bad : ℕ → Set Ω)
    (hBad : Tendsto (fun n ↦ P (Bad n)) atTop (𝓝 0))
    (hmod : ∀ j n ω, ω ∉ Bad n → ∀ K : ℕ, ν n {ξ | ∃ s t, ρhat j n ω s t < 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K < |Wlead j n ω ξ s - Wlead j n ω ξ t|} ≤
        ENNReal.ofReal (60/(2:ℝ)^K))
    (hdom : ∀ j n, ∀ᵐ ω ∂P, ω ∉ Bad n → ∀ s t,
      (ρhat j n ω s t)^2 ≤ (dist s t)^2 + ζhat j n ω)
    (hζ : ∀ j (r : ℝ), 0 < r → Tendsto (fun n ↦ P {ω | r < ζhat j n ω}) atTop (𝓝 0))
    (hA : ∀ j, Small (fun _ ↦ P) (fun n ω i ↦ Ahat j n ω i - slice j (A0 i)))
    (hAcont : ∀ j i, UniformContinuous (fun s ↦ slice j (A0 i) s))
    (hGcont : ∀ j, ∀ᵐ x ∂Q', UniformContinuous (fun s ↦ slice j (G x) s))
    (hS1tight : ∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun n ↦ P {ω |
      ENNReal.ofReal η < ν n {ξ | M < ‖Tsharp n ω ξ‖}}) atTop (𝓝 0))
    (hS1lin : ∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun n ↦ P {ω |
      ENNReal.ofReal η < ν n {ξ | ε < ‖Ssharp n ω ξ - Tsharp n ω ξ‖}}) atTop (𝓝 0))
    (hS3 : ∀ (S : Finset (JointIndex J I)) (ε : ℝ), 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ f : BoundedContinuousFunction ((S → ℝ) × (p → ℝ)) ℝ,
        LipschitzWith 1 f ∧ (∀ z, |f z| ≤ 1) ∧
        ε < |(∫ ξ, f ((fun s : S ↦ Wlead (scale s.val) n ω ξ (point s.val)),
            Tsharp n ω ξ) ∂ν n) -
          (∫ x, f ((fun s : S ↦ G x s.val), Tl x) ∂Q')|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ h : BoundedContinuousFunction (BoundedPath (JointIndex J I)) ℝ,
        LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (join (fun j ↦ Wlead j n ω ξ - correction (Ahat j n ω) (Ssharp n ω ξ)))
            ∂ν n) -
          (∫ x, h (G x - correction A0 (Tl x)) ∂Q')|}) atTop (𝓝 0) := by
  have hGcont' (j : J) : ∀ᵐ x ∂((P.map (fun _ : Ω ↦ ())) ⊗ₘ Kernel.const Unit Q'),
      UniformContinuous (fun s ↦ slice j (G x.2) s) := by
    rw [Measure.compProd_const]
    exact Measure.quasiMeasurePreserving_snd.ae (hGcont j)
  exact JointScaleSecondary.secondary_joint htot P ν (fun _ ↦ ()) measurable_const
    (Kernel.const Unit Q') G Tl (fun _ ↦ A0) hG hTl measurable_const Wlead Ssharp Tsharp Ahat
    hW hS hT ρhat ζhat Bad hBad hmod hdom hζ hA
    (fun j ↦ Eventually.of_forall (fun _ i ↦ hAcont j i)) hGcont' hS1tight hS1lin hS3

end Deterministic

section SameLimit

variable {J I q : Type*} [Fintype J] [Nonempty J] [Fintype q]
  [MeasurableSpace (BoundedPath (JointIndex J I))] [BorelSpace (BoundedPath (JointIndex J I))]
  {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {Ξ : ℕ → Type*}
  [∀ n, MeasurableSpace (Ξ n)]

omit [Fintype J] [Nonempty J] in
/-- The joint limit `𝔾 − A₀ᵀ T` is measurable. -/
theorem limit_measurable (G : Ω' → BoundedPath (JointIndex J I)) (A0 : q → BoundedPath (JointIndex J I))
    (T : Ω' → q → ℝ) (hG : Measurable G) (hT : Measurable T) :
    Measurable (fun x ↦ G x - correction A0 (T x)) := by
  have hc : Continuous (fun z : BoundedPath (JointIndex J I) × (q → ℝ) ↦ z.1 - correction A0 z.2) :=
    continuous_fst.sub (correction_continuous.comp (continuous_const.prodMk continuous_snd))
  exact hc.measurable.comp (hG.prodMk hT)

/-- **Parts (b) from the joint limits of part (a), with "the same joint limit".**  The
primary joint path converges to `Z` with `Z = 𝔾 − A₀ᵀ T` almost surely (the conclusion of
`estimated_joint_of_oracle_limits` with a deterministic coefficient limit `A₀`), and the
secondary joint path converges conditionally to the law of `𝔾 − A₀ᵀ T` (the conclusion of
`secondary_joint_deterministic` with `T` in place of `T_l`).  For 1-Lipschitz per-scale
statistics with continuous limiting marginal cdfs, the fixed-`B` minimum-`p` limit and bounds
hold, with limiting law that of the statistic vector of `𝔾 − A₀ᵀ T`. -/
theorem minp_fixed_of_joint_limits (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (ν : (n : ℕ) → Measure (Ξ n)) (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (G : Ω' → BoundedPath (JointIndex J I)) (A0 : q → BoundedPath (JointIndex J I))
    (Tlim : Ω' → q → ℝ) (hG : Measurable G) (hTlim : Measurable Tlim)
    (X : ℕ → Ω → BoundedPath (JointIndex J I))
    (Xs : (n : ℕ) → Ω → Ξ n → BoundedPath (JointIndex J I)) (hXs : ∀ n ω, Measurable (Xs n ω))
    (Z : Ω' → BoundedPath (JointIndex J I))
    (hZ : Z =ᵐ[Q'] (fun x ↦ G x - correction A0 (Tlim x)))
    (hprimproc : ∀ f : BoundedContinuousFunction (BoundedPath (JointIndex J I)) ℝ,
      Tendsto (fun n ↦ boundedUpperMean (P n) (X n) f) atTop (𝓝 (∫ x, f (Z x) ∂Q')))
    (hsecproc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω |
      ∃ h : BoundedContinuousFunction (BoundedPath (JointIndex J I)) ℝ,
        LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (Xs n ω ξ) ∂ν n) - ∫ x, h (G x - correction A0 (Tlim x)) ∂Q'|}) atTop
        (𝓝 0))
    (Φ : J → BoundedPath I → ℝ) (hΦ : ∀ j, LipschitzWith 1 (Φ j))
    (hXm : ∀ n, Measurable (fun ω ↦ statVec Φ (X n ω)))
    (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (hL : ∀ n ω, L n ω = (ν n).map (fun ξ ↦ statVec Φ (Xs n ω ξ)))
    (hcdf : ∀ j, Continuous (PValues.cdfReal
      ((Q'.map (fun x ↦ statVec Φ (G x - correction A0 (Tlim x)))).map (fun z ↦ z j))))
    (B : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (L n) B).real
        {z | ScaleRankLaw.pvalue B (statVec Φ (X n z.1), z.2) ≤ α}) atTop
      (𝓝 (((Q'.map (fun x ↦ statVec Φ (G x - correction A0 (Tlim x)))).prod
        (Measure.pi (fun _ : Fin B ↦
          Q'.map (fun x ↦ statVec Φ (G x - correction A0 (Tlim x)))))).real
          {z | ScaleRankLaw.pvalue B z ≤ α})) ∧
    max 0 ((⌊α * (B+1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card J) / (B+1 : ℕ) ≤
      ((Q'.map (fun x ↦ statVec Φ (G x - correction A0 (Tlim x)))).prod
        (Measure.pi (fun _ : Fin B ↦
          Q'.map (fun x ↦ statVec Φ (G x - correction A0 (Tlim x)))))).real
          {z | ScaleRankLaw.pvalue B z ≤ α} ∧
    ((Q'.map (fun x ↦ statVec Φ (G x - correction A0 (Tlim x)))).prod
        (Measure.pi (fun _ : Fin B ↦
          Q'.map (fun x ↦ statVec Φ (G x - correction A0 (Tlim x)))))).real
          {z | ScaleRankLaw.pvalue B z ≤ α} ≤ (⌊α * (B+1 : ℕ)⌋₊ : ℝ) / (B+1 : ℕ) := by
  have hY := limit_measurable G A0 Tlim hG hTlim
  have hprim : ∀ f : BoundedContinuousFunction (BoundedPath (JointIndex J I)) ℝ,
      Tendsto (fun n ↦ boundedUpperMean (P n) (X n) f) atTop
        (𝓝 (∫ x, f (G x - correction A0 (Tlim x)) ∂Q')) := by
    intro f
    have hint : ∫ x, f (Z x) ∂Q' = ∫ x, f (G x - correction A0 (Tlim x)) ∂Q' :=
      integral_congr_ae (hZ.mono (fun x hx ↦ congrArg f hx))
    rw [← hint]
    exact hprimproc f
  exact minp_fixed_of_processes P ν Q' X Xs hXs (fun x ↦ G x - correction A0 (Tlim x)) hY hprim
    hsecproc Φ hΦ hXm L hL hcdf B hα0 hα1

/-- **Part (c) from the joint limits of part (a), with "the same joint limit".** -/
theorem minp_growing_of_joint_limits (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (ν : (n : ℕ) → Measure (Ξ n)) (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (G : Ω' → BoundedPath (JointIndex J I)) (A0 : q → BoundedPath (JointIndex J I))
    (Tlim : Ω' → q → ℝ) (hG : Measurable G) (hTlim : Measurable Tlim)
    (X : ℕ → Ω → BoundedPath (JointIndex J I))
    (Xs : (n : ℕ) → Ω → Ξ n → BoundedPath (JointIndex J I)) (hXs : ∀ n ω, Measurable (Xs n ω))
    (Z : Ω' → BoundedPath (JointIndex J I))
    (hZ : Z =ᵐ[Q'] (fun x ↦ G x - correction A0 (Tlim x)))
    (hprimproc : ∀ f : BoundedContinuousFunction (BoundedPath (JointIndex J I)) ℝ,
      Tendsto (fun n ↦ boundedUpperMean (P n) (X n) f) atTop (𝓝 (∫ x, f (Z x) ∂Q')))
    (hsecproc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P n {ω |
      ∃ h : BoundedContinuousFunction (BoundedPath (JointIndex J I)) ℝ,
        LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (Xs n ω ξ) ∂ν n) - ∫ x, h (G x - correction A0 (Tlim x)) ∂Q'|}) atTop
        (𝓝 0))
    (Φ : J → BoundedPath I → ℝ) (hΦ : ∀ j, LipschitzWith 1 (Φ j))
    (hXm : ∀ n, Measurable (fun ω ↦ statVec Φ (X n ω)))
    (L : ℕ → Kernel Ω (J → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (hL : ∀ n ω, L n ω = (ν n).map (fun ξ ↦ statVec Φ (Xs n ω ξ)))
    (hcdf : ∀ j, Continuous (PValues.cdfReal
      ((Q'.map (fun x ↦ statVec Φ (G x - correction A0 (Tlim x)))).map (fun z ↦ z j))))
    (B : ℕ → ℕ) (hB : Tendsto B atTop atTop) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n ↦ (P n ⊗ₘ VectorReferenceKernel.rows (L n) (B n)).real
      {z | ScaleRankLaw.pvalue (B n) (statVec Φ (X n z.1), z.2) ≤ α}) atTop (𝓝 α) := by
  have hY := limit_measurable G A0 Tlim hG hTlim
  have hprim : ∀ f : BoundedContinuousFunction (BoundedPath (JointIndex J I)) ℝ,
      Tendsto (fun n ↦ boundedUpperMean (P n) (X n) f) atTop
        (𝓝 (∫ x, f (G x - correction A0 (Tlim x)) ∂Q')) := by
    intro f
    have hint : ∫ x, f (Z x) ∂Q' = ∫ x, f (G x - correction A0 (Tlim x)) ∂Q' :=
      integral_congr_ae (hZ.mono (fun x hx ↦ congrArg f hx))
    rw [← hint]
    exact hprimproc f
  exact minp_growing_of_processes P ν Q' X Xs hXs (fun x ↦ G x - correction A0 (Tlim x)) hY
    hprim hsecproc Φ hΦ hXm L hL hcdf B hB hα0 hα1

end SameLimit

end JointScaleCorollary
end ResidualProcesses
