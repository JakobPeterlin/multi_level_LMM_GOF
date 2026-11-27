import ResidualProcesses.SecondaryProcesses

/-! **Theorem `thm:secondary`** for the indicator processes `O_S` and `F`.
The secondary process is built from the actual pseudo-outcome, GLS
re-estimation with the fitted covariance and the primary fitted ordering.
The hypotheses are the model (M1)–(M2), (O2), the global (O3), the
process component of the joint limit in (E2), feasibility of the fit
(`σ̂ > 0` and `D̂ ⪰ 0` with probability tending to one), and (S1), (S3),
(S4). The conditional law of the limit given `𝒰 = σ(env)` is the Markov
kernel `κ`, and the comparison is uniform over unit bounded-Lipschitz
tests in outer probability. Conditions (O1), (E1), (E3), (E4) and (S2) of
the paper are not needed by the proof and are not assumed. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal NNReal MatrixOrder Real Matrix.Norms.L2Operator

namespace ResidualProcesses
namespace SecondaryIndicator

open BoundedProcesses PrimaryCorrection GaussianLinear LMMGlobalOracle LMMIndicatorOracle
open LMMOracle GeneralProjection LMMWhitening LMMWhitenedIndicators RandomLMMKernels
open SecondaryProcesses LMMFiniteLaws LMMFiniteIndicators MixedGaussianConstruction
open RandomLMMOracle RandomLMMWhitening GaussianMatrixTransforms

/-- Transfer from the abstract secondary theorem to a secondary process
that agrees with `W# − Âᵀ S#` outside the exceptional fits. -/
theorem transfer_off_bad
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (A B : ℕ → Set Ω) (C : ℕ → Set Ω)
    (hsub : ∀ m, A m ⊆ B m ∪ C m)
    (hB : Tendsto (fun m ↦ P (B m)) atTop (𝓝 0)) (hC : Tendsto (fun m ↦ P (C m)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ P (A m)) atTop (𝓝 0) := by
  have hs := hB.add hC
  rw [add_zero] at hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ ↦ zero_le)
    (fun m ↦ (measure_mono (hsub m)).trans (measure_union_le _ _))

/-- **Theorem `thm:secondary` for `O_S` indicator processes.** -/
theorem secondary_projected_indicator
    {Ω I Eenv Ω' q : Type*} {E : ℕ → Type*} [MeasurableSpace Ω] [∀ m, MeasurableSpace (E m)]
    [MeasurableSpace Eenv] [MeasurableSpace Ω']
    [PseudoMetricSpace I] [Nonempty I] [DecidableEq I] [Fintype q] [DecidableEq q]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    [MeasurableSpace (q → BoundedPath I)] [BorelSpace (q → BoundedPath I)]
    (htot : TotallyBounded (Set.univ : Set I)) (t : I → ℝ) (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (R : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (hmD : ∀ m, Measurable (D m)) (hmR : ∀ m, Measurable (R m))
    (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Λ ΛS : (m : ℕ) → E m → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σ : (m : ℕ) → E m → ℝ) (μ : (m : ℕ) → E m → Fin (N m) → ℝ)
    (hG : ∀ m, Measurable (G m)) (hΛ : ∀ m, Measurable (Λ m))
    (hΛS : ∀ m, Measurable (ΛS m)) (hσ : ∀ m, Measurable (σ m))
    (hμ : ∀ m, Measurable (μ m))
    (hmodel : ∀ m, ∀ᵐ e ∂P.map (D m), (Λ m e).PosSemidef ∧
      (ΛS m e).transpose = ΛS m e ∧ σ m e ≠ 0 ∧
      HasGaussianLaw id (condDistrib (R m) (D m) P e) ∧
      (∀ i, (∫ r : Fin (N m) → ℝ, r i ∂condDistrib (R m) (D m) P e) = 0) ∧
      covarianceMatrix id (condDistrib (R m) (D m) P e) =
        (σ m e)^2 • relativeCovariance (G m e) (Λ m e))
    (K : Ω → I → I → ℝ) (hK : ∀ s v, Measurable (fun ω ↦ K ω s v))
    (hposK : ∀ S : Finset I, ∀ᵐ ω ∂P, (finiteCovariance (K ω) S).PosSemidef)
    (ζ : ℕ → Ω → ℝ)
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ)
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (env : Ω → Eenv) (henv : Measurable env) (κ : Kernel Eenv Ω') [IsMarkovKernel κ]
    (Glim : Ω' → BoundedPath I) (Tl : Ω' → q → ℝ) (Alim : Eenv → q → BoundedPath I)
    (hGlim : Measurable Glim) (hTl : Measurable Tl) (hAlim : Measurable Alim)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (hTsharp : ∀ m ω, Measurable (Tsharp m ω)) (ζhat : ℕ → Ω → ℝ) :
    let U := fun m ω ↦ μ m (D m ω)+predictor (G m (D m ω)) (Λ m (D m ω))
      (ΛS m (D m ω)) *ᵥ R m ω
    let Z := fun m ω ↦ ((σ m (D m ω))⁻¹ • residualMatrix (G m (D m ω))) *ᵥ R m ω
    let W := fun m ω ↦ oraclePath t (U m ω) (Z m ω)
    let Qm := fun m ω ↦ residualMatrix (G m (D m ω))
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wlead := fun m ω ξ ↦ oraclePath t (uhat m ω) (leadingMarks (Qm m ω) (Vhat m ω) ξ)
    let Wsec := fun m ω ξ ↦ oraclePath t (uhat m ω)
      (secondaryMarks (Qm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ oraclePath t (uhat m ω)
      (coefficientMarks (Qm m ω) (Xd m (D m ω)) (σhat m ω) j)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    -- (O2)
    (∀ S : Finset I, TendstoInMeasure P
      (fun m ω ↦ weightedCovariance (G m (D m ω)) (indicatorWeights (U m ω) (fun s : S ↦ t s.val)))
      atTop (fun ω ↦ finiteCovariance (K ω) S)) →
    -- (O3)
    (∀ m, ∀ᵐ ω ∂P, ∀ s v, (canonicalMetric (G m (D m ω)) (U m ω) (t s) (t v))^2 ≤
      (dist s v)^2+ζ m ω) →
    (∀ r : ℝ, 0 < r → Tendsto (fun m ↦ P {ω | r < ζ m ω}) atTop (𝓝 0)) →
    -- (E2): the process component of the joint limiting construction
    IsTightMeasureSet {((P.map env) ⊗ₘ κ).map (fun x ↦ Glim x.2)} →
    (∀ S : Finset I, TendstoInDistribution (fun m ω (s : S) ↦ W m ω s.val) atTop
      (fun x (s : S) ↦ Glim x.2 s.val) (fun _ ↦ P) ((P.map env) ⊗ₘ κ)) →
    -- feasible fit with probability tending to one
    Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0) →
    -- (S1)
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    (∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    -- (S3)
    (∀ (S : Finset I) (ε : ℝ), 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ f : BoundedContinuousFunction ((S → ℝ) × (q → ℝ)) ℝ,
        LipschitzWith 1 f ∧ (∀ z, |f z| ≤ 1) ∧
        ε < |(∫ ξ, f ((fun s : S ↦ Wlead m ω ξ s.val),Tsharp m ω ξ) ∂ν m)-
          (∫ x, f ((fun s : S ↦ Glim x s.val),Tl x) ∂κ (env ω))|}) atTop (𝓝 0)) →
    -- (S4)
    StochasticBounds.Small (fun _ ↦ P) (fun m ω ↦ Ahat m ω-Alim (env ω)) →
    (∀ᵐ e ∂(P.map env), ∀ j, UniformContinuous (fun s ↦ Alim e j s)) →
    (∀ m, ∀ᵐ ω ∂P, ∀ s v,
      secondarySemimetricSq (Qm m ω) (Vhat m ω) (uhat m ω) (t s) (t v) ≤ (dist s v)^2+ζhat m ω) →
    (∀ r : ℝ, 0 < r → Tendsto (fun m ↦ P {ω | r < ζhat m ω}) atTop (𝓝 0)) →
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ h : BoundedContinuousFunction (BoundedPath I) ℝ,
        LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (Wsec m ω ξ) ∂ν m)-
          (∫ x, h (Glim x-correction (Alim (env ω)) (Tl x)) ∂κ (env ω))|}) atTop (𝓝 0) := by
  intro U Z W Qm Vhat Wlead Wsec Ssharp Ahat ν hconv hcmp hζ htG hfin hfit hS1t hS1l hS3
    hA hAc hdom hζhat ε hε
  -- the oracle limit and its path regularity
  obtain ⟨Q₀,Y,hQ₀,hY,htY,hYuc,-,hWY⟩ := original_global_indicator_limit htot t N J P D R
    hmD hmR G Λ ΛS σ μ hG hΛ hΛS hσ hμ hmodel K hK hposK ζ hconv hcmp hζ
  have hu (m : ℕ) : Measurable (U m) :=
    (ordering_measurable (G m) (Λ m) (ΛS m) (μ m) Prod.snd
      (hG m) (hΛ m) (hΛS m) (hμ m) measurable_snd).comp ((hmD m).prodMk (hmR m))
  have hz (m : ℕ) : Measurable (Z m) :=
    (marks_measurable (G m) (σ m) Prod.snd (hG m) (hσ m) measurable_snd).comp
      ((hmD m).prodMk (hmR m))
  have hWm (m : ℕ) (i : I) : Measurable (fun ω ↦ W m ω i) :=
    oracle_coordinate_measurable t _ _ (hu m) (hz m) i
  obtain ⟨-,-,hGcont⟩ := LimitIdentification.joint_version_regular P Q₀ ((P.map env) ⊗ₘ κ)
    W hWm Y hY htY hYuc hWY (fun x ↦ Glim x.2) (hGlim.comp measurable_snd) htG hfin
  -- the abstract secondary theorem
  let Bad : ℕ → Set Ω := fun m ↦ {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}
  have habs := SecondaryTransfer.conditional_secondary_limit htot P ν env henv κ Glim Tl Alim
    hGlim hTl hAlim Wlead Ssharp Tsharp Ahat
    (fun m ω ↦ (oracle_path_continuous t (uhat m ω)).measurable.comp
      (leading_marks_continuous _ _).measurable)
    (fun m ω ↦ (root_score_continuous _ _ _ _).measurable) hTsharp
    (fun m ω s v ↦ canonicalMetric (G m (D m ω)) (uhat m ω) (t s) (t v)) ζhat Bad hfit
    (fun m ω hω K ↦ by
      have hgood : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
        by_contra h
        exact hω h
      exact leading_projected_modulus t (G m (D m ω)) (Λhat m ω) hgood.2 (uhat m ω) K)
    (fun m ↦ by
      filter_upwards [hdom m] with ω hω _ s v
      rw [← projected_semimetric_eq]
      exact hω s v)
    hζhat hA hAc hGcont hS1t hS1l hS3 ε hε
  refine transfer_off_bad P _ _ Bad ?_ habs hfit
  intro m ω hω
  by_cases hb : ω ∈ Bad m
  · exact Or.inr hb
  · left
    have hgood : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
      by_contra h
      exact hb h
    obtain ⟨h,hh,hbh,hgt⟩ := hω
    refine ⟨h,hh,hbh,?_⟩
    have heq (ξ : Fin (N m) → ℝ) : Wsec m ω ξ = Wlead m ω ξ-correction (Ahat m ω) (Ssharp m ω ξ) :=
      path_identity (oracleLinear t (uhat m ω)) _ _ _ _ _ hgood.1.ne' ξ
    simp only [heq] at hgt
    exact hgt

/-- **Theorem `thm:secondary` for the `F` indicator process.** Here the
residual transformation is the fitted inverse square root `V̂^{-1/2}`. -/
theorem secondary_whitened_indicator
    {Ω I Eenv Ω' q : Type*} {E : ℕ → Type*} [MeasurableSpace Ω] [∀ m, MeasurableSpace (E m)]
    [MeasurableSpace Eenv] [MeasurableSpace Ω']
    [PseudoMetricSpace I] [Nonempty I] [DecidableEq I] [Fintype q] [DecidableEq q]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    [MeasurableSpace (q → BoundedPath I)] [BorelSpace (q → BoundedPath I)]
    (htot : TotallyBounded (Set.univ : Set I)) (t : I → ℝ) (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (R : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (hmD : ∀ m, Measurable (D m)) (hmR : ∀ m, Measurable (R m))
    (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Λ : (m : ℕ) → E m → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σ : (m : ℕ) → E m → ℝ) (μ : (m : ℕ) → E m → Fin (N m) → ℝ)
    (hG : ∀ m, Measurable (G m)) (hΛ : ∀ m, Measurable (Λ m))
    (hσ : ∀ m, Measurable (σ m)) (hμ : ∀ m, Measurable (μ m))
    (hmodel : ∀ m, ∀ᵐ e ∂P.map (D m), (Λ m e).PosSemidef ∧ σ m e ≠ 0 ∧
      HasGaussianLaw id (condDistrib (R m) (D m) P e) ∧
      (∀ i, (∫ r : Fin (N m) → ℝ, r i ∂condDistrib (R m) (D m) P e) = 0) ∧
      covarianceMatrix id (condDistrib (R m) (D m) P e) =
        (σ m e)^2 • relativeCovariance (G m e) (Λ m e))
    (K : Ω → I → I → ℝ) (hK : ∀ s v, Measurable (fun ω ↦ K ω s v))
    (hposK : ∀ S : Finset I, ∀ᵐ ω ∂P, (finiteCovariance (K ω) S).PosSemidef)
    (ζ : ℕ → Ω → ℝ)
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ)
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (env : Ω → Eenv) (henv : Measurable env) (κ : Kernel Eenv Ω') [IsMarkovKernel κ]
    (Glim : Ω' → BoundedPath I) (Tl : Ω' → q → ℝ) (Alim : Eenv → q → BoundedPath I)
    (hGlim : Measurable Glim) (hTl : Measurable Tl) (hAlim : Measurable Alim)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (hTsharp : ∀ m ω, Measurable (Tsharp m ω)) (ζhat : ℕ → Ω → ℝ) :
    let U := fun m ω ↦ μ m (D m ω)
    let Z := fun m ω ↦ ((σ m (D m ω))⁻¹ • whitening (G m (D m ω)) (Λ m (D m ω))) *ᵥ R m ω
    let W := fun m ω ↦ oraclePath t (U m ω) (Z m ω)
    let Bm := fun m ω ↦ whitening (G m (D m ω)) (Λhat m ω)
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wlead := fun m ω ξ ↦ oraclePath t (uhat m ω) (leadingMarks (Bm m ω) (Vhat m ω) ξ)
    let Wsec := fun m ω ξ ↦ oraclePath t (uhat m ω)
      (secondaryMarks (Bm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ oraclePath t (uhat m ω)
      (coefficientMarks (Bm m ω) (Xd m (D m ω)) (σhat m ω) j)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    -- (O2)
    (∀ S : Finset I, TendstoInMeasure P
      (fun m ω ↦ let A := indicatorWeights (U m ω) (fun s : S ↦ t s.val); A*A.transpose)
      atTop (fun ω ↦ finiteCovariance (K ω) S)) →
    -- (O3)
    (∀ m, ∀ᵐ ω ∂P, ∀ s v, (whitenedMetric (U m ω) (t s) (t v))^2 ≤ (dist s v)^2+ζ m ω) →
    (∀ r : ℝ, 0 < r → Tendsto (fun m ↦ P {ω | r < ζ m ω}) atTop (𝓝 0)) →
    -- (E2): the process component of the joint limiting construction
    IsTightMeasureSet {((P.map env) ⊗ₘ κ).map (fun x ↦ Glim x.2)} →
    (∀ S : Finset I, TendstoInDistribution (fun m ω (s : S) ↦ W m ω s.val) atTop
      (fun x (s : S) ↦ Glim x.2 s.val) (fun _ ↦ P) ((P.map env) ⊗ₘ κ)) →
    -- feasible fit with probability tending to one
    Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0) →
    -- (S1)
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    (∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    -- (S3)
    (∀ (S : Finset I) (ε : ℝ), 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ f : BoundedContinuousFunction ((S → ℝ) × (q → ℝ)) ℝ,
        LipschitzWith 1 f ∧ (∀ z, |f z| ≤ 1) ∧
        ε < |(∫ ξ, f ((fun s : S ↦ Wlead m ω ξ s.val),Tsharp m ω ξ) ∂ν m)-
          (∫ x, f ((fun s : S ↦ Glim x s.val),Tl x) ∂κ (env ω))|}) atTop (𝓝 0)) →
    -- (S4)
    StochasticBounds.Small (fun _ ↦ P) (fun m ω ↦ Ahat m ω-Alim (env ω)) →
    (∀ᵐ e ∂(P.map env), ∀ j, UniformContinuous (fun s ↦ Alim e j s)) →
    (∀ m, ∀ᵐ ω ∂P, ∀ s v,
      secondarySemimetricSq (Bm m ω) (Vhat m ω) (uhat m ω) (t s) (t v) ≤ (dist s v)^2+ζhat m ω) →
    (∀ r : ℝ, 0 < r → Tendsto (fun m ↦ P {ω | r < ζhat m ω}) atTop (𝓝 0)) →
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ h : BoundedContinuousFunction (BoundedPath I) ℝ,
        LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (Wsec m ω ξ) ∂ν m)-
          (∫ x, h (Glim x-correction (Alim (env ω)) (Tl x)) ∂κ (env ω))|}) atTop (𝓝 0) := by
  intro U Z W Bm Vhat Wlead Wsec Ssharp Ahat ν hconv hcmp hζ htG hfin hfit hS1t hS1l hS3
    hA hAc hdom hζhat ε hε
  obtain ⟨Q₀,Y,hQ₀,hY,htY,hYuc,-,hWY⟩ :=
    LMMGlobalWhitened.original_global_whitened_indicator_limit htot t N J P D R
      hmD hmR G Λ σ μ hG hΛ hσ hμ hmodel K hK hposK ζ hconv hcmp hζ
  have hu (m : ℕ) : Measurable (U m) := (hμ m).comp (hmD m)
  have hz (m : ℕ) : Measurable (Z m) :=
    (whitened_marks_measurable (G m) (Λ m) (σ m) Prod.snd (hG m) (hΛ m) (hσ m)
      measurable_snd).comp ((hmD m).prodMk (hmR m))
  have hWm (m : ℕ) (i : I) : Measurable (fun ω ↦ W m ω i) :=
    oracle_coordinate_measurable t _ _ (hu m) (hz m) i
  obtain ⟨-,-,hGcont⟩ := LimitIdentification.joint_version_regular P Q₀ ((P.map env) ⊗ₘ κ)
    W hWm Y hY htY hYuc hWY (fun x ↦ Glim x.2) (hGlim.comp measurable_snd) htG hfin
  let Bad : ℕ → Set Ω := fun m ↦ {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}
  have habs := SecondaryTransfer.conditional_secondary_limit htot P ν env henv κ Glim Tl Alim
    hGlim hTl hAlim Wlead Ssharp Tsharp Ahat
    (fun m ω ↦ (oracle_path_continuous t (uhat m ω)).measurable.comp
      (leading_marks_continuous _ _).measurable)
    (fun m ω ↦ (root_score_continuous _ _ _ _).measurable) hTsharp
    (fun m ω s v ↦ whitenedMetric (uhat m ω) (t s) (t v)) ζhat Bad hfit
    (fun m ω hω K ↦ by
      have hgood : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
        by_contra h
        exact hω h
      exact leading_whitened_modulus t (G m (D m ω)) (Λhat m ω) hgood.2 (uhat m ω) K)
    (fun m ↦ by
      filter_upwards [hdom m] with ω hω hbad s v
      have hgood : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
        by_contra h
        exact hbad h
      rw [← whitened_semimetric_eq (G m (D m ω)) (Λhat m ω) hgood.2]
      exact hω s v)
    hζhat hA hAc hGcont hS1t hS1l hS3 ε hε
  refine transfer_off_bad P _ _ Bad ?_ habs hfit
  intro m ω hω
  by_cases hb : ω ∈ Bad m
  · exact Or.inr hb
  · left
    have hgood : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
      by_contra h
      exact hb h
    obtain ⟨h,hh,hbh,hgt⟩ := hω
    refine ⟨h,hh,hbh,?_⟩
    have heq (ξ : Fin (N m) → ℝ) : Wsec m ω ξ = Wlead m ω ξ-correction (Ahat m ω) (Ssharp m ω ξ) :=
      path_identity (oracleLinear t (uhat m ω)) _ _ _ _ _ hgood.1.ne' ξ
    simp only [heq] at hgt
    exact hgt

end SecondaryIndicator
end ResidualProcesses
