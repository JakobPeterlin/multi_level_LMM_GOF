import ResidualProcesses.SecondarySmooth
import ResidualProcesses.FittedGridConsistency

/-! **The normalisation `N_n` in (S1), (S4) and (P0): the secondary and consistency theorems with a
fitted, data-dependent normalising matrix.**

The base library states the secondary re-estimation error and the coefficient function with the
root-`n` normalisation built in: `rootScore = √n (β̂# − β̂)`, `coefficientMarks = (σ̂√n)⁻¹ B̂ X`.
Since 17 November 2026 the paper normalises them by a general symmetric positive definite matrix,
by default the fitted GLS information `N̂_n = (Xᵀ V̂⁻¹ X)^{1/2}`: `S# = σ̂⁻¹ N̂ (β̂# − β̂)` and
`Â(t) = n^{-1/2} N̂⁻¹ Xᵀ B̂ᵀ σ(t)`. Because `N̂_n` depends on the data, this is not an instance of
the base theorems, whose design matrix `Xd` may depend only on the design. The base proofs,
however, use the re-estimation error and the coefficient function only through the abstract
`SecondaryTransfer.conditional_secondary_limit` and `Consistency.consistency_of_secondary`, which
take them as free inputs, together with the identity `Ŵ# = W# − Âᵀ S#`. This identity is invariant
under `S ↦ M S`, `Â_j ↦ Σ_k (M⁻¹)_{kj} Â_k` for any invertible `M` (`correction_reparam`), so the theorems below are the base theorems with (S1), (S3), (S4) and (P0) stated for

  `S#' = M_n S#_root`, `Â'_j = Σ_k (M_n⁻¹)_{kj} Â_root,k`,

where `M_n`, `M_n⁻¹` (`Mn`, `Mi`, `Mi * Mn = 1`) are arbitrary random `p × p` matrices. The paper's
default is `M_n = (σ̂√n)⁻¹ N̂_n` (then `S#' = σ̂⁻¹ N̂ (β̂# − β̂)` and `Â'` has columns
`(B̂ X N̂⁻¹)_{·j}`, by symmetry of `N̂`); `M_n = I` gives the base theorems. Each theorem `X_N` below is the base theorem `X` (`SecondaryIndicator.*`, `SecondarySmooth.*`,
`Consistency.*`), with the same proof except for this one change. For the projected processes the
coefficient marks vanish (`P0.RMarks.coefficientMarks_R`), so the normalisation matters only for
the fixed-part process `F` (the `whitened` versions).
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Finset
open scoped ENNReal NNReal MatrixOrder Real Matrix.Norms.L2Operator BigOperators

namespace P0
namespace NormalisedSecondary

open ResidualProcesses BoundedProcesses PrimaryCorrection GaussianLinear LMMGlobalOracle
  LMMIndicatorOracle LMMOracle GeneralProjection LMMWhitening LMMWhitenedIndicators RandomLMMKernels
  SecondaryProcesses LMMFiniteLaws LMMFiniteIndicators MixedGaussianConstruction RandomLMMOracle
  RandomLMMWhitening GaussianMatrixTransforms SecondaryIndicator StochasticBounds Consistency
  SmoothWeights SecondarySmooth FittedGridConsistency

/-- The correction `Âᵀ S` is invariant under `S ↦ M S`, `Â_j ↦ Σ_k (M⁻¹)_{kj} Â_k`. -/
theorem correction_reparam {I q : Type*} [Fintype q] [DecidableEq q] (A : q → BoundedPath I)
    (S : q → ℝ) (M Mi : Matrix q q ℝ) (h : Mi*M = 1) :
    correction (fun j ↦ ∑ k, Mi k j • A k) (M *ᵥ S) = correction A S := by
  unfold correction
  simp only [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_smul]
  congr 1
  have hk : (Mi *ᵥ (M *ᵥ S)) k = S k := by rw [Matrix.mulVec_mulVec,h,Matrix.one_mulVec]
  rw [← hk]
  simp only [Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- `secondary_projected_indicator` with the normalisation `M_n` of (S1), (S3), (S4). -/
theorem secondary_projected_indicator_N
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
    (hTsharp : ∀ m ω, Measurable (Tsharp m ω)) (ζhat : ℕ → Ω → ℝ)
    (Mn Mi : (m : ℕ) → Ω → Matrix q q ℝ) (hMi : ∀ m ω, Mi m ω*Mn m ω = 1) :
    let U := fun m ω ↦ μ m (D m ω)+predictor (G m (D m ω)) (Λ m (D m ω))
      (ΛS m (D m ω)) *ᵥ R m ω
    let Z := fun m ω ↦ ((σ m (D m ω))⁻¹ • residualMatrix (G m (D m ω))) *ᵥ R m ω
    let W := fun m ω ↦ oraclePath t (U m ω) (Z m ω)
    let Qm := fun m ω ↦ residualMatrix (G m (D m ω))
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wlead := fun m ω ξ ↦ oraclePath t (uhat m ω) (leadingMarks (Qm m ω) (Vhat m ω) ξ)
    let Wsec := fun m ω ξ ↦ oraclePath t (uhat m ω)
      (secondaryMarks (Qm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ Mn m ω *ᵥ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ ∑ k, Mi m ω k j • oraclePath t (uhat m ω)
      (coefficientMarks (Qm m ω) (Xd m (D m ω)) (σhat m ω) k)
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
    (fun m ω ↦ ((Matrix.mulVecLin (Mn m ω)).continuous_of_finiteDimensional.comp
      (root_score_continuous _ _ _ _)).measurable) hTsharp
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
    have heq (ξ : Fin (N m) → ℝ) : Wsec m ω ξ = Wlead m ω ξ-correction (Ahat m ω) (Ssharp m ω ξ) := by
      rw [correction_reparam _ _ _ _ (hMi m ω)]
      exact path_identity (oracleLinear t (uhat m ω)) _ _ _ _ _ hgood.1.ne' ξ
    simp only [heq] at hgt
    exact hgt

/-- `secondary_whitened_indicator` with the normalisation `M_n` of (S1), (S3), (S4). -/
theorem secondary_whitened_indicator_N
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
    (hTsharp : ∀ m ω, Measurable (Tsharp m ω)) (ζhat : ℕ → Ω → ℝ)
    (Mn Mi : (m : ℕ) → Ω → Matrix q q ℝ) (hMi : ∀ m ω, Mi m ω*Mn m ω = 1) :
    let U := fun m ω ↦ μ m (D m ω)
    let Z := fun m ω ↦ ((σ m (D m ω))⁻¹ • whitening (G m (D m ω)) (Λ m (D m ω))) *ᵥ R m ω
    let W := fun m ω ↦ oraclePath t (U m ω) (Z m ω)
    let Bm := fun m ω ↦ whitening (G m (D m ω)) (Λhat m ω)
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wlead := fun m ω ξ ↦ oraclePath t (uhat m ω) (leadingMarks (Bm m ω) (Vhat m ω) ξ)
    let Wsec := fun m ω ξ ↦ oraclePath t (uhat m ω)
      (secondaryMarks (Bm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ Mn m ω *ᵥ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ ∑ k, Mi m ω k j • oraclePath t (uhat m ω)
      (coefficientMarks (Bm m ω) (Xd m (D m ω)) (σhat m ω) k)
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
    (fun m ω ↦ ((Matrix.mulVecLin (Mn m ω)).continuous_of_finiteDimensional.comp
      (root_score_continuous _ _ _ _)).measurable) hTsharp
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
    have heq (ξ : Fin (N m) → ℝ) : Wsec m ω ξ = Wlead m ω ξ-correction (Ahat m ω) (Ssharp m ω ξ) := by
      rw [correction_reparam _ _ _ _ (hMi m ω)]
      exact path_identity (oracleLinear t (uhat m ω)) _ _ _ _ _ hgood.1.ne' ξ
    simp only [heq] at hgt
    exact hgt

/-- `secondary_projected_smooth` with the normalisation `M_n` of (S1), (S3), (S4). -/
theorem secondary_projected_smooth_N (w : Weight)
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
    (hTsharp : ∀ m ω, Measurable (Tsharp m ω)) (ζhat : ℕ → Ω → ℝ)
    (Mn Mi : (m : ℕ) → Ω → Matrix q q ℝ) (hMi : ∀ m ω, Mi m ω*Mn m ω = 1) :
    let U := fun m ω ↦ μ m (D m ω)+predictor (G m (D m ω)) (Λ m (D m ω))
      (ΛS m (D m ω)) *ᵥ R m ω
    let Z := fun m ω ↦ ((σ m (D m ω))⁻¹ • residualMatrix (G m (D m ω))) *ᵥ R m ω
    let W := fun m ω ↦ SmoothMatrices.path w t (U m ω) (Z m ω)
    let Qm := fun m ω ↦ residualMatrix (G m (D m ω))
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wlead := fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω) (leadingMarks (Qm m ω) (Vhat m ω) ξ)
    let Wsec := fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω)
      (secondaryMarks (Qm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ Mn m ω *ᵥ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ ∑ k, Mi m ω k j • SmoothMatrices.path w t (uhat m ω)
      (coefficientMarks (Qm m ω) (Xd m (D m ω)) (σhat m ω) k)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    -- (O2)
    (∀ S : Finset I, TendstoInMeasure P
      (fun m ω ↦ weightedCovariance (G m (D m ω))
        (SmoothMatrices.weights w (U m ω) (fun s : S ↦ t s.val)))
      atTop (fun ω ↦ finiteCovariance (K ω) S)) →
    -- (O3)
    (∀ m, ∀ᵐ ω ∂P, ∀ s v, (SmoothMatrices.canonicalMetric w (G m (D m ω)) (U m ω) (t s) (t v))^2 ≤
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
      smoothSecondarySemimetricSq w (Qm m ω) (Vhat m ω) (uhat m ω) (t s) (t v) ≤
        (dist s v)^2+ζhat m ω) →
    (∀ r : ℝ, 0 < r → Tendsto (fun m ↦ P {ω | r < ζhat m ω}) atTop (𝓝 0)) →
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ h : BoundedContinuousFunction (BoundedPath I) ℝ,
        LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (Wsec m ω ξ) ∂ν m)-
          (∫ x, h (Glim x-correction (Alim (env ω)) (Tl x)) ∂κ (env ω))|}) atTop (𝓝 0) := by
  intro U Z W Qm Vhat Wlead Wsec Ssharp Ahat ν hconv hcmp hζ htG hfin hfit hS1t hS1l hS3
    hA hAc hdom hζhat ε hε
  -- the oracle limit and its path regularity
  obtain ⟨Q₀,Y,hQ₀,hY,htY,hYuc,-,hWY⟩ := SmoothGlobalOracle.original_global_smooth_limit w
    htot t N J P D R hmD hmR G Λ ΛS σ μ hG hΛ hΛS hσ hμ hmodel K hK hposK ζ hconv hcmp hζ
  have hu (m : ℕ) : Measurable (U m) :=
    (ordering_measurable (G m) (Λ m) (ΛS m) (μ m) Prod.snd
      (hG m) (hΛ m) (hΛS m) (hμ m) measurable_snd).comp ((hmD m).prodMk (hmR m))
  have hz (m : ℕ) : Measurable (Z m) :=
    (marks_measurable (G m) (σ m) Prod.snd (hG m) (hσ m) measurable_snd).comp
      ((hmD m).prodMk (hmR m))
  have hWm (m : ℕ) (i : I) : Measurable (fun ω ↦ W m ω i) :=
    SmoothWeights.process_measurable w _ _ (hu m) (hz m) (t i)
  obtain ⟨-,-,hGcont⟩ := LimitIdentification.joint_version_regular P Q₀ ((P.map env) ⊗ₘ κ)
    W hWm Y hY htY hYuc hWY (fun x ↦ Glim x.2) (hGlim.comp measurable_snd) htG hfin
  -- the abstract secondary theorem
  let Bad : ℕ → Set Ω := fun m ↦ {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}
  have habs := SecondaryTransfer.conditional_secondary_limit htot P ν env henv κ Glim Tl Alim
    hGlim hTl hAlim Wlead Ssharp Tsharp Ahat
    (fun m ω ↦ (smooth_path_continuous w t (uhat m ω)).measurable.comp
      (leading_marks_continuous _ _).measurable)
    (fun m ω ↦ ((Matrix.mulVecLin (Mn m ω)).continuous_of_finiteDimensional.comp
      (root_score_continuous _ _ _ _)).measurable) hTsharp
    (fun m ω s v ↦ SmoothMatrices.canonicalMetric w (G m (D m ω)) (uhat m ω) (t s) (t v)) ζhat Bad hfit
    (fun m ω hω K ↦ by
      have hgood : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
        by_contra h
        exact hω h
      exact leading_smooth_projected_modulus w t (G m (D m ω)) (Λhat m ω) hgood.2 (uhat m ω) K)
    (fun m ↦ by
      filter_upwards [hdom m] with ω hω _ s v
      rw [← smooth_projected_semimetric_eq]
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
    have heq (ξ : Fin (N m) → ℝ) : Wsec m ω ξ = Wlead m ω ξ-correction (Ahat m ω) (Ssharp m ω ξ) := by
      rw [correction_reparam _ _ _ _ (hMi m ω)]
      exact path_identity (smoothLinear w t (uhat m ω)) _ _ _ _ _ hgood.1.ne' ξ
    simp only [heq] at hgt
    exact hgt

/-- `secondary_whitened_smooth` with the normalisation `M_n` of (S1), (S3), (S4). -/
theorem secondary_whitened_smooth_N (w : Weight)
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
    (hTsharp : ∀ m ω, Measurable (Tsharp m ω)) (ζhat : ℕ → Ω → ℝ)
    (Mn Mi : (m : ℕ) → Ω → Matrix q q ℝ) (hMi : ∀ m ω, Mi m ω*Mn m ω = 1) :
    let U := fun m ω ↦ μ m (D m ω)
    let Z := fun m ω ↦ ((σ m (D m ω))⁻¹ • whitening (G m (D m ω)) (Λ m (D m ω))) *ᵥ R m ω
    let W := fun m ω ↦ SmoothMatrices.path w t (U m ω) (Z m ω)
    let Bm := fun m ω ↦ whitening (G m (D m ω)) (Λhat m ω)
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wlead := fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω) (leadingMarks (Bm m ω) (Vhat m ω) ξ)
    let Wsec := fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω)
      (secondaryMarks (Bm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ Mn m ω *ᵥ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ ∑ k, Mi m ω k j • SmoothMatrices.path w t (uhat m ω)
      (coefficientMarks (Bm m ω) (Xd m (D m ω)) (σhat m ω) k)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    -- (O2)
    (∀ S : Finset I, TendstoInMeasure P
      (fun m ω ↦ let A := SmoothMatrices.weights w (U m ω) (fun s : S ↦ t s.val); A*A.transpose)
      atTop (fun ω ↦ finiteCovariance (K ω) S)) →
    -- (O3)
    (∀ m, ∀ᵐ ω ∂P, ∀ s v, (SmoothWhitening.metric w (U m ω) (t s) (t v))^2 ≤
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
      smoothSecondarySemimetricSq w (Bm m ω) (Vhat m ω) (uhat m ω) (t s) (t v) ≤
        (dist s v)^2+ζhat m ω) →
    (∀ r : ℝ, 0 < r → Tendsto (fun m ↦ P {ω | r < ζhat m ω}) atTop (𝓝 0)) →
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ h : BoundedContinuousFunction (BoundedPath I) ℝ,
        LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (Wsec m ω ξ) ∂ν m)-
          (∫ x, h (Glim x-correction (Alim (env ω)) (Tl x)) ∂κ (env ω))|}) atTop (𝓝 0) := by
  intro U Z W Bm Vhat Wlead Wsec Ssharp Ahat ν hconv hcmp hζ htG hfin hfit hS1t hS1l hS3
    hA hAc hdom hζhat ε hε
  obtain ⟨Q₀,Y,hQ₀,hY,htY,hYuc,-,hWY⟩ :=
    SmoothGlobalWhitened.original_global_whitened_smooth_limit w htot t N J P D R
      hmD hmR G Λ σ μ hG hΛ hσ hμ hmodel K hK hposK ζ hconv hcmp hζ
  have hu (m : ℕ) : Measurable (U m) := (hμ m).comp (hmD m)
  have hz (m : ℕ) : Measurable (Z m) :=
    (whitened_marks_measurable (G m) (Λ m) (σ m) Prod.snd (hG m) (hΛ m) (hσ m)
      measurable_snd).comp ((hmD m).prodMk (hmR m))
  have hWm (m : ℕ) (i : I) : Measurable (fun ω ↦ W m ω i) :=
    SmoothWeights.process_measurable w _ _ (hu m) (hz m) (t i)
  obtain ⟨-,-,hGcont⟩ := LimitIdentification.joint_version_regular P Q₀ ((P.map env) ⊗ₘ κ)
    W hWm Y hY htY hYuc hWY (fun x ↦ Glim x.2) (hGlim.comp measurable_snd) htG hfin
  let Bad : ℕ → Set Ω := fun m ↦ {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}
  have habs := SecondaryTransfer.conditional_secondary_limit htot P ν env henv κ Glim Tl Alim
    hGlim hTl hAlim Wlead Ssharp Tsharp Ahat
    (fun m ω ↦ (smooth_path_continuous w t (uhat m ω)).measurable.comp
      (leading_marks_continuous _ _).measurable)
    (fun m ω ↦ ((Matrix.mulVecLin (Mn m ω)).continuous_of_finiteDimensional.comp
      (root_score_continuous _ _ _ _)).measurable) hTsharp
    (fun m ω s v ↦ SmoothWhitening.metric w (uhat m ω) (t s) (t v)) ζhat Bad hfit
    (fun m ω hω K ↦ by
      have hgood : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
        by_contra h
        exact hω h
      exact leading_smooth_whitened_modulus w t (G m (D m ω)) (Λhat m ω) hgood.2 (uhat m ω) K)
    (fun m ↦ by
      filter_upwards [hdom m] with ω hω hbad s v
      have hgood : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
        by_contra h
        exact hbad h
      rw [← smooth_whitened_semimetric_eq w (G m (D m ω)) (Λhat m ω) hgood.2]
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
    have heq (ξ : Fin (N m) → ℝ) : Wsec m ω ξ = Wlead m ω ξ-correction (Ahat m ω) (Ssharp m ω ξ) := by
      rw [correction_reparam _ _ _ _ (hMi m ω)]
      exact path_identity (smoothLinear w t (uhat m ω)) _ _ _ _ _ hgood.1.ne' ξ
    simp only [heq] at hgt
    exact hgt

variable {Ω I q : Type*} {E : ℕ → Type*} [MeasurableSpace Ω] [Fintype q] [DecidableEq q]

/-- `consistency_projected_indicator` with the normalisation `M_n` of (P0), (S1). -/
theorem consistency_projected_indicator_N (t : I → ℝ) (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ)
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (What Wstar : ℕ → Ω → BoundedPath I) (mfun : ℕ → Ω → I → ℝ) (tn : ℕ → Ω → I)
    (c : ℝ) (hc : 0 < c)
    (Mn Mi : (m : ℕ) → Ω → Matrix q q ℝ) (hMi : ∀ m ω, Mi m ω*Mn m ω = 1) :
    let Qm := fun m ω ↦ residualMatrix (G m (D m ω))
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wsec := fun m ω ξ ↦ oraclePath t (uhat m ω)
      (secondaryMarks (Qm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ Mn m ω *ᵥ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ ∑ k, Mi m ω k j • oraclePath t (uhat m ω)
      (coefficientMarks (Qm m ω) (Xd m (D m ω)) (σhat m ω) k)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    -- (S0)
    Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0) →
    -- (P0)
    Bounded (fun _ ↦ P) Ahat →
    -- (S1)
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    (∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    -- growing sample and (P1)–(P3)
    Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop →
    Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0)) →
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      ν m {ξ | ‖What m ω‖ ≤ ‖Wsec m ω ξ‖}}) atTop (𝓝 0) := by
  intro Qm Vhat Wsec Ssharp Ahat ν hfit hA hS1t hS1l hN hP1 hP2 hP3
  let Bad : ℕ → Set Ω := fun m ↦ {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}
  have hgood (m : ℕ) (ω : Ω) (hω : ω ∉ Bad m) : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
    by_contra h
    exact hω h
  exact consistency_of_secondary P N
    (fun m ω ξ ↦ oraclePath t (uhat m ω) (leadingMarks (Qm m ω) (Vhat m ω) ξ))
    Wsec Ahat Ssharp Tsharp Bad What Wstar mfun tn c hc hfit
    (fun m ω hω K ↦ AnchoredSupremum.leading_projected_sup_tail t (G m (D m ω)) (Λhat m ω)
      (hgood m ω hω).2 (uhat m ω) K)
    (fun m ω hω ξ ↦ by
      rw [correction_reparam _ _ _ _ (hMi m ω)]
      exact path_identity (oracleLinear t (uhat m ω)) _ _ _ _ _ (hgood m ω hω).1.ne' ξ)
    hA hS1t hS1l hN hP1 hP2 hP3

/-- `consistency_whitened_indicator` with the normalisation `M_n` of (P0), (S1). -/
theorem consistency_whitened_indicator_N (t : I → ℝ) (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ)
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (What Wstar : ℕ → Ω → BoundedPath I) (mfun : ℕ → Ω → I → ℝ) (tn : ℕ → Ω → I)
    (c : ℝ) (hc : 0 < c)
    (Mn Mi : (m : ℕ) → Ω → Matrix q q ℝ) (hMi : ∀ m ω, Mi m ω*Mn m ω = 1) :
    let Bm := fun m ω ↦ whitening (G m (D m ω)) (Λhat m ω)
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wsec := fun m ω ξ ↦ oraclePath t (uhat m ω)
      (secondaryMarks (Bm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ Mn m ω *ᵥ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ ∑ k, Mi m ω k j • oraclePath t (uhat m ω)
      (coefficientMarks (Bm m ω) (Xd m (D m ω)) (σhat m ω) k)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0) →
    Bounded (fun _ ↦ P) Ahat →
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    (∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop →
    Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0)) →
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      ν m {ξ | ‖What m ω‖ ≤ ‖Wsec m ω ξ‖}}) atTop (𝓝 0) := by
  intro Bm Vhat Wsec Ssharp Ahat ν hfit hA hS1t hS1l hN hP1 hP2 hP3
  let Bad : ℕ → Set Ω := fun m ↦ {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}
  have hgood (m : ℕ) (ω : Ω) (hω : ω ∉ Bad m) : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
    by_contra h
    exact hω h
  exact consistency_of_secondary P N
    (fun m ω ξ ↦ oraclePath t (uhat m ω) (leadingMarks (Bm m ω) (Vhat m ω) ξ))
    Wsec Ahat Ssharp Tsharp Bad What Wstar mfun tn c hc hfit
    (fun m ω hω K ↦ AnchoredSupremum.leading_whitened_sup_tail t (G m (D m ω)) (Λhat m ω)
      (hgood m ω hω).2 (uhat m ω) K)
    (fun m ω hω ξ ↦ by
      rw [correction_reparam _ _ _ _ (hMi m ω)]
      exact path_identity (oracleLinear t (uhat m ω)) _ _ _ _ _ (hgood m ω hω).1.ne' ξ)
    hA hS1t hS1l hN hP1 hP2 hP3

/-- `consistency_projected_smooth` with the normalisation `M_n` of (P0), (S1). -/
theorem consistency_projected_smooth_N (w : Weight) (t : I → ℝ) (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ)
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (What Wstar : ℕ → Ω → BoundedPath I) (mfun : ℕ → Ω → I → ℝ) (tn : ℕ → Ω → I)
    (c : ℝ) (hc : 0 < c)
    (Mn Mi : (m : ℕ) → Ω → Matrix q q ℝ) (hMi : ∀ m ω, Mi m ω*Mn m ω = 1) :
    let Qm := fun m ω ↦ residualMatrix (G m (D m ω))
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wsec := fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω)
      (secondaryMarks (Qm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ Mn m ω *ᵥ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ ∑ k, Mi m ω k j • SmoothMatrices.path w t (uhat m ω)
      (coefficientMarks (Qm m ω) (Xd m (D m ω)) (σhat m ω) k)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0) →
    Bounded (fun _ ↦ P) Ahat →
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    (∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop →
    Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0)) →
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      ν m {ξ | ‖What m ω‖ ≤ ‖Wsec m ω ξ‖}}) atTop (𝓝 0) := by
  intro Qm Vhat Wsec Ssharp Ahat ν hfit hA hS1t hS1l hN hP1 hP2 hP3
  let Bad : ℕ → Set Ω := fun m ↦ {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}
  have hgood (m : ℕ) (ω : Ω) (hω : ω ∉ Bad m) : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
    by_contra h
    exact hω h
  exact consistency_of_secondary P N
    (fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω) (leadingMarks (Qm m ω) (Vhat m ω) ξ))
    Wsec Ahat Ssharp Tsharp Bad What Wstar mfun tn c hc hfit
    (fun m ω hω K ↦ AnchoredSupremum.leading_smooth_projected_sup_tail w t (G m (D m ω))
      (Λhat m ω) (hgood m ω hω).2 (uhat m ω) K)
    (fun m ω hω ξ ↦ by
      rw [correction_reparam _ _ _ _ (hMi m ω)]
      exact path_identity (SecondarySmooth.smoothLinear w t (uhat m ω)) _ _ _ _ _
        (hgood m ω hω).1.ne' ξ)
    hA hS1t hS1l hN hP1 hP2 hP3

/-- `consistency_whitened_smooth` with the normalisation `M_n` of (P0), (S1). -/
theorem consistency_whitened_smooth_N (w : Weight) (t : I → ℝ) (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ)
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (What Wstar : ℕ → Ω → BoundedPath I) (mfun : ℕ → Ω → I → ℝ) (tn : ℕ → Ω → I)
    (c : ℝ) (hc : 0 < c)
    (Mn Mi : (m : ℕ) → Ω → Matrix q q ℝ) (hMi : ∀ m ω, Mi m ω*Mn m ω = 1) :
    let Bm := fun m ω ↦ whitening (G m (D m ω)) (Λhat m ω)
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wsec := fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω)
      (secondaryMarks (Bm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ Mn m ω *ᵥ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ ∑ k, Mi m ω k j • SmoothMatrices.path w t (uhat m ω)
      (coefficientMarks (Bm m ω) (Xd m (D m ω)) (σhat m ω) k)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0) →
    Bounded (fun _ ↦ P) Ahat →
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    (∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop →
    Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0)) →
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      ν m {ξ | ‖What m ω‖ ≤ ‖Wsec m ω ξ‖}}) atTop (𝓝 0) := by
  intro Bm Vhat Wsec Ssharp Ahat ν hfit hA hS1t hS1l hN hP1 hP2 hP3
  let Bad : ℕ → Set Ω := fun m ↦ {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}
  have hgood (m : ℕ) (ω : Ω) (hω : ω ∉ Bad m) : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
    by_contra h
    exact hω h
  exact consistency_of_secondary P N
    (fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω) (leadingMarks (Bm m ω) (Vhat m ω) ξ))
    Wsec Ahat Ssharp Tsharp Bad What Wstar mfun tn c hc hfit
    (fun m ω hω K ↦ AnchoredSupremum.leading_smooth_whitened_sup_tail w t (G m (D m ω))
      (Λhat m ω) (hgood m ω hω).2 (uhat m ω) K)
    (fun m ω hω ξ ↦ by
      rw [correction_reparam _ _ _ _ (hMi m ω)]
      exact path_identity (SecondarySmooth.smoothLinear w t (uhat m ω)) _ _ _ _ _
        (hgood m ω hω).1.ne' ξ)
    hA hS1t hS1l hN hP1 hP2 hP3


/-- `FittedGridConsistency.grid_consistency_projected_smooth` (the implemented statistic `K_n`) with the normalisation `M_n` of
(P0), (S1). -/
theorem grid_consistency_projected_smooth_N (w : Weight) (t : I → ℝ) (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ)
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (What Wstar : ℕ → Ω → BoundedPath I) (mfun : ℕ → Ω → I → ℝ) (tn : ℕ → Ω → I)
    (grid : (m : ℕ) → Ω → Fin (N m) → I) (index : (m : ℕ) → Ω → Fin (N m))
    (c : ℝ) (hc : 0 < c)
    (Mn Mi : (m : ℕ) → Ω → Matrix q q ℝ) (hMi : ∀ m ω, Mi m ω*Mn m ω = 1) :
    let Qm := fun m ω ↦ residualMatrix (G m (D m ω))
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wsec := fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω)
      (secondaryMarks (Qm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ Mn m ω *ᵥ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ ∑ k, Mi m ω k j • SmoothMatrices.path w t (uhat m ω)
      (coefficientMarks (Qm m ω) (Xd m (D m ω)) (σhat m ω) k)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    -- (S0)
    Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0) →
    -- (P0)
    Bounded (fun _ ↦ P) Ahat →
    -- (S1)
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    (∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    -- growing sample and (P1)–(P3)
    Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop →
    Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0)) →
    -- (P1-G)
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |What m ω (grid m ω (index m ω))-What m ω (tn m ω)|/Real.sqrt (N m)})
      atTop (𝓝 0)) →
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      ν m {ξ | ‖gridValues (What m ω) (grid m ω)‖ ≤
        ‖gridValues (Wsec m ω ξ) (grid m ω)‖}}) atTop (𝓝 0) := by
  intro Qm Vhat Wsec Ssharp Ahat ν hfit hA hS1t hS1l hN hP1 hP2 hP3 hG
  let Bad : ℕ → Set Ω := fun m ↦ {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}
  have hgood (m : ℕ) (ω : Ω) (hω : ω ∉ Bad m) : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
    by_contra h
    exact hω h
  exact grid_consistency_of_secondary P N
    (fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω) (leadingMarks (Qm m ω) (Vhat m ω) ξ))
    Wsec Ahat Ssharp Tsharp Bad What Wstar mfun tn grid index c hc hfit
    (fun m ω hω K ↦ AnchoredSupremum.leading_smooth_projected_sup_tail w t (G m (D m ω))
      (Λhat m ω) (hgood m ω hω).2 (uhat m ω) K)
    (fun m ω hω ξ ↦ by
      rw [correction_reparam _ _ _ _ (hMi m ω)]
      exact path_identity (SecondarySmooth.smoothLinear w t (uhat m ω)) _ _ _ _ _
        (hgood m ω hω).1.ne' ξ)
    hA hS1t hS1l hN hP1 hP2 hP3 hG

/-- `FittedGridConsistency.grid_consistency_whitened_smooth` (the implemented statistic `K_n`) with the normalisation `M_n` of
(P0), (S1). -/
theorem grid_consistency_whitened_smooth_N (w : Weight) (t : I → ℝ) (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ)
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (What Wstar : ℕ → Ω → BoundedPath I) (mfun : ℕ → Ω → I → ℝ) (tn : ℕ → Ω → I)
    (grid : (m : ℕ) → Ω → Fin (N m) → I) (index : (m : ℕ) → Ω → Fin (N m))
    (c : ℝ) (hc : 0 < c)
    (Mn Mi : (m : ℕ) → Ω → Matrix q q ℝ) (hMi : ∀ m ω, Mi m ω*Mn m ω = 1) :
    let Bm := fun m ω ↦ whitening (G m (D m ω)) (Λhat m ω)
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wsec := fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω)
      (secondaryMarks (Bm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ Mn m ω *ᵥ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ ∑ k, Mi m ω k j • SmoothMatrices.path w t (uhat m ω)
      (coefficientMarks (Bm m ω) (Xd m (D m ω)) (σhat m ω) k)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0) →
    Bounded (fun _ ↦ P) Ahat →
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    (∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    Tendsto (fun m ↦ Real.sqrt (N m)) atTop atTop →
    Tendsto (fun m ↦ P {ω | |mfun m ω (tn m ω)| < c}) atTop (𝓝 0) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |Wstar m ω (tn m ω)/Real.sqrt (N m)-mfun m ω (tn m ω)|}) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < ‖What m ω-Wstar m ω‖/Real.sqrt (N m)}) atTop (𝓝 0)) →
    (∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ε < |What m ω (grid m ω (index m ω))-What m ω (tn m ω)|/Real.sqrt (N m)})
      atTop (𝓝 0)) →
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω | ENNReal.ofReal ε <
      ν m {ξ | ‖gridValues (What m ω) (grid m ω)‖ ≤
        ‖gridValues (Wsec m ω ξ) (grid m ω)‖}}) atTop (𝓝 0) := by
  intro Bm Vhat Wsec Ssharp Ahat ν hfit hA hS1t hS1l hN hP1 hP2 hP3 hG
  let Bad : ℕ → Set Ω := fun m ↦ {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}
  have hgood (m : ℕ) (ω : Ω) (hω : ω ∉ Bad m) : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
    by_contra h
    exact hω h
  exact grid_consistency_of_secondary P N
    (fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω) (leadingMarks (Bm m ω) (Vhat m ω) ξ))
    Wsec Ahat Ssharp Tsharp Bad What Wstar mfun tn grid index c hc hfit
    (fun m ω hω K ↦ AnchoredSupremum.leading_smooth_whitened_sup_tail w t (G m (D m ω))
      (Λhat m ω) (hgood m ω hω).2 (uhat m ω) K)
    (fun m ω hω ξ ↦ by
      rw [correction_reparam _ _ _ _ (hMi m ω)]
      exact path_identity (SecondarySmooth.smoothLinear w t (uhat m ω)) _ _ _ _ _
        (hgood m ω hω).1.ne' ξ)
    hA hS1t hS1l hN hP1 hP2 hP3 hG

/-- The secondary path identity `Ŵ# = W# − Â'ᵀ S#'` in the normalisation `M_n`, for any linear path
map: with it the abstract joint secondary theorem `JointScaleCorollary.secondary_joint_deterministic`
(which takes the re-estimation error and the coefficient function as free inputs) applies to
`S#' = M_n S#_root` and the reparametrised coefficient function (the joint statement of
`prop:minp-scales` in the `N̂_n` form). -/
theorem path_identity_N {n : ℕ} {I : Type*} (L : (Fin n → ℝ) →ₗ[ℝ] BoundedPath I)
    (B : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) q ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (β : q → ℝ) (σ : ℝ) (hσ : σ ≠ 0) (ξ : Fin n → ℝ)
    (M Mi : Matrix q q ℝ) (hMi : Mi*M = 1) :
    L (secondaryMarks B X V β σ ξ) =
      L (leadingMarks B V ξ)-correction (fun j ↦ ∑ k, Mi k j • L (coefficientMarks B X σ k))
        (M *ᵥ rootScore X V β σ ξ) := by
  rw [correction_reparam _ _ _ _ hMi]
  exact path_identity L B X V β σ hσ ξ

end NormalisedSecondary
end P0
