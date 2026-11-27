import ResidualProcesses.EstimatedProcesses
import ResidualProcesses.SecondarySmooth
import ResidualProcesses.SmoothLocalizedOracle
import ResidualProcesses.SmoothLocalizedWhitened

/-! **Theorem `thm:estimated` (smooth weights, finite λ)**: the estimated
smooth-weight processes, assembled from the model, (O2), (O3) or (O3-L),
(E1) and (E2)–(E4), all for finite λ, for the paper's actual smooth
feasible process, coefficient
function `A_{n,λ}` and plug-in remainders `R_{n,λ,ord}`, `R_{n,λ,cov}`.
The smooth oracle limit is supplied by the smooth oracle theorem. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal NNReal MatrixOrder Real Matrix.Norms.L2Operator

namespace ResidualProcesses
namespace EstimatedSmooth

open BoundedProcesses PrimaryCorrection LMMGlobalOracle LMMIndicatorOracle LMMOracle
open GeneralProjection LMMWhitening LMMWhitenedIndicators SecondaryProcesses LMMFiniteLaws
open LMMFiniteIndicators MixedGaussianConstruction RandomLMMOracle RandomLMMWhitening
open GaussianMatrixTransforms StochasticBounds ProjectionMeasurability EstimatedProcesses
open SecondarySmooth

/-- **Theorem `thm:estimated`** (finite λ) for `O_S` smooth-weight processes
under the global condition (O3). -/
theorem estimated_projected_smooth
    (w : SmoothWeights.Weight) {Ω I Ω' q : Type*} {E : ℕ → Type*} [MeasurableSpace Ω] [∀ m, MeasurableSpace (E m)]
    [MeasurableSpace Ω'] [PseudoMetricSpace I] [Nonempty I] [DecidableEq I]
    [Fintype q] [DecidableEq q]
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
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ) (hXd : ∀ m, Measurable (Xd m))
    (dhat : (m : ℕ) → Ω → q → ℝ) (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (T : ℕ → Ω → q → ℝ) (hTm : ∀ m, Measurable (T m))
    (A : Ω → q → BoundedPath I) (hA : Measurable A) (htA : IsTightMeasureSet {P.map A})
    (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (Gl : Ω' → BoundedPath I) (Alim : Ω' → q → BoundedPath I) (Tlim : Ω' → q → ℝ)
    (hGl : Measurable Gl) (hAlim : Measurable Alim) (hTlim : Measurable Tlim)
    (htGl : IsTightMeasureSet {Q'.map Gl}) (htAlim : IsTightMeasureSet {Q'.map Alim}) :
    let U := fun m ω ↦ μ m (D m ω)+predictor (G m (D m ω)) (Λ m (D m ω))
      (ΛS m (D m ω)) *ᵥ R m ω
    let Z := fun m ω ↦ ((σ m (D m ω))⁻¹ • residualMatrix (G m (D m ω))) *ᵥ R m ω
    let W := fun m ω ↦ SmoothMatrices.path w t (U m ω) (Z m ω)
    let Bm := fun m ω ↦ residualMatrix (G m (D m ω))
    let rhat := fun m ω ↦ R m ω-Xd m (D m ω) *ᵥ dhat m ω
    let ebar := fun m ω ↦ (σ m (D m ω))⁻¹ • (Bm m ω *ᵥ rhat m ω)
    let fitted := fun m ω ↦ SmoothMatrices.path w t (uhat m ω) ((σhat m ω)⁻¹ • (Bm m ω *ᵥ rhat m ω))
    let An := fun m ω j ↦ SmoothMatrices.path w t (U m ω)
      (coefficientMarks (Bm m ω) (Xd m (D m ω)) (σ m (D m ω)) j)
    let Rord := fun m ω ↦ SmoothMatrices.path w t (uhat m ω) (ebar m ω)-SmoothMatrices.path w t (U m ω) (ebar m ω)
    let Rcov := fun m ω ↦ SmoothMatrices.path w t (uhat m ω)
      (((σhat m ω)⁻¹ • Bm m ω-(σ m (D m ω))⁻¹ • Bm m ω) *ᵥ rhat m ω)
    let rootError := fun m ω ↦ Real.sqrt (N m) • dhat m ω
    -- (O2)
    (∀ S : Finset I, TendstoInMeasure P
      (fun m ω ↦ weightedCovariance (G m (D m ω)) (SmoothMatrices.weights w (U m ω) (fun s : S ↦ t s.val)))
      atTop (fun ω ↦ finiteCovariance (K ω) S)) →
    -- (O3)
    (∀ m, ∀ᵐ ω ∂P, ∀ s v, (SmoothMatrices.canonicalMetric w (G m (D m ω)) (U m ω) (t s) (t v))^2 ≤
      (dist s v)^2+ζ m ω) →
    (∀ r : ℝ, 0 < r → Tendsto (fun m ↦ P {ω | r < ζ m ω}) atTop (𝓝 0)) →
    -- (E1)
    TendstoInDistribution T atTop Tlim (fun _ ↦ P) Q' →
    Small (fun _ ↦ P) (fun m ω ↦ rootError m ω-T m ω) →
    -- (E2)
    Small (fun _ ↦ P) (fun m ω ↦ An m ω-A ω) →
    (∀ S : Finset I, TendstoInDistribution
      (fun m ω ↦ ((fun s : S ↦ W m ω s.val), T m ω, (fun (s : S) j ↦ An m ω j s.val))) atTop
      (fun ω ↦ ((fun s : S ↦ Gl ω s.val), Tlim ω, (fun (s : S) j ↦ Alim ω j s.val)))
      (fun _ ↦ P) Q') →
    -- (E3) and (E4)
    Small (fun _ ↦ P) Rord → Small (fun _ ↦ P) Rcov →
    ∃ Y : Ω' → BoundedPath I,
      Measurable Y ∧ IsTightMeasureSet {Q'.map Y} ∧
      Y =ᵐ[Q'] (fun ω ↦ Gl ω-correction (Alim ω) (Tlim ω)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto
        (fun m ↦ P {ω | ε < dist (fitted m ω) (W m ω-correction (A ω) (T m ω))}) atTop (𝓝 0)) ∧
      ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
        Tendsto (fun m ↦ OuterWeakConvergence.boundedUpperMean P (fitted m) f) atTop
          (𝓝 (∫ ω, f (Y ω) ∂Q')) := by
  intro U Z W Bm rhat ebar fitted An Rord Rcov rootError hconv hcmp hζ hT hroot hAn hjoint
    hord hcov
  obtain ⟨Q₀,Y,hQ₀,hY,htY,-,-,hWY⟩ := SmoothGlobalOracle.original_global_smooth_limit w htot t N J P D R
    hmD hmR G Λ ΛS σ μ hG hΛ hΛS hσ hμ hmodel K hK hposK ζ hconv hcmp hζ
  have hu (m : ℕ) : Measurable (U m) :=
    (ordering_measurable (G m) (Λ m) (ΛS m) (μ m) Prod.snd
      (hG m) (hΛ m) (hΛS m) (hμ m) measurable_snd).comp ((hmD m).prodMk (hmR m))
  have hz (m : ℕ) : Measurable (Z m) :=
    (marks_measurable (G m) (σ m) Prod.snd (hG m) (hσ m) measurable_snd).comp
      ((hmD m).prodMk (hmR m))
  have hWm (m : ℕ) (i : I) : Measurable (fun ω ↦ W m ω i) :=
    SmoothWeights.process_measurable w _ _ (hu m) (hz m) (t i)
  have hAnm (m : ℕ) (j : q) (i : I) : Measurable (fun ω ↦ An m ω j i) :=
    SmoothWeights.process_measurable w _ _ (hu m)
      (coefficient_marks_measurable _ _ _ (residual_matrix_measurable.comp ((hG m).comp (hmD m)))
        ((hXd m).comp (hmD m)) ((hσ m).comp (hmD m)) j) (t i)
  apply estimated_of_oracle_limit P Q₀ Q' W fitted Rord Rcov An A rootError T Gl Alim Tlim
    Y hY htY hWY hWm hAnm hTm hA hGl hAlim hTlim htA htGl htAlim hT hroot hAn hjoint hord hcov
  intro m ω
  have h := feasible_identity (smoothLinear w t (U m ω)) (smoothLinear w t (uhat m ω))
    (Bm m ω) (Bm m ω) (Xd m (D m ω)) (σ m (D m ω)) (σhat m ω) (R m ω) (dhat m ω)
  have hZ : Z m ω = (σ m (D m ω))⁻¹ • (Bm m ω *ᵥ R m ω) := Matrix.smul_mulVec _ _ _
  change _ = _ at h
  simp only [fitted,W,hZ,Rord,Rcov,An,rootError,ebar,rhat]
  exact h

/-- **Theorem `thm:estimated`** (finite λ) for the `F` smooth-weight process
under the global condition (O3). The fitted transformation is `V̂^{-1/2}`. -/
theorem estimated_whitened_smooth
    (w : SmoothWeights.Weight) {Ω I Ω' q : Type*} {E : ℕ → Type*} [MeasurableSpace Ω] [∀ m, MeasurableSpace (E m)]
    [MeasurableSpace Ω'] [PseudoMetricSpace I] [Nonempty I] [DecidableEq I]
    [Fintype q] [DecidableEq q]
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
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ) (hXd : ∀ m, Measurable (Xd m))
    (dhat : (m : ℕ) → Ω → q → ℝ) (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (T : ℕ → Ω → q → ℝ) (hTm : ∀ m, Measurable (T m))
    (A : Ω → q → BoundedPath I) (hA : Measurable A) (htA : IsTightMeasureSet {P.map A})
    (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (Gl : Ω' → BoundedPath I) (Alim : Ω' → q → BoundedPath I) (Tlim : Ω' → q → ℝ)
    (hGl : Measurable Gl) (hAlim : Measurable Alim) (hTlim : Measurable Tlim)
    (htGl : IsTightMeasureSet {Q'.map Gl}) (htAlim : IsTightMeasureSet {Q'.map Alim}) :
    let U := fun m ω ↦ μ m (D m ω)
    let Z := fun m ω ↦ ((σ m (D m ω))⁻¹ • whitening (G m (D m ω)) (Λ m (D m ω))) *ᵥ R m ω
    let W := fun m ω ↦ SmoothMatrices.path w t (U m ω) (Z m ω)
    let Bm := fun m ω ↦ whitening (G m (D m ω)) (Λ m (D m ω))
    let Bh := fun m ω ↦ whitening (G m (D m ω)) (Λhat m ω)
    let rhat := fun m ω ↦ R m ω-Xd m (D m ω) *ᵥ dhat m ω
    let ebar := fun m ω ↦ (σ m (D m ω))⁻¹ • (Bm m ω *ᵥ rhat m ω)
    let fitted := fun m ω ↦ SmoothMatrices.path w t (uhat m ω) ((σhat m ω)⁻¹ • (Bh m ω *ᵥ rhat m ω))
    let An := fun m ω j ↦ SmoothMatrices.path w t (U m ω)
      (coefficientMarks (Bm m ω) (Xd m (D m ω)) (σ m (D m ω)) j)
    let Rord := fun m ω ↦ SmoothMatrices.path w t (uhat m ω) (ebar m ω)-SmoothMatrices.path w t (U m ω) (ebar m ω)
    let Rcov := fun m ω ↦ SmoothMatrices.path w t (uhat m ω)
      (((σhat m ω)⁻¹ • Bh m ω-(σ m (D m ω))⁻¹ • Bm m ω) *ᵥ rhat m ω)
    let rootError := fun m ω ↦ Real.sqrt (N m) • dhat m ω
    -- (O2)
    (∀ S : Finset I, TendstoInMeasure P
      (fun m ω ↦ let A := SmoothMatrices.weights w (U m ω) (fun s : S ↦ t s.val); A*A.transpose)
      atTop (fun ω ↦ finiteCovariance (K ω) S)) →
    -- (O3)
    (∀ m, ∀ᵐ ω ∂P, ∀ s v, (SmoothWhitening.metric w (U m ω) (t s) (t v))^2 ≤ (dist s v)^2+ζ m ω) →
    (∀ r : ℝ, 0 < r → Tendsto (fun m ↦ P {ω | r < ζ m ω}) atTop (𝓝 0)) →
    -- (E1)
    TendstoInDistribution T atTop Tlim (fun _ ↦ P) Q' →
    Small (fun _ ↦ P) (fun m ω ↦ rootError m ω-T m ω) →
    -- (E2)
    Small (fun _ ↦ P) (fun m ω ↦ An m ω-A ω) →
    (∀ S : Finset I, TendstoInDistribution
      (fun m ω ↦ ((fun s : S ↦ W m ω s.val), T m ω, (fun (s : S) j ↦ An m ω j s.val))) atTop
      (fun ω ↦ ((fun s : S ↦ Gl ω s.val), Tlim ω, (fun (s : S) j ↦ Alim ω j s.val)))
      (fun _ ↦ P) Q') →
    -- (E3) and (E4)
    Small (fun _ ↦ P) Rord → Small (fun _ ↦ P) Rcov →
    ∃ Y : Ω' → BoundedPath I,
      Measurable Y ∧ IsTightMeasureSet {Q'.map Y} ∧
      Y =ᵐ[Q'] (fun ω ↦ Gl ω-correction (Alim ω) (Tlim ω)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto
        (fun m ↦ P {ω | ε < dist (fitted m ω) (W m ω-correction (A ω) (T m ω))}) atTop (𝓝 0)) ∧
      ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
        Tendsto (fun m ↦ OuterWeakConvergence.boundedUpperMean P (fitted m) f) atTop
          (𝓝 (∫ ω, f (Y ω) ∂Q')) := by
  intro U Z W Bm Bh rhat ebar fitted An Rord Rcov rootError hconv hcmp hζ hT hroot hAn hjoint
    hord hcov
  obtain ⟨Q₀,Y,hQ₀,hY,htY,-,-,hWY⟩ :=
    SmoothGlobalWhitened.original_global_whitened_smooth_limit w htot t N J P D R
      hmD hmR G Λ σ μ hG hΛ hσ hμ hmodel K hK hposK ζ hconv hcmp hζ
  have hu (m : ℕ) : Measurable (U m) := (hμ m).comp (hmD m)
  have hz (m : ℕ) : Measurable (Z m) :=
    (whitened_marks_measurable (G m) (Λ m) (σ m) Prod.snd (hG m) (hΛ m) (hσ m)
      measurable_snd).comp ((hmD m).prodMk (hmR m))
  have hWm (m : ℕ) (i : I) : Measurable (fun ω ↦ W m ω i) :=
    SmoothWeights.process_measurable w _ _ (hu m) (hz m) (t i)
  have hAnm (m : ℕ) (j : q) (i : I) : Measurable (fun ω ↦ An m ω j i) :=
    SmoothWeights.process_measurable w _ _ (hu m)
      (coefficient_marks_measurable _ _ _ ((whitening_measurable (G m) (Λ m) (hG m) (hΛ m)).comp (hmD m))
        ((hXd m).comp (hmD m)) ((hσ m).comp (hmD m)) j) (t i)
  apply estimated_of_oracle_limit P Q₀ Q' W fitted Rord Rcov An A rootError T Gl Alim Tlim
    Y hY htY hWY hWm hAnm hTm hA hGl hAlim hTlim htA htGl htAlim hT hroot hAn hjoint hord hcov
  intro m ω
  have h := feasible_identity (smoothLinear w t (U m ω)) (smoothLinear w t (uhat m ω))
    (Bm m ω) (Bh m ω) (Xd m (D m ω)) (σ m (D m ω)) (σhat m ω) (R m ω) (dhat m ω)
  have hZ : Z m ω = (σ m (D m ω))⁻¹ • (Bm m ω *ᵥ R m ω) := Matrix.smul_mulVec _ _ _
  change _ = _ at h
  simp only [fitted,W,hZ,Rord,Rcov,An,rootError,ebar,rhat]
  exact h

/-- **Theorem `thm:estimated`** (finite λ) for `O_S` smooth-weight processes
under the localized condition (O3-L). -/
theorem estimated_projected_smooth_localized
    (w : SmoothWeights.Weight) {Ω I Ω' q : Type*} {E : ℕ → Type*} [MeasurableSpace Ω] [∀ m, MeasurableSpace (E m)]
    [MeasurableSpace Ω'] [Nonempty I] [DecidableEq I]
    {Tg : ℕ → Type*} [∀ k, PseudoMetricSpace (Tg k)]
    [Fintype q] [DecidableEq q]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    [MeasurableSpace (q → BoundedPath I)] [BorelSpace (q → BoundedPath I)]
    (htot : ∀ k, TotallyBounded (Set.univ : Set (Tg k))) (jg : ∀ k, I → Tg k)
    (t : I → ℝ) (N J : ℕ → ℕ)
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
    (γ : ℕ → ℝ) (hγ : Tendsto γ atTop (𝓝 0))
    (Ev : ℕ → ℕ → Set Ω) (ζ : ℕ → ℕ → Ω → ℝ)
    (hbad : ∀ k, limsup (fun m ↦ P (Ev k m)ᶜ) atTop ≤ ENNReal.ofReal (γ k))
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ) (hXd : ∀ m, Measurable (Xd m))
    (dhat : (m : ℕ) → Ω → q → ℝ) (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (T : ℕ → Ω → q → ℝ) (hTm : ∀ m, Measurable (T m))
    (A : Ω → q → BoundedPath I) (hA : Measurable A) (htA : IsTightMeasureSet {P.map A})
    (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (Gl : Ω' → BoundedPath I) (Alim : Ω' → q → BoundedPath I) (Tlim : Ω' → q → ℝ)
    (hGl : Measurable Gl) (hAlim : Measurable Alim) (hTlim : Measurable Tlim)
    (htGl : IsTightMeasureSet {Q'.map Gl}) (htAlim : IsTightMeasureSet {Q'.map Alim}) :
    let U := fun m ω ↦ μ m (D m ω)+predictor (G m (D m ω)) (Λ m (D m ω))
      (ΛS m (D m ω)) *ᵥ R m ω
    let Z := fun m ω ↦ ((σ m (D m ω))⁻¹ • residualMatrix (G m (D m ω))) *ᵥ R m ω
    let W := fun m ω ↦ SmoothMatrices.path w t (U m ω) (Z m ω)
    let Bm := fun m ω ↦ residualMatrix (G m (D m ω))
    let rhat := fun m ω ↦ R m ω-Xd m (D m ω) *ᵥ dhat m ω
    let ebar := fun m ω ↦ (σ m (D m ω))⁻¹ • (Bm m ω *ᵥ rhat m ω)
    let fitted := fun m ω ↦ SmoothMatrices.path w t (uhat m ω) ((σhat m ω)⁻¹ • (Bm m ω *ᵥ rhat m ω))
    let An := fun m ω j ↦ SmoothMatrices.path w t (U m ω)
      (coefficientMarks (Bm m ω) (Xd m (D m ω)) (σ m (D m ω)) j)
    let Rord := fun m ω ↦ SmoothMatrices.path w t (uhat m ω) (ebar m ω)-SmoothMatrices.path w t (U m ω) (ebar m ω)
    let Rcov := fun m ω ↦ SmoothMatrices.path w t (uhat m ω)
      (((σhat m ω)⁻¹ • Bm m ω-(σ m (D m ω))⁻¹ • Bm m ω) *ᵥ rhat m ω)
    let rootError := fun m ω ↦ Real.sqrt (N m) • dhat m ω
    -- (O2)
    (∀ S : Finset I, TendstoInMeasure P
      (fun m ω ↦ weightedCovariance (G m (D m ω)) (SmoothMatrices.weights w (U m ω) (fun s : S ↦ t s.val)))
      atTop (fun ω ↦ finiteCovariance (K ω) S)) →
    -- (O3)
    (∀ k m, ∀ ω ∈ Ev k m, ∀ s v, (SmoothMatrices.canonicalMetric w (G m (D m ω)) (U m ω) (t s) (t v))^2 ≤
      (dist (jg k s) (jg k v))^2+ζ k m ω) →
    (∀ k (r : ℝ), 0 < r → Tendsto (fun m ↦ P {ω | r < ζ k m ω}) atTop (𝓝 0)) →
    -- (E1)
    TendstoInDistribution T atTop Tlim (fun _ ↦ P) Q' →
    Small (fun _ ↦ P) (fun m ω ↦ rootError m ω-T m ω) →
    -- (E2)
    Small (fun _ ↦ P) (fun m ω ↦ An m ω-A ω) →
    (∀ S : Finset I, TendstoInDistribution
      (fun m ω ↦ ((fun s : S ↦ W m ω s.val), T m ω, (fun (s : S) j ↦ An m ω j s.val))) atTop
      (fun ω ↦ ((fun s : S ↦ Gl ω s.val), Tlim ω, (fun (s : S) j ↦ Alim ω j s.val)))
      (fun _ ↦ P) Q') →
    -- (E3) and (E4)
    Small (fun _ ↦ P) Rord → Small (fun _ ↦ P) Rcov →
    ∃ Y : Ω' → BoundedPath I,
      Measurable Y ∧ IsTightMeasureSet {Q'.map Y} ∧
      Y =ᵐ[Q'] (fun ω ↦ Gl ω-correction (Alim ω) (Tlim ω)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto
        (fun m ↦ P {ω | ε < dist (fitted m ω) (W m ω-correction (A ω) (T m ω))}) atTop (𝓝 0)) ∧
      ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
        Tendsto (fun m ↦ OuterWeakConvergence.boundedUpperMean P (fitted m) f) atTop
          (𝓝 (∫ ω, f (Y ω) ∂Q')) := by
  intro U Z W Bm rhat ebar fitted An Rord Rcov rootError hconv hcmp hζ hT hroot hAn hjoint
    hord hcov
  obtain ⟨Q₀,Y,hQ₀,hY,htY,-,hWY⟩ := SmoothLocalizedOracle.original_localized_smooth_limit w
    htot jg t N J P D R hmD hmR G Λ ΛS σ μ hG hΛ hΛS hσ hμ hmodel K hK hposK γ hγ Ev ζ hbad
    hconv hcmp hζ
  have hu (m : ℕ) : Measurable (U m) :=
    (ordering_measurable (G m) (Λ m) (ΛS m) (μ m) Prod.snd
      (hG m) (hΛ m) (hΛS m) (hμ m) measurable_snd).comp ((hmD m).prodMk (hmR m))
  have hz (m : ℕ) : Measurable (Z m) :=
    (marks_measurable (G m) (σ m) Prod.snd (hG m) (hσ m) measurable_snd).comp
      ((hmD m).prodMk (hmR m))
  have hWm (m : ℕ) (i : I) : Measurable (fun ω ↦ W m ω i) :=
    SmoothWeights.process_measurable w _ _ (hu m) (hz m) (t i)
  have hAnm (m : ℕ) (j : q) (i : I) : Measurable (fun ω ↦ An m ω j i) :=
    SmoothWeights.process_measurable w _ _ (hu m)
      (coefficient_marks_measurable _ _ _ (residual_matrix_measurable.comp ((hG m).comp (hmD m)))
        ((hXd m).comp (hmD m)) ((hσ m).comp (hmD m)) j) (t i)
  apply estimated_of_oracle_limit P Q₀ Q' W fitted Rord Rcov An A rootError T Gl Alim Tlim
    Y hY htY hWY hWm hAnm hTm hA hGl hAlim hTlim htA htGl htAlim hT hroot hAn hjoint hord hcov
  intro m ω
  have h := feasible_identity (smoothLinear w t (U m ω)) (smoothLinear w t (uhat m ω))
    (Bm m ω) (Bm m ω) (Xd m (D m ω)) (σ m (D m ω)) (σhat m ω) (R m ω) (dhat m ω)
  have hZ : Z m ω = (σ m (D m ω))⁻¹ • (Bm m ω *ᵥ R m ω) := Matrix.smul_mulVec _ _ _
  change _ = _ at h
  simp only [fitted,W,hZ,Rord,Rcov,An,rootError,ebar,rhat]
  exact h

/-- **Theorem `thm:estimated`** (finite λ) for the `F` smooth-weight process
under the localized condition (O3-L). -/
theorem estimated_whitened_smooth_localized
    (w : SmoothWeights.Weight) {Ω I Ω' q : Type*} {E : ℕ → Type*} [MeasurableSpace Ω] [∀ m, MeasurableSpace (E m)]
    [MeasurableSpace Ω'] [Nonempty I] [DecidableEq I]
    {Tg : ℕ → Type*} [∀ k, PseudoMetricSpace (Tg k)]
    [Fintype q] [DecidableEq q]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    [MeasurableSpace (q → BoundedPath I)] [BorelSpace (q → BoundedPath I)]
    (htot : ∀ k, TotallyBounded (Set.univ : Set (Tg k))) (jg : ∀ k, I → Tg k)
    (t : I → ℝ) (N J : ℕ → ℕ)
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
    (γ : ℕ → ℝ) (hγ : Tendsto γ atTop (𝓝 0))
    (Ev : ℕ → ℕ → Set Ω) (ζ : ℕ → ℕ → Ω → ℝ)
    (hbad : ∀ k, limsup (fun m ↦ P (Ev k m)ᶜ) atTop ≤ ENNReal.ofReal (γ k))
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ) (hXd : ∀ m, Measurable (Xd m))
    (dhat : (m : ℕ) → Ω → q → ℝ) (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (T : ℕ → Ω → q → ℝ) (hTm : ∀ m, Measurable (T m))
    (A : Ω → q → BoundedPath I) (hA : Measurable A) (htA : IsTightMeasureSet {P.map A})
    (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (Gl : Ω' → BoundedPath I) (Alim : Ω' → q → BoundedPath I) (Tlim : Ω' → q → ℝ)
    (hGl : Measurable Gl) (hAlim : Measurable Alim) (hTlim : Measurable Tlim)
    (htGl : IsTightMeasureSet {Q'.map Gl}) (htAlim : IsTightMeasureSet {Q'.map Alim}) :
    let U := fun m ω ↦ μ m (D m ω)
    let Z := fun m ω ↦ ((σ m (D m ω))⁻¹ • whitening (G m (D m ω)) (Λ m (D m ω))) *ᵥ R m ω
    let W := fun m ω ↦ SmoothMatrices.path w t (U m ω) (Z m ω)
    let Bm := fun m ω ↦ whitening (G m (D m ω)) (Λ m (D m ω))
    let Bh := fun m ω ↦ whitening (G m (D m ω)) (Λhat m ω)
    let rhat := fun m ω ↦ R m ω-Xd m (D m ω) *ᵥ dhat m ω
    let ebar := fun m ω ↦ (σ m (D m ω))⁻¹ • (Bm m ω *ᵥ rhat m ω)
    let fitted := fun m ω ↦ SmoothMatrices.path w t (uhat m ω) ((σhat m ω)⁻¹ • (Bh m ω *ᵥ rhat m ω))
    let An := fun m ω j ↦ SmoothMatrices.path w t (U m ω)
      (coefficientMarks (Bm m ω) (Xd m (D m ω)) (σ m (D m ω)) j)
    let Rord := fun m ω ↦ SmoothMatrices.path w t (uhat m ω) (ebar m ω)-SmoothMatrices.path w t (U m ω) (ebar m ω)
    let Rcov := fun m ω ↦ SmoothMatrices.path w t (uhat m ω)
      (((σhat m ω)⁻¹ • Bh m ω-(σ m (D m ω))⁻¹ • Bm m ω) *ᵥ rhat m ω)
    let rootError := fun m ω ↦ Real.sqrt (N m) • dhat m ω
    -- (O2)
    (∀ S : Finset I, TendstoInMeasure P
      (fun m ω ↦ let A := SmoothMatrices.weights w (U m ω) (fun s : S ↦ t s.val); A*A.transpose)
      atTop (fun ω ↦ finiteCovariance (K ω) S)) →
    -- (O3)
    (∀ k m, ∀ ω ∈ Ev k m, ∀ s v, (SmoothWhitening.metric w (U m ω) (t s) (t v))^2 ≤
      (dist (jg k s) (jg k v))^2+ζ k m ω) →
    (∀ k (r : ℝ), 0 < r → Tendsto (fun m ↦ P {ω | r < ζ k m ω}) atTop (𝓝 0)) →
    -- (E1)
    TendstoInDistribution T atTop Tlim (fun _ ↦ P) Q' →
    Small (fun _ ↦ P) (fun m ω ↦ rootError m ω-T m ω) →
    -- (E2)
    Small (fun _ ↦ P) (fun m ω ↦ An m ω-A ω) →
    (∀ S : Finset I, TendstoInDistribution
      (fun m ω ↦ ((fun s : S ↦ W m ω s.val), T m ω, (fun (s : S) j ↦ An m ω j s.val))) atTop
      (fun ω ↦ ((fun s : S ↦ Gl ω s.val), Tlim ω, (fun (s : S) j ↦ Alim ω j s.val)))
      (fun _ ↦ P) Q') →
    -- (E3) and (E4)
    Small (fun _ ↦ P) Rord → Small (fun _ ↦ P) Rcov →
    ∃ Y : Ω' → BoundedPath I,
      Measurable Y ∧ IsTightMeasureSet {Q'.map Y} ∧
      Y =ᵐ[Q'] (fun ω ↦ Gl ω-correction (Alim ω) (Tlim ω)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto
        (fun m ↦ P {ω | ε < dist (fitted m ω) (W m ω-correction (A ω) (T m ω))}) atTop (𝓝 0)) ∧
      ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
        Tendsto (fun m ↦ OuterWeakConvergence.boundedUpperMean P (fitted m) f) atTop
          (𝓝 (∫ ω, f (Y ω) ∂Q')) := by
  intro U Z W Bm Bh rhat ebar fitted An Rord Rcov rootError hconv hcmp hζ hT hroot hAn hjoint
    hord hcov
  obtain ⟨Q₀,Y,hQ₀,hY,htY,-,hWY⟩ :=
    SmoothLocalizedWhitened.original_localized_whitened_smooth_limit w htot jg t N J P D R
      hmD hmR G Λ σ μ hG hΛ hσ hμ hmodel K hK hposK γ hγ Ev ζ hbad hconv hcmp hζ
  have hu (m : ℕ) : Measurable (U m) := (hμ m).comp (hmD m)
  have hz (m : ℕ) : Measurable (Z m) :=
    (whitened_marks_measurable (G m) (Λ m) (σ m) Prod.snd (hG m) (hΛ m) (hσ m)
      measurable_snd).comp ((hmD m).prodMk (hmR m))
  have hWm (m : ℕ) (i : I) : Measurable (fun ω ↦ W m ω i) :=
    SmoothWeights.process_measurable w _ _ (hu m) (hz m) (t i)
  have hAnm (m : ℕ) (j : q) (i : I) : Measurable (fun ω ↦ An m ω j i) :=
    SmoothWeights.process_measurable w _ _ (hu m)
      (coefficient_marks_measurable _ _ _ ((whitening_measurable (G m) (Λ m) (hG m) (hΛ m)).comp (hmD m))
        ((hXd m).comp (hmD m)) ((hσ m).comp (hmD m)) j) (t i)
  apply estimated_of_oracle_limit P Q₀ Q' W fitted Rord Rcov An A rootError T Gl Alim Tlim
    Y hY htY hWY hWm hAnm hTm hA hGl hAlim hTlim htA htGl htAlim hT hroot hAn hjoint hord hcov
  intro m ω
  have h := feasible_identity (smoothLinear w t (U m ω)) (smoothLinear w t (uhat m ω))
    (Bm m ω) (Bh m ω) (Xd m (D m ω)) (σ m (D m ω)) (σhat m ω) (R m ω) (dhat m ω)
  have hZ : Z m ω = (σ m (D m ω))⁻¹ • (Bm m ω *ᵥ R m ω) := Matrix.smul_mulVec _ _ _
  change _ = _ at h
  simp only [fitted,W,hZ,Rord,Rcov,An,rootError,ebar,rhat]
  exact h

end EstimatedSmooth
end ResidualProcesses
