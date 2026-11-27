import ResidualProcesses.PrimaryFunctionalLimit
import ResidualProcesses.SecondaryIndicator
import ResidualProcesses.LMMLocalizedOracle
import ResidualProcesses.LMMLocalizedWhitened

/-! **Theorem `thm:estimated`** assembled from the model, the oracle
conditions and (E1)–(E4) for the paper's actual feasible process. The
feasible process, the coefficient function `A_n`, and the two plug-in
remainders `R_ord` and `R_cov` are defined by the paper's formulas; their
exact decomposition is proved here, and the oracle limit is supplied by
the oracle theorem rather than assumed. The first component `𝔾` of the
joint limit in (E2) is the tight limit of the oracle process: formally,
a measurable tight random element whose finite-dimensional laws are the
joint limits in (E2). -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal NNReal MatrixOrder Real Matrix.Norms.L2Operator

namespace ResidualProcesses
namespace EstimatedProcesses

open BoundedProcesses PrimaryCorrection LMMGlobalOracle LMMIndicatorOracle LMMOracle
open GeneralProjection LMMWhitening LMMWhitenedIndicators SecondaryProcesses LMMFiniteLaws
open LMMFiniteIndicators MixedGaussianConstruction RandomLMMOracle RandomLMMWhitening
open GaussianMatrixTransforms StochasticBounds ProjectionMeasurability

/-- The primary transfer argument with the oracle limit supplied by a
constructed limit `Y`. -/
theorem estimated_of_oracle_limit
    {Ω Ω₀ Ω' I q : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₀] [MeasurableSpace Ω']
    [Nonempty I] [Fintype q]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    [MeasurableSpace (q → BoundedPath I)] [BorelSpace (q → BoundedPath I)]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q₀ : Measure Ω₀) [IsProbabilityMeasure Q₀]
    (Q : Measure Ω') [IsProbabilityMeasure Q]
    (W fitted Rord Rcov : ℕ → Ω → BoundedPath I)
    (An : ℕ → Ω → q → BoundedPath I) (A : Ω → q → BoundedPath I)
    (rootError T : ℕ → Ω → q → ℝ)
    (G : Ω' → BoundedPath I) (Alim : Ω' → q → BoundedPath I) (Tlim : Ω' → q → ℝ)
    (Y : Ω₀ → BoundedPath I) (hY : Measurable Y) (htY : IsTightMeasureSet {Q₀.map Y})
    (hWY : ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
      Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean P (W n) f) atTop
        (𝓝 (∫ x, f (Y x) ∂Q₀)))
    (hWm : ∀ n t, Measurable (fun ω ↦ W n ω t))
    (hAnm : ∀ n j t, Measurable (fun ω ↦ An n ω j t)) (hTm : ∀ n, Measurable (T n))
    (hA : Measurable A) (hG : Measurable G) (hAlim : Measurable Alim) (hTlim : Measurable Tlim)
    (htA : IsTightMeasureSet {P.map A}) (htG : IsTightMeasureSet {Q.map G})
    (htAlim : IsTightMeasureSet {Q.map Alim})
    (hT : TendstoInDistribution T atTop Tlim (fun _ ↦ P) Q)
    (hroot : Small (fun _ ↦ P) (fun n ω ↦ rootError n ω-T n ω))
    (hAn : Small (fun _ ↦ P) (fun n ω ↦ An n ω-A ω))
    (hjoint : ∀ S : Finset I, TendstoInDistribution
      (fun n ω ↦ ((fun s : S ↦ W n ω s.val), T n ω, (fun (s : S) j ↦ An n ω j s.val))) atTop
      (fun ω ↦ ((fun s : S ↦ G ω s.val), Tlim ω, (fun (s : S) j ↦ Alim ω j s.val)))
      (fun _ ↦ P) Q)
    (hord : Small (fun _ ↦ P) Rord) (hcov : Small (fun _ ↦ P) Rcov)
    (hid : ∀ n ω, fitted n ω = W n ω-correction (An n ω) (rootError n ω)+Rord n ω+Rcov n ω) :
    ∃ Z : Ω' → BoundedPath I,
      Measurable Z ∧ IsTightMeasureSet {Q.map Z} ∧
      Z =ᵐ[Q] (fun ω ↦ G ω-correction (Alim ω) (Tlim ω)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto
        (fun n ↦ P {ω | ε < dist (fitted n ω) (W n ω-correction (A ω) (T n ω))}) atTop (𝓝 0)) ∧
      ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
        Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean P (fitted n) f) atTop
          (𝓝 (∫ ω, f (Z ω) ∂Q)) := by
  have hfin (S : Finset I) : TendstoInDistribution (fun n ω (s : S) ↦ W n ω s.val) atTop
      (fun x (s : S) ↦ G x s.val) (fun _ ↦ P) Q :=
    (hjoint S).continuous_comp continuous_fst
  have hWlim := LimitIdentification.joint_version_limit P Q₀ Q W hWm Y hY htY hWY G hG htG hfin
  exact PrimaryFunctionalLimit.estimated_primary_functional_limit P Q W fitted Rord Rcov An A
    rootError T G Alim Tlim hWm hAnm hTm hA hG hAlim hTlim htA htG htAlim hWlim hT hAn hroot
    hord hcov hjoint hid

section Identity

variable {n : ℕ} {q : Type*} [Fintype q] [DecidableEq q]

theorem oracle_marks_identity (B : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) q ℝ)
    (σ : ℝ) (r : Fin n → ℝ) (d : q → ℝ) :
    σ⁻¹ • (B *ᵥ (r-X *ᵥ d)) =
      σ⁻¹ • (B *ᵥ r)-∑ j, (Real.sqrt n • d) j • coefficientMarks B X σ j := by
  by_cases hn : n = 0
  · subst n
    exact Subsingleton.elim _ _
  have hsq : Real.sqrt n ≠ 0 := by
    have : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    exact (Real.sqrt_pos.mpr this).ne'
  have hcol : (B*X) *ᵥ d = ∑ j, d j • (fun i ↦ (B*X) i j) := by
    ext i
    simp only [Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl (fun j _ ↦ mul_comm _ _)
  have hsum : ∑ j, (Real.sqrt n • d) j • coefficientMarks B X σ j = σ⁻¹ • ((B*X) *ᵥ d) := by
    rw [hcol,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [coefficientMarks,Pi.smul_apply,smul_eq_mul,smul_smul]
    congr 1
    rw [mul_inv,mul_comm,← mul_assoc,mul_assoc σ⁻¹,inv_mul_cancel₀ hsq,mul_one]
  rw [hsum,Matrix.mulVec_sub,Matrix.mulVec_mulVec,smul_sub]

/-- The exact plug-in decomposition of the paper,
`Ŵ = W − A_nᵀ √n d_n + R_ord + R_cov`, for any mark-linear path
construction. -/
theorem feasible_identity {I : Type*} (LU Lh : (Fin n → ℝ) →ₗ[ℝ] BoundedPath I)
    (B Bh : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) q ℝ) (σ σh : ℝ)
    (r : Fin n → ℝ) (d : q → ℝ) :
    Lh (σh⁻¹ • (Bh *ᵥ (r-X *ᵥ d))) =
      LU (σ⁻¹ • (B *ᵥ r))-correction (fun j ↦ LU (coefficientMarks B X σ j)) (Real.sqrt n • d)+
        (Lh (σ⁻¹ • (B *ᵥ (r-X *ᵥ d)))-LU (σ⁻¹ • (B *ᵥ (r-X *ᵥ d))))+
        Lh ((σh⁻¹ • Bh-σ⁻¹ • B) *ᵥ (r-X *ᵥ d)) := by
  have h1 : (σh⁻¹ • Bh-σ⁻¹ • B) *ᵥ (r-X *ᵥ d) =
      σh⁻¹ • (Bh *ᵥ (r-X *ᵥ d))-σ⁻¹ • (B *ᵥ (r-X *ᵥ d)) := by
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec]
  have h2 : LU (σ⁻¹ • (B *ᵥ (r-X *ᵥ d))) =
      LU (σ⁻¹ • (B *ᵥ r))-∑ j, (Real.sqrt n • d) j • LU (coefficientMarks B X σ j) := by
    rw [oracle_marks_identity B X σ r d,map_sub,map_sum]
    simp only [map_smul]
  rw [h1,map_sub,correction,h2]
  abel

theorem coefficient_marks_measurable {Ω : Type*} [MeasurableSpace Ω]
    (B : Ω → Matrix (Fin n) (Fin n) ℝ) (X : Ω → Matrix (Fin n) q ℝ) (σ : Ω → ℝ)
    (hB : Measurable B) (hX : Measurable X) (hσ : Measurable σ) (j : q) :
    Measurable (fun ω ↦ coefficientMarks (B ω) (X ω) (σ ω) j) := by
  apply Measurable.of_eval
  intro i
  simp only [coefficientMarks,Pi.smul_apply,smul_eq_mul,Matrix.mul_apply]
  apply Measurable.mul
  · exact (hσ.mul_const _).inv
  · exact Finset.measurable_sum _ (fun k _ ↦
      ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hB)).mul
        ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp hX)))

end Identity

/-- **Theorem `thm:estimated`** for `O_S` indicator processes under the
global condition (O3). -/
theorem estimated_projected_indicator
    {Ω I Ω' q : Type*} {E : ℕ → Type*} [MeasurableSpace Ω] [∀ m, MeasurableSpace (E m)]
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
    let W := fun m ω ↦ oraclePath t (U m ω) (Z m ω)
    let Bm := fun m ω ↦ residualMatrix (G m (D m ω))
    let rhat := fun m ω ↦ R m ω-Xd m (D m ω) *ᵥ dhat m ω
    let ebar := fun m ω ↦ (σ m (D m ω))⁻¹ • (Bm m ω *ᵥ rhat m ω)
    let fitted := fun m ω ↦ oraclePath t (uhat m ω) ((σhat m ω)⁻¹ • (Bm m ω *ᵥ rhat m ω))
    let An := fun m ω j ↦ oraclePath t (U m ω)
      (coefficientMarks (Bm m ω) (Xd m (D m ω)) (σ m (D m ω)) j)
    let Rord := fun m ω ↦ oraclePath t (uhat m ω) (ebar m ω)-oraclePath t (U m ω) (ebar m ω)
    let Rcov := fun m ω ↦ oraclePath t (uhat m ω)
      (((σhat m ω)⁻¹ • Bm m ω-(σ m (D m ω))⁻¹ • Bm m ω) *ᵥ rhat m ω)
    let rootError := fun m ω ↦ Real.sqrt (N m) • dhat m ω
    -- (O2)
    (∀ S : Finset I, TendstoInMeasure P
      (fun m ω ↦ weightedCovariance (G m (D m ω)) (indicatorWeights (U m ω) (fun s : S ↦ t s.val)))
      atTop (fun ω ↦ finiteCovariance (K ω) S)) →
    -- (O3)
    (∀ m, ∀ᵐ ω ∂P, ∀ s v, (canonicalMetric (G m (D m ω)) (U m ω) (t s) (t v))^2 ≤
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
  obtain ⟨Q₀,Y,hQ₀,hY,htY,-,-,hWY⟩ := original_global_indicator_limit htot t N J P D R
    hmD hmR G Λ ΛS σ μ hG hΛ hΛS hσ hμ hmodel K hK hposK ζ hconv hcmp hζ
  have hu (m : ℕ) : Measurable (U m) :=
    (ordering_measurable (G m) (Λ m) (ΛS m) (μ m) Prod.snd
      (hG m) (hΛ m) (hΛS m) (hμ m) measurable_snd).comp ((hmD m).prodMk (hmR m))
  have hz (m : ℕ) : Measurable (Z m) :=
    (marks_measurable (G m) (σ m) Prod.snd (hG m) (hσ m) measurable_snd).comp
      ((hmD m).prodMk (hmR m))
  have hWm (m : ℕ) (i : I) : Measurable (fun ω ↦ W m ω i) :=
    oracle_coordinate_measurable t _ _ (hu m) (hz m) i
  have hAnm (m : ℕ) (j : q) (i : I) : Measurable (fun ω ↦ An m ω j i) :=
    oracle_coordinate_measurable t _ _ (hu m)
      (coefficient_marks_measurable _ _ _ (residual_matrix_measurable.comp ((hG m).comp (hmD m)))
        ((hXd m).comp (hmD m)) ((hσ m).comp (hmD m)) j) i
  apply estimated_of_oracle_limit P Q₀ Q' W fitted Rord Rcov An A rootError T Gl Alim Tlim
    Y hY htY hWY hWm hAnm hTm hA hGl hAlim hTlim htA htGl htAlim hT hroot hAn hjoint hord hcov
  intro m ω
  have h := feasible_identity (oracleLinear t (U m ω)) (oracleLinear t (uhat m ω))
    (Bm m ω) (Bm m ω) (Xd m (D m ω)) (σ m (D m ω)) (σhat m ω) (R m ω) (dhat m ω)
  have hZ : Z m ω = (σ m (D m ω))⁻¹ • (Bm m ω *ᵥ R m ω) := Matrix.smul_mulVec _ _ _
  simp only [oracle_linear_apply] at h
  simp only [fitted,W,hZ,Rord,Rcov,An,rootError,ebar,rhat]
  exact h

/-- **Theorem `thm:estimated`** for the `F` indicator process under the
global condition (O3). The fitted transformation is `V̂^{-1/2}`. -/
theorem estimated_whitened_indicator
    {Ω I Ω' q : Type*} {E : ℕ → Type*} [MeasurableSpace Ω] [∀ m, MeasurableSpace (E m)]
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
    let W := fun m ω ↦ oraclePath t (U m ω) (Z m ω)
    let Bm := fun m ω ↦ whitening (G m (D m ω)) (Λ m (D m ω))
    let Bh := fun m ω ↦ whitening (G m (D m ω)) (Λhat m ω)
    let rhat := fun m ω ↦ R m ω-Xd m (D m ω) *ᵥ dhat m ω
    let ebar := fun m ω ↦ (σ m (D m ω))⁻¹ • (Bm m ω *ᵥ rhat m ω)
    let fitted := fun m ω ↦ oraclePath t (uhat m ω) ((σhat m ω)⁻¹ • (Bh m ω *ᵥ rhat m ω))
    let An := fun m ω j ↦ oraclePath t (U m ω)
      (coefficientMarks (Bm m ω) (Xd m (D m ω)) (σ m (D m ω)) j)
    let Rord := fun m ω ↦ oraclePath t (uhat m ω) (ebar m ω)-oraclePath t (U m ω) (ebar m ω)
    let Rcov := fun m ω ↦ oraclePath t (uhat m ω)
      (((σhat m ω)⁻¹ • Bh m ω-(σ m (D m ω))⁻¹ • Bm m ω) *ᵥ rhat m ω)
    let rootError := fun m ω ↦ Real.sqrt (N m) • dhat m ω
    -- (O2)
    (∀ S : Finset I, TendstoInMeasure P
      (fun m ω ↦ let A := indicatorWeights (U m ω) (fun s : S ↦ t s.val); A*A.transpose)
      atTop (fun ω ↦ finiteCovariance (K ω) S)) →
    -- (O3)
    (∀ m, ∀ᵐ ω ∂P, ∀ s v, (whitenedMetric (U m ω) (t s) (t v))^2 ≤ (dist s v)^2+ζ m ω) →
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
    LMMGlobalWhitened.original_global_whitened_indicator_limit htot t N J P D R
      hmD hmR G Λ σ μ hG hΛ hσ hμ hmodel K hK hposK ζ hconv hcmp hζ
  have hu (m : ℕ) : Measurable (U m) := (hμ m).comp (hmD m)
  have hz (m : ℕ) : Measurable (Z m) :=
    (whitened_marks_measurable (G m) (Λ m) (σ m) Prod.snd (hG m) (hΛ m) (hσ m)
      measurable_snd).comp ((hmD m).prodMk (hmR m))
  have hWm (m : ℕ) (i : I) : Measurable (fun ω ↦ W m ω i) :=
    oracle_coordinate_measurable t _ _ (hu m) (hz m) i
  have hAnm (m : ℕ) (j : q) (i : I) : Measurable (fun ω ↦ An m ω j i) :=
    oracle_coordinate_measurable t _ _ (hu m)
      (coefficient_marks_measurable _ _ _ ((whitening_measurable (G m) (Λ m) (hG m) (hΛ m)).comp (hmD m))
        ((hXd m).comp (hmD m)) ((hσ m).comp (hmD m)) j) i
  apply estimated_of_oracle_limit P Q₀ Q' W fitted Rord Rcov An A rootError T Gl Alim Tlim
    Y hY htY hWY hWm hAnm hTm hA hGl hAlim hTlim htA htGl htAlim hT hroot hAn hjoint hord hcov
  intro m ω
  have h := feasible_identity (oracleLinear t (U m ω)) (oracleLinear t (uhat m ω))
    (Bm m ω) (Bh m ω) (Xd m (D m ω)) (σ m (D m ω)) (σhat m ω) (R m ω) (dhat m ω)
  have hZ : Z m ω = (σ m (D m ω))⁻¹ • (Bm m ω *ᵥ R m ω) := Matrix.smul_mulVec _ _ _
  simp only [oracle_linear_apply] at h
  simp only [fitted,W,hZ,Rord,Rcov,An,rootError,ebar,rhat]
  exact h

/-- **Theorem `thm:estimated`** for `O_S` indicator processes under the
localized condition (O3-L). -/
theorem estimated_projected_indicator_localized
    {Ω I Ω' q : Type*} {E : ℕ → Type*} [MeasurableSpace Ω] [∀ m, MeasurableSpace (E m)]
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
    let W := fun m ω ↦ oraclePath t (U m ω) (Z m ω)
    let Bm := fun m ω ↦ residualMatrix (G m (D m ω))
    let rhat := fun m ω ↦ R m ω-Xd m (D m ω) *ᵥ dhat m ω
    let ebar := fun m ω ↦ (σ m (D m ω))⁻¹ • (Bm m ω *ᵥ rhat m ω)
    let fitted := fun m ω ↦ oraclePath t (uhat m ω) ((σhat m ω)⁻¹ • (Bm m ω *ᵥ rhat m ω))
    let An := fun m ω j ↦ oraclePath t (U m ω)
      (coefficientMarks (Bm m ω) (Xd m (D m ω)) (σ m (D m ω)) j)
    let Rord := fun m ω ↦ oraclePath t (uhat m ω) (ebar m ω)-oraclePath t (U m ω) (ebar m ω)
    let Rcov := fun m ω ↦ oraclePath t (uhat m ω)
      (((σhat m ω)⁻¹ • Bm m ω-(σ m (D m ω))⁻¹ • Bm m ω) *ᵥ rhat m ω)
    let rootError := fun m ω ↦ Real.sqrt (N m) • dhat m ω
    -- (O2)
    (∀ S : Finset I, TendstoInMeasure P
      (fun m ω ↦ weightedCovariance (G m (D m ω)) (indicatorWeights (U m ω) (fun s : S ↦ t s.val)))
      atTop (fun ω ↦ finiteCovariance (K ω) S)) →
    -- (O3)
    (∀ k m, ∀ ω ∈ Ev k m, ∀ s v, (canonicalMetric (G m (D m ω)) (U m ω) (t s) (t v))^2 ≤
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
  obtain ⟨Q₀,Y,hQ₀,hY,htY,-,hWY⟩ := LMMLocalizedOracle.original_localized_indicator_limit
    htot jg t N J P D R hmD hmR G Λ ΛS σ μ hG hΛ hΛS hσ hμ hmodel K hK hposK γ hγ Ev ζ hbad
    hconv hcmp hζ
  have hu (m : ℕ) : Measurable (U m) :=
    (ordering_measurable (G m) (Λ m) (ΛS m) (μ m) Prod.snd
      (hG m) (hΛ m) (hΛS m) (hμ m) measurable_snd).comp ((hmD m).prodMk (hmR m))
  have hz (m : ℕ) : Measurable (Z m) :=
    (marks_measurable (G m) (σ m) Prod.snd (hG m) (hσ m) measurable_snd).comp
      ((hmD m).prodMk (hmR m))
  have hWm (m : ℕ) (i : I) : Measurable (fun ω ↦ W m ω i) :=
    oracle_coordinate_measurable t _ _ (hu m) (hz m) i
  have hAnm (m : ℕ) (j : q) (i : I) : Measurable (fun ω ↦ An m ω j i) :=
    oracle_coordinate_measurable t _ _ (hu m)
      (coefficient_marks_measurable _ _ _ (residual_matrix_measurable.comp ((hG m).comp (hmD m)))
        ((hXd m).comp (hmD m)) ((hσ m).comp (hmD m)) j) i
  apply estimated_of_oracle_limit P Q₀ Q' W fitted Rord Rcov An A rootError T Gl Alim Tlim
    Y hY htY hWY hWm hAnm hTm hA hGl hAlim hTlim htA htGl htAlim hT hroot hAn hjoint hord hcov
  intro m ω
  have h := feasible_identity (oracleLinear t (U m ω)) (oracleLinear t (uhat m ω))
    (Bm m ω) (Bm m ω) (Xd m (D m ω)) (σ m (D m ω)) (σhat m ω) (R m ω) (dhat m ω)
  have hZ : Z m ω = (σ m (D m ω))⁻¹ • (Bm m ω *ᵥ R m ω) := Matrix.smul_mulVec _ _ _
  simp only [oracle_linear_apply] at h
  simp only [fitted,W,hZ,Rord,Rcov,An,rootError,ebar,rhat]
  exact h

/-- **Theorem `thm:estimated`** for the `F` indicator process under the
localized condition (O3-L). -/
theorem estimated_whitened_indicator_localized
    {Ω I Ω' q : Type*} {E : ℕ → Type*} [MeasurableSpace Ω] [∀ m, MeasurableSpace (E m)]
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
    let W := fun m ω ↦ oraclePath t (U m ω) (Z m ω)
    let Bm := fun m ω ↦ whitening (G m (D m ω)) (Λ m (D m ω))
    let Bh := fun m ω ↦ whitening (G m (D m ω)) (Λhat m ω)
    let rhat := fun m ω ↦ R m ω-Xd m (D m ω) *ᵥ dhat m ω
    let ebar := fun m ω ↦ (σ m (D m ω))⁻¹ • (Bm m ω *ᵥ rhat m ω)
    let fitted := fun m ω ↦ oraclePath t (uhat m ω) ((σhat m ω)⁻¹ • (Bh m ω *ᵥ rhat m ω))
    let An := fun m ω j ↦ oraclePath t (U m ω)
      (coefficientMarks (Bm m ω) (Xd m (D m ω)) (σ m (D m ω)) j)
    let Rord := fun m ω ↦ oraclePath t (uhat m ω) (ebar m ω)-oraclePath t (U m ω) (ebar m ω)
    let Rcov := fun m ω ↦ oraclePath t (uhat m ω)
      (((σhat m ω)⁻¹ • Bh m ω-(σ m (D m ω))⁻¹ • Bm m ω) *ᵥ rhat m ω)
    let rootError := fun m ω ↦ Real.sqrt (N m) • dhat m ω
    -- (O2)
    (∀ S : Finset I, TendstoInMeasure P
      (fun m ω ↦ let A := indicatorWeights (U m ω) (fun s : S ↦ t s.val); A*A.transpose)
      atTop (fun ω ↦ finiteCovariance (K ω) S)) →
    -- (O3)
    (∀ k m, ∀ ω ∈ Ev k m, ∀ s v, (whitenedMetric (U m ω) (t s) (t v))^2 ≤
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
    LMMLocalizedWhitened.original_localized_whitened_indicator_limit htot jg t N J P D R
      hmD hmR G Λ σ μ hG hΛ hσ hμ hmodel K hK hposK γ hγ Ev ζ hbad hconv hcmp hζ
  have hu (m : ℕ) : Measurable (U m) := (hμ m).comp (hmD m)
  have hz (m : ℕ) : Measurable (Z m) :=
    (whitened_marks_measurable (G m) (Λ m) (σ m) Prod.snd (hG m) (hΛ m) (hσ m)
      measurable_snd).comp ((hmD m).prodMk (hmR m))
  have hWm (m : ℕ) (i : I) : Measurable (fun ω ↦ W m ω i) :=
    oracle_coordinate_measurable t _ _ (hu m) (hz m) i
  have hAnm (m : ℕ) (j : q) (i : I) : Measurable (fun ω ↦ An m ω j i) :=
    oracle_coordinate_measurable t _ _ (hu m)
      (coefficient_marks_measurable _ _ _ ((whitening_measurable (G m) (Λ m) (hG m) (hΛ m)).comp (hmD m))
        ((hXd m).comp (hmD m)) ((hσ m).comp (hmD m)) j) i
  apply estimated_of_oracle_limit P Q₀ Q' W fitted Rord Rcov An A rootError T Gl Alim Tlim
    Y hY htY hWY hWm hAnm hTm hA hGl hAlim hTlim htA htGl htAlim hT hroot hAn hjoint hord hcov
  intro m ω
  have h := feasible_identity (oracleLinear t (U m ω)) (oracleLinear t (uhat m ω))
    (Bm m ω) (Bh m ω) (Xd m (D m ω)) (σ m (D m ω)) (σhat m ω) (R m ω) (dhat m ω)
  have hZ : Z m ω = (σ m (D m ω))⁻¹ • (Bm m ω *ᵥ R m ω) := Matrix.smul_mulVec _ _ _
  simp only [oracle_linear_apply] at h
  simp only [fitted,W,hZ,Rord,Rcov,An,rootError,ebar,rhat]
  exact h

end EstimatedProcesses
end ResidualProcesses
