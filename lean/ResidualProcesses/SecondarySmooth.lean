import ResidualProcesses.SecondaryIndicator
import ResidualProcesses.SmoothGlobalOracle
import ResidualProcesses.SmoothGlobalWhitened

/-! **Theorem `thm:secondary` (smooth weights, finite λ)** for the
smooth-weight processes `O_S` and `F`. The weights `σ_λ` enter only through the structure
`SmoothWeights.Weight` (continuous, nonincreasing, `[0,1]`-valued, limits
one and zero), exactly as the paper's proofs use them; the concrete quintic
`σ_λ` of the paper is an instance (`QuinticSmoothing.weight`). The
conditional smooth modulus uses rational threshold pairs, since the smooth
weight vectors are not finitely many patterns. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal NNReal MatrixOrder Real Matrix.Norms.L2Operator

namespace ResidualProcesses
namespace SecondarySmooth

open BoundedProcesses PrimaryCorrection GaussianLinear LMMGlobalOracle
open LMMOracle GeneralProjection LMMWhitening RandomLMMKernels SmoothWeights
open SecondaryProcesses LMMFiniteLaws MixedGaussianConstruction
open RandomLMMOracle RandomLMMWhitening GaussianMatrixTransforms SecondaryIndicator

section Definitions

variable {n : ℕ}

/-- The fitted smooth secondary kernel
`K̂_λ(s,t) = n⁻¹ s_{λ,s}(û)ᵀ B̂ V̂ B̂ᵀ s_{λ,t}(û)`. -/
noncomputable def smoothSecondaryKernel (w : Weight) (B V : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) (s t : ℝ) : ℝ :=
  ((fun i ↦ w (u i-s)) ⬝ᵥ ((B*V*B.transpose) *ᵥ (fun i ↦ w (u i-t))))/(n:ℝ)

/-- `ρ̂²_λ(s,t) = K̂_λ(s,s) + K̂_λ(t,t) − 2 K̂_λ(s,t)`. -/
noncomputable def smoothSecondarySemimetricSq (w : Weight) (B V : Matrix (Fin n) (Fin n) ℝ)
    (u : Fin n → ℝ) (s t : ℝ) : ℝ :=
  smoothSecondaryKernel w B V u s s+smoothSecondaryKernel w B V u t t-
    2*smoothSecondaryKernel w B V u s t

theorem vector_gram_semimetric (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.transpose = M)
    (a b : Fin n → ℝ) :
    (a ⬝ᵥ (M *ᵥ a))/(n:ℝ)+(b ⬝ᵥ (M *ᵥ b))/(n:ℝ)-2*((a ⬝ᵥ (M *ᵥ b))/(n:ℝ)) =
      ((a-b) ⬝ᵥ (M *ᵥ (a-b)))/(n:ℝ) := by
  have hsym : b ⬝ᵥ (M *ᵥ a) = a ⬝ᵥ (M *ᵥ b) := by
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,hM,dotProduct_comm]
  rw [Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub]
  simp only [div_eq_mul_inv]
  linear_combination (n:ℝ)⁻¹*hsym

theorem smooth_projected_semimetric_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (w : Weight) (G : Matrix (Fin n) κ ℝ) (Λ : Matrix κ κ ℝ) (u : Fin n → ℝ) (s t : ℝ) :
    smoothSecondarySemimetricSq w (residualMatrix G) (relativeCovariance G Λ) u s t =
      (SmoothMatrices.canonicalMetric w G u s t)^2 := by
  have hQ : residualMatrix G*relativeCovariance G Λ*(residualMatrix G).transpose =
      residualMatrix G := by
    simpa only [relativeCovariance,contribution] using residual_relative_covariance G Λ
  rw [SmoothMatrices.canonical_metric_matrix,smoothSecondarySemimetricSq,smoothSecondaryKernel,
    smoothSecondaryKernel,smoothSecondaryKernel,hQ,
    vector_gram_semimetric _ (residual_matrix_symmetric G)]
  rfl

theorem smooth_whitened_semimetric_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (w : Weight) (G : Matrix (Fin n) κ ℝ) (Λ : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef)
    (u : Fin n → ℝ) (s t : ℝ) :
    smoothSecondarySemimetricSq w (whitening G Λ) (relativeCovariance G Λ) u s t =
      (SmoothWhitening.metric w u s t)^2 := by
  have hmet : (SmoothWhitening.metric w u s t)^2 =
      ((fun i ↦ w (u i-s)-w (u i-t)) ⬝ᵥ
        ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ (fun i ↦ w (u i-s)-w (u i-t))))/(n:ℝ) := by
    unfold SmoothWhitening.metric coefficient
    rw [dist_eq_norm,← smul_sub,← map_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    have hdiff : vector w u s-vector w u t = WithLp.toLp 2 (fun i ↦ w (u i-s)-w (u i-t)) := rfl
    rw [ContinuousLinearMap.id_apply,hdiff,EuclideanSpace.real_norm_sq_eq,Matrix.one_mulVec]
    simp only [dotProduct,div_eq_mul_inv,mul_comm,sq]
  rw [hmet,smoothSecondarySemimetricSq,smoothSecondaryKernel,smoothSecondaryKernel,
    smoothSecondaryKernel,whitening_covariance G Λ hΛ,
    vector_gram_semimetric _ Matrix.transpose_one]
  rfl

variable {I : Type*}

/-- The smooth-weight process as a linear map of its marks. -/
noncomputable def smoothLinear (w : Weight) (t : I → ℝ) (u : Fin n → ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] BoundedPath I where
  toFun := SmoothMatrices.path w t u
  map_add' z z' := by
    ext i
    simp only [lp.coeFn_add,Pi.add_apply,SmoothMatrices.path_apply,process,mul_add,
      Finset.sum_add_distrib]
  map_smul' c z := by
    ext i
    simp only [lp.coeFn_smul,Pi.smul_apply,SmoothMatrices.path_apply,process,smul_eq_mul,
      RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem smooth_path_continuous (w : Weight) (t : I → ℝ) (u : Fin n → ℝ) :
    Continuous (SmoothMatrices.path w t u) :=
  (smoothLinear w t u).continuous_of_finiteDimensional

end Definitions

section Modulus

variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {I : Type*}

theorem leading_smooth_projected_modulus (w : Weight) (t : I → ℝ) (G : Matrix (Fin n) κ ℝ)
    (Λ : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (u : Fin n → ℝ) (K : ℕ) :
    standardNormalLaw (Fin n) {ξ | ∃ s v : I,
      SmoothMatrices.canonicalMetric w G u (t s) (t v) < 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K <
        |SmoothMatrices.path w t u (leadingMarks (residualMatrix G) (relativeCovariance G Λ) ξ) s-
          SmoothMatrices.path w t u
            (leadingMarks (residualMatrix G) (relativeCovariance G Λ) ξ) v|} ≤
      ENNReal.ofReal (60/(2:ℝ)^K) := by
  set V := relativeCovariance G Λ with hV
  set Q := residualMatrix G with hQ
  set M := Q*CFC.sqrt V with hM
  have hVpsd : V.PosSemidef := (relative_covariance_posDef G Λ hΛ).posSemidef
  have hGram : M*M.transpose = Q*Q.transpose := by
    have hs := GaussianMatrixLaws.sqrt_gram V hVpsd
    have hQV : Q*V*Q.transpose = Q := by
      simpa only [hV,hQ,relativeCovariance,contribution] using residual_relative_covariance G Λ
    rw [hM,Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (CFC.sqrt V),hs,
      ← Matrix.mul_assoc,hQV,hQ,residual_matrix_symmetric,residual_matrix_idempotent]
  have hid := GaussianMatrixLaws.gram_identDistrib (P := standardNormalLaw (Fin n))
    (P' := standardNormalLaw (Fin n)) M Q (fun i z ↦ z i) (fun i z ↦ z i)
    (fun i ↦ measurable_pi_apply i) (fun i ↦ measurable_pi_apply i)
    (standard_normal_independent (Fin n)) (standard_normal_independent (Fin n))
    standard_normal_coordinate_law standard_normal_coordinate_law hGram
  let Sset : Set (Fin n → ℝ) := {z | ∃ s t : ℝ,
    SmoothMatrices.canonicalMetric w G u s t < 1/(2:ℝ)^K ∧
    (96*(K:ℝ)+160)/(2:ℝ)^K < |process w u z s-process w u z t|}
  have hS : MeasurableSet Sset :=
    SmoothMatrices.modulus_measurable w (fun _ ↦ G) (fun _ ↦ u) id
      measurable_const measurable_const measurable_id _ _
  calc
    _ ≤ standardNormalLaw (Fin n) {ξ | M *ᵥ ξ ∈ Sset} := by
      apply measure_mono
      rintro ξ ⟨s,v,hsv,hgt⟩
      exact ⟨t s,t v,hsv,by simpa only [SmoothMatrices.path_apply,leadingMarks] using hgt⟩
    _ = standardNormalLaw (Fin n) {ξ | Q *ᵥ ξ ∈ Sset} := by
      have h := hid.measure_mem_eq hS
      simpa only [Set.preimage,Set.mem_setOf_eq] using h
    _ ≤ _ := SmoothMatrices.projected_gaussian_modulus w G u K

theorem leading_smooth_whitened_modulus (w : Weight) (t : I → ℝ) (G : Matrix (Fin n) κ ℝ)
    (Λ : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (u : Fin n → ℝ) (K : ℕ) :
    standardNormalLaw (Fin n) {ξ | ∃ s v : I, SmoothWhitening.metric w u (t s) (t v) < 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K <
        |SmoothMatrices.path w t u (leadingMarks (whitening G Λ) (relativeCovariance G Λ) ξ) s-
          SmoothMatrices.path w t u
            (leadingMarks (whitening G Λ) (relativeCovariance G Λ) ξ) v|} ≤
      ENNReal.ofReal (60/(2:ℝ)^K) := by
  have hmarks (ξ : Fin n → ℝ) :
      leadingMarks (whitening G Λ) (relativeCovariance G Λ) ξ = ξ := by
    rw [leadingMarks,sqrt_covariance_inverse G Λ hΛ,Matrix.one_mulVec]
  refine le_trans (measure_mono ?_) (SmoothWhitening.standard_smooth_modulus w u K)
  rintro ξ ⟨s,v,hsv,hgt⟩
  exact ⟨t s,t v,hsv,by simpa only [hmarks,SmoothMatrices.path_apply] using hgt⟩

end Modulus

/-- **Theorem `thm:secondary` (finite λ) for `O_S` smooth-weight processes.** -/
theorem secondary_projected_smooth (w : Weight)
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
    let W := fun m ω ↦ SmoothMatrices.path w t (U m ω) (Z m ω)
    let Qm := fun m ω ↦ residualMatrix (G m (D m ω))
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wlead := fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω) (leadingMarks (Qm m ω) (Vhat m ω) ξ)
    let Wsec := fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω)
      (secondaryMarks (Qm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ SmoothMatrices.path w t (uhat m ω)
      (coefficientMarks (Qm m ω) (Xd m (D m ω)) (σhat m ω) j)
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
    (fun m ω ↦ (root_score_continuous _ _ _ _).measurable) hTsharp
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
    have heq (ξ : Fin (N m) → ℝ) : Wsec m ω ξ = Wlead m ω ξ-correction (Ahat m ω) (Ssharp m ω ξ) :=
      path_identity (smoothLinear w t (uhat m ω)) _ _ _ _ _ hgood.1.ne' ξ
    simp only [heq] at hgt
    exact hgt

/-- **Theorem `thm:secondary` (finite λ) for the smooth-weight `F` process.** -/
theorem secondary_whitened_smooth (w : Weight)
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
    let W := fun m ω ↦ SmoothMatrices.path w t (U m ω) (Z m ω)
    let Bm := fun m ω ↦ whitening (G m (D m ω)) (Λhat m ω)
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wlead := fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω) (leadingMarks (Bm m ω) (Vhat m ω) ξ)
    let Wsec := fun m ω ξ ↦ SmoothMatrices.path w t (uhat m ω)
      (secondaryMarks (Bm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun m ω j ↦ SmoothMatrices.path w t (uhat m ω)
      (coefficientMarks (Bm m ω) (Xd m (D m ω)) (σhat m ω) j)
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
    (fun m ω ↦ (root_score_continuous _ _ _ _).measurable) hTsharp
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
    have heq (ξ : Fin (N m) → ℝ) : Wsec m ω ξ = Wlead m ω ξ-correction (Ahat m ω) (Ssharp m ω ξ) :=
      path_identity (smoothLinear w t (uhat m ω)) _ _ _ _ _ hgood.1.ne' ξ
    simp only [heq] at hgt
    exact hgt

end SecondarySmooth
end ResidualProcesses
