import ResidualProcesses.MLREMLGeneralCalibration
import ResidualProcesses.DesignReparametrization

/-! Orthogonal fixed-effect decomposition (Corollary `cor:orthogonal-fixed`).
When the fixed design splits into a block inside the random-design span and a
block orthogonal to it, the actual fitted O diagnostic matrix equals the
pure-error projection for every feasible covariance. Hence its fitted offset
and extra secondary covariance vanish identically, and the general ML/REML
calibration assembly needs only the pure-error grid nondegeneracy. -/

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal MatrixOrder

namespace ResidualProcesses
namespace OrthogonalFixedCalibration

open GeneralProjection ProjectionGeometry GLSProjections LMMOracle ProjectedLikelihood
  DiagnosticDecomposition DiagnosticCovariance

set_option linter.unusedSectionVars false

variable {ι κ p₁ p₂ : Type*} [Fintype ι] [Fintype κ] [Fintype p₁] [Fintype p₂]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p₁] [DecidableEq p₂]

/-- Every relative covariance fixes the block orthogonal to the random design. -/
theorem covariance_fixes_orthogonal (Z : Matrix ι κ ℝ) (XW : Matrix ι p₂ ℝ)
    (hZW : Z.transpose*XW=0) (G : Matrix κ κ ℝ) :
    relativeCovariance Z G*XW=XW := by
  rw [relativeCovariance,contribution,Matrix.add_mul,Matrix.one_mul,
    Matrix.mul_assoc (Z*G),hZW,Matrix.mul_zero,add_zero]

theorem inverse_fixes_orthogonal (Z : Matrix ι κ ℝ) (XW : Matrix ι p₂ ℝ)
    (hZW : Z.transpose*XW=0) (G : Matrix κ κ ℝ) (hG : G.PosSemidef) :
    (relativeCovariance Z G)⁻¹*XW=XW := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (relative_covariance_posDef Z G hG).isUnit
  calc
    (relativeCovariance Z G)⁻¹*XW=(relativeCovariance Z G)⁻¹*(relativeCovariance Z G*XW) := by
      rw [covariance_fixes_orthogonal Z XW hZW G]
    _ = XW := by rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.one_mul]

/-- The actual GLS normal equations: `Xᵀ V⁻¹ M = 0`. -/
theorem normal_equation {p : Type*} [Fintype p] [DecidableEq p]
    (X : Matrix ι p ℝ) (V : Matrix ι ι ℝ)
    (hX : Function.Injective X.mulVec) (hV : V.PosDef) :
    X.transpose*V⁻¹*residual X V=0 := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (information_posDef X V hX hV).isUnit
  rw [GLSProjections.residual,Matrix.mul_sub,Matrix.mul_one,estimator]
  have he : X.transpose*V⁻¹*(X*((information X V)⁻¹*X.transpose*V⁻¹))=
      (information X V*(information X V)⁻¹)*(X.transpose*V⁻¹) := by
    simp only [information,Matrix.mul_assoc]
  rw [he,Matrix.mul_nonsing_inv _ hu,Matrix.one_mul,sub_self]

/-- The GLS residual operator annihilates the fixed design. -/
theorem residual_annihilates_design {p : Type*} [Fintype p] [DecidableEq p]
    (X : Matrix ι p ℝ) (V : Matrix ι ι ℝ)
    (hX : Function.Injective X.mulVec) (hV : V.PosDef) :
    residual X V*X=0 := by
  rw [GLSProjections.residual,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,
    estimator_left_inverse X V hX hV,Matrix.mul_one,sub_self]

/-- Under the split `X = [Z H, X_W]` with `Zᵀ X_W = 0`, the orthogonal block
of every fitted GLS residual vanishes: `X_Wᵀ M = 0`. -/
theorem orthogonal_rows (Z : Matrix ι κ ℝ) (H : Matrix κ p₁ ℝ) (XW : Matrix ι p₂ ℝ)
    (hZW : Z.transpose*XW=0)
    (hX : Function.Injective (Matrix.fromCols (Z*H) XW).mulVec)
    (G : Matrix κ κ ℝ) (hG : G.PosSemidef) :
    XW.transpose*residual (Matrix.fromCols (Z*H) XW) (relativeCovariance Z G)=0 := by
  have hn := normal_equation (Matrix.fromCols (Z*H) XW) (relativeCovariance Z G) hX
    (relative_covariance_posDef Z G hG)
  rw [transpose_fromCols,fromRows_mul,fromRows_mul] at hn
  have h2 : XW.transpose*(relativeCovariance Z G)⁻¹*
      residual (Matrix.fromCols (Z*H) XW) (relativeCovariance Z G)=0 := by
    rw [← Matrix.fromRows_zero] at hn
    exact (Matrix.fromRows_inj hn).2
  have hW : XW.transpose*(relativeCovariance Z G)⁻¹=XW.transpose := by
    have hs : ((relativeCovariance Z G)⁻¹).transpose=(relativeCovariance Z G)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv,relative_covariance_symmetric Z G hG]
    simpa only [Matrix.transpose_mul,hs] using
      congrArg Matrix.transpose (inverse_fixes_orthogonal Z XW hZW G hG)
  rwa [hW] at h2

/-- The random-design projection annihilates the contained block and fixes
the orthogonal one. -/
theorem projection_design (Z : Matrix ι κ ℝ) (H : Matrix κ p₁ ℝ) (XW : Matrix ι p₂ ℝ)
    (hZW : Z.transpose*XW=0) :
    residualMatrix Z*Matrix.fromCols (Z*H) XW=Matrix.fromCols 0 XW := by
  rw [Matrix.mul_fromCols,← Matrix.mul_assoc,residual_matrix_annihilates,Matrix.zero_mul]
  congr 1
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mulVec_mulVec]
  apply residual_fixed_on_orthogonal
  rw [Matrix.mulVec_mulVec,hZW,Matrix.zero_mulVec]

/-- The random-design projection fixes the orthogonal block. -/
theorem projection_fixes_orthogonal (Z : Matrix ι κ ℝ) (XW : Matrix ι p₂ ℝ)
    (hZW : Z.transpose*XW=0) : residualMatrix Z*XW=XW := by
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mulVec_mulVec]
  apply residual_fixed_on_orthogonal
  rw [Matrix.mulVec_mulVec,hZW,Matrix.zero_mulVec]

/-- The O diagnostic annihilates the random-design span. -/
theorem O_annihilates_random (Z : Matrix ι κ ℝ) (H : Matrix κ p₁ ℝ) (XW : Matrix ι p₂ ℝ)
    (hZW : Z.transpose*XW=0)
    (hX : Function.Injective (Matrix.fromCols (Z*H) XW).mulVec)
    (G : Matrix κ κ ℝ) (hG : G.PosSemidef) :
    diagnosticO Z (Matrix.fromCols (Z*H) XW) G*Z=0 := by
  set X := Matrix.fromCols (Z*H) XW with hXdef
  set M := GLSProjections.residual X (relativeCovariance Z G) with hM
  set K := estimator X (relativeCovariance Z G)*Z with hK
  have hMZ : M*Z=Z-X*K := by
    rw [hM,GLSProjections.residual,Matrix.sub_mul,Matrix.one_mul,hK,Matrix.mul_assoc]
  have hsplit : X*K=Z*H*K.toRows₁+XW*K.toRows₂ := by
    conv_lhs => rw [← Matrix.fromRows_toRows K]
    rw [hXdef,Matrix.fromCols_mul_fromRows]
  have hXWZ : XW.transpose*Z=0 := by
    simpa only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_zero] using
      congrArg Matrix.transpose hZW
  have hgram : XW.transpose*XW*K.toRows₂=0 := by
    have hrows : XW.transpose*(M*Z)=0 := by
      rw [← Matrix.mul_assoc,orthogonal_rows Z H XW hZW hX G hG,Matrix.zero_mul]
    rw [hMZ,hsplit] at hrows
    simpa only [Matrix.mul_sub,Matrix.mul_add,← Matrix.mul_assoc,hXWZ,Matrix.zero_mul,
      zero_sub,zero_add,neg_eq_zero] using hrows
  have hzero : XW*K.toRows₂=0 := by
    have hq : (XW*K.toRows₂).transpose*(XW*K.toRows₂)=0 := by
      rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc XW.transpose,hgram,
        Matrix.mul_zero]
    ext i j
    have hd := congrFun (congrFun hq j) j
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.zero_apply] at hd
    have hnn : ∀ k ∈ Finset.univ, 0 ≤ (XW*K.toRows₂) k j*(XW*K.toRows₂) k j :=
      fun k _ ↦ mul_self_nonneg _
    have hk := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hd i (Finset.mem_univ i)
    simpa only [Matrix.zero_apply] using mul_self_eq_zero.mp hk
  have hPXW := projection_fixes_orthogonal Z XW hZW
  rw [diagnosticO,Matrix.mul_assoc,← hM,hMZ,hsplit]
  simp only [Matrix.mul_sub,Matrix.mul_add,← Matrix.mul_assoc,residual_matrix_annihilates,
    Matrix.zero_mul,hPXW,zero_sub,zero_add]
  rw [hzero,neg_zero]

/-- Main identity: the actual fitted O diagnostic is the pure-error projection. -/
theorem O_eq_noise (Z : Matrix ι κ ℝ) (H : Matrix κ p₁ ℝ) (XW : Matrix ι p₂ ℝ)
    (hZW : Z.transpose*XW=0)
    (hX : Function.Injective (Matrix.fromCols (Z*H) XW).mulVec)
    (G : Matrix κ κ ℝ) (hG : G.PosSemidef) :
    diagnosticO Z (Matrix.fromCols (Z*H) XW) G=noiseProjection Z (Matrix.fromCols (Z*H) XW) := by
  have hPZ := O_annihilates_random Z H XW hZW hX G hG
  have hV := relative_covariance_posDef Z G hG
  have hMX := residual_annihilates_design (Matrix.fromCols (Z*H) XW) _ hX hV
  have hMXW : GLSProjections.residual (Matrix.fromCols (Z*H) XW) (relativeCovariance Z G)*XW=0 := by
    rw [Matrix.mul_fromCols,← Matrix.fromCols_zero] at hMX
    exact (Matrix.fromCols_inj hMX).2
  have hMR : GLSProjections.residual (Matrix.fromCols (Z*H) XW) (relativeCovariance Z G)*
      noiseProjection Z (Matrix.fromCols (Z*H) XW)=noiseProjection Z (Matrix.fromCols (Z*H) XW) :=
    residual_fixes_combined Z (Matrix.fromCols (Z*H) XW) G hG
  have hPR : residualMatrix Z*residualMatrix (Matrix.fromCols Z (Matrix.fromCols (Z*H) XW))=
      residualMatrix (Matrix.fromCols Z (Matrix.fromCols (Z*H) XW)) :=
    projection_fixes_combined Z (Matrix.fromCols (Z*H) XW)
  apply Matrix.mulVec_injective
  funext x
  obtain ⟨a,ha⟩ := residual_decomposition Z x
  obtain ⟨c,d,hcd⟩ := augmented_decomposition Z (Matrix.fromCols (Z*H) XW) x
  have hPx : residualMatrix Z *ᵥ x-noiseProjection Z (Matrix.fromCols (Z*H) XW) *ᵥ x=
      XW *ᵥ (d ∘ Sum.inr) := by
    have hh := congrArg (fun v ↦ residualMatrix Z *ᵥ v) hcd
    simp only [Matrix.mulVec_add,Matrix.mulVec_sub,Matrix.mulVec_mulVec] at hh
    rw [residual_matrix_annihilates,Matrix.zero_mulVec,zero_add,projection_design Z H XW hZW,
      Matrix.fromCols_mulVec,Matrix.zero_mulVec,zero_add,hPR] at hh
    exact hh.symm
  have hx : x=(residualMatrix Z *ᵥ x-noiseProjection Z (Matrix.fromCols (Z*H) XW) *ᵥ x)+
      noiseProjection Z (Matrix.fromCols (Z*H) XW) *ᵥ x+Z *ᵥ a := by
    rw [ha]
    abel
  have h1 : diagnosticO Z (Matrix.fromCols (Z*H) XW) G *ᵥ (XW *ᵥ (d ∘ Sum.inr))=0 := by
    rw [diagnosticO,Matrix.mulVec_mulVec,Matrix.mul_assoc,hMXW,Matrix.mul_zero,Matrix.zero_mulVec]
  have h2 : diagnosticO Z (Matrix.fromCols (Z*H) XW) G *ᵥ
      (noiseProjection Z (Matrix.fromCols (Z*H) XW) *ᵥ x)=
      noiseProjection Z (Matrix.fromCols (Z*H) XW) *ᵥ x := by
    rw [diagnosticO,Matrix.mulVec_mulVec,Matrix.mul_assoc,hMR]
    exact congrArg (fun A ↦ A *ᵥ x) hPR
  have h3 : diagnosticO Z (Matrix.fromCols (Z*H) XW) G *ᵥ (Z *ᵥ a)=0 := by
    rw [Matrix.mulVec_mulVec,hPZ,Matrix.zero_mulVec]
  conv_lhs => rw [hx]
  rw [Matrix.mulVec_add,Matrix.mulVec_add,hPx,h1,h2,h3,zero_add,add_zero]

/-- The fitted O offset of the general conditional representation vanishes. -/
theorem O_offset_zero (Z : Matrix ι κ ℝ) (H : Matrix κ p₁ ℝ) (XW : Matrix ι p₂ ℝ)
    (hZW : Z.transpose*XW=0)
    (hX : Function.Injective (Matrix.fromCols (Z*H) XW).mulVec)
    (G : Matrix κ κ ℝ) (hG : G.PosSemidef) (y : ι → ℝ) :
    diagnosticO Z (Matrix.fromCols (Z*H) XW) G *ᵥ
      (meanProjection Z (Matrix.fromCols (Z*H) XW) *ᵥ y)=0 := by
  rw [O_eq_noise Z H XW hZW hX G hG,meanProjection,Matrix.mulVec_mulVec,Matrix.mul_sub,
    Matrix.mul_one,noiseProjection,residual_matrix_idempotent,sub_self,Matrix.zero_mulVec]

/-- The actual Gaussian O secondary matrix is exactly the pure-error projection,
so its extra covariance `Σ_O - R` is zero. -/
theorem O_secondary_eq_noise (Z : Matrix ι κ ℝ) (H : Matrix κ p₁ ℝ) (XW : Matrix ι p₂ ℝ)
    (hZW : Z.transpose*XW=0)
    (hX : Function.Injective (Matrix.fromCols (Z*H) XW).mulVec)
    (G : Matrix κ κ ℝ) (hG : G.PosSemidef) :
    secondaryO Z (Matrix.fromCols (Z*H) XW) G=noiseProjection Z (Matrix.fromCols (Z*H) XW) := by
  rw [secondaryO,O_eq_noise Z H XW hZW hX G hG]
  have hs := sqrt_fixes_combined Z (Matrix.fromCols (Z*H) XW) G hG
  have hsym : (CFC.sqrt (relativeCovariance Z G)).transpose=CFC.sqrt (relativeCovariance Z G) := by
    have hh := (CFC.sqrt_nonneg (relativeCovariance Z G)).posSemidef.isHermitian
    simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hh
  simpa only [Matrix.transpose_mul,hsym,noiseProjection,residual_matrix_symmetric] using
    congrArg Matrix.transpose hs

theorem O_extra_zero (Z : Matrix ι κ ℝ) (H : Matrix κ p₁ ℝ) (XW : Matrix ι p₂ ℝ)
    (hZW : Z.transpose*XW=0)
    (hX : Function.Injective (Matrix.fromCols (Z*H) XW).mulVec)
    (G : Matrix κ κ ℝ) (hG : G.PosSemidef) :
    secondaryO Z (Matrix.fromCols (Z*H) XW) G*(secondaryO Z (Matrix.fromCols (Z*H) XW) G).transpose-
      noiseProjection Z (Matrix.fromCols (Z*H) XW)=0 := by
  rw [O_secondary_eq_noise Z H XW hZW hX G hG,noiseProjection,residual_matrix_symmetric,
    residual_matrix_idempotent,sub_self]


open LikelihoodSummaries GaussianSubspaces MLPrediction ProjectedStatisticKernel
  RandomLMMKernels LikelihoodPrediction MLREMLGeneralCalibration

set_option maxHeartbeats 1200000 in
/-- Corollary `cor:orthogonal-fixed`: ML/REML O calibration for a fixed design
whose columns, after a nonsingular change of coordinates `T`, split into a block
`Z H` inside the random-design span and a block `X_W` orthogonal to it. The
fitted offset and extra secondary covariance vanish identically, so only the
pure-error grid nondegeneracy (PN) remains. Containment is not required. -/
theorem orthogonal_O_calibration {Ω J : Type*} [Fintype J] [Nonempty J] [MeasurableSpace Ω]
    {p₁ p₂ : Type*} [Fintype p₁] [Fintype p₂] [DecidableEq p₁] [DecidableEq p₂]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (N q : ℕ → ℕ) (p : ℕ) (hN : ∀ n, 0 < N n) (hNlim : Tendsto N atTop atTop)
    (Z : (n : ℕ) → Matrix (Fin (N n)) (Fin (q n)) ℝ)
    (X : (n : ℕ) → Matrix (Fin (N n)) (Fin p) ℝ)
    (H : (n : ℕ) → Matrix (Fin (q n)) p₁ ℝ) (XW : (n : ℕ) → Matrix (Fin (N n)) p₂ ℝ)
    (T : ℕ → Matrix (p₁ ⊕ p₂) (Fin p) ℝ) (T' : ℕ → Matrix (Fin p) (p₁ ⊕ p₂) ℝ)
    (hTT' : ∀ n, T n*T' n=1) (hT'T : ∀ n, T' n*T n=1)
    (hsplit : ∀ n, X n=Matrix.fromCols (Z n*H n) (XW n)*T n)
    (hZW : ∀ n, (Z n).transpose*XW n=0)
    (hX : ∀ n, Function.Injective (X n).mulVec)
    (hR : ∀ n, 0 < noiseDimension (Z n) (X n))
    (hq : Tendsto (fun n ↦ ((Z n).rank : ℝ)/(N n : ℝ)) atTop (𝓝 0))
    (β : ℕ → Fin p → ℝ) (G₀ : (n : ℕ) → Matrix (Fin (q n)) (Fin (q n)) ℝ)
    (σ K : ℝ) (hσ : 0 < σ) (hK : 0 < K) (hG : ∀ n, (G₀ n).PosSemidef)
    (htrace : ∀ n, (Z n*G₀ n*(Z n).transpose).trace ≤ K*(N n : ℝ))
    (b : (n : ℕ) → Ω → Fin (q n) → ℝ) (ε : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (hmb : ∀ n, Measurable (b n)) (hmε : ∀ n, Measurable (ε n))
    (hu : ∀ n i, MemLp (fun ω ↦ (Z n *ᵥ b n ω) i) 2 (P n))
    (hum : ∀ n i, (∫ ω, (Z n *ᵥ b n ω) i ∂P n)=0)
    (hucov : ∀ n, GaussianMatrixTransforms.covarianceMatrix (fun ω ↦ Z n *ᵥ b n ω) (P n)=Z n*G₀ n*(Z n).transpose)
    (hε : ∀ n, HasLaw (ε n) (standardNormalLaw (Fin (N n))) (P n))
    (hbε : ∀ n, IndepFun (b n) (ε n) (P n))
    (F : (n : ℕ) → Set (CovarianceParameter (Fin (q n))))
    (htrue : ∀ n, (⟨(σ^2,G₀ n),sq_pos_of_pos hσ,hG n⟩ : CovarianceParameter (Fin (q n))) ∈ F n)
    (fit : (n : ℕ) → Ω → F n) (δ : ℕ → Ω → ℝ) (restricted : Bool)
    (hδ : StochasticBounds.Small P (fun n ω ↦ δ n ω/(N n : ℝ)))
    (hfit : ∀ n, ∀ᵐ ω ∂P n,
      ApproximateGlobal (fun θ : F n ↦ objective restricted (Z n) (X n)
        (X n *ᵥ β n+Z n *ᵥ b n ω+σ • ε n ω) θ.val) (fit n ω) (δ n ω))
    (select : (n : ℕ) → ((Fin (N n) → ℝ) × ℝ) → F n)
    (hselect : ∀ n, Measurable (select n))
    (hselection : ∀ n ω, fit n ω=select n (summary (Z n) (X n)
      (X n *ᵥ β n+Z n *ᵥ b n ω+σ • ε n ω)))
    (w : (n : ℕ) → ((Fin (N n) → ℝ) × ℝ) → J → Fin (N n) → Fin (N n) → ℝ)
    (hw : ∀ n, Measurable (w n))
    (hw01 : ∀ n v c j i, 0 ≤ w n v c j i ∧ w n v c j i ≤ 1)
    (ho : ∀ n v c j l, (∀ i, w n v c j i ≤ w n v c l i) ∨ (∀ i, w n v c l i ≤ w n v c j i))
    (useCvM : Bool) :
    let y := fun n ω ↦ X n *ᵥ β n+Z n *ᵥ b n ω+σ • ε n ω
    let Q := fun n ω ↦ summary (Z n) (X n) (y n ω)
    let θ := fun n v ↦ (select n v).val
    let hθ : ∀ n, Measurable (θ n) := fun n ↦ measurable_subtype_coe.comp (hselect n)
    let t := fun n v ↦ (θ n v).val.1
    let ht : ∀ n, Measurable (t n) := fun n ↦ (measurable_subtype_coe.comp (hθ n)).fst
    let G := fun n v ↦ (t n v)⁻¹ • (θ n v).val.2
    let hmG : ∀ n, Measurable (G n) := fun n ↦ (ht n).inv.smul ((measurable_subtype_coe.comp (hθ n)).snd)
    let A := fun n v ↦ GeneralConditionalMarks.fittedDiagnostics (Z n) (X n) (G n) v false
    let hmA : ∀ n, Measurable (A n) := fun n ↦ (measurable_pi_apply false).comp
      (GeneralConditionalMarks.fitted_diagnostics_measurable (Z n) (X n) (G n) (hmG n))
    let D := fun n v ↦ SecondaryDiagnosticLaw.fittedSecondary (Z n) (X n) (G n) v false
    let hmD : ∀ n, Measurable (D n) := fun n ↦ (measurable_pi_apply false).comp
      (SecondaryDiagnosticLaw.fitted_secondary_measurable (Z n) (X n) (G n) (hmG n))
    let μ := fun n ↦ GeneralScaleKernel.primaryKernel useCvM (Z n) (X n) (t n) (ht n) (A n) (hmA n) (w n) (hw n)
    let ρ := fun n ↦ GeneralScaleKernel.referenceKernel useCvM (D n) (hmD n) (w n) (hw n)
    (∀ c γ, 0 < γ → ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop,
      P n {ω | ¬Nondegenerate useCvM (Matrix.fromCols (Z n) (X n)) (w n (Q n ω) c) a}<ENNReal.ofReal γ) →
    (∀ n, (P n |>.map (fun ω ↦ (Q n ω,fun c ↦ statistic useCvM (w n (Q n ω) c)
      ((Real.sqrt (t n (Q n ω)))⁻¹ • (A n (Q n ω) *ᵥ y n ω))))).IsCondKernel (μ n)) ∧
    ScaleRankLaw.RankValid P (fun n ω ↦ μ n (Q n ω)) (fun n ω ↦ ρ n (Q n ω)) ∧
    ScaleUnconditionalCalibration.RankValid P (fun n ↦ (Fin (N n) → ℝ) × ℝ) Q μ ρ := by
  intro y Q θ hθ t ht G hmG A hmA D hmD μ ρ hPN
  have hgen := mlreml_general_calibration P N q p hN hNlim Z X hX hR hq β G₀ σ K hσ hK hG htrace
    b ε hmb hmε hu hum hucov hε hbε F htrue fit δ restricted hδ hfit select hselect hselection
    w hw hw01 ho false useCvM
  -- Fitted relative covariances are positive semidefinite.
  have hGfit n v : (G n v).PosSemidef :=
    (θ n v).property.2.smul (inv_nonneg.mpr (θ n v).property.1.le)
  -- The coordinates of the split design are injective.
  have hXs n : Function.Injective (Matrix.fromCols (Z n*H n) (XW n)).mulVec := by
    have he : Matrix.fromCols (Z n*H n) (XW n)=X n*T' n := by
      rw [hsplit n,Matrix.mul_assoc,hTT' n,Matrix.mul_one]
    rw [he]
    exact DesignReparametrization.reparam_injective (X n) (T' n) (T n) (hTT' n) (hX n)
  have hXinj' n := hXs n
  -- The actual fitted O diagnostic is the pure-error projection.
  have hA n v : A n v=noiseProjection (Z n) (X n) := by
    change GeneralConditionalMarks.fittedDiagnostics (Z n) (X n) (G n) v false=_
    rw [hsplit n,DesignReparametrization.fittedDiagnostics_reparam (Z n) _ (T n) (T' n)
      (hTT' n) (hT'T n) (hXs n) (G n) (hGfit n) v false,
      DesignReparametrization.noise_reparam (Z n) _ (T n) (T' n) (hTT' n)]
    exact O_eq_noise (Z n) (H n) (XW n) (hZW n) (hXs n) (G n v) (hGfit n v)
  have hD n v : D n v=noiseProjection (Z n) (X n) := by
    change SecondaryDiagnosticLaw.fittedSecondary (Z n) (X n) (G n) v false=_
    rw [hsplit n,DesignReparametrization.fittedSecondary_reparam (Z n) _ (T n) (T' n)
      (hTT' n) (hT'T n) (hXs n) (G n) (hGfit n) v false,
      DesignReparametrization.noise_reparam (Z n) _ (T n) (T' n) (hTT' n)]
    exact O_secondary_eq_noise (Z n) (H n) (XW n) (hZW n) (hXs n) (G n v) (hGfit n v)
  -- (GC): the offset vanishes identically.
  have hoff : ∀ c : J, ∀ r : ℝ, 0 < r → Tendsto (fun n ↦ P n {ω | r < ‖fun l ↦
      (Real.sqrt (N n : ℝ))⁻¹*(w n (Q n ω) c l ⬝ᵥ GeneralScaleKernel.offset (t n) (A n) (Q n ω))‖})
      atTop (𝓝 0) := by
    intro c r hr
    have hz n ω : GeneralScaleKernel.offset (t n) (A n) (Q n ω)=0 := by
      rw [GeneralScaleKernel.offset,hA n]
      change (Real.sqrt (t n (Q n ω)))⁻¹ • (noiseProjection (Z n) (X n) *ᵥ
        (meanProjection (Z n) (X n) *ᵥ y n ω))=0
      rw [Matrix.mulVec_mulVec,meanProjection,Matrix.mul_sub,Matrix.mul_one,noiseProjection,
        residual_matrix_idempotent,sub_self,Matrix.zero_mulVec,smul_zero]
    have he n : {ω | r < ‖fun l ↦ (Real.sqrt (N n : ℝ))⁻¹*(w n (Q n ω) c l ⬝ᵥ
        GeneralScaleKernel.offset (t n) (A n) (Q n ω))‖}=∅ := by
      ext ω
      simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false,not_lt]
      rw [hz n ω]
      simp only [dotProduct_zero,mul_zero]
      have h0 : (fun _ : Fin (N n) ↦ (0 : ℝ))=0 := rfl
      rw [h0,norm_zero]
      exact hr.le
    simp only [he,measure_empty,tendsto_const_nhds]
  -- (GC): the extra secondary covariance vanishes identically.
  have hvar : ∀ c : J, ∀ a : ℝ, 0 < a → Tendsto (fun n ↦ P n {ω | ∃ l,
      a < (w n (Q n ω) c l ⬝ᵥ ((D n (Q n ω)*(D n (Q n ω)).transpose-noiseProjection (Z n) (X n))
        *ᵥ w n (Q n ω) c l))/(N n : ℝ)}) atTop (𝓝 0) := by
    intro c a ha
    have hzero n v : D n v*(D n v).transpose-noiseProjection (Z n) (X n)=0 := by
      rw [hD n v,noiseProjection,residual_matrix_symmetric,residual_matrix_idempotent,sub_self]
    have he n : {ω | ∃ l, a < (w n (Q n ω) c l ⬝ᵥ ((D n (Q n ω)*(D n (Q n ω)).transpose-
        noiseProjection (Z n) (X n)) *ᵥ w n (Q n ω) c l))/(N n : ℝ)}=∅ := by
      ext ω
      simp only [hzero,Matrix.zero_mulVec,dotProduct_zero,zero_div,Set.mem_setOf_eq,
        Set.mem_empty_iff_false,iff_false,not_exists,not_lt]
      exact fun _ ↦ ha.le
    simp only [he,measure_empty,tendsto_const_nhds]
  exact hgen hoff hvar hPN

end OrthogonalFixedCalibration
end ResidualProcesses
