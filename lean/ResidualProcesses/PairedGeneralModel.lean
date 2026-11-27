import ResidualProcesses.PairedGeneralDefs
import ResidualProcesses.CovarianceLimitPSD
import ResidualProcesses.GeneralPenrose
import ResidualProcesses.PairedModel

/-! The paired example instantiates the general oracle, estimated and
secondary theorems literally. This file proves the required matrix
identities (`residualMatrix G = Q`, `relativeCovariance G Λ = σ⁻² Σ`,
`predictor = blup`, the ordering `U` and the marks `Z` in `Fin (2m)`
coordinates), the model hypothesis `hmodel` with the constant conditioning
variable, and conditions (O2), (O3) in the matrix form of the general
theorems. -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped NNReal ENNReal BigOperators Real MatrixOrder Matrix.Norms.L2Operator

namespace ResidualProcesses
namespace PairedGeneralForm

open PairedMatrices PairedMatrixLimit PairedRemainders CDFGeometry
open GeneralPenrose GeneralProjection LMMOracle LMMFiniteLaws LMMFiniteIndicators
open LMMIndicatorOracle MixedGaussianConstruction PairedOracleConditions
open PairedCovarianceMatrices GaussianMatrixTransforms GaussianLinear

section Matrices

variable (m : ℕ)

theorem groupDesignFin_mul_groupInverse :
    groupDesignFin m*(groupInverse m).submatrix id (rowEquiv m).symm =
      (groupDesign m*groupInverse m).submatrix (rowEquiv m).symm (rowEquiv m).symm := by
  rw [Matrix.submatrix_mul (groupDesign m) (groupInverse m) _ id _ Function.bijective_id]
  rfl

/-- The Moore–Penrose inverse of the group design in `Fin (2m)`
coordinates is the reindexed explicit group inverse. -/
theorem pseudoinverse_groupDesignFin :
    pseudoinverse (groupDesignFin m) = (groupInverse m).submatrix id (rowEquiv m).symm := by
  obtain ⟨h1,h2,h3,h4⟩ := group_penrose_equations m
  symm
  apply pseudoinverse_unique
  · rw [groupDesignFin_mul_groupInverse,groupDesignFin,Matrix.submatrix_mul_equiv,h1]
  · rw [groupDesignFin,Matrix.submatrix_mul_equiv,
      ← Matrix.submatrix_mul (groupInverse m*groupDesign m) (groupInverse m) id id
        (rowEquiv m).symm Function.bijective_id,h2]
  · rw [groupDesignFin_mul_groupInverse,Matrix.transpose_submatrix,h3]
  · rw [groupDesignFin,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id,h4]

/-- **Identity 1.** The residual projection of the group design in
`Fin (2m)` coordinates is the reindexed paired projection `Q`. -/
theorem residualMatrix_groupDesignFin :
    residualMatrix (groupDesignFin m) =
      (projection m).submatrix (rowEquiv m).symm (rowEquiv m).symm := by
  rw [residual_pseudoinverse_formula,pseudoinverse_groupDesignFin,groupDesignFin_mul_groupInverse,
    projection,Matrix.submatrix_sub,Pi.sub_apply,Pi.sub_apply,Matrix.submatrix_one_equiv]

theorem groupDesignFin_mul_transpose :
    groupDesignFin m*(groupDesignFin m).transpose =
      (groupDesign m*(groupDesign m).transpose).submatrix (rowEquiv m).symm (rowEquiv m).symm := by
  rw [groupDesignFin,Matrix.transpose_submatrix,
    Matrix.submatrix_mul (groupDesign m) (groupDesign m).transpose _ id _ Function.bijective_id]

theorem contribution_groupDesignFin (v w : ℝ) :
    contribution (groupDesignFin m) (relativeIntercept m v w) =
      ((2*w)⁻¹ • randomCovariance m v w).submatrix (rowEquiv m).symm (rowEquiv m).symm := by
  rw [contribution,relativeIntercept,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    groupDesignFin_mul_transpose,randomCovariance]
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,div_eq_inv_mul,mul_assoc]

theorem relativeCovariance_groupDesignFin (v w : ℝ) :
    relativeCovariance (groupDesignFin m) (relativeIntercept m v w) =
      (1+(2*w)⁻¹ • randomCovariance m v w).submatrix (rowEquiv m).symm (rowEquiv m).symm := by
  rw [relativeCovariance,contribution_groupDesignFin,Matrix.submatrix_add,Pi.add_apply,
    Pi.add_apply,Matrix.submatrix_one_equiv]

theorem one_add_relative_random (v w : ℝ) (hw : w ≠ 0) :
    (1 : Matrix (Row m) (Row m) ℝ)+(2*w)⁻¹ • randomCovariance m v w =
      (2*w)⁻¹ • covariance m v w := by
  have hs : (2*w) ≠ 0 := mul_ne_zero (by norm_num) hw
  rw [covariance_decomposition,smul_add,smul_smul,inv_mul_cancel₀ hs,one_smul]

/-- **Identity 2.** The relative covariance `V = I + G Λ Gᵀ` is `σ⁻² Σ`
with `σ² = 2w`, reindexed. -/
theorem relativeCovariance_eq (v w : ℝ) (hw : w ≠ 0) :
    relativeCovariance (groupDesignFin m) (relativeIntercept m v w) =
      (2*w)⁻¹ • (covariance m v w).submatrix (rowEquiv m).symm (rowEquiv m).symm := by
  rw [relativeCovariance_groupDesignFin,one_add_relative_random m v w hw]
  rfl

/-- **Identity 3.** The BLUP predictor of the general theorems is the
reindexed paired BLUP matrix. -/
theorem predictor_eq (v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    predictor (groupDesignFin m) (relativeIntercept m v w) (relativeIntercept m v w) =
      (blup m v w).submatrix (rowEquiv m).symm (rowEquiv m).symm := by
  rw [predictor,contribution_groupDesignFin,relativeCovariance_groupDesignFin,
    Matrix.inv_submatrix_equiv,Matrix.submatrix_mul_equiv,relative_blup_eq m v w hv hw]

end Matrices

section Vectors

variable {Ω : Type*} (M D : ℕ → Ω → ℝ) (a β : ℝ) (m : ℕ)

theorem residual_comp_rowEquiv (ω : Ω) :
    residual M D a β m ω ∘ rowEquiv m = observations M D m ω-design m *ᵥ ![a,β] := by
  funext k
  simp only [Function.comp_apply,residual,Equiv.symm_apply_apply]

/-- **Identity 4.** The general ordering `U = μ + predictor r` is the
reindexed paired BLUP ordering. -/
theorem ordering_eq (v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) (ω : Ω) :
    meanFin a β m+predictor (groupDesignFin m) (relativeIntercept m v w)
      (relativeIntercept m v w) *ᵥ residual M D a β m ω =
      fun i ↦ ordering m v w (observations M D m ω) a β ((rowEquiv m).symm i) := by
  rw [predictor_eq m v w hv hw]
  funext i
  simp only [Pi.add_apply,meanFin,ordering,Matrix.submatrix_mulVec_equiv,
    Equiv.symm_symm,Function.comp_apply,residual_comp_rowEquiv]

/-- **Identity 5.** The general marks `Z = σ⁻¹ B r` are the reindexed
scaled projected residuals. -/
theorem marks_eq (w : ℝ) (ω : Ω) :
    ((scale w)⁻¹ • residualMatrix (groupDesignFin m)) *ᵥ residual M D a β m ω =
      fun i ↦ ((√(2*w))⁻¹ • (projection m *ᵥ (observations M D m ω-design m *ᵥ ![a,β])))
        ((rowEquiv m).symm i) := by
  rw [residualMatrix_groupDesignFin,Matrix.smul_mulVec]
  funext i
  simp only [Pi.smul_apply,scale,Matrix.submatrix_mulVec_equiv,Equiv.symm_symm,
    Function.comp_apply,residual_comp_rowEquiv]

end Vectors

section Parameters

/-- **Identity 6.** `Λ = D₁ I` is positive semidefinite for `w ≤ v`. -/
theorem relativeIntercept_posSemidef (m : ℕ) (v w : ℝ) (hwv : w ≤ v) (hw : 0 < w) :
    (relativeIntercept m v w).PosSemidef := by
  have hc : (0:ℝ) ≤ (v-w)/(2*w) := div_nonneg (by linarith) (by linarith)
  exact Matrix.PosSemidef.one.smul hc

theorem relativeIntercept_transpose (m : ℕ) (v w : ℝ) :
    (relativeIntercept m v w).transpose = relativeIntercept m v w := by
  rw [relativeIntercept,Matrix.transpose_smul,Matrix.transpose_one]

theorem scale_ne_zero (w : ℝ) (hw : 0 < w) : scale w ≠ 0 :=
  Real.sqrt_ne_zero'.mpr (by linarith)

theorem scale_sq (w : ℝ) (hw : 0 < w) : (scale w)^2 = 2*w :=
  Real.sq_sqrt (by linarith)

end Parameters

section General

/-- For a constant conditioning variable the regular conditional
distribution is the law of the conditioned variable. -/
theorem condDistrib_const_unit {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    [StandardBorelSpace F] [Nonempty F] (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Ω → F) (hR : Measurable R) :
    ∀ᵐ e ∂P.map (fun _ : Ω ↦ ()), condDistrib R (fun _ ↦ ()) P e = P.map R := by
  have hmap : P.map (fun _ : Ω ↦ ()) = Measure.dirac () := by
    rw [Measure.map_const,measure_univ,one_smul]
  have h := condDistrib_ae_eq_of_measure_eq_compProd (μ := P) (X := fun _ : Ω ↦ ())
    (Y := R) measurable_const.aemeasurable hR.aemeasurable
    (κ := Kernel.const Unit (P.map R)) (by
      rw [hmap,Measure.dirac_unit_compProd_const,Measure.map_map measurable_prodMk_left hR]
      rfl)
  filter_upwards [h] with e he
  rw [he,Kernel.const_apply]

/-- The `L²` operator norm of a real matrix is bounded by the sum of the
absolute values of its entries. -/
theorem l2_opNorm_le_sum_abs {S : Type*} [Fintype S] [DecidableEq S] (A : Matrix S S ℝ) :
    ‖A‖ ≤ ∑ i, ∑ j, |A i j| := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
  intro x
  have hx (j : S) : |x j| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  have happ : (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) A x =
      WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) := rfl
  rw [happ,EuclideanSpace.norm_eq]
  have hnn (i : S) : 0 ≤ ‖(WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) : EuclideanSpace ℝ S) i‖ :=
    norm_nonneg _
  calc
    √(∑ i, ‖(WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) : EuclideanSpace ℝ S) i‖^2)
        ≤ √((∑ i, ‖(WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) : EuclideanSpace ℝ S) i‖)^2) :=
          Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hnn i)
    _ = ∑ i, ‖(WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) : EuclideanSpace ℝ S) i‖ :=
          Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ hnn i)
    _ ≤ ∑ i, ∑ j, |A i j| * ‖x‖ := by
          apply Finset.sum_le_sum
          intro i _
          change |∑ j, A i j*x j| ≤ _
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
    _ = (∑ i, ∑ j, |A i j|) * ‖x‖ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm

/-- Entrywise convergence in probability of real matrices gives
convergence in probability for the matrix metric. -/
theorem tendstoInMeasure_matrix_of_entries {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S]
    (P : Measure Ω) (C : ℕ → Ω → Matrix S S ℝ) (B : Ω → Matrix S S ℝ)
    (h : ∀ i j, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P {ω | ε ≤ |C n ω i j-B ω i j|}) atTop (𝓝 0)) :
    TendstoInMeasure P C atTop B := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  set c : ℝ := (Fintype.card S:ℝ)*(Fintype.card S:ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  set δ : ℝ := ε/(c+1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hsub (n : ℕ) : {ω | ε ≤ dist (C n ω) (B ω)} ⊆
      ⋃ i, ⋃ j, {ω | δ ≤ |C n ω i j-B ω i j|} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq,not_exists,not_le] at hcon
    have hlt : dist (C n ω) (B ω) < ε := by
      rw [dist_eq_norm]
      calc
        ‖C n ω-B ω‖ ≤ ∑ i, ∑ j, |(C n ω-B ω) i j| := l2_opNorm_le_sum_abs _
        _ ≤ ∑ i : S, ∑ j : S, δ := by
              apply Finset.sum_le_sum
              intro i _
              apply Finset.sum_le_sum
              intro j _
              exact (hcon i j).le
        _ = c*δ := by
              simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc]
              ring
        _ < ε := by
              rw [hδ,mul_div_assoc',div_lt_iff₀ (by positivity)]
              nlinarith
    exact absurd hω (not_le.mpr hlt)
  have hsum : Tendsto (fun n ↦ ∑ i : S, ∑ j : S, P {ω | δ ≤ |C n ω i j-B ω i j|}) atTop
      (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset S) (fun i _ ↦
      tendsto_finsetSum (Finset.univ : Finset S) (fun j _ ↦ h i j δ hδ0))
    simpa only [Finset.sum_const_zero] using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
  intro n
  exact (measure_mono (hsub n)).trans ((measure_iUnion_fintype_le _ _).trans
    (Finset.sum_le_sum fun i _ ↦ measure_iUnion_fintype_le _ _))

end General

section Kernels

/-- The empirical ordering cdf of the general theorems is the paired
empirical ordering cdf after reindexing. -/
theorem indicatorCdf_eq (m : ℕ) (u : Row m → ℝ) (t : ℝ) :
    indicatorCdf (fun i ↦ u ((rowEquiv m).symm i)) t = empiricalOrderingCDF m u t := by
  unfold indicatorCdf empiricalOrderingCDF
  rw [Fintype.sum_equiv (rowEquiv m).symm (fun i ↦ threshold (u ((rowEquiv m).symm i)) t)
    (fun i ↦ threshold (u i) t) (fun _ ↦ rfl),Nat.cast_mul,Nat.cast_ofNat]

/-- The (O2) matrices of the general theorems are the paired leading
kernels `(2m)⁻¹ aₛᵀ Q aₜ` after reindexing. -/
theorem weightedCovariance_eq_leadingKernel (m : ℕ) (v w : ℝ) (u : Row m → ℝ)
    {τ : Type*} [Fintype τ] [DecidableEq τ] (tS : τ → ℝ) (j k : τ) :
    weightedCovariance (groupDesignFin m) (indicatorWeights (fun i ↦ u ((rowEquiv m).symm i)) tS)
      j k = leadingKernel m v w u (tS j) (tS k) := by
  have hn : (√((2*m:ℕ):ℝ))⁻¹*(√((2*m:ℕ):ℝ))⁻¹ = (2*(m:ℝ))⁻¹ := by
    rw [← mul_inv,Real.mul_self_sqrt (by positivity),Nat.cast_mul,Nat.cast_ofNat]
  rw [weighted_covariance_eq,residualMatrix_groupDesignFin,leadingKernel,
    projected_relative_covariance,Matrix.mul_assoc,Matrix.mul_apply,Finset.sum_div]
  refine Fintype.sum_equiv (rowEquiv m).symm _ _ (fun i ↦ ?_)
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.submatrix_apply,indicatorWeights,
    Matrix.mulVec,dotProduct]
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_div]
  refine Fintype.sum_equiv (rowEquiv m).symm _ _ (fun l ↦ ?_)
  linear_combination (threshold (u ((rowEquiv m).symm i)) (tS j)*
    projection m ((rowEquiv m).symm i) ((rowEquiv m).symm l)*
    threshold (u ((rowEquiv m).symm l)) (tS k))*hn

/-- The deterministic limit kernel `K⁰(s,t)` on the threshold index. -/
noncomputable def K0 (F0 : StieltjesFunction ℝ) (G0 : ℝ → ℝ) (β : ℝ) :
    Index F0 → Index F0 → ℝ :=
  fun s t ↦ Paired.oracleKernel G0 β (toThreshold F0 s) (toThreshold F0 t)

/-- The variance `vC = κ² v` of the BLUP centers is positive. -/
theorem paired_vC_ne_zero (b e : ℝ≥0) (hb : 0 < b) (he : 0 < e) :
    let v : ℝ≥0 := b+e/2
    let w : ℝ≥0 := e/2
    let κ : ℝ := 1-(w:ℝ)/(v:ℝ)
    NNReal.mk (κ^2) (sq_nonneg κ)*v ≠ 0 := by
  intro v w κ
  have hw : 0 < w := by positivity
  have hgap : w < v := lt_add_of_pos_left _ hb
  have hwR : (0:ℝ) < w := by exact_mod_cast hw
  have hgapR : (w:ℝ) < v := by exact_mod_cast hgap
  have hκ := Paired.shrinkage_bounds (v:ℝ) (w:ℝ) hwR hgapR
  intro h
  have h' := congrArg NNReal.toReal h
  simp only [NNReal.coe_mul,NNReal.coe_mk,NNReal.coe_zero] at h'
  rcases mul_eq_zero.mp h' with h1|h1
  · exact (pow_ne_zero 2 hκ.1.ne') h1
  · exact (hwR.trans hgapR).ne' h1

end Kernels

section Model

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem residual_measurable (M D : ℕ → Ω → ℝ) (hM : ∀ j, Measurable (M j))
    (hD : ∀ j, Measurable (D j)) (a β : ℝ) (m : ℕ) : Measurable (residual M D a β m) := by
  apply measurable_pi_iff.mpr
  intro i
  have h : (fun ω ↦ residual M D a β m ω i) = fun ω ↦
      observations M D m ω ((rowEquiv m).symm i)-(design m *ᵥ ![a,β]) ((rowEquiv m).symm i) := rfl
  rw [h]
  exact ((measurable_pi_apply _).comp (observations_measurable M D hM hD m)).sub_const _

/-- **`hmodel` for the paired example.** With the constant design
`D m = ()`, the conditional law of `r = Y − Xβ` is `N(0, σ² V)` with
`σ² = 2w` and `V = I + D₁ G Gᵀ`. -/
theorem paired_hmodel
    (X : ℕ × Fin 3 → Ω → ℝ) (hX : ∀ p, Measurable (X p)) (hi : iIndepFun X P)
    (b e : ℝ≥0) (he : 0 < e)
    (hB : ∀ j, HasLaw (X (j,0)) (gaussianReal 0 b) P)
    (hplus : ∀ j, HasLaw (X (j,1)) (gaussianReal 0 e) P)
    (hminus : ∀ j, HasLaw (X (j,2)) (gaussianReal 0 e) P) (a β : ℝ) :
    let v : ℝ≥0 := b+e/2
    let w : ℝ≥0 := e/2
    let M := fun j ω ↦ PairedSampling.pairMean a (fun i ↦ X (j,i) ω)
    let D := fun j ω ↦ PairedSampling.pairDifference β (fun i ↦ X (j,i) ω)
    0 < b → ∀ m, ∀ᵐ u ∂P.map (fun _ : Ω ↦ ()), (relativeIntercept m v w).PosSemidef ∧
      (relativeIntercept m v w).transpose = relativeIntercept m v w ∧ scale w ≠ 0 ∧
      HasGaussianLaw id (condDistrib (residual M D a β m) (fun _ ↦ ()) P u) ∧
      (∀ i, (∫ r : Fin (2*m) → ℝ, r i ∂condDistrib (residual M D a β m) (fun _ ↦ ()) P u) = 0) ∧
      covarianceMatrix id (condDistrib (residual M D a β m) (fun _ ↦ ()) P u) =
        (scale w)^2 • relativeCovariance (groupDesignFin m) (relativeIntercept m v w) := by
  intro v w M D _hb m
  obtain ⟨-,-,-,hrG,hmean,hcov⟩ := PairedModel.paired_model_conditions X hX hi b e hB hplus hminus a β m
  have hm (j : ℕ) : Measurable (M j) := by dsimp [M,PairedSampling.pairMean]; fun_prop
  have hd (j : ℕ) : Measurable (D j) := by dsimp [D,PairedSampling.pairDifference]; fun_prop
  have hR : Measurable (residual M D a β m) := residual_measurable M D hm hd a β m
  have hw : 0 < w := by positivity
  have hwv : w ≤ v := le_add_of_nonneg_left zero_le
  have hwR : (0:ℝ) < w := by exact_mod_cast hw
  have hwvR : (w:ℝ) ≤ v := by exact_mod_cast hwv
  let L : (Row m → ℝ) →ₗ[ℝ] (Fin (2*m) → ℝ) := LinearMap.funLeft ℝ ℝ (rowEquiv m).symm
  let Lc := LinearMap.toContinuousLinearMap L
  have hres : residual M D a β m =
      Lc ∘ (fun ω ↦ observations M D m ω-design m *ᵥ ![a,β]) := rfl
  have hRG : HasGaussianLaw (residual M D a β m) P := by
    rw [hres]
    exact HasGaussianLaw.map_of_measurable Lc hrG Lc.continuous.measurable
  filter_upwards [condDistrib_const_unit P (residual M D a β m) hR] with u hu
  rw [hu]
  refine ⟨relativeIntercept_posSemidef m v w hwvR hwR,relativeIntercept_transpose m v w,
    scale_ne_zero w hwR,?_,?_,?_⟩
  · have := hRG.isGaussian_map
    exact IsGaussian.hasGaussianLaw_id
  · intro i
    rw [integral_map hR.aemeasurable (measurable_pi_apply i).aestronglyMeasurable]
    exact hmean ((rowEquiv m).symm i)
  · ext i j
    rw [relativeCovariance_eq m v w hwR.ne',smul_smul,scale_sq w hwR,
      mul_inv_cancel₀ (by positivity),one_smul]
    simp only [covarianceMatrix,id_eq,Matrix.submatrix_apply]
    rw [covariance_map (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable hR.aemeasurable]
    exact hcov _ _

end Model

section Conditions

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **(O2) for the paired example in matrix form**, with the constant
limit kernel `K⁰`, its measurability `hK` and positivity `hposK`. -/
theorem paired_O2
    (X : ℕ × Fin 3 → Ω → ℝ) (hX : ∀ p, Measurable (X p)) (hi : iIndepFun X P)
    (b e : ℝ≥0) (hb : 0 < b) (he : 0 < e)
    (hB : ∀ j, HasLaw (X (j,0)) (gaussianReal 0 b) P)
    (hplus : ∀ j, HasLaw (X (j,1)) (gaussianReal 0 e) P)
    (hminus : ∀ j, HasLaw (X (j,2)) (gaussianReal 0 e) P) (a β : ℝ) (hβ : 0 ≤ β) :
    let v : ℝ≥0 := b+e/2
    let w : ℝ≥0 := e/2
    let M := fun j ω ↦ PairedSampling.pairMean a (fun i ↦ X (j,i) ω)
    let D := fun j ω ↦ PairedSampling.pairDifference β (fun i ↦ X (j,i) ω)
    let κ : ℝ := 1-(w:ℝ)/(v:ℝ)
    let vC : ℝ≥0 := NNReal.mk (κ^2) (sq_nonneg κ)*v
    let G := cdf (gaussianReal a vC)
    let F0 : StieltjesFunction ℝ := orderingStieltjes G
      (GaussianCDF.continuous_gaussian_cdf a vC (paired_vC_ne_zero b e hb he)) (monotone_cdf _) β
    let U := fun (m : ℕ) (ω : Ω) ↦ meanFin a β m+predictor (groupDesignFin m)
      (relativeIntercept m v w) (relativeIntercept m v w) *ᵥ residual M D a β m ω
    (∀ S : Finset (Index F0), TendstoInMeasure P (fun m ω ↦ weightedCovariance (groupDesignFin m)
      (indicatorWeights (U m ω) (fun s : S ↦ toThreshold F0 s.val))) atTop
      (fun _ ↦ finiteCovariance (K0 F0 G β) S)) ∧
    (∀ s t : Index F0, Measurable (fun _ : Ω ↦ K0 F0 G β s t)) ∧
    (∀ S : Finset (Index F0), ∀ᵐ _ω ∂P, (finiteCovariance (K0 F0 G β) S).PosSemidef) := by
  intro v w M D κ vC G F0 U
  obtain ⟨hML,-,hiM,-,-⟩ :=
    PairedSampling.original_array_sampling_laws X hX hi b e hB hplus hminus a β
  have hm (j : ℕ) : Measurable (M j) := by dsimp [M,PairedSampling.pairMean]; fun_prop
  have hd (j : ℕ) : Measurable (D j) := by dsimp [D,PairedSampling.pairDifference]; fun_prop
  have hw : 0 < w := by positivity
  have hgap : w < v := lt_add_of_pos_left _ hb
  have hwR : (0:ℝ) < w := by exact_mod_cast hw
  have hvR : (0:ℝ) < v := by exact_mod_cast (hw.trans hgap)
  have hO2 := oracle_kernel_in_probability M D a β v w hm hd hw hgap hβ hiM hML
  have hconv : ∀ S : Finset (Index F0), TendstoInMeasure P
      (fun m ω ↦ weightedCovariance (groupDesignFin m)
        (indicatorWeights (U m ω) (fun s : S ↦ toThreshold F0 s.val))) atTop
      (fun _ ↦ finiteCovariance (K0 F0 G β) S) := by
    intro S
    apply tendstoInMeasure_matrix_of_entries
    intro s s' ε hε
    have h := hO2 (toThreshold F0 s.val) (toThreshold F0 s'.val) (ε/2) (by positivity)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    intro n
    apply measure_mono
    intro ω hω
    simp only [Set.mem_ofPred_eq,U] at hω
    rw [ordering_eq M D a β n v w hvR.ne' hwR.ne' ω,
      weightedCovariance_eq_leadingKernel n v w (ordering n v w (observations M D n ω) a β)] at hω
    change ε ≤ |oracleKernelMatrix M D a β v w n ω (toThreshold F0 s.val) (toThreshold F0 s'.val)-
      Paired.oracleKernel G β (toThreshold F0 s.val) (toThreshold F0 s'.val)| at hω
    change ε/2 < |oracleKernelMatrix M D a β v w n ω (toThreshold F0 s.val)
      (toThreshold F0 s'.val)-Paired.oracleKernel G β (toThreshold F0 s.val) (toThreshold F0 s'.val)|
    linarith
  refine ⟨hconv,fun s t ↦ measurable_const,?_⟩
  exact CovarianceLimitPSD.weighted_limit_kernel_posSemidef (N := fun m ↦ 2*m) (J := fun m ↦ m)
    P (fun _ ↦ K0 F0 G β) (fun m _ ↦ groupDesignFin m)
    (fun S m ω ↦ indicatorWeights (U m ω) (fun s : S ↦ toThreshold F0 s.val)) hconv

/-- **(O3) for the paired example in the form of the general theorems**,
with the error `ζ_m = 2 sup_t |F_m^O(t) − F^O(t)|`. -/
theorem paired_O3
    (X : ℕ × Fin 3 → Ω → ℝ) (hX : ∀ p, Measurable (X p)) (hi : iIndepFun X P)
    (b e : ℝ≥0) (hb : 0 < b) (he : 0 < e)
    (hB : ∀ j, HasLaw (X (j,0)) (gaussianReal 0 b) P)
    (hplus : ∀ j, HasLaw (X (j,1)) (gaussianReal 0 e) P)
    (hminus : ∀ j, HasLaw (X (j,2)) (gaussianReal 0 e) P) (a β : ℝ) (hβ : 0 ≤ β) :
    let v : ℝ≥0 := b+e/2
    let w : ℝ≥0 := e/2
    let M := fun j ω ↦ PairedSampling.pairMean a (fun i ↦ X (j,i) ω)
    let D := fun j ω ↦ PairedSampling.pairDifference β (fun i ↦ X (j,i) ω)
    let κ : ℝ := 1-(w:ℝ)/(v:ℝ)
    let vC : ℝ≥0 := NNReal.mk (κ^2) (sq_nonneg κ)*v
    let G := cdf (gaussianReal a vC)
    let F0 : StieltjesFunction ℝ := orderingStieltjes G
      (GaussianCDF.continuous_gaussian_cdf a vC (paired_vC_ne_zero b e hb he)) (monotone_cdf _) β
    let U := fun (m : ℕ) (ω : Ω) ↦ meanFin a β m+predictor (groupDesignFin m)
      (relativeIntercept m v w) (relativeIntercept m v w) *ᵥ residual M D a β m ω
    let ζ := fun (m : ℕ) (ω : Ω) ↦
      2*UniformCDFError.error (oracleCDF M D a β v w m ω) (Paired.orderingCDF G β)
    (∀ m, ∀ᵐ ω ∂P, ∀ s t : Index F0, (canonicalMetric (groupDesignFin m) (U m ω)
      (toThreshold F0 s) (toThreshold F0 t))^2 ≤ (dist s t)^2+ζ m ω) ∧
    (∀ r : ℝ, 0 < r → Tendsto (fun m ↦ P {ω | r < ζ m ω}) atTop (𝓝 0)) := by
  intro v w M D κ vC G F0 U ζ
  obtain ⟨hML,-,hiM,-,-⟩ :=
    PairedSampling.original_array_sampling_laws X hX hi b e hB hplus hminus a β
  have hm (j : ℕ) : Measurable (M j) := by dsimp [M,PairedSampling.pairMean]; fun_prop
  have hd (j : ℕ) : Measurable (D j) := by dsimp [D,PairedSampling.pairDifference]; fun_prop
  have hw : 0 < w := by positivity
  have hgap : w < v := lt_add_of_pos_left _ hb
  have hwR : (0:ℝ) < w := by exact_mod_cast hw
  have hvR : (0:ℝ) < v := by exact_mod_cast (hw.trans hgap)
  have hFb := ordering_cdf_bounds a vC β
  refine ⟨fun m ↦ Eventually.of_forall (fun ω s t ↦ ?_),fun r hr ↦ ?_⟩
  · have hU : U m ω = fun i ↦ ordering m v w (observations M D m ω) a β ((rowEquiv m).symm i) :=
      ordering_eq M D a β m v w hvR.ne' hwR.ne' ω
    have hdom := canonical_metric_domination (groupDesignFin m) (U m ω)
      (toThreshold F0 s) (toThreshold F0 t)
    rw [hU,indicatorCdf_eq,indicatorCdf_eq] at hdom
    rw [hU,index_dist_sq]
    change _ ≤ |oracleCDF M D a β v w m ω (toThreshold F0 s)-
      oracleCDF M D a β v w m ω (toThreshold F0 t)| at hdom
    change _ ≤ |Paired.orderingCDF G β (toThreshold F0 s)-Paired.orderingCDF G β (toThreshold F0 t)|+
      2*UniformCDFError.error (oracleCDF M D a β v w m ω) (Paired.orderingCDF G β)
    have hb := (UniformCDFError.error_bounds (oracleCDF M D a β v w m ω)
      (Paired.orderingCDF G β) (fun t ↦ empirical_ordering_bounds m _ t) hFb).2
    have h1 := hb (toThreshold F0 s)
    have h2 := hb (toThreshold F0 t)
    have htri : |oracleCDF M D a β v w m ω (toThreshold F0 s)-
        oracleCDF M D a β v w m ω (toThreshold F0 t)| ≤
        |oracleCDF M D a β v w m ω (toThreshold F0 s)-Paired.orderingCDF G β (toThreshold F0 s)|+
          |Paired.orderingCDF G β (toThreshold F0 s)-Paired.orderingCDF G β (toThreshold F0 t)|+
          |oracleCDF M D a β v w m ω (toThreshold F0 t)-
            Paired.orderingCDF G β (toThreshold F0 t)| := by
      calc
        _ = |(oracleCDF M D a β v w m ω (toThreshold F0 s)-
            Paired.orderingCDF G β (toThreshold F0 s))+
            (Paired.orderingCDF G β (toThreshold F0 s)-Paired.orderingCDF G β (toThreshold F0 t))-
            (oracleCDF M D a β v w m ω (toThreshold F0 t)-
              Paired.orderingCDF G β (toThreshold F0 t))| := by ring_nf
        _ ≤ _ := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    linarith
  · have hsmall := StochasticBounds.small_const_mul (fun _ ↦ P) _
      (oracle_cdf_small M D a β v w hm hd hw hgap hβ hiM hML) 2 r hr
    refine hsmall.congr (fun n ↦ ?_)
    congr 1
    ext ω
    have hnn : 0 ≤ 2*UniformCDFError.error (oracleCDF M D a β v w n ω) (Paired.orderingCDF G β) :=
      mul_nonneg (by norm_num) (UniformCDFError.error_bounds _ _
        (fun t ↦ empirical_ordering_bounds n _ t) hFb).1
    simp only [Set.mem_ofPred_eq,ζ,Real.norm_eq_abs]
    rw [abs_of_nonneg hnn]

end Conditions

end PairedGeneralForm
end ResidualProcesses
