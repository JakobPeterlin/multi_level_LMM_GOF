import ResidualProcesses.SecondaryTransfer
import ResidualProcesses.LimitIdentification
import ResidualProcesses.LMMGlobalWhitened
import ResidualProcesses.GaussianMatrixLaws
import ResidualProcesses.LMMWhitening

/-! The secondary processes of the paper, built from the Gaussian
pseudo-outcome `X β̂ + σ̂ V̂^{1/2} ξ`, GLS re-estimation with the fitted
covariance held fixed, and the primary fitted ordering. The exact
identity `Ŵ# = W# − Âᵀ √n (β̂# − β̂)` is proved from these definitions, and
the conditional Gaussian modulus of the leading process `W#` is derived
from the standard-normal law of `ξ` and the identity `Q V̂ Q = Q`
(respectively `V̂^{-1/2} V̂ V̂^{-1/2} = I`). -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Finset
open scoped ENNReal NNReal MatrixOrder

namespace ResidualProcesses
namespace SecondaryProcesses

open BoundedProcesses PrimaryCorrection GaussianLinear LMMGlobalOracle LMMIndicatorOracle
open LMMOracle GeneralProjection LMMWhitening LMMWhitenedIndicators RandomLMMKernels

section Definitions

variable {n : ℕ} {q : Type*} [Fintype q] [DecidableEq q]

/-- The GLS map `(Xᵀ V⁻¹ X)⁻¹ Xᵀ V⁻¹`. -/
noncomputable def glsMap (X : Matrix (Fin n) q ℝ) (V : Matrix (Fin n) (Fin n) ℝ) :
    Matrix q (Fin n) ℝ :=
  (X.transpose*V⁻¹*X)⁻¹*X.transpose*V⁻¹

/-- The Gaussian pseudo-residual `r# = σ̂ V̂^{1/2} ξ`, with the symmetric
positive semidefinite square root. -/
noncomputable def pseudoResidual (σ : ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) :
    Fin n → ℝ :=
  σ • (CFC.sqrt V *ᵥ ξ)

/-- GLS re-estimation from `Y# = X β̂ + r#`, keeping the covariance fixed. -/
noncomputable def reestimate (X : Matrix (Fin n) q ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (β : q → ℝ) (σ : ℝ) (ξ : Fin n → ℝ) : q → ℝ :=
  glsMap X V *ᵥ (X *ᵥ β+pseudoResidual σ V ξ)

/-- The normalized re-estimation error `√n (β̂# − β̂)`. -/
noncomputable def rootScore (X : Matrix (Fin n) q ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (β : q → ℝ) (σ : ℝ) (ξ : Fin n → ℝ) : q → ℝ :=
  Real.sqrt n • (reestimate X V β σ ξ-β)

/-- The regenerated marks `e# = σ̂⁻¹ B̂ {r# − X (β̂# − β̂)}`. -/
noncomputable def secondaryMarks (B : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) q ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (β : q → ℝ) (σ : ℝ) (ξ : Fin n → ℝ) : Fin n → ℝ :=
  σ⁻¹ • (B *ᵥ (pseudoResidual σ V ξ-X *ᵥ (reestimate X V β σ ξ-β)))

/-- The marks `B̂ V̂^{1/2} ξ` of the leading secondary process. -/
noncomputable def leadingMarks (B V : Matrix (Fin n) (Fin n) ℝ) (ξ : Fin n → ℝ) : Fin n → ℝ :=
  (B*CFC.sqrt V) *ᵥ ξ

/-- Column `j` of `B̂ X`, normalized so that the indicator process with
these marks is coordinate `j` of `(σ̂ n)⁻¹ Xᵀ B̂ᵀ a_t(û)`. -/
noncomputable def coefficientMarks (B : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) q ℝ)
    (σ : ℝ) (j : q) : Fin n → ℝ :=
  (σ*Real.sqrt n)⁻¹ • (fun i ↦ (B*X) i j)

/-- The fitted secondary covariance kernel
`K̂(s,t) = n⁻¹ a_s(û)ᵀ B̂ V̂ B̂ᵀ a_t(û)`. -/
noncomputable def secondaryKernel (B V : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ)
    (s t : ℝ) : ℝ :=
  ((fun i ↦ threshold (u i) s) ⬝ᵥ ((B*V*B.transpose) *ᵥ (fun i ↦ threshold (u i) t)))/(n:ℝ)

/-- The squared increment semimetric `ρ̂²(s,t) = K̂(s,s) + K̂(t,t) − 2 K̂(s,t)`. -/
noncomputable def secondarySemimetricSq (B V : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ)
    (s t : ℝ) : ℝ :=
  secondaryKernel B V u s s+secondaryKernel B V u t t-2*secondaryKernel B V u s t

theorem marks_identity (B : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) q ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (β : q → ℝ) (σ : ℝ) (hσ : σ ≠ 0) (ξ : Fin n → ℝ) :
    secondaryMarks B X V β σ ξ =
      leadingMarks B V ξ-∑ j, rootScore X V β σ ξ j • coefficientMarks B X σ j := by
  by_cases hn : n = 0
  · subst n
    exact Subsingleton.elim _ _
  have hsq : Real.sqrt n ≠ 0 := by
    have : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    exact (Real.sqrt_pos.mpr this).ne'
  set d := reestimate X V β σ ξ-β with hd
  have hcol : (B*X) *ᵥ d = ∑ j, d j • (fun i ↦ (B*X) i j) := by
    ext i
    simp only [Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl (fun j _ ↦ mul_comm _ _)
  have hsum : ∑ j, rootScore X V β σ ξ j • coefficientMarks B X σ j =
      σ⁻¹ • ((B*X) *ᵥ d) := by
    rw [hcol,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [rootScore,coefficientMarks,Pi.smul_apply,smul_eq_mul,smul_smul,← hd]
    congr 1
    field_simp
  rw [hsum,secondaryMarks,leadingMarks,pseudoResidual,Matrix.mulVec_sub,Matrix.mulVec_smul,
    Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← hd,smul_sub,smul_smul,inv_mul_cancel₀ hσ,one_smul]

/-- The exact secondary identity for any path construction that is linear
in the marks, in particular the indicator and smooth-weight processes. -/
theorem path_identity {I : Type*} (L : (Fin n → ℝ) →ₗ[ℝ] BoundedPath I)
    (B : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) q ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (β : q → ℝ) (σ : ℝ) (hσ : σ ≠ 0) (ξ : Fin n → ℝ) :
    L (secondaryMarks B X V β σ ξ) =
      L (leadingMarks B V ξ)-correction (fun j ↦ L (coefficientMarks B X σ j))
        (rootScore X V β σ ξ) := by
  rw [marks_identity B X V β σ hσ ξ,map_sub,map_sum,correction]
  simp only [map_smul]

theorem leading_marks_continuous (B V : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (leadingMarks B V) :=
  (Matrix.mulVecLin (B*CFC.sqrt V)).continuous_of_finiteDimensional

theorem root_score_continuous (X : Matrix (Fin n) q ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (β : q → ℝ) (σ : ℝ) : Continuous (rootScore X V β σ) := by
  unfold rootScore reestimate pseudoResidual
  fun_prop

theorem secondary_marks_continuous (B : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) q ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (β : q → ℝ) (σ : ℝ) :
    Continuous (secondaryMarks B X V β σ) := by
  unfold secondaryMarks reestimate pseudoResidual
  fun_prop

end Definitions

section IndicatorPaths

variable {n : ℕ} {I : Type*}

/-- The indicator process as a linear map of its marks. -/
noncomputable def oracleLinear (t : I → ℝ) (u : Fin n → ℝ) :
    (Fin n → ℝ) →ₗ[ℝ] BoundedPath I where
  toFun := oraclePath t u
  map_add' z z' := by
    ext i
    simp only [lp.coeFn_add,Pi.add_apply,oracle_path_apply,indicatorProcess,mul_add,
      Finset.sum_add_distrib]
  map_smul' c z := by
    ext i
    simp only [lp.coeFn_smul,Pi.smul_apply,oracle_path_apply,indicatorProcess,smul_eq_mul,
      RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem oracle_linear_apply (t : I → ℝ) (u z : Fin n → ℝ) :
    oracleLinear t u z = oraclePath t u z := rfl

theorem oracle_path_continuous (t : I → ℝ) (u : Fin n → ℝ) :
    Continuous (oraclePath t u) :=
  (oracleLinear t u).continuous_of_finiteDimensional

end IndicatorPaths

section Kernels

variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem semimetric_of_gram (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.transpose = M)
    (u : Fin n → ℝ) (s t : ℝ) :
    (secondaryKernel (1 : Matrix (Fin n) (Fin n) ℝ) M u s s+
      secondaryKernel 1 M u t t-2*secondaryKernel 1 M u s t) =
      ((fun i ↦ threshold (u i) s-threshold (u i) t) ⬝ᵥ
        (M *ᵥ (fun i ↦ threshold (u i) s-threshold (u i) t)))/(n:ℝ) := by
  simp only [secondaryKernel,Matrix.one_mul,Matrix.transpose_one,Matrix.mul_one]
  set a := fun i ↦ threshold (u i) s
  set b := fun i ↦ threshold (u i) t
  have hsym : b ⬝ᵥ (M *ᵥ a) = a ⬝ᵥ (M *ᵥ b) := by
    rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,hM,dotProduct_comm]
  have hdiff : (fun i ↦ threshold (u i) s-threshold (u i) t) = a-b := rfl
  rw [hdiff,Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub]
  simp only [div_eq_mul_inv]
  linear_combination (n:ℝ)⁻¹*hsym

/-- For the `O_S` processes, `Q V̂ Q = Q` for every positive semidefinite
fitted random-effect covariance, so `ρ̂` is the projected indicator metric
at the fitted ordering. -/
theorem projected_semimetric_eq (G : Matrix (Fin n) κ ℝ) (Λ : Matrix κ κ ℝ)
    (u : Fin n → ℝ) (s t : ℝ) :
    secondarySemimetricSq (residualMatrix G) (relativeCovariance G Λ) u s t =
      (canonicalMetric G u s t)^2 := by
  have hQ : residualMatrix G*relativeCovariance G Λ*(residualMatrix G).transpose =
      residualMatrix G := by
    simpa only [relativeCovariance,contribution] using residual_relative_covariance G Λ
  have h := semimetric_of_gram (residualMatrix G) (residual_matrix_symmetric G) u s t
  rw [canonical_metric_matrix,← h]
  simp only [secondarySemimetricSq,secondaryKernel,Matrix.one_mul,Matrix.transpose_one,
    Matrix.mul_one,hQ]

/-- For the `F` process, `V̂^{-1/2} V̂ V̂^{-1/2} = I`. -/
theorem whitened_semimetric_eq (G : Matrix (Fin n) κ ℝ) (Λ : Matrix κ κ ℝ)
    (hΛ : Λ.PosSemidef) (u : Fin n → ℝ) (s t : ℝ) :
    secondarySemimetricSq (whitening G Λ) (relativeCovariance G Λ) u s t =
      (whitenedMetric u s t)^2 := by
  have h := semimetric_of_gram (1 : Matrix (Fin n) (Fin n) ℝ) Matrix.transpose_one u s t
  have hmet : (whitenedMetric u s t)^2 =
      ((fun i ↦ threshold (u i) s-threshold (u i) t) ⬝ᵥ
        ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ (fun i ↦ threshold (u i) s-threshold (u i) t)))/(n:ℝ) := by
    unfold whitenedMetric projectedCoefficient
    rw [dist_eq_norm,← smul_sub,← map_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    have hdiff : indicatorVector u s-indicatorVector u t =
        WithLp.toLp 2 (fun i ↦ threshold (u i) s-threshold (u i) t) := rfl
    rw [ContinuousLinearMap.id_apply,hdiff,EuclideanSpace.real_norm_sq_eq,Matrix.one_mulVec]
    simp only [dotProduct,div_eq_mul_inv,mul_comm,sq]
  rw [hmet,← h]
  simp only [secondarySemimetricSq,secondaryKernel,Matrix.one_mul,Matrix.transpose_one,
    Matrix.mul_one,whitening_covariance G Λ hΛ]

end Kernels

section Modulus

variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {I : Type*}

/-- The conditional Gaussian modulus of the leading `O_S` secondary
process. Its marks `Q V̂^{1/2} ξ` have the same law as `Q ξ`. -/
theorem leading_projected_modulus (t : I → ℝ) (G : Matrix (Fin n) κ ℝ) (Λ : Matrix κ κ ℝ)
    (hΛ : Λ.PosSemidef) (u : Fin n → ℝ) (K : ℕ) :
    standardNormalLaw (Fin n) {ξ | ∃ s v : I, canonicalMetric G u (t s) (t v) < 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K <
        |oraclePath t u (leadingMarks (residualMatrix G) (relativeCovariance G Λ) ξ) s-
          oraclePath t u (leadingMarks (residualMatrix G) (relativeCovariance G Λ) ξ) v|} ≤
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
  let Sset : Set (Fin n → ℝ) :=
    (fun z : Fin n → ℝ ↦ (u,z)) ⁻¹' {p : (Fin n → ℝ) × (Fin n → ℝ) | ∃ s t : ℝ,
      canonicalMetric G p.1 s t ≤ 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K < |indicatorProcess p.1 p.2 s-indicatorProcess p.1 p.2 t|}
  have hS : MeasurableSet Sset :=
    (oracle_modulus_measurable G (1/(2:ℝ)^K) ((96*(K:ℝ)+160)/(2:ℝ)^K)).preimage
      (measurable_const.prodMk measurable_id)
  calc
    _ ≤ standardNormalLaw (Fin n) {ξ | M *ᵥ ξ ∈ Sset} := by
      apply measure_mono
      rintro ξ ⟨s,v,hsv,hgt⟩
      refine ⟨t s,t v,hsv.le,?_⟩
      simpa only [oracle_path_apply,leadingMarks] using hgt
    _ = standardNormalLaw (Fin n) {ξ | Q *ᵥ ξ ∈ Sset} := by
      have h := hid.measure_mem_eq hS
      simpa only [Set.preimage,Set.mem_setOf_eq] using h
    _ ≤ _ := by
      have h := projected_indicator_modulus u (residualProjection G)
        (residual_projection_idempotent G) (residual_projection_symmetric G)
        (fun i (z : Fin n → ℝ) ↦ z i) (standard_normal_independent (Fin n))
        standard_normal_coordinate_law K
      refine le_trans (measure_mono ?_) h
      rintro ξ ⟨s,v,hsv,hgt⟩
      refine ⟨s,v,by simpa only [canonicalMetric,one_div] using hsv,?_⟩
      have hs := projected_indicator_identity G u ξ s
      have hv := projected_indicator_identity G u ξ v
      simp only [linearProcess]
      rw [← hs,← hv]
      exact hgt

/-- The conditional Gaussian modulus of the leading `F` secondary process,
whose marks `V̂^{-1/2} V̂^{1/2} ξ = ξ` are exactly standard normal. -/
theorem leading_whitened_modulus (t : I → ℝ) (G : Matrix (Fin n) κ ℝ) (Λ : Matrix κ κ ℝ)
    (hΛ : Λ.PosSemidef) (u : Fin n → ℝ) (K : ℕ) :
    standardNormalLaw (Fin n) {ξ | ∃ s v : I, whitenedMetric u (t s) (t v) < 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K <
        |oraclePath t u (leadingMarks (whitening G Λ) (relativeCovariance G Λ) ξ) s-
          oraclePath t u (leadingMarks (whitening G Λ) (relativeCovariance G Λ) ξ) v|} ≤
      ENNReal.ofReal (60/(2:ℝ)^K) := by
  have hmarks (ξ : Fin n → ℝ) :
      leadingMarks (whitening G Λ) (relativeCovariance G Λ) ξ = ξ := by
    rw [leadingMarks,sqrt_covariance_inverse G Λ hΛ,Matrix.one_mulVec]
  have h := projected_indicator_modulus u (ContinuousLinearMap.id ℝ _)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun i (z : Fin n → ℝ) ↦ z i)
    (standard_normal_independent (Fin n)) standard_normal_coordinate_law K
  refine le_trans (measure_mono ?_) h
  rintro ξ ⟨s,v,hsv,hgt⟩
  refine ⟨t s,t v,by simpa only [whitenedMetric,one_div] using hsv.le,?_⟩
  rw [identity_indicator_process,identity_indicator_process]
  simpa only [hmarks,oracle_path_apply] using hgt

end Modulus

end SecondaryProcesses
end ResidualProcesses
