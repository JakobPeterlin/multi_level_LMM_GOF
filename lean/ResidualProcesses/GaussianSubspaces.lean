import ResidualProcesses.LikelihoodSummaries
import ResidualProcesses.ContrastBasis

/-! Gaussian coordinates in an orthonormal residual basis and independence
from the structured response under independent, arbitrary random effects. -/

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

namespace ResidualProcesses
namespace GaussianSubspaces

open RandomLMMKernels GaussianMatrixTransforms ProjectedLikelihood

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Regroup three variables when the first is independent of the pair,
and the two entries of the pair are themselves independent. -/
theorem independent_regroup {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (u : Ω → A) (v : Ω → B) (w : Ω → C)
    (hu : Measurable u) (hv : Measurable v) (hw : Measurable w)
    (hup : IndepFun u (fun x ↦ (v x,w x)) P) (hvw : IndepFun v w P) :
    IndepFun (fun x ↦ (u x,v x)) w P := by
  have h₁ := hup.map_prod_eq_prod_map_map hu.aemeasurable (hv.prodMk hw).aemeasurable
  have h₂ := hvw.map_prod_eq_prod_map_map hv.aemeasurable hw.aemeasurable
  rw [h₂] at h₁
  let ea : (A × B) × C ≃ᵐ A × B × C := MeasurableEquiv.prodAssoc
  have ha := (measurePreserving_prodAssoc (P.map u) (P.map v) (P.map w)).symm ea
  have h₃ := congrArg (fun μ : Measure (A × B × C) ↦ μ.map ea.symm) h₁
  rw [Measure.map_map ea.symm.measurable (hu.prodMk (hv.prodMk hw)),ha.map_eq] at h₃
  have huv := (hup.comp measurable_id measurable_fst)
  have h₄ := huv.map_prod_eq_prod_map_map hu.aemeasurable hv.aemeasurable
  apply (indepFun_iff_map_prod_eq_prod_map_map (hu.prodMk hv).aemeasurable hw.aemeasurable).mpr
  rw [h₄]
  exact h₃

variable {ι r : Type*} [Fintype ι] [Fintype r] [DecidableEq ι] [DecidableEq r]

instance standard_normal_gaussian : IsGaussian (standardNormalLaw ι) := by
  have h : HasGaussianLaw (fun z : ι → ℝ ↦ z) (standardNormalLaw ι) :=
    iIndepFun.hasGaussianLaw (fun i ↦ (standard_normal_coordinate_law i).hasGaussianLaw)
      (standard_normal_independent ι)
  change HasGaussianLaw id (standardNormalLaw ι) at h
  simpa only [Measure.map_id] using h.isGaussian_map

/-- Orthonormal residual coordinates have the actual product standard-
normal law, derived from the observation-noise sampling law. -/
theorem orthonormal_coordinates_law (ε : Ω → ι → ℝ) (hm : Measurable ε)
    (hε : HasLaw ε (standardNormalLaw ι) P) (E : Matrix ι r ℝ)
    (hE : E.transpose*E=1) :
    HasLaw (fun ω ↦ E.transpose *ᵥ ε ω) (standardNormalLaw r) P := by
  have hid : IdentDistrib ε id P (standardNormalLaw ι) := hε.identDistrib HasLaw.id
  have hG : HasGaussianLaw ε P := hε.hasGaussianLaw
  have he := matrix_factor_law ε hm hG
    (fun i ↦ (ProjectedMoments.normal_vector_coordinate_law ε hid i).integral_eq.trans
      (integral_id_gaussianReal (μ := 0) (v := 1)))
    E.transpose (1 : Matrix r r ℝ)
    (fun i (z : r → ℝ) ↦ z i) (fun i ↦ measurable_pi_apply i)
    (standard_normal_independent r) standard_normal_coordinate_law
    (by rw [ProjectedMoments.normal_vector_covariance ε hid,Matrix.mul_one,
      Matrix.transpose_transpose,hE,Matrix.transpose_one,Matrix.one_mul])
  have hh : HasLaw (fun z : r → ℝ ↦ (1 : Matrix r r ℝ) *ᵥ z)
      (standardNormalLaw r) (standardNormalLaw r) := by
    refine ⟨(by fun_prop),?_⟩
    have hf : (fun z : r → ℝ ↦ (1 : Matrix r r ℝ) *ᵥ z)=id := by
      funext z
      exact Matrix.one_mulVec z
    rw [hf,Measure.map_id]
  exact he.symm.hasLaw hh

/-- The residual-basis coordinates are independent of any orthogonal
linear observation-noise summary. -/
theorem orthogonal_coordinates_independent (ε : Ω → ι → ℝ)
    (hε : HasLaw ε (standardNormalLaw ι) P) (E : Matrix ι r ℝ)
    (S : Matrix ι ι ℝ) (hSE : S*E=0) :
    IndepFun (fun ω ↦ S *ᵥ ε ω) (fun ω ↦ E.transpose *ᵥ ε ω) P := by
  apply matrix_transforms_independent ε hε.hasGaussianLaw S E.transpose
  rw [ProjectedMoments.normal_vector_covariance ε (hε.identDistrib HasLaw.id),
    Matrix.mul_one,Matrix.transpose_transpose,hSE]

/-- Adding independent non-Gaussian random effects to the structured
summary preserves independence from the residual Gaussian coordinates. -/
theorem structured_response_independent (ε u : Ω → ι → ℝ)
    (hmε : Measurable ε) (hmu : Measurable u)
    (hε : HasLaw ε (standardNormalLaw ι) P) (huε : IndepFun u ε P)
    (E : Matrix ι r ℝ) (S : Matrix ι ι ℝ) (hSE : S*E=0)
    (μ : ι → ℝ) (σ : ℝ) :
    IndepFun (fun ω ↦ μ+u ω+σ • (S *ᵥ ε ω))
      (fun ω ↦ E.transpose *ᵥ ε ω) P := by
  have hf : Measurable (fun z : ι → ℝ ↦ S *ᵥ z) := by fun_prop
  have hg : Measurable (fun z : ι → ℝ ↦ E.transpose *ᵥ z) := by fun_prop
  have hup := huε.comp measurable_id (hf.prodMk hg)
  have hh := independent_regroup u (fun ω ↦ S *ᵥ ε ω)
    (fun ω ↦ E.transpose *ᵥ ε ω) hmu (hf.comp hmε) (hg.comp hmε) hup
    (orthogonal_coordinates_independent ε hε E S hSE)
  exact hh.comp (show Measurable (fun p : (ι → ℝ) × (ι → ℝ) ↦ μ+p.1+σ • p.2) by
    fun_prop) measurable_id

variable {κ p : Type*} [Fintype κ] [Fintype p] [DecidableEq κ] [DecidableEq p]

noncomputable abbrev noiseBasis (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) :=
  ContrastBasis.contrastMatrix (Matrix.fromCols Z X)

noncomputable abbrev noiseDimension (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) :=
  Module.finrank ℝ (ContrastBasis.contrastSpace (Matrix.fromCols Z X))

theorem noise_basis_orthonormal (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) :
    (noiseBasis Z X).transpose*noiseBasis Z X=1 :=
  ContrastBasis.contrast_matrix_orthonormal _

theorem noise_basis_spans (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) :
    noiseBasis Z X*(noiseBasis Z X).transpose=noiseProjection Z X :=
  ContrastBasis.contrast_matrix_spans _

theorem structured_noise_basis_orthogonal (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) :
    meanProjection Z X*noiseBasis Z X=0 := by
  rw [meanProjection,← noise_basis_spans Z X,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_assoc,noise_basis_orthonormal Z X,Matrix.mul_one,sub_self]

noncomputable def coordinates (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (ε : ι → ℝ) :=
  WithLp.toLp 2 ((noiseBasis Z X).transpose *ᵥ ε)

theorem coordinates_measurable (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) :
    Measurable (coordinates Z X) := by unfold coordinates; fun_prop

theorem coordinates_law (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (ε : Ω → ι → ℝ) (hmε : Measurable ε) (hε : HasLaw ε (standardNormalLaw ι) P) :
    HasLaw (fun ω ↦ coordinates Z X (ε ω))
      (stdGaussian (EuclideanSpace ℝ (Fin (noiseDimension Z X)))) P := by
  have h := orthonormal_coordinates_law ε hmε hε (noiseBasis Z X)
    (noise_basis_orthonormal Z X)
  have ht : HasLaw (WithLp.toLp 2) (stdGaussian (EuclideanSpace ℝ (Fin (noiseDimension Z X))))
      (standardNormalLaw (Fin (noiseDimension Z X))) :=
    ⟨(by fun_prop),map_pi_eq_stdGaussian⟩
  exact ht.comp h

/-- Actual mixed-model structured response is independent of residual-
basis coordinates. Random effects may have any law and need no moments. -/
theorem mixed_model_coordinates_independent (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (β : p → ℝ) (σ : ℝ) (b : Ω → κ → ℝ) (ε : Ω → ι → ℝ)
    (hmb : Measurable b) (hmε : Measurable ε)
    (hε : HasLaw ε (standardNormalLaw ι) P) (hbε : IndepFun b ε P) :
    IndepFun (fun ω ↦ meanProjection Z X *ᵥ (X *ᵥ β+Z *ᵥ b ω+σ • ε ω))
      (fun ω ↦ coordinates Z X (ε ω)) P := by
  have hz : Measurable (fun a : κ → ℝ ↦ Z *ᵥ a) := by fun_prop
  have h := structured_response_independent ε (fun ω ↦ Z *ᵥ b ω) hmε (hz.comp hmb)
    hε (hbε.comp hz measurable_id) (noiseBasis Z X) (meanProjection Z X)
    (structured_noise_basis_orthogonal Z X) (X *ᵥ β) σ
  have hi := h.comp measurable_id (show Measurable (WithLp.toLp 2 :
    (Fin (noiseDimension Z X) → ℝ) → EuclideanSpace ℝ (Fin (noiseDimension Z X))) by fun_prop)
  convert hi using 1
  · funext ω
    rw [Matrix.mulVec_add,mean_projection_fixes_mean,Matrix.mulVec_smul]
    rfl
  · rfl

/-- Full joint law on the original probability space, without assuming
a conditional representation of the fitted information. -/
theorem mixed_model_summary_coordinates_joint (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (β : p → ℝ) (σ : ℝ) (b : Ω → κ → ℝ) (ε : Ω → ι → ℝ)
    (hmb : Measurable b) (hmε : Measurable ε)
    (hε : HasLaw ε (standardNormalLaw ι) P) (hbε : IndepFun b ε P) :
    HasLaw (fun ω ↦ (meanProjection Z X *ᵥ (X *ᵥ β+Z *ᵥ b ω+σ • ε ω),
      coordinates Z X (ε ω)))
      ((P.map (fun ω ↦ meanProjection Z X *ᵥ (X *ᵥ β+Z *ᵥ b ω+σ • ε ω))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin (noiseDimension Z X))))) P := by
  exact (mixed_model_coordinates_independent Z X β σ b ε hmb hmε hε hbε).hasLaw_prod
    (hasLaw_map (by fun_prop)) (coordinates_law Z X ε hmε hε)

/-- Exact reconstruction of the observed pure-error vector from its
orthonormal Gaussian coordinates. -/
theorem mixed_model_noise_reconstruction (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (β : p → ℝ) (σ : ℝ) (b : κ → ℝ) (ε : ι → ℝ) :
    noiseProjection Z X *ᵥ (X *ᵥ β+Z *ᵥ b+σ • ε)=
      σ • (noiseBasis Z X *ᵥ (coordinates Z X ε).ofLp) := by
  rw [coordinates,WithLp.ofLp_toLp,Matrix.mulVec_mulVec,noise_basis_spans]
  simp only [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_mulVec,noiseProjection,
    (ProjectionGeometry.augmented_annihilates Z X).1,
    (ProjectionGeometry.augmented_annihilates Z X).2,Matrix.zero_mulVec,zero_add]

end GaussianSubspaces
end ResidualProcesses
