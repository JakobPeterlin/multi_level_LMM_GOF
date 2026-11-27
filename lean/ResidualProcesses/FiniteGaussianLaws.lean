import ResidualProcesses.RandomLMMKernels
import ResidualProcesses.CountableExtension

/-! Centered finite Gaussian laws, including singular covariances, and
their consistent coordinate restrictions. The probability laws and their
measurable dependence on the covariance are constructed explicitly. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped Real MatrixOrder Matrix.Norms.L2Operator

namespace ResidualProcesses
namespace FiniteGaussianLaws

open RandomLMMKernels GaussianMatrixLaws GaussianMatrixTransforms
open MatrixMeasurability ConditionalParameterMaps

variable {E ι κ : Type*} [MeasurableSpace E]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

noncomputable def centeredLaw (S : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  (standardNormalLaw ι).map (fun z ↦ CFC.sqrt S *ᵥ z)

theorem factor_measurable (S : E → Matrix ι ι ℝ) (hS : Measurable S) :
    Measurable (fun p : E × (ι → ℝ) ↦ CFC.sqrt (S p.1) *ᵥ p.2) :=
  measurable_mulVec _ _ (RandomLMMWhitening.matrix_sqrt_measurable.comp
    (hS.comp measurable_fst)) measurable_snd

instance centeredLaw_probability (S : Matrix ι ι ℝ) :
    IsProbabilityMeasure (centeredLaw S) := by unfold centeredLaw; infer_instance

theorem factor_hasLaw (S : Matrix ι ι ℝ) :
    HasLaw (fun z ↦ CFC.sqrt S *ᵥ z) (centeredLaw S) (standardNormalLaw ι) :=
  ⟨(CFC.sqrt S).mulVecLin.toContinuousLinearMap.continuous.measurable.aemeasurable,rfl⟩

instance centeredLaw_gaussian (S : Matrix ι ι ℝ) : IsGaussian (centeredLaw S) := by
  exact (matrix_gaussian (fun z : ι → ℝ ↦ z)
    (iIndepFun.hasGaussianLaw (fun i ↦ (standard_normal_coordinate_law i).hasGaussianLaw)
      (standard_normal_independent ι)) (CFC.sqrt S)).isGaussian_map

theorem centered_mean (S : Matrix ι ι ℝ) (i : ι) :
    (∫ z, z i ∂centeredLaw S) = 0 := by
  rw [← (factor_hasLaw S).integral_comp (measurable_pi_apply i).aestronglyMeasurable]
  exact matrix_mean (CFC.sqrt S) _ standard_normal_coordinate_law i

theorem centered_covariance (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (i j : ι) :
    cov[fun z ↦ z i,fun z ↦ z j;centeredLaw S] = S i j := by
  rw [centeredLaw,covariance_map]
  · exact (matrix_covariance (CFC.sqrt S) _ (standard_normal_independent ι)
      standard_normal_coordinate_law i j).trans (congrFun (congrFun (sqrt_gram S hS) i) j)
  · exact (measurable_pi_apply i).aestronglyMeasurable
  · exact (measurable_pi_apply j).aestronglyMeasurable
  · exact (CFC.sqrt S).mulVecLin.toContinuousLinearMap.continuous.measurable.aemeasurable

noncomputable def centeredKernel (S : E → Matrix ι ι ℝ) (hS : Measurable S) :
    Kernel E (ι → ℝ) :=
  parameterMap (Kernel.const E (standardNormalLaw ι)) _ (factor_measurable S hS)

instance centeredKernel_markov (S : E → Matrix ι ι ℝ) (hS : Measurable S) :
    IsMarkovKernel (centeredKernel S hS) := by unfold centeredKernel; infer_instance

theorem centered_kernel_apply (S : E → Matrix ι ι ℝ) (hS : Measurable S) (e : E) :
    centeredKernel S hS e = centeredLaw (S e) := by
  rw [centeredKernel,parameter_map_apply,Kernel.const_apply]; rfl

/-- Every finite coordinate selection, with repetitions allowed, has
the Gaussian law with the selected covariance matrix. -/
theorem centered_reindex (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (r : κ → ι) :
    (centeredLaw S).map (fun z i ↦ z (r i)) = centeredLaw (S.submatrix r r) := by
  let A : Matrix κ ι ℝ := fun i j ↦ CFC.sqrt S (r i) j
  have hGram : A*A.transpose = S.submatrix r r := by
    ext i j
    exact congrFun (congrFun (sqrt_gram S hS) (r i)) (r j)
  have hid := gram_identDistrib A (CFC.sqrt (S.submatrix r r))
    (fun j (z : ι → ℝ) ↦ z j) (fun j (z : κ → ℝ) ↦ z j)
    (fun j ↦ measurable_pi_apply j) (fun j ↦ measurable_pi_apply j)
    (standard_normal_independent ι) (standard_normal_independent κ)
    standard_normal_coordinate_law standard_normal_coordinate_law
    (hGram.trans (sqrt_gram _ (hS.submatrix r)).symm)
  rw [centeredLaw,Measure.map_map]
  · exact hid.map_eq
  · fun_prop
  · exact (CFC.sqrt S).mulVecLin.toContinuousLinearMap.continuous.measurable

/-- An arbitrary centered Gaussian vector is identified by its
covariance, even when that covariance is singular. -/
theorem centered_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Ω → ι → ℝ) (hmX : Measurable X) (hX : HasGaussianLaw X P)
    (hmean : ∀ i, (∫ ω, X ω i ∂P) = 0)
    (S : Matrix ι ι ℝ) (hS : S.PosSemidef) (hcov : covarianceMatrix X P = S) :
    HasLaw X (centeredLaw S) P := by
  have hid := matrix_factor_law X hmX hX hmean (1 : Matrix ι ι ℝ) (CFC.sqrt S)
    (fun j (z : ι → ℝ) ↦ z j) (fun j ↦ measurable_pi_apply j)
    (standard_normal_independent ι) standard_normal_coordinate_law
    (by simpa [hcov] using (sqrt_gram S hS).symm)
  exact ⟨hmX.aemeasurable,by simpa [centeredLaw] using hid.map_eq⟩

noncomputable def finiteFamily {T : Type*} (K : T → T → ℝ) (I : Finset T) :
    Measure (I → ℝ) := by
  classical
  exact centeredLaw (fun i j ↦ K i j)

instance finiteFamily_probability {T : Type*} (K : T → T → ℝ) (I : Finset T) :
    IsProbabilityMeasure (finiteFamily K I) := by
  classical
  unfold finiteFamily
  exact centeredLaw_probability _

theorem finite_family_projective {T : Type*} (K : T → T → ℝ)
    (hK : ∀ I : Finset T, Matrix.PosSemidef (fun i j : I ↦ K i j)) :
    IsProjectiveMeasureFamily (α := fun _ : T ↦ ℝ) (finiteFamily K) := by
  classical
  intro I J hJI
  exact (centered_reindex _ (hK I) (fun j : J ↦ (⟨j.val,hJI j.property⟩ : I))).symm

/-- The countable Gaussian candidate is a conclusion, obtained from
positive semidefiniteness and consistent finite Gaussian laws. -/
theorem exists_countable_gaussian (K : ℕ → ℕ → ℝ)
    (hK : ∀ I : Finset ℕ, Matrix.PosSemidef (fun i j : I ↦ K i j)) :
    ∃ P : Measure (ℕ → ℝ), IsProbabilityMeasure P ∧
      IsProjectiveLimit (α := fun _ : ℕ ↦ ℝ) P (finiteFamily K) :=
  CountableExtension.exists_projective_extension _ (finite_family_projective K hK)

end FiniteGaussianLaws
end ResidualProcesses
