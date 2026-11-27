import ResidualProcesses.ProjectedConditional
import ResidualProcesses.PValues

/-! Atomlessness of finite-dimensional Gaussian homogeneous statistics,
using the derived polar law rather than an atomless-statistic premise. -/

open MeasureTheory ProbabilityTheory Matrix

namespace ResidualProcesses
namespace GaussianSeminorm

open GaussianPolar GaussianConditioning

variable {ι : Type*} [Fintype ι] [Nonempty ι]

instance radial_null_singletons (d : ℕ) : NullSingletonClass (radialMeasure d) := by
  constructor
  intro r
  unfold radialMeasure Measure.volumeIoiPow
  apply withDensity_absolutelyContinuous
  apply withDensity_absolutelyContinuous
  rw [comap_subtype_coe_apply measurableSet_Ioi]
  simp

instance radius_law_null_singletons : NullSingletonClass (radiusLaw (ι := ι)) := by
  constructor
  intro r
  rw [radiusLaw,Measure.smul_apply,measure_singleton,smul_zero]

/-- Every measurable positively homogeneous statistic of a finite Gaussian
has no nonzero atoms. Degeneracy at zero is treated separately. -/
theorem homogeneous_no_nonzero_atoms
    (T : EuclideanSpace ℝ ι → ℝ) (hT : Measurable T)
    (hh : ∀ r : ℝ, 0 < r → ∀ x, T (r • x)=r*T x) (a : ℝ) (ha : a ≠ 0) :
    (stdGaussian (EuclideanSpace ℝ ι)).map T {a}=0 := by
  let f := fun v : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 × Set.Ioi (0 : ℝ) ↦
    v.2.1*T v.1.1
  have hf : Measurable f := measurable_subtype_coe.comp measurable_snd |>.mul
    (hT.comp (measurable_subtype_coe.comp measurable_fst))
  have he : T ∘ (Subtype.val : ({0}ᶜ : Set (EuclideanSpace ℝ ι)) → _)=
      f ∘ (homeomorphUnitSphereProd (EuclideanSpace ℝ ι)) := by
    funext x
    have hx := congrArg Subtype.val
      ((homeomorphUnitSphereProd (EuclideanSpace ℝ ι)).symm_apply_apply x)
    rw [homeomorphUnitSphereProd_symm_apply_coe] at hx
    change T x.1=(((homeomorphUnitSphereProd (EuclideanSpace ℝ ι)) x).2.1)*
      T (((homeomorphUnitSphereProd (EuclideanSpace ℝ ι)) x).1.1)
    conv_lhs => rw [← hx]
    exact hh _ (((homeomorphUnitSphereProd (EuclideanSpace ℝ ι)) x).2.2) _
  rw [← punctured_coe_law,Measure.map_map hT measurable_subtype_coe,he,
    ← Measure.map_map hf (homeomorphUnitSphereProd (EuclideanSpace ℝ ι)).measurable,
    gaussian_polar_normalized,Measure.map_apply hf (measurableSet_singleton a)]
  apply Measure.measure_prod_null_of_ae_null (hf (measurableSet_singleton a))
  apply Filter.Eventually.of_forall
  intro θ
  change (radiusLaw (ι := ι)) (Prod.mk θ ⁻¹' (f ⁻¹' {a}))=0
  by_cases hz : T θ.1=0
  · have he : Prod.mk θ ⁻¹' (f ⁻¹' {a})=∅ := by
      ext r
      simp [f,hz,ha.symm]
    rw [he,measure_empty]
  · apply Set.Subsingleton.measure_zero
    intro r hr s hs
    apply Subtype.ext
    have hr' : r.1*T θ.1=a := hr
    have hs' : s.1*T θ.1=a := hs
    exact mul_right_cancel₀ hz (hr'.trans hs'.symm)

/-- A nonzero continuous linear functional of the standard Gaussian has
no atoms, with its variance derived from the Gaussian sampling law. -/
theorem linear_zero_null (L : StrongDual ℝ (EuclideanSpace ℝ ι)) (hL : L ≠ 0) :
    (stdGaussian (EuclideanSpace ℝ ι)) {z | L z=0}=0 := by
  have hm := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (EuclideanSpace ℝ ι)) L
  rw [variance_dual_stdGaussian] at hm
  have hn : NullSingletonClass (gaussianReal
      (∫ z, L z ∂stdGaussian (EuclideanSpace ℝ ι)) (‖L‖^2).toNNReal) := by
    apply nullSingletonClass_gaussianReal
    rw [ne_eq,Real.toNNReal_eq_zero]
    exact not_le.mpr (sq_pos_of_pos (norm_pos_iff.mpr hL))
  have h := hn.measure_singleton 0
  rw [← hm,Measure.map_apply L.continuous.measurable (measurableSet_singleton 0)] at h
  exact h

/-- Nontriviality is supplied by one actual nonzero Gaussian linear
coordinate controlled by the statistic. Together with positive homogeneity
this proves a continuous statistic law, including at zero. -/
theorem homogeneous_atomless
    (T : EuclideanSpace ℝ ι → ℝ) (hT : Measurable T)
    (hh : ∀ r : ℝ, 0 < r → ∀ x, T (r • x)=r*T x)
    (L : StrongDual ℝ (EuclideanSpace ℝ ι)) (hL : L ≠ 0)
    (hzero : ∀ x, T x=0 → L x=0) :
    NullSingletonClass ((stdGaussian (EuclideanSpace ℝ ι)).map T) := by
  constructor
  intro a
  by_cases ha : a=0
  · rw [ha,Measure.map_apply hT (measurableSet_singleton 0)]
    exact measure_mono_null (fun x hx ↦ hzero x hx) (linear_zero_null L hL)
  · exact homogeneous_no_nonzero_atoms T hT hh a ha

/-- A nonzero finite vector Gaussian seminorm has an atomless law. Both
sup norms (KS) and Euclidean norms (root CvM) are special cases. -/
theorem linear_map_norm_atomless {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : EuclideanSpace ℝ ι →L[ℝ] F)
    (L : StrongDual ℝ F) (hLA : L.comp A ≠ 0) :
    NullSingletonClass ((stdGaussian (EuclideanSpace ℝ ι)).map (fun z ↦ ‖A z‖)) := by
  have hh : ∀ r : ℝ, 0 < r → ∀ x : EuclideanSpace ℝ ι, ‖A (r • x)‖=r*‖A x‖ := by
    intro r hr x
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  have hz : ∀ x, ‖A x‖=0 → (L.comp A) x=0 := by
    intro x hx
    have ha : A x=0 := norm_eq_zero.mp hx
    simp [ha]
  exact homogeneous_atomless _ A.continuous.norm.measurable hh (L.comp A) hLA hz

variable {κ : Type*} [Fintype κ] [DecidableEq ι]

noncomputable def matrixKSMap (A : Matrix κ ι ℝ) : EuclideanSpace ℝ ι →L[ℝ] (κ → ℝ) :=
  A.mulVecLin.toContinuousLinearMap.comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).toContinuousLinearMap

/-- Positive variance at an actual grid coordinate suffices for the KS
Gaussian reference cdf to have no atoms, even with singular covariance. -/
theorem matrix_ks_atomless (A : Matrix κ ι ℝ) (i : κ) (j : ι) (hA : A i j ≠ 0) :
    NullSingletonClass ((stdGaussian (EuclideanSpace ℝ ι)).map
      (fun z ↦ ‖A *ᵥ z.ofLp‖)) := by
  apply linear_map_norm_atomless (matrixKSMap A) (ContinuousLinearMap.proj i)
  intro h
  have he := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ ι) ↦
    L (WithLp.toLp 2 (Pi.single j 1))) h
  change (A *ᵥ Pi.single j 1) i=0 at he
  rw [Matrix.mulVec_single_one] at he
  exact hA he

/-- The Euclidean version gives the root-CvM statistic, with its averaging
and observation factors incorporated into A. -/
theorem matrix_cvm_atomless (A : Matrix κ ι ℝ) (i : κ) (j : ι) (hA : A i j ≠ 0) :
    NullSingletonClass ((stdGaussian (EuclideanSpace ℝ ι)).map
      (fun z ↦ ‖WithLp.toLp 2 (A *ᵥ z.ofLp)‖)) := by
  apply linear_map_norm_atomless (Matrix.toEuclideanLin A).toContinuousLinearMap
    (EuclideanSpace.proj i)
  intro h
  have he := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ ι) ↦
    L (WithLp.toLp 2 (Pi.single j 1))) h
  change (A *ᵥ Pi.single j 1) i=0 at he
  rw [Matrix.mulVec_single_one] at he
  exact hA he

/-- Atomlessness supplies the actual cdf continuity required by the
finite-rank and probability-integral-transform arguments. -/
theorem atomless_cdf_continuous (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    [NullSingletonClass ρ] : Continuous (PValues.cdfReal ρ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hi : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Iic (x+1)) ρ :=
    (integrable_const 1).integrableOn
  have hc := hi.continuousOn_Iic_primitive_Iic x (by simp)
  have he : (fun b : ℝ ↦ ∫ z in Set.Iic b, (1 : ℝ) ∂ρ)=PValues.cdfReal ρ := by
    funext b
    simp [PValues.cdfReal,Measure.real,measureReal_def]
  rw [he] at hc
  exact hc.continuousAt (Iic_mem_nhds (by linarith))

end GaussianSeminorm
end ResidualProcesses
