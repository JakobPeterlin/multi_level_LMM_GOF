import Paper0.BlockLeverage
import Paper0.OrderedGaussianBound

/-! Moments of the marks conditional on the fitting summaries, for
Proposition 8. A block may contain linearly dependent rows of R. -/
open MeasureTheory ProbabilityTheory Matrix Finset
namespace P0.SphericalLeverage
open ResidualProcesses ProjectedLikelihood GaussianSubspaces ProjectedMoments RandomLMMKernels
  PredictionMatrices TildeRepresentation TildeCalibration TildeBL OrderedGaussianBound GaussianMatrixLaws
variable {N k : ℕ} (W : Matrix (Fin N) (Fin k) ℝ) (hr : 0 < noiseDimension W (noFixed N))

noncomputable def marks (z : Fin N → ℝ) :=
  Real.sqrt (noiseDimension W (noFixed N):ℝ) • direction W z

include hr in
/-- Exact factorisation of every homogeneous moment, from independence of
length and direction. The factor is one in degree two and (r+2)/r in degree four. -/
theorem homogeneous (l : ℕ) (f : (Fin N → ℝ) → ℝ) (mf : Measurable f)
    (hf : ∀ a v, f (a • v)=a^l*f v) :
    (∫ z, f (noiseProjection W (noFixed N) *ᵥ z) ∂standardNormalLaw (Fin N)) =
      (∫ z, radial W z^l ∂standardNormalLaw (Fin N)) * ∫ z, f (marks W z) ∂standardNormalLaw (Fin N) := by
  let s := Real.sqrt (noiseDimension W (noFixed N):ℝ)
  let g := fun u : Fin N → ℝ ↦ f (s • u)
  have mg : Measurable g := mf.comp (continuous_const_smul s).measurable
  have ind : IndepFun (radial W) (direction W) (standardNormalLaw (Fin N)) := by
    apply (indepFun_iff_map_prod_eq_prod_map_map (radial_measurable W).aemeasurable (direction_measurable W).aemeasurable).mpr
    rw [secondary_polar_law W hr,direction_law W hr]; rfl
  have e z : f (noiseProjection W (noFixed N) *ᵥ z) = radial W z^l*g (direction W z) := by
    rw [secondary_marks_eq W hr,mul_smul,hf]
  simp_rw [e]
  exact (ind.comp (measurable_id.pow_const l) mg).integral_fun_mul_eq_mul_integral
    ((radial_measurable W).pow_const l).aestronglyMeasurable (mg.comp (direction_measurable W)).aestronglyMeasurable

include hr in
theorem radial_fourth :
    (∫ z, radial W z^4 ∂standardNormalLaw (Fin N)) = 1 + 2/(noiseDimension W (noFixed N):ℝ) := by
  let P := standardNormalLaw (Fin N)
  let X := fun z ↦ radial W z^2
  have h := energy_memLp_and_moment W hr
  simp only [← radial_sq,normalSquareVariance_eq_two] at h
  have lp : MemLp (fun z ↦ X z-1) 2 P := h.1
  have intX : Integrable X P := by
    have v := (lp.integrable one_le_two).add (integrable_const (μ:=P) (1:ℝ))
    change Integrable (fun z ↦ (X z-1)+1) P at v
    simpa only [sub_add_cancel] using v
  have point z : radial W z^4 = (X z-1)^2+2*X z-1 := by dsimp [X]; ring
  simp_rw [point]
  have hsum : Integrable (fun z ↦ (X z-1)^2+2*X z) P := lp.integrable_sq.add (intX.const_mul 2)
  rw [integral_sub hsum (integrable_const (μ:=P) (1:ℝ)),
    integral_add lp.integrable_sq (intX.const_mul 2),integral_const_mul,
    integral_const,probReal_univ,one_smul]
  change (∫ z, (radial W z^2-1)^2 ∂standardNormalLaw (Fin N)) +
    2*(∫ z, radial W z^2 ∂standardNormalLaw (Fin N))-1=_
  rw [h.2,radial_second W hr]; ring

theorem normal_iso (i j : Fin N) :
    (∫ z : Fin N → ℝ, z i*z j ∂standardNormalLaw (Fin N))=if i=j then 1 else 0 := by
  have h := matrix_covariance (1 : Matrix (Fin N) (Fin N) ℝ) (fun i (z : Fin N → ℝ) ↦ z i)
    (standard_normal_independent _) standard_normal_coordinate_law i j
  simp only [one_mulVec,transpose_one,mul_one] at h
  rw [covariance_eq_sub (standard_normal_coordinate_law i).hasGaussianLaw.memLp_two
    (standard_normal_coordinate_law j).hasGaussianLaw.memLp_two] at h
  simpa [(standard_normal_coordinate_law i).integral_eq,Matrix.one_apply] using h

include hr in
/-- Given the summaries, the two corrected unit scores have the target
cross-moment for the actual residual standard deviation. -/
theorem expected_block {U : Type*} [Fintype U] [DecidableEq U]
    (ids : U → Fin N) (a b : Fin N → ℝ) :
    let M := (noiseProjection W (noFixed N)).submatrix ids id
    let score (w : Fin N → ℝ) (z : Fin N → ℝ) := (M *ᵥ w) ⬝ᵥ
      (BlockLeverage.adjust M *ᵥ (fun i ↦ marks W z (ids i)))
    (∫ z, score a z*score b z ∂standardNormalLaw (Fin N)) = (M *ᵥ a) ⬝ᵥ (M *ᵥ b) := by
  let M := (noiseProjection W (noFixed N)).submatrix ids id
  let v := fun (w : Fin N → ℝ) (x : Fin N → ℝ) ↦ (M *ᵥ w) ⬝ᵥ (BlockLeverage.adjust M *ᵥ (x ∘ ids))
  let f := fun x ↦ v a x*v b x
  have sm (w : Fin N → ℝ) (c : ℝ) (x : Fin N → ℝ) : v w (c • x)=c*v w x := by
    change (M *ᵥ w) ⬝ᵥ (BlockLeverage.adjust M *ᵥ (c • (x ∘ ids)))=_
    rw [mulVec_smul,dotProduct_smul]; rfl
  have mf : Measurable f := by unfold f v dotProduct mulVec; fun_prop
  have tr := homogeneous W hr 2 f mf (fun c x ↦ by dsimp only [f]; rw [sm,sm]; ring)
  rw [radial_second W hr,one_mul] at tr
  exact tr.symm.trans (BlockLeverage.expected_block (standardNormalLaw (Fin N)) M a b id
    (fun i ↦ (standard_normal_coordinate_law i).hasGaussianLaw.memLp_two) normal_iso)

end P0.SphericalLeverage
