import Paper0.BlockKernelEnergy
import ResidualProcesses.NonGaussianCLTEnergy

/-! The two moment bounds for corrected unit multipliers under Gaussian
observation errors. All distributions are given the fitting summaries. -/
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace P0.GaussianBlockMoments
open ResidualProcesses GaussianMatrixLaws EmpiricalBridge RandomLMMKernels ProjectedMoments
  ProjectedLikelihood PredictionMatrices GaussianSubspaces TildeCalibration SphericalLeverage TildeRepresentation TildeBL BlockKernelEnergy
variable {N k : ℕ} (W : Matrix (Fin N) (Fin k) ℝ) (hr : 0 < noiseDimension W (noFixed N))

theorem linear_fourth {I : Type*} [Fintype I] (a : I → ℝ) :
    (∫ z, (a ⬝ᵥ z)^4 ∂standardNormalLaw I)=3*(a ⬝ᵥ a)^2 := by
  classical
  let c := Real.sqrt (a ⬝ᵥ a)
  have pos : 0 ≤ a ⬝ᵥ a := sum_nonneg (fun i _ ↦ mul_self_nonneg _)
  have cs : c*c=a ⬝ᵥ a := Real.mul_self_sqrt pos
  let A : Matrix Unit I ℝ := fun _ ↦ a
  let B : Matrix Unit Unit ℝ := fun _ _ ↦ c
  have same := gram_identDistrib (P':=gaussianReal 0 1) A B (fun i (z : I → ℝ) ↦ z i) (fun _ (z : ℝ) ↦ z)
    (fun _ ↦ measurable_pi_apply _) (fun _ ↦ measurable_id)
    (standard_normal_independent _) iIndepFun.of_subsingleton
    standard_normal_coordinate_law (fun _ ↦ HasLaw.id (μ:=gaussianReal 0 1))
    (by ext i j; change a ⬝ᵥ a=∑ _ : Unit,c*c; simpa using cs.symm)
  have h := (same.comp (show Measurable (fun z : Unit → ℝ ↦ z ()^4) by fun_prop)).integral_eq
  change (∫ z, (a ⬝ᵥ z)^4 ∂standardNormalLaw I)=(∫ z, (∑ _ : Unit, c*z)^4 ∂gaussianReal 0 1) at h
  rw [h]; simp only [Fintype.sum_unique,mul_pow,integral_const_mul,fourth_moment]
  rw [show c^4=(a ⬝ᵥ a)^2 by rw [← cs]; ring]; ring

include hr in
/-- A homogeneous fourth moment of the normalised direction is bounded by
the same Gaussian moment. The exact factor is r/(r+2). -/
theorem fourth_transfer (f : (Fin N → ℝ) → ℝ) (mf : Measurable f) (nn : ∀ z, 0≤f z)
    (hom : ∀ a z, f (a • z)=a^4*f z) :
    (∫ z, f (marks W z) ∂standardNormalLaw (Fin N)) ≤
      ∫ z, f (noiseProjection W (noFixed N) *ᵥ z) ∂standardNormalLaw (Fin N) := by
  rw [homogeneous W hr 4 f mf hom,radial_fourth W hr]
  exact le_mul_of_one_le_left (integral_nonneg (fun z ↦ nn _)) (le_add_of_nonneg_right (by positivity))

/-- The centered quadratic form in standard Gaussian errors for an
arbitrary real matrix. The constant 16 suffices for the consistency rate. -/
theorem quadratic_moment {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) :
    (∫ z : I → ℝ, (∑ i, ∑ j, z i*A i j*z j - A.trace)^2 ∂standardNormalLaw I) ≤ 16*energy A := by
  have h4 (i : I) : Integrable (fun z : I → ℝ ↦ z i ^ 4) (standardNormalLaw I) := by
    have h := (standard_normal_coordinate_law (ι:=I) i).hasGaussianLaw
    simpa only [← pow_mul] using (gaussian_square_memLp _ h).integrable_sq
  have fourth (i : I) : (∫ z : I → ℝ, z i^4 ∂standardNormalLaw I)=3 := by
    have e := (standard_normal_coordinate_law (ι:=I) i).integral_comp
      (show AEStronglyMeasurable (fun t : ℝ ↦ t^4) (gaussianReal 0 1) by fun_prop)
    exact e.trans fourth_moment
  have bound := NonGaussianCLT.energy_quad_variance_bound_general (X:=fun i (z : I → ℝ) ↦ z i)
    1 3 (fun i ↦ measurable_pi_apply i) (standard_normal_independent I) h4
    (fun i ↦ by rw [(standard_normal_coordinate_law i).integral_eq]; simp)
    (fun i ↦ normal_square_mean _ (standard_normal_coordinate_law i)) (fun i ↦ (fourth i).le) A
  norm_num [energy] at bound ⊢; exact bound

include hr in
/-- The fourth moment bound for the actual corrected scalar score, including
a singular unit block, after dividing by the residual standard deviation. -/
theorem block_fourth {U : Type*} [Fintype U] [DecidableEq U] (ids : U → Fin N) (w : Fin N → ℝ) :
    let M := (noiseProjection W (noFixed N)).submatrix ids id
    let c := M *ᵥ w
    let score := fun z ↦ c ⬝ᵥ (BlockLeverage.adjust M *ᵥ (fun i ↦ marks W z (ids i)))
    (∫ z, (score z)^4 ∂standardNormalLaw (Fin N)) ≤ 3*(c ⬝ᵥ c)^2 := by
  let M := (noiseProjection W (noFixed N)).submatrix ids id
  let c := M *ᵥ w
  let a := M.transpose *ᵥ (BlockLeverage.adjust M *ᵥ c)
  let f := fun x : Fin N → ℝ ↦ (c ⬝ᵥ (BlockLeverage.adjust M *ᵥ (x ∘ ids)))^4
  have mf : Measurable f := by unfold f dotProduct mulVec; fun_prop
  have hom (v : ℝ) (x : Fin N → ℝ) : f (v • x)=v^4 * f x := by
    change (c ⬝ᵥ (BlockLeverage.adjust M *ᵥ (v • (x ∘ ids))))^4=_
    rw [mulVec_smul,dotProduct_smul]; exact mul_pow ..
  have eq z : f (noiseProjection W (noFixed N) *ᵥ z)=(a ⬝ᵥ z)^4 := by
    change (c ⬝ᵥ (BlockLeverage.adjust M *ᵥ (M *ᵥ z)))^4=_
    rw [dotProduct_mulVec,← mulVec_transpose,BlockLeverage.symmetric,dotProduct_mulVec,← mulVec_transpose]
  have h := fourth_transfer W hr f mf (fun _ ↦ by dsimp [f]; positivity) hom
  simp_rw [eq] at h
  rw [linear_fourth,show a ⬝ᵥ a=c ⬝ᵥ c from BlockLeverage.covariance_identity M w w] at h
  exact h

theorem direction_moment (f : (Fin N → ℝ) → ℝ) (hf : Continuous f) :
    MemLp (fun z ↦ f (marks W z)) 2 (standardNormalLaw (Fin N)) := by
  let s := Real.sqrt (noiseDimension W (noFixed N):ℝ)
  have hm : Measurable (marks W) := (continuous_const_smul s).measurable.comp (direction_measurable W)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0 : Fin N → ℝ) s).image hf).isBounded.exists_norm_le
  apply MemLp.of_bound (hf.measurable.comp hm).aestronglyMeasurable C
  refine ae_of_all _ (fun z ↦ hC _ ⟨marks W z,?_,rfl⟩)
  rw [Metric.mem_closedBall,dist_zero_right,marks,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (direction_norm_le W z)

include hr in
/-- The spherical quadratic form has the Gaussian mean and no larger
variance for any continuous homogeneous quadratic function. -/
theorem variance_transfer (f : (Fin N → ℝ) → ℝ) (hf : Continuous f)
    (hom : ∀ a z, f (a • z)=a^2*f z)
    (lp : MemLp (fun z ↦ f (noiseProjection W (noFixed N) *ᵥ z)) 2 (standardNormalLaw (Fin N))) :
    Var[fun z ↦ f (marks W z);standardNormalLaw (Fin N)] ≤
      Var[fun z ↦ f (noiseProjection W (noFixed N) *ᵥ z);standardNormalLaw (Fin N)] := by
  have hL := direction_moment W f hf
  have m := homogeneous W hr 2 f hf.measurable hom
  rw [OrderedGaussianBound.radial_second W hr,one_mul] at m
  have second := fourth_transfer W hr (fun x ↦ (f x)^2) (hf.measurable.pow_const 2)
    (fun x ↦ sq_nonneg _) (fun a x ↦ by rw [hom]; ring)
  rw [variance_eq_sub hL,variance_eq_sub lp,m]
  exact sub_le_sub_right second _

include hr in
/-- The conditional covariance averaged over the fitting summaries'
residual direction is exactly the Gaussian-draw covariance on the entire
partition, including all singular unit blocks. -/
theorem partition_covariance {U : Type*} [Fintype U] {I : U → Type*}
    [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)] (ids : (Σ u, I u) ≃ Fin N)
    (a b : Fin N → ℝ) :
    let R := noiseProjection W (noFixed N)
    let M := fun u ↦ R.submatrix (fun i ↦ ids ⟨u,i⟩) id
    let score := fun u v z ↦ (M u *ᵥ v) ⬝ᵥ (BlockLeverage.adjust (M u) *ᵥ
      (fun i ↦ marks W z (ids ⟨u,i⟩)))
    (∫ z, (∑ u, score u a z*score u b z)/(N:ℝ) ∂standardNormalLaw (Fin N)) =
      ((R *ᵥ a) ⬝ᵥ (R *ᵥ b))/(N:ℝ) := by
  dsimp only
  let R := noiseProjection W (noFixed N)
  let M (u : U) := R.submatrix (fun i ↦ ids ⟨u,i⟩) id
  let f (u : U) (v : Fin N → ℝ) (y : Fin N → ℝ) :=
    (M u *ᵥ v) ⬝ᵥ (BlockLeverage.adjust (M u) *ᵥ (fun i ↦ y (ids ⟨u,i⟩)))
  have hi u v := direction_moment W (f u v) (by unfold f dotProduct mulVec; fun_prop)
  have integr u : Integrable (fun z ↦ f u a (marks W z)*f u b (marks W z)) (standardNormalLaw (Fin N)) :=
    (hi u a).integrable_mul (hi u b)
  change (∫ z, (∑ u, f u a (marks W z)*f u b (marks W z))/(N:ℝ) ∂standardNormalLaw (Fin N)) = _
  rw [integral_div,integral_finsetSum _ (fun u _ ↦ integr u)]
  congr 1
  have block (u : U) : (∫ z, f u a (marks W z)*f u b (marks W z) ∂standardNormalLaw (Fin N)) =
      (M u *ᵥ a) ⬝ᵥ (M u *ᵥ b) := expected_block W hr (fun i ↦ ids ⟨u,i⟩) a b
  simp_rw [block]
  unfold dotProduct
  rw [← ids.sum_comp (fun i ↦ (R *ᵥ a) i*(R *ᵥ b) i),Fintype.sum_sigma]
  rfl

end P0.GaussianBlockMoments
