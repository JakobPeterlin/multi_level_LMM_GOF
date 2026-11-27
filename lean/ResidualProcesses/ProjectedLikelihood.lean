import ResidualProcesses.LowRankDeterminant
import ResidualProcesses.GLSProjections

/-! Actual mixed-model covariance and combined-design likelihood geometry.
The two projectors are constructed from [Z,X]. The quadratic decomposition
and GLS minimisation below are conclusions, rather than hypotheses of a
scalar consistency transfer theorem.
-/

open Matrix Finset
open scoped BigOperators

namespace ResidualProcesses
namespace ProjectedLikelihood

open GeneralProjection ProjectionGeometry PredictionMatrices

variable {ι κ p : Type*} [Fintype ι] [Fintype κ] [Fintype p]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq p]

noncomputable def covariance (Z : Matrix ι κ ℝ) (G : Matrix κ κ ℝ) (t : ℝ) :=
  t • (1 : Matrix ι ι ℝ)+Z*G*Z.transpose

noncomputable def noiseProjection (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) :=
  residualMatrix (Matrix.fromCols Z X)

noncomputable def meanProjection (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) :=
  1-noiseProjection Z X

omit [DecidableEq κ] in
theorem covariance_posDef (Z : Matrix ι κ ℝ) (G : Matrix κ κ ℝ) (t : ℝ)
    (hG : G.PosSemidef) (ht : 0 < t) : (covariance Z G t).PosDef :=
  (Matrix.PosDef.one.smul ht).add_posSemidef (LMMOracle.contribution_posSemidef Z G hG)

omit [DecidableEq κ] in
theorem covariance_symmetric (Z : Matrix ι κ ℝ) (G : Matrix κ κ ℝ) (t : ℝ)
    (hG : G.PosSemidef) (ht : 0 < t) : (covariance Z G t).transpose=covariance Z G t := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (covariance_posDef Z G t hG ht).isHermitian.eq

theorem mean_projection_symmetric (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) :
    (meanProjection Z X).transpose=meanProjection Z X := by
  simp [meanProjection, noiseProjection, residual_matrix_symmetric]

theorem mean_projection_idempotent (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) :
    meanProjection Z X*meanProjection Z X=meanProjection Z X := by
  simp only [meanProjection, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, noiseProjection, residual_matrix_idempotent]
  abel

theorem mean_projection_fixes_design (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) :
    meanProjection Z X*Z=Z ∧ meanProjection Z X*X=X := by
  obtain ⟨hZ,hX⟩ := augmented_annihilates Z X
  simp [meanProjection, noiseProjection, Matrix.sub_mul, hZ, hX]

theorem mean_projection_fixes_mean (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (b : κ → ℝ) (β : p → ℝ) :
    meanProjection Z X *ᵥ (X *ᵥ β+Z *ᵥ b)=X *ᵥ β+Z *ᵥ b := by
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    (mean_projection_fixes_design Z X).1, (mean_projection_fixes_design Z X).2]

theorem mean_projection_rank_bound (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) :
    (meanProjection Z X).rank ≤ Z.rank+Fintype.card p := by
  have hr : LinearMap.range (meanProjection Z X).mulVecLin ≤
      LinearMap.range Z.mulVecLin ⊔ LinearMap.range X.mulVecLin := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨a,b,h⟩ := augmented_decomposition Z X v
    have he : meanProjection Z X *ᵥ v=Z *ᵥ a+X *ᵥ b := by
      simpa only [meanProjection, noiseProjection, Matrix.sub_mulVec, Matrix.one_mulVec] using h.symm
    change meanProjection Z X *ᵥ v ∈ _
    rw [he]
    exact Submodule.mem_sup.mpr ⟨Z *ᵥ a,⟨a,rfl⟩,X *ᵥ b,⟨b,rfl⟩,rfl⟩
  exact (Submodule.finrank_mono hr).trans
    ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (Nat.add_le_add_left X.rank_le_card_width Z.rank))

theorem mean_projection_fixes_component (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (t : ℝ) :
    meanProjection Z X*(covariance Z G t-t • 1)=covariance Z G t-t • 1 := by
  simp only [covariance, add_sub_cancel_left]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (mean_projection_fixes_design Z X).1]

theorem noise_covariance (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (t : ℝ) :
    noiseProjection Z X*covariance Z G t=t • noiseProjection Z X := by
  obtain ⟨hZ,_⟩ := augmented_annihilates Z X
  simp only [noiseProjection, covariance, Matrix.mul_add, Matrix.mul_smul,
    Matrix.mul_one, ← Matrix.mul_assoc, hZ, Matrix.zero_mul, add_zero]

theorem noise_inverse (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (t : ℝ) (hG : G.PosSemidef) (ht : 0 < t) :
    noiseProjection Z X*(covariance Z G t)⁻¹=t⁻¹ • noiseProjection Z X := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (covariance_posDef Z G t hG ht).isUnit
  have h := congrArg (fun M : Matrix ι ι ℝ ↦ M*(covariance Z G t)⁻¹)
    (noise_covariance Z X G t)
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one, Matrix.smul_mul] at h
  have hs := congrArg (fun M : Matrix ι ι ℝ ↦ t⁻¹ • M) h
  simpa [smul_smul, ht.ne'] using hs.symm

theorem mean_covariance_commutes (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (t : ℝ) (hG : G.PosSemidef) (ht : 0 < t) :
    covariance Z G t*meanProjection Z X=meanProjection Z X*covariance Z G t := by
  have hright : covariance Z G t*noiseProjection Z X=t • noiseProjection Z X := by
    have h := congrArg Matrix.transpose (noise_covariance Z X G t)
    simpa only [Matrix.transpose_mul, covariance_symmetric Z G t hG ht,
      noiseProjection, residual_matrix_symmetric, Matrix.transpose_smul] using h
  simp only [meanProjection, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_one, noise_covariance, hright]

theorem inverse_noise (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (t : ℝ) (hG : G.PosSemidef) (ht : 0 < t) :
    (covariance Z G t)⁻¹*noiseProjection Z X=t⁻¹ • noiseProjection Z X := by
  have h := congrArg Matrix.transpose (noise_inverse Z X G t hG ht)
  simpa only [Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    covariance_symmetric Z G t hG ht, noiseProjection, residual_matrix_symmetric,
    Matrix.transpose_smul] using h

theorem noise_residual (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (β : p → ℝ) (y : ι → ℝ) :
    noiseProjection Z X *ᵥ (y-X *ᵥ β)=noiseProjection Z X *ᵥ y := by
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  simp only [noiseProjection, (augmented_annihilates Z X).2, Matrix.zero_mulVec, sub_zero]

theorem noise_mean_orthogonal (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (u v : ι → ℝ) :
    (noiseProjection Z X *ᵥ u) ⬝ᵥ (meanProjection Z X *ᵥ v)=0 := by
  have hRS : noiseProjection Z X*meanProjection Z X=0 := by
    simp [meanProjection, noiseProjection, Matrix.mul_sub, residual_matrix_idempotent]
  rw [← dotProduct_transpose_mulVec, Matrix.mulVec_mulVec]
  change v ⬝ᵥ ((meanProjection Z X).transpose*noiseProjection Z X) *ᵥ u=0
  rw [mean_projection_symmetric]
  have hSR : meanProjection Z X*noiseProjection Z X=0 := by
    simpa only [Matrix.transpose_mul, noiseProjection, residual_matrix_symmetric,
      mean_projection_symmetric, Matrix.transpose_zero] using congrArg Matrix.transpose hRS
  rw [hSR, Matrix.zero_mulVec, dotProduct_zero]

/-- The profiled GLS residual quadratic splits into its pure-error part
and a nonnegative structured residual quadratic. -/
theorem residual_quadratic_decomposition (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (t : ℝ) (hG : G.PosSemidef) (ht : 0 < t)
    (β : p → ℝ) (y : ι → ℝ) :
    (y-X *ᵥ β) ⬝ᵥ ((covariance Z G t)⁻¹ *ᵥ (y-X *ᵥ β)) =
      sqNorm (noiseProjection Z X *ᵥ y)/t+
      (meanProjection Z X *ᵥ (y-X *ᵥ β)) ⬝ᵥ
        ((covariance Z G t)⁻¹ *ᵥ (meanProjection Z X *ᵥ (y-X *ᵥ β))) := by
  let e := y-X *ᵥ β
  let u := noiseProjection Z X *ᵥ e
  let v := meanProjection Z X *ᵥ e
  have he : e=u+v := by
    dsimp [u,v,meanProjection]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  have hu : (covariance Z G t)⁻¹ *ᵥ u=t⁻¹ • u := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec, inverse_noise Z X G t hG ht, Matrix.smul_mulVec]
  have huv : u ⬝ᵥ v=0 := noise_mean_orthogonal Z X e e
  have hic : ((covariance Z G t)⁻¹).transpose=(covariance Z G t)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, covariance_symmetric Z G t hG ht]
  have huv' : u ⬝ᵥ ((covariance Z G t)⁻¹ *ᵥ v)=0 := by
    rw [← hic, dotProduct_transpose_mulVec, hu, dotProduct_smul, smul_eq_mul,
      dotProduct_comm v u, huv, mul_zero]
  change e ⬝ᵥ ((covariance Z G t)⁻¹ *ᵥ e)=_+v ⬝ᵥ ((covariance Z G t)⁻¹ *ᵥ v)
  conv_lhs => rw [he]
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    hu, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm v u, huv, huv', mul_zero, add_zero, zero_add]
  dsimp [u,e]
  rw [noise_residual, ← sqNorm_eq_dot]
  ring

/-- Actual GLS minimises the covariance-weighted residual sum of squares. -/
theorem gls_quadratic_minimum (X : Matrix ι p ℝ) (C : Matrix ι ι ℝ)
    (hX : Function.Injective X.mulVec) (hC : C.PosDef) (y : ι → ℝ) (β : p → ℝ) :
    (y-X *ᵥ (GLSProjections.estimator X C *ᵥ y)) ⬝ᵥ
      (C⁻¹ *ᵥ (y-X *ᵥ (GLSProjections.estimator X C *ᵥ y))) ≤
    (y-X *ᵥ β) ⬝ᵥ (C⁻¹ *ᵥ (y-X *ᵥ β)) := by
  let b := GLSProjections.estimator X C *ᵥ y
  let e := y-X *ᵥ b
  let v := X *ᵥ (b-β)
  have he : y-X *ᵥ β=e+v := by
    dsimp [e,v]
    rw [Matrix.mulVec_sub]
    abel
  have hc : v ⬝ᵥ (C⁻¹ *ᵥ e)=0 := by
    rw [dotProduct_comm]
    dsimp [v,e,b]
    rw [← dotProduct_transpose_mulVec, Matrix.mulVec_mulVec,
      ComponentPrediction.gls_score_zero X C hX hC y, dotProduct_zero]
  have hCt : (C⁻¹).transpose=C⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    congr 1
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.isHermitian.eq
  have hc' : e ⬝ᵥ (C⁻¹ *ᵥ v)=0 := by
    rw [← hCt, dotProduct_transpose_mulVec, hc]
  have hn : 0 ≤ v ⬝ᵥ (C⁻¹ *ᵥ v) := by
    simpa only [star_trivial] using hC.inv.posSemidef.dotProduct_mulVec_nonneg v
  change e ⬝ᵥ (C⁻¹ *ᵥ e) ≤ _
  rw [he, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hc, hc']
  linarith

omit [DecidableEq κ] in
/-- Exact determinant split for absolute covariance units. -/
theorem logdet_covariance (Z : Matrix ι κ ℝ) (G : Matrix κ κ ℝ) (t : ℝ)
    (hG : G.PosSemidef) (ht : 0 < t) :
    Real.log (covariance Z G t).det=(Fintype.card ι : ℝ)*Real.log t+
      Real.log (1+t⁻¹ • (Z*G*Z.transpose)).det := by
  have hA := LMMOracle.contribution_posSemidef Z G hG
  have hM : (1+t⁻¹ • (Z*G*Z.transpose)).PosDef :=
    Matrix.PosDef.one.add_posSemidef (hA.smul (inv_nonneg.mpr ht.le))
  have he : covariance Z G t=t • (1+t⁻¹ • (Z*G*Z.transpose)) := by
    simp [covariance, smul_add, smul_smul, ht.ne']
  rw [he, Matrix.det_smul, Real.log_mul (pow_ne_zero _ ht.ne') hM.det_pos.ne', Real.log_pow]

noncomputable def profiledObjective (X : Matrix ι p ℝ) (C : Matrix ι ι ℝ) (y : ι → ℝ) :=
  Real.log C.det+(y-X *ᵥ (GLSProjections.estimator X C *ᵥ y)) ⬝ᵥ
    (C⁻¹ *ᵥ (y-X *ᵥ (GLSProjections.estimator X C *ᵥ y)))

noncomputable def structuredQuadratic (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (C : Matrix ι ι ℝ) (β : p → ℝ) (y : ι → ℝ) :=
  (meanProjection Z X *ᵥ (y-X *ᵥ β)) ⬝ᵥ (C⁻¹ *ᵥ (meanProjection Z X *ᵥ (y-X *ᵥ β)))

theorem structured_quadratic_nonneg (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (C : Matrix ι ι ℝ) (hC : C.PosDef) (β : p → ℝ) (y : ι → ℝ) :
    0 ≤ structuredQuadratic Z X C β y := by
  simpa only [structuredQuadratic, star_trivial] using hC.inv.posSemidef.dotProduct_mulVec_nonneg
    (meanProjection Z X *ᵥ (y-X *ᵥ β))

theorem profiled_objective_decomposition (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (G : Matrix κ κ ℝ) (t : ℝ) (hG : G.PosSemidef) (ht : 0 < t) (y : ι → ℝ) :
    profiledObjective X (covariance Z G t) y =
      (Fintype.card ι : ℝ)*Real.log t+sqNorm (noiseProjection Z X *ᵥ y)/t+
      Real.log (1+t⁻¹ • (Z*G*Z.transpose)).det+
      structuredQuadratic Z X (covariance Z G t)
        (GLSProjections.estimator X (covariance Z G t) *ᵥ y) y := by
  unfold profiledObjective structuredQuadratic
  rw [logdet_covariance Z G t hG ht, residual_quadratic_decomposition Z X G t hG ht]
  ring

/-- Candidate upper bound at the actual fixed coefficient. No Gaussian
random-effect assumption is required for this deterministic statement. -/
theorem candidate_objective_bound (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hX : Function.Injective X.mulVec) (G : Matrix κ κ ℝ) (t : ℝ)
    (hG : G.PosSemidef) (ht : 0 < t) (y : ι → ℝ) (β : p → ℝ) :
    profiledObjective X (covariance Z G t) y ≤
      (Fintype.card ι : ℝ)*Real.log t+sqNorm (noiseProjection Z X *ᵥ y)/t+
      Real.log (1+t⁻¹ • (Z*G*Z.transpose)).det+
      structuredQuadratic Z X (covariance Z G t) β y := by
  have h := add_le_add_right (gls_quadratic_minimum X (covariance Z G t) hX
    (covariance_posDef Z G t hG ht) y β) (Real.log (covariance Z G t).det)
  change profiledObjective X (covariance Z G t) y ≤ _ at h
  apply h.trans_eq
  rw [logdet_covariance Z G t hG ht, residual_quadratic_decomposition Z X G t hG ht]
  dsimp [structuredQuadratic]
  ring

/-- The finite comparison in the scalar consistency theorem follows from
an actual profiled-likelihood comparison and feasibility of the candidate. -/
theorem fitted_likelihood_comparison (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (hX : Function.Injective X.mulVec) (G G₀ : Matrix κ κ ℝ) (t s δ : ℝ)
    (hG : G.PosSemidef) (hG₀ : G₀.PosSemidef) (ht : 0 < t) (hs : 0 < s)
    (y : ι → ℝ) (β : p → ℝ)
    (hfit : profiledObjective X (covariance Z G t) y ≤
      profiledObjective X (covariance Z G₀ s) y+δ) :
    (Fintype.card ι : ℝ)*Real.log t+sqNorm (noiseProjection Z X *ᵥ y)/t+
      structuredQuadratic Z X (covariance Z G t)
        (GLSProjections.estimator X (covariance Z G t) *ᵥ y) y ≤
    (Fintype.card ι : ℝ)*Real.log s+sqNorm (noiseProjection Z X *ᵥ y)/s+
      Real.log (1+s⁻¹ • (Z*G₀*Z.transpose)).det+
      structuredQuadratic Z X (covariance Z G₀ s) β y+δ := by
  have hb := candidate_objective_bound Z X hX G₀ s hG₀ hs y β
  have hD := (LowRankDeterminant.logdet_rank_trace_bound (Z*G*Z.transpose)
    (LMMOracle.contribution_posSemidef Z G hG) t ht).1
  rw [profiled_objective_decomposition Z X G t hG ht] at hfit
  linarith

/-! Approximate global optimisation is defined using the actual infimum,
not by assuming a comparison with a particular candidate. -/

def ApproximateGlobal {Θ : Type*} (L : Θ → ℝ) (θ : Θ) (δ : ℝ) : Prop :=
  L θ ≤ sInf (Set.range L)+δ

theorem approximate_global_comparison {Θ : Type*} (L : Θ → ℝ)
    (hbounded : BddBelow (Set.range L)) (θ θ₀ : Θ) (δ : ℝ)
    (hfit : ApproximateGlobal L θ δ) : L θ ≤ L θ₀+δ := by
  have hc := csInf_le hbounded (Set.mem_range_self θ₀)
  exact hfit.trans (by linarith)

/-- The profiled objective has a finite lower bound whenever there is
positive residual energy. This makes the approximate-infimum definition
nonvacuous, even for an unbounded covariance parameter space. -/
theorem profiled_objective_bounded_below (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ)
    (y : ι → ℝ) (hn : 0 < (Fintype.card ι : ℝ))
    (hE : 0 < sqNorm (noiseProjection Z X *ᵥ y)) :
    BddBelow (Set.range (fun θ : {v : ℝ × Matrix κ κ ℝ // 0 < v.1 ∧ v.2.PosSemidef} ↦
      profiledObjective X (covariance Z θ.val.2 θ.val.1) y)) := by
  let a := sqNorm (noiseProjection Z X *ᵥ y)/(Fintype.card ι : ℝ)
  refine ⟨(Fintype.card ι : ℝ)*(Real.log a+1),?_⟩
  rintro _ ⟨θ,rfl⟩
  have hmin := RevisionChecks.noise_objective_minimum a θ.val.1
    (div_pos hE hn) θ.property.1
  have hscaled := mul_le_mul_of_nonneg_left hmin hn.le
  have hD := (LowRankDeterminant.logdet_rank_trace_bound (Z*θ.val.2*Z.transpose)
    (LMMOracle.contribution_posSemidef Z θ.val.2 θ.property.2) θ.val.1 θ.property.1).1
  have hJ := structured_quadratic_nonneg Z X (covariance Z θ.val.2 θ.val.1)
    (covariance_posDef Z θ.val.2 θ.val.1 θ.property.2 θ.property.1)
    (GLSProjections.estimator X (covariance Z θ.val.2 θ.val.1) *ᵥ y) y
  dsimp only
  rw [profiled_objective_decomposition Z X θ.val.2 θ.val.1 θ.property.2 θ.property.1]
  have ha : (Fintype.card ι : ℝ)*a=sqNorm (noiseProjection Z X *ᵥ y) := by
    dsimp [a]
    field_simp
  simp only [mul_add, ← mul_div_assoc, ha] at hscaled
  linarith

end ProjectedLikelihood
end ResidualProcesses
