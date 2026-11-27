import ResidualProcesses.ProjectedLikelihood
import ResidualProcesses.Probability

/-! Primitive quadratic moments for the combined-design likelihood proof.
The random effects require only centred second moments; Gaussian assumptions
are used separately for residual-energy concentration. -/

open Matrix Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal

namespace ResidualProcesses
namespace ProjectedMoments

open PredictionMatrices ProjectedLikelihood GaussianMatrixTransforms

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem quadratic_integrable (e : Ω → ι → ℝ)
    (he : ∀ i, MemLp (fun ω ↦ e ω i) 2 P) (B : Matrix ι ι ℝ) :
    Integrable (fun ω ↦ e ω ⬝ᵥ (B *ᵥ e ω)) P := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply integrable_finsetSum
  intro i hi
  apply integrable_finsetSum
  intro j hj
  convert ((he i).integrable_mul (he j)).const_mul (B i j) using 1
  funext ω
  simp only [Pi.mul_apply]
  ring

theorem quadratic_expectation (e : Ω → ι → ℝ)
    (he : ∀ i, MemLp (fun ω ↦ e ω i) 2 P)
    (hm : ∀ i, (∫ ω, e ω i ∂P)=0) (B : Matrix ι ι ℝ) :
    (∫ ω, e ω ⬝ᵥ (B *ᵥ e ω) ∂P)=(B*covarianceMatrix e P).trace := by
  have hc (i j : ι) : (∫ ω, e ω i * e ω j ∂P)=covarianceMatrix e P j i := by
    simp only [covarianceMatrix, ProbabilityTheory.covariance, hm, sub_zero]
    apply integral_congr_ae
    exact Eventually.of_forall (fun ω ↦ mul_comm _ _)
  have hi (i j : ι) : Integrable (fun ω ↦ B i j*(e ω i*e ω j)) P :=
    ((he i).integrable_mul (he j)).const_mul (B i j)
  have heq (ω : Ω) : e ω ⬝ᵥ (B *ᵥ e ω)=∑ i, ∑ j, B i j*(e ω i*e ω j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    congr 1
    funext i
    apply sum_congr rfl
    intro j hj
    ring
  simp only [heq]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hi i j))]
  simp only [integral_finsetSum _ (fun j _ ↦ hi _ j), integral_const_mul, hc,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

theorem projected_coordinate_memLp (e : Ω → ι → ℝ)
    (he : ∀ i, MemLp (fun ω ↦ e ω i) 2 P) (S : Matrix ι ι ℝ) (i : ι) :
    MemLp (fun ω ↦ (S *ᵥ e ω) i) 2 P := by
  simp only [Matrix.mulVec, dotProduct]
  convert memLp_finsetSum' Finset.univ (fun j _ ↦ (he j).const_mul (S i j)) using 1
  ext ω
  simp

theorem projected_covariance (e : Ω → ι → ℝ)
    (he : ∀ i, MemLp (fun ω ↦ e ω i) 2 P) (S : Matrix ι ι ℝ) :
    covarianceMatrix (fun ω ↦ S *ᵥ e ω) P=S*covarianceMatrix e P*S.transpose := by
  ext i j
  exact matrix_cross_covariance e he S S i j

/-- Exact rank expectation of the true candidate quadratic, including
singular random-effect covariance matrices. Gaussian effects are unnecessary. -/
theorem candidate_quadratic_moment [DecidableEq ι] (e : Ω → ι → ℝ)
    (he : ∀ i, MemLp (fun ω ↦ e ω i) 2 P)
    (hm : ∀ i, (∫ ω, e ω i ∂P)=0) (C S : Matrix ι ι ℝ)
    (hC : C.PosDef) (hcov : covarianceMatrix e P=C)
    (hS : S.transpose=S) (hi : S*S=S) (hcomm : C*S=S*C) :
    (∫ ω, (S *ᵥ e ω) ⬝ᵥ (C⁻¹ *ᵥ (S *ᵥ e ω)) ∂P)=(S.rank : ℝ) := by
  rw [quadratic_expectation _ (projected_coordinate_memLp e he S)
    (matrix_centered e (fun i ↦ (he i).integrable (by norm_num)) hm S),
    projected_covariance e he S, hcov, hS]
  have hprod : C⁻¹*(S*C*S)=S := by
    rw [← hcomm, Matrix.mul_assoc C S S, hi, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hC.det_pos.ne'), Matrix.one_mul]
  rw [hprod, projection_trace_rank S hi]

theorem gaussian_square_memLp (X : Ω → ℝ) (hX : HasGaussianLaw X P) :
    MemLp (fun ω ↦ (X ω)^2) 2 P := by
  have hfour : MemLp X 4 P := hX.memLp (by norm_num)
  have hdiv : (4 : ENNReal)/2=2 := by
    symm
    apply (ENNReal.eq_div_iff (by norm_num : (2 : ENNReal) ≠ 0)
      (by norm_num : (2 : ENNReal) ≠ ∞)).2
    norm_num
  simpa [hdiv, Real.norm_eq_abs, Real.rpow_natCast, sq_abs] using hfour.norm_rpow_div 2

theorem normal_square_mean (X : Ω → ℝ) (hX : HasLaw X (gaussianReal 0 1) P) :
    (∫ ω, (X ω)^2 ∂P)=1 := by
  have hm : (∫ ω, X ω ∂P)=0 := by rw [hX.integral_eq]; simp
  have hv : Var[X;P]=1 := by rw [hX.variance_eq, variance_id_gaussianReal]; norm_num
  rw [variance_eq_sub hX.hasGaussianLaw.memLp_two, hm] at hv
  simpa using hv

noncomputable def normalSquareVariance : ℝ := Var[fun z : ℝ ↦ z^2;gaussianReal 0 1]

/-- The energy variance is derived from independent Gaussian coordinates.
The finite fourth moment is supplied by the Gaussian law itself. -/
theorem normal_energy_variance (ε : ι → Ω → ℝ)
    (hi : iIndepFun ε P) (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 1) P) :
    Var[fun ω ↦ ∑ i, (ε i ω)^2;P]=(Fintype.card ι : ℝ)*normalSquareVariance := by
  have hsq i := gaussian_square_memLp (ε i) (hε i).hasGaussianLaw
  have hiSq : Pairwise (fun i j ↦ IndepFun (fun ω ↦ (ε i ω)^2)
      (fun ω ↦ (ε j ω)^2) P) := by
    intro i j hij
    exact (hi.indepFun hij).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hv i : Var[fun ω ↦ (ε i ω)^2;P]=normalSquareVariance :=
    (((hε i).identDistrib HasLaw.id).comp (measurable_id.pow_const 2)).variance_eq
  have hh := IndepFun.variance_sum (s := Finset.univ) (fun i _ ↦ hsq i)
    (fun i _ j _ hij ↦ hiSq hij)
  simp only [hv, sum_const, card_univ, nsmul_eq_mul] at hh
  convert hh using 1
  congr 1
  ext ω
  simp

theorem normal_energy_mean (ε : ι → Ω → ℝ)
    (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 1) P) :
    (∫ ω, ∑ i, (ε i ω)^2 ∂P)=(Fintype.card ι : ℝ) := by
  rw [integral_finsetSum _ (fun i _ ↦ (hε i).hasGaussianLaw.memLp_two.integrable_sq)]
  simp only [normal_square_mean _ (hε _), sum_const, card_univ, nsmul_eq_mul, mul_one]

theorem normal_energy_memLp (ε : ι → Ω → ℝ)
    (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 1) P) :
    MemLp (fun ω ↦ ∑ i, (ε i ω)^2) 2 P := by
  convert memLp_finsetSum' Finset.univ (fun i _ ↦ gaussian_square_memLp _ (hε i).hasGaussianLaw) using 1
  ext ω
  simp

theorem normal_energy_centered_square (ε : ι → Ω → ℝ)
    (hi : iIndepFun ε P) (hε : ∀ i, HasLaw (ε i) (gaussianReal 0 1) P) :
    (∫ ω, ((∑ i, (ε i ω)^2)-(Fintype.card ι : ℝ))^2 ∂P)=
      (Fintype.card ι : ℝ)*normalSquareVariance := by
  have h := normal_energy_variance ε hi hε
  rw [variance_eq_integral (normal_energy_memLp ε hε).aemeasurable,
    normal_energy_mean ε hε] at h
  exact h

theorem normal_energy_normalized_square (n : ℕ) (hn : n ≠ 0) :
    (∫ z, (sqNorm z/(n : ℝ)-1)^2 ∂(RandomLMMKernels.standardNormalLaw (Fin n)))=
      normalSquareVariance/(n : ℝ) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h := normal_energy_centered_square (fun i (z : Fin n → ℝ) ↦ z i)
    (RandomLMMKernels.standard_normal_independent (Fin n))
    RandomLMMKernels.standard_normal_coordinate_law
  simp only [Fintype.card_fin] at h
  have heq (z : Fin n → ℝ) : (sqNorm z/(n : ℝ)-1)^2=
      (sqNorm z-(n : ℝ))^2/(n : ℝ)^2 := by field_simp
  simp_rw [heq]
  rw [integral_div]
  change (∫ z, (∑ i, (z i)^2-(n : ℝ))^2 ∂(RandomLMMKernels.standardNormalLaw (Fin n)))/(n : ℝ)^2=_
  rw [h]
  field_simp

/-- Energy concentration from the actual Gaussian sampling law in growing
dimension, with the finite fourth moment and independence proved above. -/
theorem normal_energy_converges (Q : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (Q n)]
    (d : ℕ → ℕ) (hd : ∀ n, d n ≠ 0) (hd_tendsto : Tendsto d atTop atTop)
    (ε : (n : ℕ) → Ω → Fin (d n) → ℝ)
    (hlaw : ∀ n, IdentDistrib (ε n) id (Q n) (RandomLMMKernels.standardNormalLaw (Fin (d n)))) :
    LikelihoodPrediction.Converges Q (fun n ω ↦ sqNorm (ε n ω)/(d n : ℝ)) 1 := by
  let Y := fun n ω ↦ sqNorm (ε n ω)/(d n : ℝ)-1
  have hdist n : IdentDistrib (Y n) (fun z ↦ sqNorm z/(d n : ℝ)-1)
      (Q n) (RandomLMMKernels.standardNormalLaw (Fin (d n))) :=
    (hlaw n).comp (show Measurable (fun z : Fin (d n) → ℝ ↦ sqNorm z/(d n : ℝ)-1) from by
      unfold sqNorm; fun_prop)
  have hLp n : MemLp (Y n) 2 (Q n) := by
    apply (hdist n).memLp_iff.mpr
    have h := normal_energy_memLp (fun i (z : Fin (d n) → ℝ) ↦ z i)
      RandomLMMKernels.standard_normal_coordinate_law
    convert (h.mul_const ((d n : ℝ)⁻¹)).sub (memLp_const 1) using 1
    ext z
    simp [sqNorm, div_eq_mul_inv]
  have hm n : (∫ ω, (Y n ω)^2 ∂Q n)=normalSquareVariance/(d n : ℝ) := by
    have hh := ((hdist n).comp (measurable_id.pow_const 2)).integral_eq
    have he : (∫ ω, (Y n ω)^2 ∂Q n)=
        ∫ z, (sqNorm z/(d n : ℝ)-1)^2 ∂(RandomLMMKernels.standardNormalLaw (Fin (d n))) := by
      simpa only [Function.comp_def, id_eq] using hh
    exact he.trans (normal_energy_normalized_square (d n) (hd n))
  have hlim : Tendsto (fun n ↦ normalSquareVariance/(d n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hd_tendsto)
  have hsq : StochasticBounds.Small Q (fun n ω ↦ (Y n ω)^2) := by
    apply LikelihoodPrediction.small_of_integral_abs Q _ (fun n ↦ (hLp n).integrable_sq)
    simpa only [abs_pow, sq_abs, hm] using hlim
  exact LikelihoodPrediction.small_of_square_bound Q Y _ hsq
    (fun _ ↦ Eventually.of_forall (fun _ ↦ le_rfl))

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
theorem complementary_projection_energy [DecidableEq ι]
    (S : Matrix ι ι ℝ) (hS : S.transpose=S) (hi : S*S=S) (v : ι → ℝ) :
    sqNorm ((1-S) *ᵥ v)=sqNorm v-sqNorm (S *ᵥ v) := by
  have he : (S *ᵥ v) ⬝ᵥ (S *ᵥ v)=v ⬝ᵥ (S *ᵥ v) := by
    rw [← dotProduct_transpose_mulVec, hS, Matrix.mulVec_mulVec, hi, dotProduct_comm]
  simp only [sqNorm_eq_dot, Matrix.sub_mulVec, Matrix.one_mulVec,
    sub_dotProduct, dotProduct_sub, he, dotProduct_comm (S *ᵥ v) v]
  ring

theorem residual_energy_converges (Q : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (Q n)]
    (d : ℕ → ℕ) (hd : ∀ n, d n ≠ 0) (hd_tendsto : Tendsto d atTop atTop)
    (S : (n : ℕ) → Matrix (Fin (d n)) (Fin (d n)) ℝ)
    (hS : ∀ n, (S n).transpose=S n) (hi : ∀ n, S n*S n=S n)
    (ε : (n : ℕ) → Ω → Fin (d n) → ℝ)
    (hlaw : ∀ n, IdentDistrib (ε n) id (Q n) (RandomLMMKernels.standardNormalLaw (Fin (d n))))
    (hrank : Tendsto (fun n ↦ ((S n).rank : ℝ)/(d n : ℝ)) atTop (𝓝 0)) :
    LikelihoodPrediction.Converges Q
      (fun n ω ↦ sqNorm ((1-S n) *ᵥ ε n ω)/(d n : ℝ)) 1 := by
  have ht := normal_energy_converges Q d hd hd_tendsto ε hlaw
  have hp := gaussian_projection_small Q d S ε (fun n ↦ (d n : ℝ))
    (fun n ↦ by exact_mod_cast Nat.pos_of_ne_zero (hd n)) hS hi hlaw hrank
  have hh := StochasticBounds.small_add Q _ _ ht
    (StochasticBounds.small_const_mul Q _ hp (-1))
  unfold LikelihoodPrediction.Converges
  convert hh using 1
  funext n ω
  dsimp only
  rw [complementary_projection_energy (S n) (hS n) (hi n)]
  ring

theorem normal_vector_covariance [DecidableEq ι] (ε : Ω → ι → ℝ)
    (hlaw : IdentDistrib ε id P (RandomLMMKernels.standardNormalLaw ι)) :
    covarianceMatrix ε P=1 := by
  have hl : HasLaw ε (RandomLMMKernels.standardNormalLaw ι) P := hlaw.symm.hasLaw HasLaw.id
  ext i j
  rw [covarianceMatrix, hl.covariance_fun_comp (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable]
  have h := GaussianMatrixLaws.matrix_covariance (1 : Matrix ι ι ℝ)
    (fun k (z : ι → ℝ) ↦ z k) (RandomLMMKernels.standard_normal_independent ι)
    RandomLMMKernels.standard_normal_coordinate_law i j
  simpa only [Matrix.one_mulVec, Matrix.transpose_one, Matrix.mul_one] using h

theorem normal_vector_coordinate_law (ε : Ω → ι → ℝ)
    (hlaw : IdentDistrib ε id P (RandomLMMKernels.standardNormalLaw ι)) (i : ι) :
    HasLaw (fun ω ↦ ε ω i) (gaussianReal 0 1) P := by
  exact ((hlaw.comp (measurable_pi_apply i)).symm).hasLaw
    (RandomLMMKernels.standard_normal_coordinate_law i)

/-- Actual error covariance from independent random effects and observation
errors; no joint-Gaussian assumption is imposed on the random effects. -/
theorem independent_error_covariance [DecidableEq ι] (u ε : Ω → ι → ℝ)
    (hu : ∀ i, MemLp (fun ω ↦ u ω i) 2 P)
    (hε : ∀ i, MemLp (fun ω ↦ ε ω i) 2 P)
    (hind : IndepFun u ε P) (σ : ℝ) :
    covarianceMatrix (fun ω ↦ u ω+σ • ε ω) P=
      covarianceMatrix u P+σ^2 • covarianceMatrix ε P := by
  have hcross i j : cov[fun ω ↦ u ω i,fun ω ↦ ε ω j;P]=0 :=
    (hind.comp (measurable_pi_apply i) (measurable_pi_apply j)).covariance_eq_zero (hu i) (hε j)
  ext i j
  change cov[(fun ω ↦ u ω i)+(fun ω ↦ σ*ε ω i),
    (fun ω ↦ u ω j)+(fun ω ↦ σ*ε ω j);P]=_
  rw [covariance_add_left (hu i) ((hε i).const_mul σ) ((hu j).add ((hε j).const_mul σ)),
    covariance_add_right (hu i) (hu j) ((hε j).const_mul σ),
    covariance_add_right ((hε i).const_mul σ) (hu j) ((hε j).const_mul σ)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, hcross, mul_zero,
    add_zero, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, covarianceMatrix]
  rw [covariance_comm (fun ω ↦ ε ω i), hcross]
  ring

theorem independent_error_mean (u ε : Ω → ι → ℝ)
    (hu : ∀ i, MemLp (fun ω ↦ u ω i) 2 P)
    (hm : ∀ i, (∫ ω, u ω i ∂P)=0)
    (hlaw : IdentDistrib ε id P (RandomLMMKernels.standardNormalLaw ι)) (σ : ℝ) (i : ι) :
    (∫ ω, (u ω+σ • ε ω) i ∂P)=0 := by
  have hε := normal_vector_coordinate_law ε hlaw i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_add ((hu i).integrable (by norm_num)) (hε.hasGaussianLaw.integrable.const_mul σ),
    integral_const_mul, hm, hε.integral_eq]
  simp

theorem lmm_candidate_moment {κ p : Type*} [Fintype κ] [Fintype p]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq p]
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (G : Matrix κ κ ℝ)
    (σ : ℝ) (hσ : 0 < σ) (hG : G.PosSemidef) (β : p → ℝ)
    (u ε : Ω → ι → ℝ) (hu : ∀ i, MemLp (fun ω ↦ u ω i) 2 P)
    (hm : ∀ i, (∫ ω, u ω i ∂P)=0)
    (hcov : covarianceMatrix u P=Z*G*Z.transpose)
    (hind : IndepFun u ε P)
    (hlaw : IdentDistrib ε id P (RandomLMMKernels.standardNormalLaw ι)) :
    (∫ ω, structuredQuadratic Z X (covariance Z G (σ^2)) β
      (X *ᵥ β+u ω+σ • ε ω) ∂P)=((meanProjection Z X).rank : ℝ) := by
  have hε i := (normal_vector_coordinate_law ε hlaw i).hasGaussianLaw.memLp_two
  have he i : MemLp (fun ω ↦ (u ω+σ • ε ω) i) 2 P := (hu i).add ((hε i).const_mul σ)
  have hc : covarianceMatrix (fun ω ↦ u ω+σ • ε ω) P=covariance Z G (σ^2) := by
    rw [independent_error_covariance u ε hu hε hind σ, hcov, normal_vector_covariance ε hlaw]
    exact add_comm _ _
  have h := candidate_quadratic_moment (fun ω ↦ u ω+σ • ε ω) he
    (independent_error_mean u ε hu hm hlaw σ) (covariance Z G (σ^2)) (meanProjection Z X)
    (covariance_posDef Z G (σ^2) hG (sq_pos_of_pos hσ)) hc
    (mean_projection_symmetric Z X) (mean_projection_idempotent Z X)
    (mean_covariance_commutes Z X G (σ^2) hG (sq_pos_of_pos hσ))
  convert h using 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  unfold structuredQuadratic
  dsimp only
  have heq : X *ᵥ β+u ω+σ • ε ω-X *ᵥ β=u ω+σ • ε ω := by abel
  rw [heq]

theorem gaussian_projection_energy_positive {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℝ) (hR : R ≠ 0) :
    ∀ᵐ z ∂(RandomLMMKernels.standardNormalLaw (Fin n)), 0 < sqNorm (R *ᵥ z) := by
  classical
  have hex : ∃ i j, R i j ≠ 0 := by
    by_contra h
    push_neg at h
    apply hR
    ext i j
    exact h i j
  obtain ⟨i,j,hij⟩ := hex
  let X := fun z : Fin n → ℝ ↦ (R *ᵥ z) i
  have hG : HasGaussianLaw X (RandomLMMKernels.standardNormalLaw (Fin n)) :=
    SecondarySufficient.coordinate_gaussian R i
  have hm : (∫ z, X z ∂(RandomLMMKernels.standardNormalLaw (Fin n)))=0 :=
    GaussianMatrixLaws.matrix_mean R (fun k (z : Fin n → ℝ) ↦ z k)
      RandomLMMKernels.standard_normal_coordinate_law i
  have hv : 0 < Var[X;RandomLMMKernels.standardNormalLaw (Fin n)] := by
    rw [variance_eq_sub hG.memLp_two, hm]
    change 0 < (∫ z, ((R *ᵥ z) i)^2 ∂(RandomLMMKernels.standardNormalLaw (Fin n)))-0^2
    rw [SecondarySufficient.coordinate_second_moment]
    simp only [sq, zero_mul, sub_zero, Matrix.mul_apply, Matrix.transpose_apply]
    have hle := Finset.single_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin n))) ↦
      mul_self_nonneg (R i k)) (Finset.mem_univ j)
    exact (mul_self_pos.mpr hij).trans_le hle
  have hzero : (RandomLMMKernels.standardNormalLaw (Fin n)) {z | X z=0}=0 := by
    have hmap := hG.map_eq_gaussianReal
    have hv' : (Var[X;RandomLMMKernels.standardNormalLaw (Fin n)]).toNNReal ≠ 0 :=
      ne_of_gt (Real.toNNReal_pos.mpr hv)
    have hl : HasLaw X (gaussianReal _ (Var[X;RandomLMMKernels.standardNormalLaw (Fin n)]).toNNReal)
        (RandomLMMKernels.standardNormalLaw (Fin n)) := ⟨hG.aemeasurable,hmap⟩
    have he := hl.measure_eq (p := fun x : ℝ ↦ x=0) (measurableSet_singleton 0)
    exact he.trans (gaussianReal_absolutelyContinuous _ hv' Real.volume_singleton)
  have hae : ∀ᵐ z ∂(RandomLMMKernels.standardNormalLaw (Fin n)), X z ≠ 0 := by
    simpa only [ae_iff, not_not] using hzero
  filter_upwards [hae] with z hz
  exact (sq_pos_of_ne_zero hz).trans_le
    (Finset.single_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin n))) ↦ sq_nonneg ((R *ᵥ z) k))
      (Finset.mem_univ i))

theorem structured_quadratic_integrable {κ p : Type*} [Fintype κ] [Fintype p]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq p]
    (Z : Matrix ι κ ℝ) (X : Matrix ι p ℝ) (C : Matrix ι ι ℝ)
    (β : p → ℝ) (y : Ω → ι → ℝ) (hy : ∀ i, MemLp (fun ω ↦ y ω i) 2 P) :
    Integrable (fun ω ↦ structuredQuadratic Z X C β (y ω)) P := by
  apply quadratic_integrable
  apply projected_coordinate_memLp
  intro i
  exact (hy i).sub (memLp_const ((X *ᵥ β) i))

end ProjectedMoments
end ResidualProcesses
