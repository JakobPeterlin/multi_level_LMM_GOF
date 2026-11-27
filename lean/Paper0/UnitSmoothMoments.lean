import Paper0.CorrectedFiniteLimit
import Paper0.SmoothOracleModulus

/-! Second moments of the corrected secondary process, averaging over
the residual direction conditional on the fitting summaries and over an
independent multiplier for each unit. The weights can be derivatives. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset
open scoped ENNReal
namespace P0.UnitSmoothMoments
open ResidualProcesses ProjectedLikelihood TildeCalibration RandomLMMKernels PredictionMatrices
  GaussianSubspaces SphericalLeverage CorrectedPartition GaussianBlockMoments
variable {N k m : ℕ} {I : Fin m → Type*} [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
    (ids : (Σ u,I u) ≃ Fin N) (W : Matrix (Fin N) (Fin k) ℝ)
local notation "R" => noiseProjection W (noFixed N)
local notation "G" => standardNormalLaw (Fin N)
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]
local notation "Q" => Measure.pi (fun _ : Fin m ↦ μ)

noncomputable def multiplierMarks (z : Fin N → ℝ) (s : Fin m → ℝ) : Fin N → ℝ :=
  (Real.sqrt N)⁻¹ • (R *ᵥ fun i ↦ (matrix ids W *ᵥ marks W z) i * s (unit ids i))

noncomputable def coeff (w : Fin N → ℝ) (z : Fin N → ℝ) (u : Fin m) :=
  CorrectedFiniteLaw.score ids W (fun _ : Unit ↦ (Real.sqrt N)⁻¹ • w) z u ()

theorem path_value (w z : Fin N → ℝ) (s : Fin m → ℝ) :
    ScoreEnvelope.score (multiplierMarks ids W z s) w = ∑ u, coeff ids W w z u*s u := by
  unfold ScoreEnvelope.score multiplierMarks
  change w ⬝ᵥ ((Real.sqrt N)⁻¹ • (R *ᵥ _)) = _
  rw [dotProduct_smul,dotProduct_mulVec,← mulVec_transpose,show (R).transpose=R from GeneralProjection.residual_matrix_symmetric _]
  simp only [coeff,CorrectedFiniteLaw.score,CorrectedKernel.contribution,mulVec_smul,Pi.smul_apply,
    smul_eq_mul,sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]; unfold dotProduct; rw [mul_sum]
  apply sum_congr rfl; intro i _
  rw [sum_ite_eq,if_pos (mem_univ _)]; ring

theorem coordinate_inputs (mean : ∫ x,x ∂μ=0) (second : ∫ x,x^2 ∂μ=1) :
    (∀ u, MemLp (fun s : Fin m → ℝ ↦ s u) 2 Q) ∧ ∀ i j,
      (∫ s : Fin m → ℝ,s i*s j ∂Q)=if i=j then 1 else 0 := by
  have law (i : Fin m) := (measurePreserving_eval (fun _ : Fin m ↦ μ) i).hasLaw
  have sec i : (∫ s : Fin m → ℝ,s i^2 ∂Q)=1 :=
    ((law i).integral_comp (show AEStronglyMeasurable (fun z : ℝ ↦ z^2) μ by fun_prop)).trans second
  refine ⟨fun i ↦ (memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).mpr ?_,?_⟩
  · by_contra bad; simpa [integral_undef bad] using sec i
  · intro i j; by_cases eq : i=j
    · subst j; simpa [sq] using sec i
    · have ind : iIndepFun (fun u (s : Fin m → ℝ) ↦ s u) Q := iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
      rw [ite_eq_right eq,((ind.indepFun eq).integral_fun_mul_eq_mul_integral (measurable_pi_apply i).aestronglyMeasurable
        (measurable_pi_apply j).aestronglyMeasurable),(law i).integral_eq,(law j).integral_eq,mean,zero_mul]

variable (mean : ∫ x,x ∂μ=0) (second : ∫ x,x^2 ∂μ=1)
include mean second
theorem moment (hr : 0<noiseDimension W (noFixed N)) (w : Fin N → ℝ) :
    let S := fun p : (Fin N → ℝ) × (Fin m → ℝ) ↦ ScoreEnvelope.score (multiplierMarks ids W p.1 p.2) w
    MemLp S 2 ((G).prod Q) ∧ (∫ p,S p^2 ∂(G).prod Q) =
      (R *ᵥ ((Real.sqrt N)⁻¹ • w)) ⬝ᵥ (R *ᵥ ((Real.sqrt N)⁻¹ • w)) := by
  let c := coeff ids W w
  have inp := coordinate_inputs (m:=m) μ mean second
  have L (u : Fin m) : MemLp (fun z ↦ c z u) 2 G :=
    direction_moment W (fun y ↦ CorrectedKernel.contribution (unit ids)
      (R *ᵥ ((Real.sqrt N)⁻¹ • w)) (matrix ids W *ᵥ y) u)
      (by unfold CorrectedKernel.contribution mulVec dotProduct; fun_prop)
  have prod (u : Fin m) : MemLp (fun p : (Fin N → ℝ) × (Fin m → ℝ) ↦ c p.1 u*p.2 u) 2 ((G).prod Q) := by
    apply (memLp_two_iff_integrable_sq (((L u).aestronglyMeasurable.comp_fst.mul
      (inp.1 u).aestronglyMeasurable.comp_snd))).mpr
    simpa only [Pi.mul_apply,mul_pow] using (L u).integrable_sq.mul_prod (inp.1 u).integrable_sq
  let f (p : (Fin N → ℝ) × (Fin m → ℝ)) := ∑ u,c p.1 u*p.2 u
  have lp : MemLp f 2 ((G).prod Q) := memLp_finsetSum _ (fun u _ ↦ prod u)
  have e (z : Fin N → ℝ) : (∫ s, (f (z,s))^2 ∂Q)=∑ u,(c z u)^2 :=
    ReferenceMoments.isotropic_contrast id inp.1 inp.2 (c z)
  dsimp only
  simp_rw [path_value]
  refine ⟨lp,?_⟩
  change (∫ p, (f p)^2 ∂(G).prod Q)=_
  rw [integral_prod _ lp.integrable_sq]; simp_rw [e]
  simpa only [c,coeff,sq,CorrectedFiniteLaw.gram] using CorrectedFiniteLaw.mean ids W hr (fun _ : Unit ↦ (Real.sqrt N)⁻¹ • w) () ()

theorem box (hr : 0<noiseDimension W (noFixed N)) (w : Fin N → ℝ) {B : ℝ} (hb : 0≤B) (bound : ∀ i, |w i|≤B) :
    (∫ p, |ScoreEnvelope.score (multiplierMarks ids W p.1 p.2) w| ∂(G).prod Q)≤B := by
  have h := moment ids W μ mean second hr w
  apply ScoreEnvelope.abs_mean_of_energy h.1 hb
  rw [h.2]
  have e : ∀ a : Fin N → ℝ, a ⬝ᵥ a = ∑ i,(a i)^2 := fun a ↦ by simp only [dotProduct,sq]
  rw [e]
  apply (RandomInterceptVerification.residual_sum_sq_le _ _).trans
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum,inv_pow,Real.sq_sqrt (Nat.cast_nonneg N)]
  have ws : (∑ i, (w i)^2)≤(N:ℝ)*B^2 := by
    simpa using sum_le_sum (s:=univ) (fun i _ ↦ (show (w i)^2≤B^2 from (sq_le_sq).mpr (by simpa [abs_of_nonneg hb] using bound i)))
  apply (mul_le_mul_of_nonneg_left ws (by positivity : (0:ℝ)≤(N:ℝ)⁻¹)).trans
  by_cases hN : N=0
  · simp [hN,sq_nonneg]
  · simp [←mul_assoc,hN]

end P0.UnitSmoothMoments
