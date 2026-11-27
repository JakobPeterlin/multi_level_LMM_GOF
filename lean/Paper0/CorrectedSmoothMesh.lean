import Paper0.SmoothMeshBound
import Paper0.PrimaryOrderingLimit

/-! Finite-mesh comparison of the smooth corrected secondary process and
Gaussian draws conditional on the fitting summaries. No covariance limit
and no moment of the unit multipliers above their variance are required. -/
open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ENNReal
namespace P0.CorrectedSmoothMesh
open ResidualProcesses GeneralProjection GaussianSubspaces ProjectedLikelihood RandomLMMKernels
  TildeCalibration PredictionMatrices ProjectedMoments BoundedProcesses ContinuousPaths FiniteGaussianLaws RadialGeneral
  CorrectedPartition CorrectedFiniteLaw CorrectedFiniteLimit UnitSmoothMoments SmoothMeshBound SmoothFamily
variable {N k m : ℕ} {I : Fin m → Type} [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
    {J F : Type*} [MetricSpace J] [DecidableEq J] [Fintype J] [Nonempty J] [Fintype F] [DecidableEq F]
    [MeasurableSpace (BoundedPath (J × Time))] [BorelSpace (BoundedPath (J × Time))]
    (ids : (Σ u,I u) ≃ Fin N) (W : Matrix (Fin N) (Fin k) ℝ)
local notation "G" => standardNormalLaw (Fin N)
local notation "R" => noiseProjection W (noFixed N)
variable (μ : Measure ℝ) [IsProbabilityMeasure μ] (h₁ : ∫ x,x ∂μ=0) (h₂ : ∫ x,x^2 ∂μ=1)
local notation "Q" => Measure.pi (fun _ : Fin m ↦ μ)
noncomputable def atGrid (v : J → Fin N → ℝ) (l : J → ℝ) (grid : F → Time) (t : J × F) := weights v l (t.1,grid t.2)

noncomputable def distance (v : J → Fin N → ℝ) (l : J → ℝ) (z : Fin N → ℝ) :=
  blDistance ((Q).map (fun s ↦ path v l (multiplierMarks ids W z s)))
    ((G).map (fun g ↦ path v l (ProjectedScore.marks W g)))

theorem finite_laws (v : J → Fin N → ℝ) (l : J → ℝ) (grid : F → Time) (z : Fin N → ℝ) :
    let w := normalize (atGrid v l grid)
    (Q).map (fun s ↦ evaluate (path v l (multiplierMarks ids W z s)) grid) =
      ProfileMultiplier.multiplierLaw μ (CorrectedFiniteLaw.score ids W w z) ∧
    (G).map (fun g ↦ evaluate (path v l (ProjectedScore.marks W g)) grid) =
      centeredLaw (CorrectedFiniteLaw.gram W w) := by
  classical
  let w := atGrid v l grid
  constructor
  · apply congrArg (Measure.map · Q)
    funext s t
    exact path_value ids W (w t) z s
  · let A : Matrix (J × F) (Fin N) ℝ := fun t ↦ R *ᵥ (normalize w t)
    have point (g : Fin N → ℝ) (t : J × F) : evaluate (path v l (ProjectedScore.marks W g)) grid t=(A *ᵥ g) t := by
      change ScoreEnvelope.score (ProjectedScore.marks W g) (w t)=_
      rw [ProjectedScore.swap]
      change _=(R *ᵥ ((Real.sqrt N)⁻¹ • w t)) ⬝ᵥ g
      rw [mulVec_smul,smul_dotProduct,PrimaryOrderingLimit.append_empty]; rfl
    change (G).map _=centeredLaw (A*A.transpose)
    rw [show (fun g ↦ evaluate (path v l (ProjectedScore.marks W g)) grid) = (fun g ↦ A *ᵥ g) from funext (fun g ↦ funext (point g))]
    exact linear_gaussian_law A

theorem gaussian_expected (v : J → Fin N → ℝ) (l : J → ℝ) {L : ℝ} (hl : ∀ j, |l j|≤L) :
    Integrable (fun g ↦ slopeSum v l (ProjectedScore.marks W g)) G ∧
    (∫ g,slopeSum v l (ProjectedScore.marks W g) ∂G)≤(Fintype.card J:ℝ)*(30*L+2*(360*L*L)) := by
  have lp (i : Fin N) : MemLp (fun g : Fin N → ℝ ↦ g i) 2 G :=
    (standard_normal_coordinate_law i).hasGaussianLaw.memLp_two
  exact expected G _ v l (SmoothReplacement.integrable_mark W id lp)
    (ProjectedScore.box W id lp SphericalLeverage.normal_iso) hl

include h₁ h₂ in
theorem corrected_expected (hr : 0<noiseDimension W (noFixed N)) (v : J → Fin N → ℝ) (l : J → ℝ)
    {L : ℝ} (hl : ∀ j, |l j|≤L) :
    let f := fun p : (Fin N → ℝ) × (Fin m → ℝ) ↦ slopeSum v l (multiplierMarks ids W p.1 p.2)
    Integrable f ((G).prod Q) ∧ (∫ p,f p ∂(G).prod Q)≤(Fintype.card J:ℝ)*(30*L+2*(360*L*L)) := by
  let r := fun p : (Fin N → ℝ) × (Fin m → ℝ) ↦ multiplierMarks ids W p.1 p.2
  have int (i : Fin N) : Integrable (fun p ↦ r p i) ((G).prod Q) := by
    have h := (moment ids W μ h₁ h₂ hr (Pi.single i 1)).1.integrable (by norm_num : (1:ℝ≥0∞)≤2)
    simpa only [ScoreEnvelope.score,Pi.single_apply,ite_mul,one_mul,zero_mul,sum_ite_eq',sum_ite_eq,mem_univ,ite_true] using h
  exact expected _ r v l int (fun w b hb hw ↦ box ids W μ h₁ h₂ hr w hb hw) hl

include h₁ h₂ in
/-- A small probability of a finite-dimensional discrepancy and bounded
scales control the probability of a discrepancy on the full paths. -/
theorem tail (hr : 0<noiseDimension W (noFixed N)) (v : J → Fin N → ℝ) (l : J → ℝ) {L : ℝ} (hl : ∀ j, |l j|≤L)
    (grid : F → Time) (idx : Time → F) {δ : ℝ} (hd : 0≤δ) (near : ∀ t, |t.val-(grid (idx t)).val|≤δ)
    {ε : ℝ} (he : 0<ε) (small : δ*((Fintype.card J:ℝ)*(30*L+2*(360*L*L)))≤ε/4) :
    let w := normalize (atGrid v l grid)
    (G).real {z | ε≤distance ids W μ v l z} ≤
      (G).real {z | ε/2≤blDistance (ProfileMultiplier.multiplierLaw μ (CorrectedFiniteLaw.score ids W w z))
        (centeredLaw (CorrectedFiniteLaw.gram W w))} + δ*((Fintype.card J:ℝ)*(30*L+2*(360*L*L)))/(ε/4) := by
  let H (z : Fin N → ℝ) := ∫ s,slopeSum v l (multiplierMarks ids W z s) ∂Q
  let C := (Fintype.card J:ℝ)*(30*L+2*(360*L*L))
  let gridGap z := blDistance (ProfileMultiplier.multiplierLaw μ (CorrectedFiniteLaw.score ids W (normalize (atGrid v l grid)) z))
    (centeredLaw (CorrectedFiniteLaw.gram W (normalize (atGrid v l grid))))
  obtain ⟨hi,hm⟩ := corrected_expected ids W μ h₁ h₂ hr v l hl
  obtain ⟨hg,gm⟩ := gaussian_expected W v l hl
  have mark := mul_meas_ge_le_integral_of_nonneg (μ:=G) (f:=fun z ↦ δ*H z)
    (ae_of_all _ (fun z ↦ mul_nonneg hd (integral_nonneg (fun s ↦ bound_pos v l _))))
    (hi.integral_prod_left.const_mul δ) (ε/4)
  have upper : (G).real {z | ε/4≤δ*H z} ≤ δ*C/(ε/4) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    rw [integral_const_mul] at mark
    apply mark.trans; apply mul_le_mul_of_nonneg_left _ hd
    dsimp [H]; rwa [← integral_prod _ hi]
  have sub : ∀ᵐ z ∂G, z∈{z | ε≤distance ids W μ v l z} →
      z∈{z | ε/2≤gridGap z} ∪ {z | ε/4≤δ*H z} := by
    filter_upwards [hi.prod_right_ae] with z hz big
    by_contra h
    simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_le] at h
    have b := triangle Q G (multiplierMarks ids W z) (ProjectedScore.marks W)
      (by unfold multiplierMarks mulVec dotProduct; fun_prop) (by unfold ProjectedScore.marks mulVec dotProduct; fun_prop)
      v l grid idx hd near hz hg
    dsimp only at b
    rw [(finite_laws ids W μ v l grid z).1,(finite_laws ids W μ v l grid z).2] at b
    change distance ids W μ v l z ≤ gridGap z+δ*(H z+_) at b
    have p := mul_le_mul_of_nonneg_left gm hd
    change ε≤distance ids W μ v l z at big; linarith
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)).trans
    ((measureReal_union_le _ _).trans (add_le_add_right upper _))
end P0.CorrectedSmoothMesh
