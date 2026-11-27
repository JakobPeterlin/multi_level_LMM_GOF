import Paper0.CorrectedFiniteLimit
import Paper0.CorrectedSmoothLimit

/-! **Proposition `prop:gauss-unit` (theory.tex) for the corrected unit multipliers of the data.**

`P0.CorrectedFiniteLimit.converges` and `P0.CorrectedSmoothLimit.converges` are stated under the
product law `P ⊗ N(0, I)` of a summary variable `x` and an independent Gaussian vector `z` whose
direction gives the marks.  Here the summary variable is the actual fitting summary
`Q = (Πy, ‖R y‖²)` of the model `y = W b + σ ε` and the marks are the actual primary marks
`R y/σ̃ = √r U_0` (`primary_marks_eq`).  The bridge is `transfer`: by
`P0.TildeRepresentation.primary_direction_law` and `direction_law`, the event that the distance
exceeds `ε` has the same probability under the model as under the product law, because the
distance depends on the marks only through their direction (`direction_idem`). -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset
open scoped Matrix.Norms.L2Operator ENNReal
namespace P0.AssembledLawUnit
open ResidualProcesses RandomLMMKernels ProjectedLikelihood LikelihoodSummaries GaussianSubspaces
  PredictionMatrices GeneralProjection TildeCalibration TildeRepresentation CorrectedPartition
  FiniteGaussianLaws RadialGeneral ProfileMultiplier BoundedProcesses SmoothFamily
  CorrectedSmoothMesh

set_option linter.unusedSectionVars false

variable {N k : ℕ}

/-- The direction of a direction is itself. -/
theorem direction_idem (W : Matrix (Fin N) (Fin k) ℝ) (z : Fin N → ℝ) :
    direction W (direction W z) = direction W z := by
  have hR : noiseProjection W (noFixed N) *ᵥ direction W z = direction W z := by
    rw [direction, Matrix.mulVec_smul, Matrix.mulVec_mulVec, noiseProjection,
      residual_matrix_idempotent]
  by_cases h : sqNorm (noiseProjection W (noFixed N) *ᵥ z) = 0
  · have h0 : noiseProjection W (noFixed N) *ᵥ z = 0 := (sqNorm_eq_zero_iff _).mp h
    have hd : direction W z = 0 := by rw [direction, h0, smul_zero]
    rw [hd, direction, Matrix.mulVec_zero, smul_zero]
  · have hn : sqNorm (direction W z) = 1 := by
      rw [direction, sqNorm_smul, inv_pow, Real.sq_sqrt (sqNorm_nonneg _), inv_mul_cancel₀ h]
    conv_lhs => rw [direction, hR, hn, Real.sqrt_one, inv_one, one_smul]

theorem marks_direction (W : Matrix (Fin N) (Fin k) ℝ) (z : Fin N → ℝ) :
    SphericalLeverage.marks W (direction W z) = SphericalLeverage.marks W z := by
  unfold SphericalLeverage.marks; rw [direction_idem]

/-- The bridge from the product law to the model: for a measurable functional `F` of the summary
and the marks that depends on the marks only through their direction, the probability that
`F(Q, y) ≥ c` under the model equals the probability that `F(x-summary, z) ≥ c` under
`P ⊗ N(0, I)`.  From `primary_direction_law` and `direction_law`. -/
theorem transfer {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Matrix (Fin N) (Fin k) ℝ) (hR : 0 < noiseDimension W (noFixed N)) (σ : ℝ) (hσ : 0 < σ)
    (b : Ω → Fin k → ℝ) (ε : Ω → Fin N → ℝ) (mb : Measurable b) (mε : Measurable ε)
    (law : HasLaw ε (standardNormalLaw (Fin N)) P) (ind : IndepFun b ε P)
    (F : ((Fin N → ℝ) × ℝ) × (Fin N → ℝ) → ℝ) (mF : Measurable F)
    (hF : ∀ q z, F (q, direction W z) = F (q, z)) (c : ℝ) :
    let y := fun ω ↦ W *ᵥ b ω+σ • ε ω
    let Q := fun ω ↦ LikelihoodSummaries.summary W (noFixed N) (y ω)
    P {ω | c ≤ F (Q ω, y ω)} =
      (P.prod (standardNormalLaw (Fin N))) {z | c ≤ F (Q z.1, z.2)} := by
  intro y Q
  have : Nonempty (Fin (noiseDimension W (noFixed N))) := ⟨⟨0,hR⟩⟩
  have my : Measurable y := by dsimp only [y]; fun_prop
  have mQ : Measurable Q := (LikelihoodSummaries.summary_measurable _ _).comp my
  have md := direction_measurable W
  have mS : MeasurableSet {p | c ≤ F p} := measurableSet_le measurable_const mF
  have e1 : {ω | c ≤ F (Q ω, y ω)} = (fun ω ↦ (Q ω, direction W (y ω))) ⁻¹' {p | c ≤ F p} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hF]
  have e2 : {z : Ω × (Fin N → ℝ) | c ≤ F (Q z.1, z.2)} =
      (Prod.map Q (direction W)) ⁻¹' {p | c ≤ F p} := by
    ext z; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.map, hF]
  have hpd : P.map (fun ω ↦ (Q ω, direction W (y ω))) = (P.map Q).prod (sphereLaw W) :=
    primary_direction_law P W hR σ hσ b ε mb mε law ind
  have mG : Measurable (fun ω ↦ (Q ω, direction W (y ω))) := mQ.prodMk (md.comp my)
  rw [e1, e2, ← Measure.map_apply mG mS, hpd,
    ← Measure.map_apply (mQ.prodMap md) mS, ← Measure.map_prod_map _ _ mQ md, direction_law W hR]

section Finite
variable {J : Type*} [Fintype J] [DecidableEq J]

theorem score_direction {m : ℕ} {I : Fin m → Type*} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
    (ids : (Σ u, I u) ≃ Fin N) (W : Matrix (Fin N) (Fin k) ℝ) (w : J → Fin N → ℝ)
    (z : Fin N → ℝ) :
    CorrectedFiniteLaw.score ids W w (direction W z) = CorrectedFiniteLaw.score ids W w z := by
  funext u j; simp only [CorrectedFiniteLaw.score, marks_direction]

/-- **Proposition `prop:gauss-unit` (theory.tex), finite lists, for the actual data.**  Gaussian
error null `y_n = W_n b_n + σ_n ε_n`; fitted weight vectors `w_n(Q_n)` in `[-1, 1]` that are
measurable functions of the fitting summary; any iid centred, variance-one multiplier law `μ`;
`b_n` bounds the unit energies `‖c_{j,U}‖²` of `c_j = R w_j`; `χ_n² b_n/n → 0` in probability; and
`r_n ≥ 1` eventually (implied by `r → ∞`).  Then the corrected unit multipliers computed from the
actual primary marks `R y/σ̃` (first conjunct) have a finite-dimensional secondary law given the
data whose BL distance to that of Gaussian draws tends to zero in probability.
Combines `P0.CorrectedFiniteLimit.converges` with `transfer` (`primary_direction_law`,
`direction_law`) and `primary_marks_eq`. -/
theorem finite_lists {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (mean : ∫ x,x ∂μ=0) (second : ∫ x,x^2 ∂μ=1)
    (N k m : ℕ → ℕ) (I : (n : ℕ) → Fin (m n) → Type)
    [∀ n u,Fintype (I n u)] [∀ n u,DecidableEq (I n u)]
    (ids : ∀ n, (Σ u,I n u) ≃ Fin (N n)) (W : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (σ : ℕ → ℝ) (hσ : ∀ n, 0 < σ n) (b : (n : ℕ) → Ω → Fin (k n) → ℝ)
    (e : (n : ℕ) → Ω → Fin (N n) → ℝ) (mb : ∀ n, Measurable (b n)) (me : ∀ n, Measurable (e n))
    (law : ∀ n, HasLaw (e n) (standardNormalLaw (Fin (N n))) P) (ind : ∀ n, IndepFun (b n) (e n) P)
    (w : (n : ℕ) → (Fin (N n) → ℝ) × ℝ → J → Fin (N n) → ℝ) (mw : ∀ n, Measurable (w n))
    (hw : ∀ n q j i, |w n q j i| ≤ 1) (bound : ℕ → Ω → ℝ) (hb : ∀ n x, 0 ≤ bound n x)
    (rank : ∀ᶠ n in atTop, 0 < noiseDimension (W n) (noFixed (N n))) :
    let y := fun n ω ↦ W n *ᵥ b n ω+σ n • e n ω
    let Q := fun n ω ↦ LikelihoodSummaries.summary (W n) (noFixed (N n)) (y n ω)
    (∀ n ω, SphericalLeverage.marks (W n) (y n ω) =
      (Real.sqrt (tildeVar (W n) (Q n ω)))⁻¹ • (noiseProjection (W n) (noFixed (N n)) *ᵥ y n ω)) ∧
    ((∀ n ω j u, ∑ i ∈ univ.filter (fun i ↦ unit (ids n) i=u),
        ((noiseProjection (W n) (noFixed (N n)) *ᵥ w n (Q n ω) j) i)^2 ≤ bound n ω) →
      (∀ η>0, Tendsto (fun n ↦ P {ω | η < ‖matrix (ids n) (W n)*noiseProjection (W n) (noFixed (N n))*
        matrix (ids n) (W n)‖^2*(bound n ω/(N n))}) atTop (𝓝 0)) →
      ∀ ε>0, Tendsto (fun n ↦ P {ω | ε ≤ blDistance
        (multiplierLaw μ (CorrectedFiniteLaw.score (ids n) (W n)
          (CorrectedFiniteLimit.normalize (w n (Q n ω))) (y n ω)))
        (centeredLaw (CorrectedFiniteLaw.gram (W n) (CorrectedFiniteLimit.normalize (w n (Q n ω)))))})
        atTop (𝓝 0)) := by
  intro y Q
  refine ⟨fun n ω ↦ (primary_marks_eq (W n) (y n ω)).symm, fun units rate ε he ↦ ?_⟩
  have mQ (n : ℕ) : Measurable (Q n) := by
    have := mb n; have := me n
    exact (LikelihoodSummaries.summary_measurable _ _).comp (by dsimp only [y]; fun_prop)
  have h := CorrectedFiniteLimit.converges P μ mean second N k m I ids W
    (fun n x ↦ w n (Q n x)) (fun n ↦ (mw n).comp (mQ n)) bound hb (fun n x j i ↦ hw n _ j i)
    rank units rate ε he
  apply h.congr'
  filter_upwards [rank] with n hn
  let F := fun p : ((Fin (N n) → ℝ) × ℝ) × (Fin (N n) → ℝ) ↦ blDistance
    (multiplierLaw μ (CorrectedFiniteLaw.score (ids n) (W n)
      (CorrectedFiniteLimit.normalize (w n p.1)) p.2))
    (centeredLaw (CorrectedFiniteLaw.gram (W n) (CorrectedFiniteLimit.normalize (w n p.1))))
  have mF : Measurable F := by
    have md := direction_measurable (W n)
    have := mw n
    apply CorrectedFiniteLimit.measurable_gap μ _ ?_ _ ?_
    · unfold CorrectedFiniteLaw.score CorrectedKernel.contribution CorrectedFiniteLimit.normalize
        SphericalLeverage.marks mulVec dotProduct
      fun_prop
    · unfold CorrectedFiniteLaw.gram CorrectedFiniteLimit.normalize mulVec dotProduct; fun_prop
  have hF : ∀ q z, F (q, direction (W n) z) = F (q, z) := by
    intro q z; simp only [F, score_direction]
  exact (transfer P (W n) hn (σ n) (hσ n) (b n) (e n) (mb n) (me n) (law n) (ind n) F mF hF ε).symm

end Finite

section Smooth
variable {J : Type*} [MetricSpace J] [Fintype J] [Nonempty J] [DecidableEq J]
  [MeasurableSpace (BoundedPath (J × Time))] [BorelSpace (BoundedPath (J × Time))]

theorem distance_direction {m : ℕ} {I : Fin m → Type} [∀ u, Fintype (I u)]
    [∀ u, DecidableEq (I u)] (ids : (Σ u, I u) ≃ Fin N) (W : Matrix (Fin N) (Fin k) ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : J → Fin N → ℝ) (l : J → ℝ) (z : Fin N → ℝ) :
    distance ids W μ v l (direction W z) = distance ids W μ v l z := by
  have h : ∀ s, UnitSmoothMoments.multiplierMarks ids W (direction W z) s =
      UnitSmoothMoments.multiplierMarks ids W z s := by
    intro s; simp only [UnitSmoothMoments.multiplierMarks, marks_direction]
  simp only [distance, h]

/-- **Proposition `prop:gauss-unit` (theory.tex), path convergence for smooth columns, for the
actual data.**  Smooth columns with fitted orderings `v_n(Q_n)` and scales `l_n(Q_n)` that are
measurable functions of the fitting summary, scales bounded by `L` with probability tending to
one, `r_n ≥ 1` eventually, and the unit-energy bound with `χ_n² b_n/n → 0` in probability at every
finite list of thresholds.  Then the BL distance between the path law of the corrected unit
multipliers computed from the actual primary marks and that of Gaussian draws tends to zero in
probability.  Combines `P0.CorrectedSmoothLimit.converges` with `transfer`. -/
theorem smooth_paths {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (mean : ∫ x,x ∂μ=0) (second : ∫ x,x^2 ∂μ=1)
    (N k m : ℕ → ℕ) (I : (n : ℕ) → Fin (m n) → Type)
    [∀ n u,Fintype (I n u)] [∀ n u,DecidableEq (I n u)]
    (ids : ∀ n, (Σ u,I n u) ≃ Fin (N n)) (W : ∀ n, Matrix (Fin (N n)) (Fin (k n)) ℝ)
    (σ : ℕ → ℝ) (hσ : ∀ n, 0 < σ n) (b : (n : ℕ) → Ω → Fin (k n) → ℝ)
    (e : (n : ℕ) → Ω → Fin (N n) → ℝ) (mb : ∀ n, Measurable (b n)) (me : ∀ n, Measurable (e n))
    (law : ∀ n, HasLaw (e n) (standardNormalLaw (Fin (N n))) P) (ind : ∀ n, IndepFun (b n) (e n) P)
    (v : (n : ℕ) → (Fin (N n) → ℝ) × ℝ → J → Fin (N n) → ℝ) (l : (n : ℕ) → (Fin (N n) → ℝ) × ℝ → J → ℝ)
    (mv : ∀ n, Measurable (v n)) (ml : ∀ n, Measurable (l n)) {L : ℝ} (hL : 0 ≤ L)
    (rank : ∀ᶠ n in atTop, 0 < noiseDimension (W n) (noFixed (N n))) :
    let y := fun n ω ↦ W n *ᵥ b n ω+σ n • e n ω
    let Q := fun n ω ↦ LikelihoodSummaries.summary (W n) (noFixed (N n)) (y n ω)
    Tendsto (fun n ↦ P {ω | ∃ j, L < |l n (Q n ω) j|}) atTop (𝓝 0) →
    (∀ S : Finset Time, ∃ bound : ℕ → Ω → ℝ, (∀ n x, 0 ≤ bound n x) ∧
      (∀ n x (t : J × S) u, ∑ i ∈ univ.filter (fun i ↦ unit (ids n) i=u),
        ((noiseProjection (W n) (noFixed (N n)) *ᵥ
          atGrid (v n (Q n x)) (l n (Q n x)) Subtype.val t) i)^2 ≤ bound n x) ∧
      ∀ η>0, Tendsto (fun n ↦ P {x | η < ‖matrix (ids n) (W n)*noiseProjection (W n) (noFixed (N n))*
        matrix (ids n) (W n)‖^2*(bound n x/(N n))}) atTop (𝓝 0)) →
    ∀ ε>0, Tendsto (fun n ↦ P {ω | ε ≤ distance (ids n) (W n) μ (v n (Q n ω)) (l n (Q n ω)) (y n ω)})
      atTop (𝓝 0) := by
  intro y Q scales finite ε he
  have mQ (n : ℕ) : Measurable (Q n) := by
    have := mb n; have := me n
    exact (LikelihoodSummaries.summary_measurable _ _).comp (by dsimp only [y]; fun_prop)
  have h := CorrectedSmoothLimit.converges P μ mean second N k m I ids W
    (fun n x ↦ v n (Q n x)) (fun n x ↦ l n (Q n x)) (fun n ↦ (mv n).comp (mQ n))
    (fun n ↦ (ml n).comp (mQ n)) hL scales rank finite ε he
  apply h.congr'
  filter_upwards [rank] with n hn
  let F := fun p : ((Fin (N n) → ℝ) × ℝ) × (Fin (N n) → ℝ) ↦
    distance (ids n) (W n) μ (v n p.1) (l n p.1) p.2
  have mF : Measurable F :=
    CorrectedSmoothLimit.measurable_gap (ids n) (W n) μ (v n) (l n) (mv n) (ml n)
  have hF : ∀ q z, F (q, direction (W n) z) = F (q, z) := by
    intro q z; simp only [F, distance_direction]
  exact (transfer P (W n) hn (σ n) (hσ n) (b n) (e n) (mb n) (me n) (law n) (ind n) F mF hF ε).symm

end Smooth

end P0.AssembledLawUnit
