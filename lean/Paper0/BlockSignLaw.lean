import Paper0.SignRanks
import Paper0.CorrectedFiniteLaw

/-! The finite-sample sign test following Proposition 8. The conditional
experiment uses the uniform residual direction given the fitting summaries.
Block diagonality makes the correction the identity on the observed marks. -/
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal MatrixOrder
namespace P0.BlockSignLaw
open ResidualProcesses GeneralProjection GeneralPenrose RandomLMMKernels GaussianSubspaces
  PredictionMatrices ProjectedLikelihood TildeCalibration TildeRepresentation
  CorrectedPartition SphericalLeverage SignRanks
variable {N k m : ℕ} {I : Fin m → Type} [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
    (ids : (Σ u,I u) ≃ Fin N) (W : Matrix (Fin N) (Fin k) ℝ)
local notation "R" => noiseProjection W (noFixed N)
local notation "G" => standardNormalLaw (Fin N)

def flip (D : Fin m → ℝ) (v : Fin N → ℝ) (i : Fin N) := D (unit ids i)*v i
def Block : Prop := ∀ i j, unit ids i ≠ unit ids j → (R) i j=0

theorem gaussian_flip (D : Fin m → ℝ) (hD : IsSign D) : MeasurePreserving (flip ids D) G G := by
  apply measurePreserving_pi; intro i
  refine ⟨by fun_prop,?_⟩
  change (gaussianReal 0 1).map (fun x ↦ D (unit ids i)*x)=gaussianReal 0 1
  rcases hD (unit ids i) with h|h
  · simp [h,Measure.map_id]
  · simp only [h,neg_one_mul]; simpa only [neg_zero] using (gaussianReal_map_neg (μ:=(0:ℝ)) (v:=1))

theorem projection_flip (h : Block ids W) (D : Fin m → ℝ) (v : Fin N → ℝ) :
    R *ᵥ (flip ids D v)=flip ids D (R *ᵥ v) := by
  ext i; simp only [flip,mulVec,dotProduct,mul_sum]
  apply sum_congr rfl; intro j _
  by_cases eq : unit ids i=unit ids j
  · rw [eq]; ring
  · rw [h i j eq]; ring

theorem marks_flip (h : Block ids W) (D : Fin m → ℝ) (hd : IsSign D) (z : Fin N → ℝ) :
    marks W (flip ids D z) = flip ids D (marks W z) := by
  have sq (v : Fin N → ℝ) : sqNorm (flip ids D v)=sqNorm v := by
    unfold sqNorm; apply sum_congr rfl; intro i _
    dsimp only [flip]; rcases hd (unit ids i) with h|h <;> simp [h]
  unfold marks direction; rw [projection_flip ids W h,sq]; ext i
  simp only [Pi.smul_apply,smul_eq_mul,flip]; ring

/-- A row block of a block diagonal projection is fixed by its own
principal projection. The assertion also covers singular blocks. -/
theorem fixed_rows (h : Block ids W) (u : Fin m) :
    let M := (R).submatrix (fun i ↦ ids ⟨u,i⟩) id
    let P := (R).submatrix (fun i ↦ ids ⟨u,i⟩) (fun i ↦ ids ⟨u,i⟩)
    P*M=M := by
  dsimp only; ext i j
  have eq := congrFun (congrFun (show R*R=R from residual_matrix_idempotent _) (ids ⟨u,i⟩)) j
  change (∑ l, (R) (ids ⟨u,i⟩) (ids ⟨u,l⟩)*(R) (ids ⟨u,l⟩) j)=(R) (ids ⟨u,i⟩) j
  rw [← fiber_sum ids u (fun l ↦ (R) (ids ⟨u,i⟩) l*(R) l j)]
  rw [sum_filter]; apply Eq.trans _ eq
  apply sum_congr rfl; intro l _
  by_cases a : unit ids l=u
  · simp [a]
  · have ne : unit ids (ids ⟨u,i⟩)≠unit ids l := by rw [show unit ids (ids ⟨u,i⟩)=u by simp [unit]]; exact Ne.symm a
    simp [a,h _ _ ne]

theorem correction (h : Block ids W) (u : Fin m) :
    let M := (R).submatrix (fun i ↦ ids ⟨u,i⟩) id
    BlockLeverage.adjust M = (R).submatrix (fun i ↦ ids ⟨u,i⟩) (fun i ↦ ids ⟨u,i⟩) := by
  let M := (R).submatrix (fun i ↦ ids ⟨u,i⟩) id
  let P := (R).submatrix (fun i ↦ ids ⟨u,i⟩) (fun i ↦ ids ⟨u,i⟩)
  have eq : M*M.transpose=P := BlockLeverage.row_gram R (residual_matrix_symmetric _) (residual_matrix_idempotent _) _
  have fixed : P*M=M := fixed_rows ids W h u
  have idem : P*P=P := by nth_rw 2 [← eq]; rw [← Matrix.mul_assoc,fixed,eq]
  have psd : P.PosSemidef := eq ▸ RadialGeneral.gram_posSemidef M
  have sym : P.transpose=P := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using psd.isHermitian.eq
  have pinv : P=pseudoinverse P := pseudoinverse_unique P P (by rw [idem,idem]) (by rw [idem,idem])
    (by rw [idem,sym]) (by rw [idem,sym])
  change BlockLeverage.adjust M=P
  rw [BlockLeverage.formula,eq,← pinv]
  exact (congrArg CFC.sqrt idem.symm).trans (CFC.sqrt_mul_self P psd.nonneg)

theorem fixes_marks (h : Block ids W) (z : Fin N → ℝ) :
    matrix ids W *ᵥ marks W z = marks W z := by
  ext l; obtain ⟨⟨u,i⟩,rfl⟩ := ids.surjective l
  have e := congrFun (action ids W u (marks W z)) i
  rw [e,correction ids W h u]
  let M := (R).submatrix (fun i ↦ ids ⟨u,i⟩) id
  let P := (R).submatrix (fun i ↦ ids ⟨u,i⟩) (fun i ↦ ids ⟨u,i⟩)
  let a := Real.sqrt (noiseDimension W (noFixed N):ℝ)*(Real.sqrt (sqNorm (R *ᵥ z)))⁻¹
  have v (l : Fin N) : marks W z l=a*(R *ᵥ z) l := by simp only [marks,direction,Pi.smul_apply,smul_eq_mul,a]; ring
  simp_rw [v]
  change (P *ᵥ (a • (M *ᵥ z))) i = a*(M *ᵥ z) i
  rw [mulVec_smul,mulVec_mulVec,show P*M=M from fixed_rows ids W h u]; rfl

/-- A statistic may use every threshold and every column at the fixed
fitting summaries. The tested array uses block signs of the actual marks.
The all-positive row is the primary row, and ties are allowed. -/
theorem exact {J : Type*} [Fintype J] [Nonempty J] (B : ℕ) (h : Block ids W)
    (T : (Fin N → ℝ) → J → ℝ) (mt : Measurable T) {α : ℝ} (ha : 0≤α) (hb : α≤1) :
    ((B:ℝ≥0∞)+1)*((G).prod (Measure.pi fun _ : Fin B ↦ signs m))
      {p | ScaleRankLaw.pvalue B (T (marks W p.1),fun b ↦ T (flip ids (p.2 b) (matrix ids W *ᵥ marks W p.1)))≤α}
      ≤ ⌊α*((B:ℝ)+1)⌋₊ := by
  let stat (x : Fin m → ℝ) (z : Fin N → ℝ) := T (flip ids x (marks W z))
  have hm : Measurable (fun p : (Fin m → ℝ) × (Fin N → ℝ) ↦ stat p.1 p.2) := by
    have md := direction_measurable W; unfold stat; apply mt.comp; unfold flip marks; fun_prop
  have cov (D x : Fin m → ℝ) (z : Fin N → ℝ) (hd : IsSign D) :
      stat x (flip ids D z)=stat (fun u ↦ D u*x u) z := by
    unfold stat; rw [marks_flip ids W h D hd]; congr 1; ext i; unfold flip; ring
  have b := exch_minp (B:=B) G (flip ids) stat (gaussian_flip ids) hm cov
    (A:=Set.univ) MeasurableSet.univ (fun _ _ ↦ rfl) ha hb
  have one (z : Fin N → ℝ) : stat (fun _ ↦ 1) z=T (marks W z) := by unfold stat; congr 1; ext; simp [flip]
  simpa only [Set.mem_univ,true_and,one,fixes_marks ids W h,measure_univ,mul_one] using b
end P0.BlockSignLaw
