import Paper0.WholeProfile

/-! Repeated fitted design and the covariance of projected profile errors.
The matrix C may already include the deterministic factor 1/sqrt(d). -/
open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped BigOperators Real ENNReal
namespace P0.ProfileDesign
open ResidualProcesses GeneralProjection ProjectionGeometry ProfileScores ProfileValidity WholeProfile
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false

/-- The global fitted residual projection of a repeated weight is exactly
its repeated within-profile contrast. The removed affine part belongs to
the fitted fixed intercept and slope. -/
theorem repeated_weight {G D L : Type*} [Fintype G] [Fintype D] [Fintype L]
    [DecidableEq G] [DecidableEq D] [DecidableEq L]
    (A : Matrix (G × D) L ℝ) (x c f : D → ℝ)
    (affine : ∀ g l, ∃ u v : ℝ, ∀ h, A (g,h) l = u + v*x h)
    (hc : ∑ h, c h = 0) (hcx : ∑ h, c h * x h = 0)
    (a : L → ℝ) (ha : ∀ p : G × D, (A *ᵥ a) p = f p.2 - c p.2) :
    residualMatrix A *ᵥ (fun p ↦ f p.2) = fun p ↦ c p.2 := by
  have ortho : A.transpose *ᵥ (fun p ↦ c p.2) = 0 := by
    ext l
    change (∑ p : G × D, A p l * c p.2) = 0
    rw [Fintype.sum_prod_type]
    apply sum_eq_zero
    intro g _
    obtain ⟨u,v,h⟩ := affine g l
    simp_rw [h, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hc, mul_zero, zero_add,
      mul_assoc, mul_comm (x _) (c _), ← Finset.mul_sum, hcx, mul_zero]
  have he : (fun p : G × D ↦ f p.2) = A *ᵥ a + fun p ↦ c p.2 := by
    ext p; simp [ha]
  rw [he, Matrix.mulVec_add, Matrix.mulVec_mulVec, residual_matrix_annihilates,
    Matrix.zero_mulVec, zero_add, residual_fixed_on_orthogonal A _ ortho]

variable {Ω D J : Type*} [MeasurableSpace Ω] [Fintype D] [DecidableEq D]
    [Fintype J] [DecidableEq J] {P : Measure Ω} [IsProbabilityMeasure P]

theorem contrast_project (C : Matrix J D ℝ) (t : J → ℝ) (u : D → ℝ) :
    contrast t (C *ᵥ u) = contrast (t ᵥ* C) u := Matrix.dotProduct_mulVec t C u

/-- The population cross-moment of two contrast rows. -/
theorem cross_moment (C : Matrix J D ℝ) (U : Ω → D → ℝ)
    (h2 : ∀ h, MemLp (fun ω ↦ U ω h) 2 P) (i j : J) :
    (∫ ω, (C *ᵥ U ω) i * (C *ᵥ U ω) j ∂P) =
      ∑ l, ∑ k, C i k * (∫ ω, U ω k * U ω l ∂P) * C j l := by
  have hI k l : Integrable (fun ω ↦ C i k * (U ω k * U ω l) * C j l) P :=
    (((h2 k).integrable_mul (h2 l)).const_mul _).mul_const _
  have eq ω : (C *ᵥ U ω) i * (C *ᵥ U ω) j =
      ∑ l, ∑ k, C i k * (U ω k * U ω l) * C j l := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro l _
    apply sum_congr rfl; intro k _; ring
  simp_rw [eq, integral_finsetSum _ (fun l _ ↦ integrable_finsetSum _ (fun k _ ↦ hI k l)),
    integral_finsetSum _ (fun k _ ↦ hI k _), integral_mul_const, integral_const_mul]

/-- Linear propagation of the average *population* covariance. Individual
profiles may have different laws and any within-profile correlation. -/
theorem projected_covariance (C : Matrix J D ℝ) (U : Rows Ω D)
    (h2 : ∀ n g h, MemLp (fun ω ↦ U n g ω h) 2 P) (V : Matrix D D ℝ)
    (cov : ∀ k l, Tendsto (fun n : ℕ ↦ (∑ g, ∫ ω, U n g ω k * U n g ω l ∂P)/(n:ℝ))
      atTop (𝓝 (V k l))) (i j : J) :
    Tendsto (fun n : ℕ ↦ (∑ g, ∫ ω, (C *ᵥ U n g ω) i * (C *ᵥ U n g ω) j ∂P)/(n:ℝ))
      atTop (𝓝 ((C * V * C.transpose) i j)) := by
  have e n : (∑ g, ∫ ω, (C *ᵥ U n g ω) i * (C *ᵥ U n g ω) j ∂P)/(n:ℝ) =
      ∑ l, ∑ k, C i k * ((∑ g, ∫ ω, U n g ω k * U n g ω l ∂P)/(n:ℝ)) * C j l := by
    simp_rw [cross_moment C _ (h2 _ _)]
    rw [Finset.sum_comm, Finset.sum_div]
    apply sum_congr rfl; intro l _
    rw [Finset.sum_comm, Finset.sum_div]
    apply sum_congr rfl; intro k _
    rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
  simp_rw [e]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact tendsto_finsetSum _ (fun l _ ↦ tendsto_finsetSum _ (fun k _ ↦
    ((cov k l).const_mul (C i k)).mul_const (C j l)))

/-- Applying C preserves centring, independence and bounded contrast moments.
Together with projected_covariance, these are every population input to
WholeProfile.calibration and ProfileRanks.rank_calibration. -/
theorem projected_inputs (C : Matrix J D ℝ) (U : Rows Ω D)
    (hm : ∀ n g, Measurable (U n g)) (hi : ∀ n, iIndepFun (U n) P)
    (hc : ∀ n g h, (∫ ω, U n g ω h ∂P) = 0)
    (moments : ∀ t : D → ℝ, ∃ M : ℝ, ∀ n g, Integrable (fun ω ↦ |contrast t (U n g ω)|^4) P ∧
      (∫ ω, |contrast t (U n g ω)|^4 ∂P) ≤ M) :
    (∀ n g, Measurable (fun ω ↦ C *ᵥ U n g ω)) ∧
    (∀ n, iIndepFun (fun g ω ↦ C *ᵥ U n g ω) P) ∧
    (∀ n g i, (∫ ω, (C *ᵥ U n g ω) i ∂P) = 0) ∧
    (∀ n g h, MemLp (fun ω ↦ U n g ω h) 2 P) ∧
    (∀ t : J → ℝ, ∃ M : ℝ, ∀ n g, Integrable (fun ω ↦ |contrast t (C *ᵥ U n g ω)|^4) P ∧
      (∫ ω, |contrast t (C *ᵥ U n g ω)|^4 ∂P) ≤ M) := by
  have hC : Measurable (fun z ↦ C *ᵥ z) := Measurable.of_eval (fun i ↦
    Finset.measurable_sum _ (fun k _ ↦ (measurable_pi_apply k).const_mul _))
  have h2 n g h : MemLp (fun ω ↦ U n g ω h) 2 P := by
    have eq (z : D → ℝ) : contrast (Pi.single h 1) z = z h := by
      simp [contrast, Pi.single_apply, ite_mul]
    have h4 := ((moments (Pi.single h 1)).choose_spec n g).1
    simp_rw [eq] at h4
    have hcoord : Measurable (fun ω ↦ U n g ω h) := (measurable_pi_apply h).comp (hm n g)
    apply (memLp_two_iff_integrable_sq hcoord.aestronglyMeasurable).mpr
    simpa only [sq_abs] using (lower_moment hcoord h4 2 (by decide)).1
  refine ⟨fun n g ↦ hC.comp (hm n g), fun n ↦ (hi n).comp (fun _ z ↦ C *ᵥ z) (fun _ ↦ hC), ?_, h2, ?_⟩
  · intro n g i
    change (∫ ω, ∑ k, C i k * U n g ω k ∂P) = 0
    rw [integral_finsetSum _ (fun k _ ↦ ((h2 n g k).integrable (by norm_num)).const_mul _)]
    simp [integral_const_mul, hc]
  · intro t
    simpa only [contrast_project] using moments (t ᵥ* C)
end P0.ProfileDesign
