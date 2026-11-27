import Paper0.ProfileCLT
import Paper0.ProfileMultiplier
import ResidualProcesses.ProjectionGeometry
import ResidualProcesses.FiniteRankCalibration

/-! Whole-profile contributions to the fixed-order process. The within-profile
covariances may differ. All probabilistic inputs below concern population
moments of independent profiles, before any multiplier is drawn. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped BigOperators Real ENNReal BoundedContinuousFunction
set_option maxHeartbeats 1300000
namespace P0.ProfileScores
open ResidualProcesses GeneralProjection ProjectionGeometry FiniteGaussianLaws
  StochasticBounds LikelihoodPrediction WeakRankContinuity

section Geometry
variable {G D L : Type*} [Fintype G] [Fintype D] [Fintype L]
  [DecidableEq G] [DecidableEq D] [DecidableEq L]

def localRow (g : G) (c : D → ℝ) : Matrix Unit (G × D) ℝ :=
  fun _ p ↦ if p.1 = g then c p.2 else 0

/-- The raw fitted design may share columns across profiles. Its restriction
to each individual profile is affine in the same covariate. -/
theorem profile_design_annihilated (A : Matrix (G × D) L ℝ) (x c : D → ℝ)
    (affine : ∀ g l, ∃ u v : ℝ, ∀ h, A (g,h) l = u + v*x h)
    (hc : ∑ h, c h = 0) (hcx : ∑ h, c h * x h = 0) (g : G) :
    localRow g c * A = 0 := by
  ext u l
  obtain ⟨a,b,hab⟩ := affine g l
  simp only [localRow, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, hab, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hc, zero_mul, zero_add,
    Matrix.zero_apply]
  simp_rw [mul_left_comm (c _) b, ← Finset.mul_sum, hcx, mul_zero]

/-- Applying the global projection leaves the local contrast unchanged.
Fixed effects and arbitrary realised fitted group intercepts disappear. -/
theorem observed_score (A : Matrix (G × D) L ℝ) (x c : D → ℝ)
    (affine : ∀ g l, ∃ u v : ℝ, ∀ h, A (g,h) l = u + v*x h)
    (hc : ∑ h, c h = 0) (hcx : ∑ h, c h * x h = 0) (g : G)
    (b : L → ℝ) (e : G × D → ℝ) :
    (∑ h, c h * (residualMatrix A *ᵥ (A *ᵥ b + e)) (g,h)) =
      ∑ h, c h * e (g,h) := by
  let B : Matrix Unit (G × D) ℝ := fun _ p ↦ if p.1 = g then c p.2 else 0
  have hBA : B * A = 0 := profile_design_annihilated A x c affine hc hcx g
  have hBR := annihilator_fixes_residual A B hBA
  have h : B *ᵥ (residualMatrix A *ᵥ (A *ᵥ b + e)) = B *ᵥ e := by
    rw [Matrix.mulVec_mulVec, hBR, Matrix.mulVec_add, Matrix.mulVec_mulVec, hBA,
      Matrix.zero_mulVec, zero_add]
  simpa [B, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul,
    Finset.sum_ite_irrel] using congrFun h ()

/-- A common positive residual scale preserves every inner minimum-rank score. -/
theorem scale_rank {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (T : I → J → ℝ) (s : ℝ) (hs : 0 < s) (i : I) :
    FiniteRankCalibration.scaleScore (fun b j ↦ s * T b j) i =
      FiniteRankCalibration.scaleScore T i := by
  classical
  simp [FiniteRankCalibration.scaleScore, DataDrivenRanks.rank, hs]
end Geometry

section Array
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
variable (P : Measure Ω) [IsProbabilityMeasure P]
abbrev Rows (Ω J : Type*) := (n : ℕ) → Fin n → Ω → J → ℝ

/-- For scaled scores, the sum of the fourth moments controls the largest
observed score by Markov's inequality, with no within-profile assumptions. -/
theorem maximum_small (U : (n : ℕ) → Fin n → Ω → ℝ)
    (hint : ∀ n g, Integrable (fun ω ↦ U n g ω ^ 4) P)
    (hsmall : Tendsto (fun n ↦ ∑ g, ∫ ω, U n g ω ^ 4 ∂P) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n ↦ P {ω | ∃ g, δ ≤ |U n g ω|}) atTop (𝓝 0) := by
  have ht := ENNReal.tendsto_ofReal (hsmall.div_const (δ^4))
  simp only [zero_div, ENNReal.ofReal_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ zero_le)
  intro n
  let V : Ω → ℝ := fun ω ↦ ∑ g, (U n g ω)^4
  have hv : Integrable V P := integrable_finsetSum _ (fun g _ ↦ hint n g)
  have hsub : {ω | ∃ g, δ ≤ |U n g ω|} ⊆ {ω | δ^4 ≤ V ω} := by
    rintro ω ⟨g,hg⟩
    change δ^4 ≤ ∑ k, (U n k ω)^4
    apply le_trans _ (Finset.single_le_sum (f := fun k ↦ (U n k ω)^4) (fun _ _ ↦ by positivity) (mem_univ g))
    simpa only [Even.pow_abs (by decide : Even 4)] using pow_le_pow_left₀ hδ.le hg 4
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (Eventually.of_forall (fun ω ↦ Finset.sum_nonneg (f := fun g : Fin n ↦ U n g ω ^ 4) (fun _ _ ↦ by positivity))) hv (δ^4)
  apply (measure_mono hsub).trans
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (by positivity)]
  rw [integral_finsetSum _ (fun g _ ↦ hint n g)] at hmark
  linarith

/-- Chebyshev for independent products of scores. -/
theorem gram_consistent (X : Rows Ω J) (hm : ∀ n g, Measurable (X n g))
    (hi : ∀ n, iIndepFun (X n) P) (i j : J) (k : ℝ)
    (h4 : ∀ n g l, Integrable (fun ω ↦ X n g ω l ^ 4) P)
    (h4lim : ∀ l, Tendsto (fun n ↦ ∑ g, ∫ ω, X n g ω l ^ 4 ∂P) atTop (𝓝 0))
    (hmean : Tendsto (fun n ↦ ∑ g, ∫ ω, X n g ω i * X n g ω j ∂P) atTop (𝓝 k)) :
    Converges (fun _ ↦ P) (fun n ω ↦ ∑ g, X n g ω i * X n g ω j) k := by
  let Z := fun n (g : Fin n) ω ↦ X n g ω i * X n g ω j
  have hb (n) (g : Fin n) (ω) : (Z n g ω)^2 ≤ (X n g ω i^4 + X n g ω j^4)/2 := by
    dsimp [Z]; nlinarith [sq_nonneg (X n g ω i^2-X n g ω j^2)]
  have hzi n (g : Fin n) : MemLp (Z n g) 2 P := by
    have hz : Measurable (Z n g) := ((measurable_pi_apply i).comp (hm n g)).mul
      ((measurable_pi_apply j).comp (hm n g))
    apply (memLp_two_iff_integrable_sq hz.aestronglyMeasurable).mpr
    apply (((h4 n g i).add (h4 n g j)).div_const 2).mono' (hz.pow_const 2).aestronglyMeasurable
    exact Eventually.of_forall (fun ω ↦ by simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Z n g ω)), Pi.add_apply] using hb n g ω)
  let V := fun n ↦ ∑ g, (∫ ω, X n g ω i^4 ∂P + ∫ ω, X n g ω j^4 ∂P)/2
  have hv : Tendsto V atTop (𝓝 0) := by
    simpa [V, ← Finset.sum_div, Finset.sum_add_distrib] using ((h4lim i).add (h4lim j)).div_const 2
  let S := fun n ω ↦ ∑ g, Z n g ω
  have hs n : MemLp (S n) 2 P := by simpa [S, Finset.sum_apply] using memLp_finsetSum univ (fun g _ ↦ hzi n g)
  have hvar n : Var[S n; P] ≤ V n := by
    rw [show S n = ∑ g, Z n g by funext ω; simp [S, Finset.sum_apply], IndepFun.variance_sum (fun g _ ↦ hzi n g)]
    · apply Finset.sum_le_sum
      intro g _
      apply (variance_le_expectation_sq (hzi n g).aestronglyMeasurable).trans
      have ht := integral_mono (hzi n g).integrable_sq (((h4 n g i).add (h4 n g j)).div_const 2) (hb n g)
      simpa [integral_div, integral_add (h4 n g i) (h4 n g j)] using ht
    · intro a _ b _ hab
      exact ((hi n).indepFun hab).comp (φ := fun z : J → ℝ ↦ z i*z j) (ψ := fun z : J → ℝ ↦ z i*z j) (by fun_prop) (by fun_prop)
  have hEs : Tendsto (fun n ↦ ∫ ω, S n ω ∂P) atTop (𝓝 k) := by
    simpa [S, Finset.sum_apply, integral_finsetSum _ (fun g _ ↦ (hzi _ g).integrable (by norm_num)), Z] using hmean
  have hsconv := P0.ProfileCLT.variance_consistent (P := P) S hs V hvar hv
  have hd : Converges (fun _ ↦ P) (fun n _ ↦ ∫ ω, S n ω ∂P) k := by
    intro ε hε
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [(Metric.tendsto_nhds.mp hEs) ε hε] using fun n hn ↦ by
      simp [Real.dist_eq, Real.norm_eq_abs] at hn ⊢
      simp [not_lt.mpr hn.le]
  have hdev : Converges (fun _ ↦ P) (fun n ω ↦ S n ω - ∫ x, S n x ∂P) 0 := by
    simpa [Converges] using hsconv
  have ht := add_converges (fun _ ↦ P) _ _ 0 k hdev hd
  simpa [S, Z, Finset.sum_apply] using ht
end Array
end P0.ProfileScores
