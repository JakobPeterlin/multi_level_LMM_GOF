import Paper0.OraclePath
import ResidualProcesses.NonGaussianCLTEnergy
import Mathlib.Topology.TietzeExtension

/-! The residual scale for heterogeneous observation laws, and joint weak
convergence after fitting and studentising on the same observations. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped ENNReal BoundedContinuousFunction
namespace P0.StudentisedPath
open ResidualProcesses StochasticBounds NonGaussianCLT GeneralProjection

variable {Ω : Type*} [MeasurableSpace Ω]
variable {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]

noncomputable def residualEnergy {n : ℕ} {K : Type*} [Fintype K] [DecidableEq K]
    (G : Matrix (Fin n) K ℝ) (x : Fin n → ℝ) : ℝ :=
  let R := residualMatrix G
  (∑ i, ((R *ᵥ x) i)^2) / R.trace

theorem energy_eq {n : ℕ} {K : Type*} [Fintype K] [DecidableEq K]
    (G : Matrix (Fin n) K ℝ) (x : Fin n → ℝ) :
    residualEnergy G x = (∑ i, ∑ j, x i * residualMatrix G i j * x j) / (residualMatrix G).trace := by
  let R := residualMatrix G
  have h : (R *ᵥ x) ⬝ᵥ (R *ᵥ x) = x ⬝ᵥ (R *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, residual_matrix_symmetric,
      mulVec_mulVec, residual_matrix_idempotent, dotProduct_comm]
  change (∑ i, ((R *ᵥ x) i)^2) / R.trace = _
  congr 1
  calc _ = (R *ᵥ x) ⬝ᵥ (R *ᵥ x) := by simp [dotProduct, sq]
       _ = x ⬝ᵥ (R *ᵥ x) := h
       _ = _ := by simp [mulVec, dotProduct, mul_sum, mul_assoc, R]

theorem inverse_scale (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (G : (n : ℕ) → Matrix (Fin n) (κ n) ℝ) (e : (n : ℕ) → Ω → Fin n → ℝ)
    (hm : ∀ n i, Measurable (fun ω ↦ e n ω i))
    (ind : ∀ n, iIndepFun (fun i ω ↦ e n ω i) (P n))
    (hi : ∀ n i, Integrable (fun ω ↦ (e n ω i)^4) (P n))
    (h0 : ∀ n i, ∫ ω, e n ω i ∂P n = 0)
    (h2 : ∀ n i, ∫ ω, (e n ω i)^2 ∂P n = 1)
    (M : ℝ) (h4 : ∀ n i, ∫ ω, (e n ω i)^4 ∂P n ≤ M)
    (rank : Tendsto (fun n ↦ (residualMatrix (G n)).trace) atTop atTop) :
    Small P (fun n ω ↦ (Real.sqrt (residualEnergy (G n) (e n ω)))⁻¹ - 1) := by
  let R n := residualMatrix (G n)
  have law := energy_chebyshev_seq P (fun n ω ↦ ∑ i, ∑ j, e n ω i * R n i j * e n ω j)
    (fun n ↦ (R n).trace) 1 (4*(M+1^2)) rank
    (fun n ↦ energy_quad_sq_integrable (P:=P n) (X:=fun i ω ↦ e n ω i) 1 (hm n) (hi n) (R n))
    (fun n ↦ by
      have h := energy_quad_variance_bound (P:=P n) (X:=fun i ω ↦ e n ω i)
        1 M (hm n) (ind n) (hi n) (h0 n) (h2 n) (h4 n) (R n) (residual_matrix_symmetric _)
      rwa [energy_sum_sq_eq_trace _ (residual_matrix_symmetric _) (residual_matrix_idempotent _)] at h)
  have hc : ContinuousAt (fun x : ℝ ↦ (Real.sqrt x)⁻¹) 1 :=
    Real.continuous_sqrt.continuousAt.inv₀ (by norm_num)
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp hc ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (law (δ/2) (by positivity))
    (fun _ ↦ zero_le)
  intro n
  apply measure_mono; intro ω hw; by_contra hn
  change ¬ δ/2 < |_/ (R n).trace - 1| at hn
  have near : dist (residualEnergy (G n) (e n ω)) 1 < δ := by
    rw [Real.dist_eq, energy_eq]; exact (not_lt.mp hn).trans_lt (by linarith)
  have hh := h near
  simp only [Real.dist_eq,Real.sqrt_one,inv_one] at hh
  exact hh.not_gt hw

/-- The closed isometric embedding into all bounded paths reflects weak
convergence of continuous paths, including convergence tested by arbitrary
bounded continuous functions in the supremum norm. -/
theorem continuous_law {T Δ : Type*} [MetricSpace T] [CompactSpace T] [MeasurableSpace Δ]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)] (Q : Measure Δ) [IsProbabilityMeasure Q]
    (X : ℕ → Ω → C(T,ℝ)) (Y : Δ → C(T,ℝ)) (hm : ∀ n, Measurable (X n)) (hy : Measurable Y)
    (lim : ∀ f : BoundedProcesses.BoundedPath T →ᵇ ℝ, Tendsto
      (fun n ↦ OuterWeakConvergence.boundedUpperMean (P n) (fun ω ↦ ContinuousPaths.toBounded (X n ω)) f)
        atTop (𝓝 (∫ ω, f (ContinuousPaths.toBounded (Y ω)) ∂Q))) :
    TendstoInDistribution X atTop Y P Q := by
  refine ⟨fun n ↦ (hm n).aemeasurable,hy.aemeasurable,?_⟩
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr; intro f
  obtain ⟨g,_,hg⟩ := f.exists_extension_norm_eq_of_isClosedEmbedding
    (ContinuousPaths.to_bounded_isometry (T:=T)).isClosedEmbedding
  have he x : g (ContinuousPaths.toBounded x) = f x := congrFun hg x
  have hh := lim g
  simp_rw [OuterWeakConvergence.bounded_upper_mean_eq_integral _ _ _
    (g.continuous.comp ContinuousPaths.to_bounded_isometry.continuous |>.measurable.comp (hm _)),
    he] at hh
  simpa only [ProbabilityMeasure.coe_mk,integral_map (hm _).aemeasurable f.continuous.measurable.aestronglyMeasurable,
    integral_map hy.aemeasurable f.continuous.measurable.aestronglyMeasurable] using hh

/-- Joint convergence to the diagonal law. All three random inputs may
depend on the same observations, and the sample law can change with n. -/
theorem joint {E Δ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Δ]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)] (Q : Measure Δ) [IsProbabilityMeasure Q]
    (X F : ℕ → Ω → E) (a : ℕ → Ω → ℝ) (Y : Δ → E) (hm : ∀ n, Measurable (X n))
    (hy : Measurable Y) (lim : TendstoInDistribution X atTop Y P Q)
    (fit : Small P (fun n ω ↦ F n ω - X n ω)) (scale : Small P (fun n ω ↦ a n ω-1)) :
    Small P (fun n ω ↦ a n ω • F n ω - X n ω) ∧
      ∀ f : E × E →ᵇ ℝ, Tendsto (fun n ↦ OuterWeakConvergence.boundedUpperMean (P n)
        (fun ω ↦ (X n ω,a n ω • F n ω)) f) atTop (𝓝 (∫ ω, f (Y ω,Y ω) ∂Q)) := by
  have bx := bounded_of_distribution_limit P Q X Y lim
  have bf : Bounded P F := by
    simpa only [sub_add_cancel] using bounded_add P _ _ (small_bounded P _ fit) bx
  have prod := small_bilinear P _ _ (fun (r : ℝ) (x : E) ↦ r • x) 1 zero_le_one
    (fun r x ↦ by rw [one_mul,norm_smul]) scale bf
  have sm : Small P (fun n ω ↦ a n ω • F n ω - X n ω) := by
    simpa only [sub_smul,one_smul,sub_add_sub_cancel] using small_add P _ _ prod fit
  refine ⟨sm,?_⟩
  apply OuterWeakConvergence.bounded_continuous_limit_transfer P Q _
    (fun n ω ↦ (X n ω,X n ω)) _ (fun g hg ↦ (hg.comp (continuous_id.prodMk continuous_id)).measurable.comp hy)
  · intro δ hd
    have hdist (x y : E) : dist (x,y) (x,x) = ‖y-x‖ := by rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm]
    simp_rw [hdist]; exact sm δ hd
  · intro f
    let g := f.compContinuous ⟨fun x : E ↦ (x,x),continuous_id.prodMk continuous_id⟩
    have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim.tendsto g
    simp only [ProbabilityMeasure.coe_mk,integral_map (hm _).aemeasurable g.continuous.measurable.aestronglyMeasurable,
      integral_map hy.aemeasurable g.continuous.measurable.aestronglyMeasurable] at h
    have hme n : Measurable (fun ω ↦ f (X n ω,X n ω)) := (f.continuous.comp (continuous_id.prodMk continuous_id)).measurable.comp (hm n)
    simp_rw [OuterWeakConvergence.bounded_upper_mean_eq_integral _ _ _ (hme _)]
    exact h

end P0.StudentisedPath
