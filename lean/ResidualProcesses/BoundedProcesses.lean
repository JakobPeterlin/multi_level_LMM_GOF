import ResidualProcesses.GaussianLinear
import ResidualProcesses.OuterExpectation
import ResidualProcesses.ProcessApproximation
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! The actual supremum-norm space used by the paper, together with finite
coordinate embeddings and bounded indicator paths. Pointwise bounds are
connected to its metric, so finite-dimensional checks are not confused
with a function-space theorem. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped BigOperators ENNReal

namespace ResidualProcesses
namespace BoundedProcesses

abbrev BoundedPath (T : Type*) := lp (fun _ : T ↦ ℝ) ∞

/-- Precomposition with any index map is defined on the whole bounded
function space, independently of any topology on the index set. -/
noncomputable def precompose {T S : Type*} (π : T → S) (f : BoundedPath S) : BoundedPath T :=
  ⟨fun t ↦ f (π t), memℓp_infty ⟨‖f‖,by
    rintro _ ⟨t,rfl⟩
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero f (π t)⟩⟩

theorem precompose_norm_le {T S : Type*} (π : T → S) (f : BoundedPath S) :
    ‖precompose π f‖ ≤ ‖f‖ := by
  apply lp.norm_le_of_forall_le (norm_nonneg f)
  intro t
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero f (π t)

/-- Finite-net approximation is a continuous linear contraction in the
supremum norm. -/
noncomputable def precomposeCLM {T S : Type*} (π : T → S) : BoundedPath S →L[ℝ] BoundedPath T :=
  LinearMap.mkContinuous
    { toFun := precompose π
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
    1 (fun f ↦ by
      change ‖precompose π f‖ ≤ 1*‖f‖
      simpa only [one_mul] using precompose_norm_le π f)

/-- The norm metric is precisely uniform coordinate control. -/
theorem path_dist_le_iff {T : Type*} (f g : BoundedPath T) {ε : ℝ} (hε : 0 ≤ ε) :
    dist f g ≤ ε ↔ ∀ t, |f t-g t| ≤ ε := by
  rw [dist_eq_norm]
  constructor
  · intro h t
    have hb := lp.norm_apply_le_norm ENNReal.top_ne_zero (f-g) t
    exact (show |f t-g t| ≤ ‖f-g‖ from hb).trans h
  · intro h
    apply lp.norm_le_of_forall_le hε
    exact h

/-- Strict supremum exceedances have a coordinate witness, even if the
supremum is not attained. -/
theorem path_dist_gt_iff {T : Type*} (f g : BoundedPath T) {ε : ℝ} (hε : 0 ≤ ε) :
    ε < dist f g ↔ ∃ t, ε < |f t-g t| := by
  have h := not_congr (path_dist_le_iff f g hε)
  simpa only [not_le,not_forall] using h

/-- Lift a finite vector into the bounded-function space along a finite
label map. Its continuity justifies the finite-dimensional mapping step. -/
noncomputable def embedFinite {T I : Type*} [Fintype I] (π : T → I) (x : I → ℝ) : BoundedPath T :=
  ⟨fun t ↦ x (π t), memℓp_infty ⟨‖x‖,by
    rintro _ ⟨t,rfl⟩
    exact norm_le_pi_norm x (π t)⟩⟩

theorem embed_finite_norm_le {T I : Type*} [Fintype I] (π : T → I) (x : I → ℝ) :
    ‖embedFinite π x‖ ≤ ‖x‖ := by
  apply lp.norm_le_of_forall_le (norm_nonneg x)
  intro t
  exact norm_le_pi_norm x (π t)

noncomputable def embedFiniteCLM {T I : Type*} [Fintype I] (π : T → I) :
    (I → ℝ) →L[ℝ] BoundedPath T :=
  LinearMap.mkContinuous
    { toFun := embedFinite π
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
    1 (fun x ↦ by
      change ‖embedFinite π x‖ ≤ 1*‖x‖
      simpa only [one_mul] using embed_finite_norm_le π x)

/-- The finite-dimensional embedding agrees exactly with discretization. -/
theorem finite_embedding_eq_precompose {T : Type*} (S : Finset T)
    (π : T → S) (f : BoundedPath T) :
    embedFiniteCLM π (fun i : S ↦ f i.val) = precompose (fun t ↦ (π t).val) f := by
  ext t
  rfl

/-- Ordinary convergence in distribution of a finite coordinate vector
gives the bounded-Lipschitz upper-expectation limit of its embedded path.
This supplies the finite-dimensional premise of the approximation theorem. -/
theorem finite_vector_upper_mean_limit
    {T I Ω Ω' : Type*} [Fintype I] [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ω') [IsProbabilityMeasure ν]
    (X : ℕ → Ω → I → ℝ) (Y : Ω' → I → ℝ)
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hXY : TendstoInDistribution X atTop Y μ ν)
    (π : T → I) (f : BoundedPath T → ℝ) (hf : LipschitzWith 1 f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    Tendsto (fun n ↦ OuterExpectation.upperMean (μ n)
      (fun ω ↦ f (embedFiniteCLM π (X n ω)))) atTop
      (𝓝 (OuterExpectation.upperMean ν (fun ω ↦ f (embedFiniteCLM π (Y ω))))) := by
  let g : BoundedContinuousFunction (I → ℝ) ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ f (embedFiniteCLM π x),hf.continuous.comp (embedFiniteCLM π).continuous⟩ 1 (by
      intro x y
      change dist (f (embedFiniteCLM π x)) (f (embedFiniteCLM π y)) ≤ 1
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [hf0 (embedFiniteCLM π x),hf0 (embedFiniteCLM π y),
        hf1 (embedFiniteCLM π x),hf1 (embedFiniteCLM π y)])
  have hm (n : ℕ) : Measurable (fun ω ↦ f (embedFiniteCLM π (X n ω))) :=
    g.continuous.measurable.comp (hX n)
  have hmY : Measurable (fun ω ↦ f (embedFiniteCLM π (Y ω))) :=
    g.continuous.measurable.comp hY
  have hx (n : ℕ) := OuterExpectation.upper_mean_eq_integral (μ n)
    (fun ω ↦ f (embedFiniteCLM π (X n ω))) (hm n) (fun ω ↦ hf0 _)
  have hy := OuterExpectation.upper_mean_eq_integral ν
    (fun ω ↦ f (embedFiniteCLM π (Y ω))) hmY (fun ω ↦ hf0 _)
  simp_rw [hx,hy]
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ (hX n).aemeasurable) hY.aemeasurable).mp hXY g

/-- Finite-dimensional distribution limits plus uniform finite
approximation give bounded-Lipschitz upper-expectation convergence in the
actual supremum-norm space. The candidate limit and its approximation
must still be constructed in each application. -/
theorem finite_approximation_upper_mean_limit
    {T Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ω') [IsProbabilityMeasure ν]
    (X : ℕ → Ω → BoundedPath T) (Y : Ω' → BoundedPath T)
    (hX : ∀ n t, Measurable (fun ω ↦ X n ω t))
    (hY : ∀ t, Measurable (fun ω ↦ Y ω t))
    (S : ℕ → Finset T) (π : ∀ k, T → S k)
    (hfinite : ∀ k, TendstoInDistribution
      (fun n ω (i : S k) ↦ X n ω i.val) atTop (fun ω (i : S k) ↦ Y ω i.val) μ ν)
    (happrox : ∀ δ η : ℝ, 0 < δ → 0 < η → ∃ K : ℕ, ∀ k ≥ K,
      ∀ᶠ n in atTop, μ n {ω | ∃ t, δ < |X n ω t-X n ω (π k t).val|} < ENNReal.ofReal η)
    (hYapprox : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun k ↦ ν {ω | ∃ t, δ < |Y ω t-Y ω (π k t).val|}) atTop (𝓝 0))
    (f : BoundedPath T → ℝ) (hf : LipschitzWith 1 f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    Tendsto (fun n ↦ OuterExpectation.upperMean (μ n) (fun ω ↦ f (X n ω)))
      atTop (𝓝 (OuterExpectation.upperMean ν (fun ω ↦ f (Y ω)))) := by
  let Xk (k n : ℕ) (ω : Ω) := precompose (fun t ↦ (π k t).val) (X n ω)
  let Yk (k : ℕ) (ω : Ω') := precompose (fun t ↦ (π k t).val) (Y ω)
  refine OuterExpectation.upper_mean_limit_via_approximations μ ν X Xk Y Yk ?_ ?_ f hf hf0 hf1 ?_
  · intro δ η hδ hη
    obtain ⟨K,hK⟩ := happrox δ η hδ hη
    refine ⟨K,?_⟩
    intro k hk
    filter_upwards [hK k hk] with n hn
    have heq : {ω | δ < dist (X n ω) (Xk k n ω)} =
        {ω | ∃ t, δ < |X n ω t-X n ω (π k t).val|} := by
      ext ω
      exact path_dist_gt_iff (X n ω) (Xk k n ω) hδ.le
    rwa [heq]
  · intro δ hδ
    have heq (k : ℕ) : {ω | δ < dist (Yk k ω) (Y ω)} =
        {ω | ∃ t, δ < |Y ω t-Y ω (π k t).val|} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [dist_comm]
      exact path_dist_gt_iff (Y ω) (Yk k ω) hδ.le
    simp_rw [heq]
    exact hYapprox δ hδ
  · intro k
    have h := finite_vector_upper_mean_limit μ ν
      (fun n ω (i : S k) ↦ X n ω i.val) (fun ω (i : S k) ↦ Y ω i.val)
      (fun n ↦ Measurable.of_eval (fun i ↦ hX n i.val))
      (Measurable.of_eval (fun i ↦ hY i.val)) (hfinite k) (π k) f hf hf0 hf1
    simpa only [finite_embedding_eq_precompose,Xk,Yk] using h

/-- Every finite-sample indicator path is bounded. This follows from the
finite pattern representation, without stochastic boundedness assumptions. -/
theorem indicator_path_bounded {Ω : Type*} {n : ℕ} (u : Fin n → ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (Z : Fin n → Ω → ℝ) (ω : Ω) :
    BddAbove (Set.range fun t : ℝ ↦
      ‖GaussianLinear.linearProcess (GaussianLinear.projectedCoefficient u Q) Z t ω‖) := by
  have hb := (Set.finite_range (fun i : Option (Fin n) ↦
    ‖GaussianLinear.linearProcess (GaussianLinear.projectedCoefficient u Q) Z
      (GaussianLinear.patternRepresentative u i) ω‖)).bddAbove
  apply hb.mono
  rintro _ ⟨t,rfl⟩
  obtain ⟨i,hi⟩ := GaussianLinear.indicator_representative_exists u t
  refine ⟨i,?_⟩
  simp only [GaussianLinear.linearProcess,GaussianLinear.projectedCoefficient,hi]

noncomputable def indicatorPath {Ω : Type*} {n : ℕ} (u : Fin n → ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (Z : Fin n → Ω → ℝ) (ω : Ω) : BoundedPath ℝ :=
  ⟨fun t ↦ GaussianLinear.linearProcess (GaussianLinear.projectedCoefficient u Q) Z t ω,
    memℓp_infty (indicator_path_bounded u Q Z ω)⟩

theorem indicator_path_apply {Ω : Type*} {n : ℕ} (u : Fin n → ℝ)
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (Z : Fin n → Ω → ℝ) (ω : Ω) (t : ℝ) :
    indicatorPath u Q Z ω t =
      GaussianLinear.linearProcess (GaussianLinear.projectedCoefficient u Q) Z t ω := rfl

end BoundedProcesses
end ResidualProcesses
