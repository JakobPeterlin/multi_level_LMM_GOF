import Paper0.SmoothFamily
import Paper0.ProfileMultiplier

/-! A common continuous limit for observations and fresh draws. The
finite-dimensional laws on the dense set determine the same candidate
for different experiments and different error distributions. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped ENNReal BoundedContinuousFunction
namespace P0.OracleExperiments
open ResidualProcesses FiniteGaussianLaws BoundedProcesses ContinuousPaths
open SmoothFamily OraclePath GeneralProjection ProjectedScore

variable {Ω : Type*} [MeasurableSpace Ω] {P : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (P n)]

structure Sample (P : ℕ → Measure Ω) where
  error : (n : ℕ) → Ω → Fin n → ℝ
  measurable : ∀ n i, Measurable (fun ω ↦ error n ω i)
  independent : ∀ n, iIndepFun (fun i ω ↦ error n ω i) (P n)
  mean : ∀ n i, ∫ ω, error n ω i ∂P n = 0
  second : ∀ n i, ∫ ω, (error n ω i)^2 ∂P n = 1

namespace Sample
variable (s : Sample P)

theorem lp (n : ℕ) (i : Fin n) : MemLp (fun ω ↦ s.error n ω i) 2 (P n) := by
  apply (memLp_two_iff_integrable_sq (s.measurable n i).aestronglyMeasurable).mpr
  by_contra h
  simpa [integral_undef h] using s.second n i

theorem iso (n : ℕ) (i j : Fin n) :
    (∫ ω, s.error n ω i*s.error n ω j ∂P n) = if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst j; simpa [sq] using s.second n i
  · rw [ite_eq_right h, ((s.independent n).indepFun h).integral_fun_mul_eq_mul_integral
      (s.measurable n i).aestronglyMeasurable (s.measurable n j).aestronglyMeasurable,s.mean,zero_mul]

theorem heterogeneous (M : ℝ) (hi : ∀ n i, Integrable (fun ω ↦ (s.error n ω i)^4) (P n))
    (h4 : ∀ n i, ∫ ω, (s.error n ω i)^4 ∂P n ≤ M) : MomentCondition P s.error := by
  right; refine ⟨1+M,?_⟩; intro n i
  let X := fun ω ↦ s.error n ω i
  let μ := (P n).map X
  have hm : Measurable X := s.measurable n i
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have mapint (g : ℝ → ℝ) (hg : Measurable g) : (∫ x, g x ∂μ) = ∫ ω, g (X ω) ∂P n :=
    integral_map hm.aemeasurable hg.aestronglyMeasurable
  have integr (g : ℝ → ℝ) (hg : Measurable g) :
      Integrable g μ ↔ Integrable (fun ω ↦ g (X ω)) (P n) := integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable
  have third := OracleContrasts.third_of_fourth μ ((integr _ (measurable_id.pow_const 4)).mpr (hi n i))
    M ((mapint (fun x ↦ x^4) (by fun_prop)).le.trans (h4 n i))
  exact ⟨(integr id measurable_id).mpr ((s.lp n i).integrable (by norm_num)),
    (integr _ (measurable_id.pow_const 2)).mpr (s.lp n i).integrable_sq,third.1,
    (mapint id measurable_id).trans (s.mean n i),(mapint _ (measurable_id.pow_const 2)).trans (s.second n i),third.2⟩

theorem common (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (law : ∀ n i, (P n).map (fun ω ↦ s.error n ω i)=μ) : MomentCondition P s.error := by
  left
  let i : Fin 1 := 0
  have he (g : ℝ → ℝ) (hg : Measurable g) : ∫ x, g x ∂μ = ∫ ω, g (s.error 1 ω i) ∂P 1 := by
    rw [← law 1 i]; exact integral_map (s.measurable 1 i).aemeasurable hg.aestronglyMeasurable
  exact ⟨μ,inferInstance,law,(he id measurable_id).trans (s.mean 1 i),
    (he _ (measurable_id.pow_const 2)).trans (s.second 1 i)⟩
end Sample

variable {J : Type*} [MetricSpace J] [Fintype J] [Nonempty J]
  {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]

structure Design (J : Type*) [MetricSpace J] (κ : ℕ → Type*) [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)] where
  matrix : (n : ℕ) → Matrix (Fin n) (κ n) ℝ
  offset : (n : ℕ) → J → Fin n → ℝ
  slope : ℕ → J → ℝ
  bounded : ∃ L ≥ 0, ∀ n j, |slope n j| ≤ L
  kernel : J × Time → J × Time → ℝ
  gram : ∀ s t, Tendsto (fun (n : ℕ) ↦ (n:ℝ)⁻¹ * (weights (offset n) (slope n) s ⬝ᵥ
    (residualMatrix (matrix n) *ᵥ weights (offset n) (slope n) t))) atTop (𝓝 (kernel s t))
  diffuse : ∀ t (δ:ℝ), 0<δ → ∀ᶠ (n : ℕ) in atTop, ∀ i, |(Real.sqrt n)⁻¹ *
    (residualMatrix (matrix n) *ᵥ weights (offset n) (slope n) t) i| ≤ δ

variable (D : Design J κ)
noncomputable def oracle (s : Sample P) (n : ℕ) (ω : Ω) : C(J × Time,ℝ) :=
  coordinate (marks (D.matrix n) (s.error n ω)) (D.offset n) (D.slope n)

theorem measurable_oracle (s : Sample P) (n : ℕ) : Measurable (oracle D s n) :=
  measurable_coordinate D.matrix s.error s.measurable D.offset D.slope n

structure Candidate (D : Design J κ) (q : ℕ → J × Time) where
  law : Measure (ℕ → ℝ)
  probability : IsProbabilityMeasure law
  path : (ℕ → ℝ) → C(J × Time,ℝ)
  measurable : Measurable path
  projective : IsProjectiveLimit (α:=fun _ : ℕ ↦ ℝ) law (finiteFamily (fun i j ↦ D.kernel (q i) (q j)))
  agrees : ∀ᵐ ω ∂law, ∀ i, path ω (q i) = ω i

instance {q : ℕ → J × Time} (C : Candidate D q) : IsProbabilityMeasure C.law := C.probability

theorem exists_candidate (s : Sample P) (mom : MomentCondition P s.error)
    (q : ℕ → J × Time) (hq : DenseRange q) : Nonempty (Candidate D q) := by
  borelize ↥(BoundedPath (J × Time))
  obtain ⟨L,hL,hl⟩ := D.bounded
  obtain ⟨Q,Y,hQ,hy,proj,he,_⟩ := OraclePath.construct P s.error s.measurable s.independent mom D.matrix
    (fun n ↦ weights (D.offset n) (D.slope n)) (fun n ↦ norms _ _) D.kernel D.gram D.diffuse
    (fun _ _ he hh ↦ equicontinuity P D.matrix s.error s.lp s.iso D.offset D.slope hL hl he hh) q hq
  exact ⟨⟨Q,hQ,Y,hy,proj,he⟩⟩

theorem same_limit (s : Sample P) (mom : MomentCondition P s.error)
    (q : ℕ → J × Time) (hq : DenseRange q) (C : Candidate D q) :
    TendstoInDistribution (oracle D s) atTop C.path P C.law := by
  obtain ⟨L,hL,hl⟩ := D.bounded
  apply StudentisedPath.continuous_law P C.law _ _ (measurable_oracle D s) C.measurable
  intro f
  apply DenseFunctionalLimits.dense_indexed_outer_weak_limit P C.law id q hq _
    C.path (fun n t ↦ (ContinuousMap.measurable_eval t).comp (measurable_oracle D s n)) C.measurable _ _ f
  · intro I
    have lim := (OraclePath.finite P s.error s.measurable s.independent mom D.matrix
      (fun n (i : I) ↦ weights (D.offset n) (D.slope n) (q i.val))
      (fun (i j : I) ↦ D.kernel (q i.val) (q j.val))
      (fun i j ↦ D.gram (q i.val) (q j.val)) (fun i ↦ D.diffuse (q i.val))).2
    have lim' := ContinuousLimitConstruction.finite_limit_to_projective_limit P C.law _ C.projective
      (fun n ω i ↦ oracle D s n ω (q i)) I lim
    refine lim'.congr (fun _ ↦ EventuallyEq.rfl) ?_
    filter_upwards [C.agrees] with ω h
    exact funext fun i ↦ (h i.val).symm
  · exact fun _ _ he hh ↦ equicontinuity P D.matrix s.error s.lp s.iso D.offset D.slope hL hl he hh

/-- Every finite evaluation has the stated Gaussian law, including lists off the
construction grid, repeated thresholds and singular limiting covariance matrices. -/
theorem all_finite {I : Type*} [Fintype I] [DecidableEq I] (s : Sample P)
    (mom : MomentCondition P s.error) (q : ℕ → J × Time) (hq : DenseRange q)
    (C : Candidate D q) (t : I → J × Time) :
    C.law.map (fun ω i ↦ C.path ω (t i)) = centeredLaw (fun i j ↦ D.kernel (t i) (t j)) := by
  let eval := fun f : C(J × Time,ℝ) ↦ fun i ↦ f (t i)
  have hc : Continuous eval := continuous_pi fun i ↦ continuous_eval_const (t i)
  have h₁ := (same_limit D s mom q hq C).continuous_comp hc
  have h₂ := (OraclePath.finite P s.error s.measurable s.independent mom D.matrix
    (fun n i ↦ weights (D.offset n) (D.slope n) (t i)) (fun i j ↦ D.kernel (t i) (t j))
    (fun i j ↦ D.gram (t i) (t j)) (fun i ↦ D.diffuse (t i))).2
  haveI : IsProbabilityMeasure (centeredLaw (fun (i j : I) ↦ D.kernel (t i) (t j))) :=
    centeredLaw_probability (fun (i j : I) ↦ D.kernel (t i) (t j))
  change C.law.map (eval ∘ C.path) = _
  exact (tendstoInDistribution_unique _ h₁ h₂).trans Measure.map_id

end P0.OracleExperiments
