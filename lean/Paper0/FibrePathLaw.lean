import Paper0.OraclePath
import Paper0.ProfileMultiplier
import Mathlib.Topology.TietzeExtension

/-! Theorem 6 on a realised sequence of orderings. Supremum-norm laws can
live in a nonseparable ambient space when indicator weights are present.
For a fixed sequence, the images of all finite-dimensional draw vectors
and the continuous limit paths lie in one closed separable subspace. -/
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set Matrix Finset
open scoped ENNReal BoundedContinuousFunction MatrixOrder Matrix.Norms.L2Operator
namespace P0.FibrePathLaw
open ResidualProcesses BoundedProcesses ContinuousPaths FiniteGaussianLaws RadialGeneral

theorem weak_to_bl {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {A : ℕ → Type*} [∀ n, TopologicalSpace (A n)] [∀ n, SeparableSpace (A n)]
    [∀ n, MeasurableSpace (A n)] [∀ n, OpensMeasurableSpace (A n)]
    {B : Type*} [TopologicalSpace B] [SeparableSpace B] [MeasurableSpace B] [OpensMeasurableSpace B]
    (P : ∀ n, Measure (A n)) [∀ n, IsProbabilityMeasure (P n)] (Q : Measure B) [IsProbabilityMeasure Q]
    (X : ∀ n, A n → E) (Y : B → E) (hX : ∀ n, Continuous (X n)) (hY : Continuous Y)
    (lim : TendstoInDistribution X atTop Y P Q) :
    Tendsto (fun n ↦ blDistance ((P n).map (X n)) (Q.map Y)) atTop (𝓝 0) := by
  let S := closure ((⋃ n, range (X n)) ∪ range Y)
  have hs : IsClosed S := isClosed_closure
  have sep : IsSeparable S := ((IsSeparable.iUnion (fun n ↦ isSeparable_range (hX n))).union (isSeparable_range hY)).closure
  letI : SeparableSpace S := sep.separableSpace
  let x (n) (ω : A n) : S := ⟨X n ω,subset_closure (Or.inl (mem_iUnion.mpr ⟨n,mem_range_self ω⟩))⟩
  let y (ω : B) : S := ⟨Y ω,subset_closure (Or.inr (mem_range_self ω))⟩
  have mx n : Measurable (x n) := ((hX n).subtype_mk _).measurable
  have my : Measurable y := (hY.subtype_mk _).measurable
  have lim' : TendstoInDistribution x atTop y P Q := by
    refine ⟨fun n ↦ (mx n).aemeasurable,my.aemeasurable,?_⟩
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr; intro f
    obtain ⟨g,_,hg⟩ := f.exists_extension_norm_eq_of_isClosedEmbedding hs.isClosedEmbedding_subtypeVal
    have eq (z : S) : g z.val=f z := congrFun hg z
    have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim.tendsto g
    simp only [ProbabilityMeasure.coe_mk,integral_map (hX _).measurable.aemeasurable g.continuous.measurable.aestronglyMeasurable,
      integral_map hY.measurable.aemeasurable g.continuous.measurable.aestronglyMeasurable] at h
    have e₁ n : (∫ z, f z ∂((P n).map (x n))) = ∫ ω, f (x n ω) ∂P n :=
      integral_map (mx n).aemeasurable f.continuous.measurable.aestronglyMeasurable
    have e₂ : (∫ z, f z ∂(Q.map y)) = ∫ ω, f (y ω) ∂Q :=
      integral_map my.aemeasurable f.continuous.measurable.aestronglyMeasurable
    simp only [ProbabilityMeasure.coe_mk,e₁,e₂]
    simp_rw [← eq]
    exact h
  have b := ProfileMultiplier.bl_tendsto_of_weak _ _ lim'.tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds b
  · intro n
    have : IsProbabilityMeasure ((P n).map (X n)) := (Measure.isProbabilityMeasure_map_iff (hX n).measurable.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (Q.map Y) := (Measure.isProbabilityMeasure_map_iff hY.measurable.aemeasurable).mpr inferInstance
    exact blDistance_nonneg _ _
  · intro n
    have : IsProbabilityMeasure ((P n).map (x n)) := (Measure.isProbabilityMeasure_map_iff (mx n).aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (Q.map y) := (Measure.isProbabilityMeasure_map_iff my.aemeasurable).mpr inferInstance
    have hh := blDistance_map_le ((P n).map (x n)) (Q.map y) Subtype.val (isometry_subtype_coe.lipschitzWith)
    rw [Measure.map_map measurable_subtype_coe (mx n), Measure.map_map measurable_subtype_coe my] at hh
    exact hh

/-- The exact Gaussian finite-vector law requires no diffuse-coefficient
hypothesis. Array lengths can follow any subsequence. -/
theorem gaussian_finite {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ → ℕ}
    (A : (n : ℕ) → Matrix I (Fin (N n)) ℝ) (K : Matrix I I ℝ)
    (gram : Tendsto (fun n ↦ A n*(A n).transpose) atTop (𝓝 K)) :
    K.PosSemidef ∧ TendstoInDistribution (fun n z ↦ A n *ᵥ z) atTop id
      (fun n ↦ RandomLMMKernels.standardNormalLaw (Fin (N n))) (centeredLaw K) := by
  have ps n := gram_posSemidef (A n)
  have pk := Matrix.posSemidef_is_closed.mem_of_tendsto gram (Eventually.of_forall ps)
  refine ⟨pk,?_⟩
  let G := RandomLMMKernels.standardNormalLaw I
  have conv := tendstoInDistribution_of_ae_tendsto (μ':=G)
    (fun n ↦ (factor_hasLaw (A n*(A n).transpose)).aemeasurable) (factor_hasLaw K).aemeasurable
    (ae_of_all G (MixedGaussianLimits.factor_tendsto ps pk gram))
  refine ⟨fun n ↦ (A n).mulVecLin.toContinuousLinearMap.continuous.measurable.aemeasurable,
    measurable_id.aemeasurable,?_⟩
  have tgt : (⟨(centeredLaw K).map id,by simpa using centeredLaw_probability K⟩ : ProbabilityMeasure (I → ℝ)) =
      ⟨G.map (fun z ↦ CFC.sqrt K *ᵥ z),by change IsProbabilityMeasure (centeredLaw K); infer_instance⟩ :=
    Subtype.ext Measure.map_id
  rw [tgt]
  apply conv.tendsto.congr; intro n
  apply Subtype.ext
  exact (factor_hasLaw _).map_eq.trans (linear_gaussian_law (A n)).symm

section Paths
variable {T : Type*} [MetricSpace T] [CompactSpace T] [SecondCountableTopology T]
    [MeasurableSpace (BoundedPath T)] [BorelSpace (BoundedPath T)]

private theorem eval_cont (t : T) : Continuous (fun x : BoundedPath T ↦ x t) :=
  (LipschitzWith.mk_one (fun x y ↦ by
    rw [Real.dist_eq]; exact (path_dist_le_iff _ _ dist_nonneg).mp le_rfl t)).continuous

def oscillates (δ ε : ℝ) : Set (BoundedPath T) :=
  {x | ∃ s t, dist s t ≤ δ ∧ ε < |x s-x t|}

theorem open_oscillates (δ ε : ℝ) : IsOpen (oscillates (T:=T) δ ε) := by
  have eq : oscillates (T:=T) δ ε = ⋃ (s : T) (t : T) (_ : dist s t ≤ δ),
      {x : BoundedPath T | ε < |x s-x t|} := by ext; simp [oscillates]
  rw [eq]; apply isOpen_iUnion; intro s; apply isOpen_iUnion; intro t
  apply isOpen_iUnion; intro _; exact isOpen_lt continuous_const ((eval_cont s).sub (eval_cont t)).abs

/-- Along a realised sequence the conditional draw spaces can change with
sample size. Finite Gaussian limits and the increment bounds produce a
continuous Gaussian law and convergence in bounded-Lipschitz distance on
the full bounded-path space, including for processes with jumps. -/
theorem construct {A : ℕ → Type*} [∀ n, TopologicalSpace (A n)] [∀ n, SeparableSpace (A n)]
    [∀ n, MeasurableSpace (A n)] [∀ n, OpensMeasurableSpace (A n)]
    (P : ∀ n, Measure (A n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, A n → BoundedPath T) (hc : ∀ n, Continuous (X n))
    (K : T → T → ℝ) (q : ℕ → T) (hq : DenseRange q)
    (psd : ∀ S : Finset ℕ, Matrix.PosSemidef (fun i j : S ↦ K (q i) (q j)))
    (finite : ∀ S : Finset ℕ, TendstoInDistribution (fun n ω (i : S) ↦ X n ω (q i))
      atTop id P (finiteFamily (fun i j ↦ K (q i) (q j)) S))
    (osc : ∀ ε η : ℝ, 0<ε → 0<η → ∃ δ>0, ∀ᶠ n in atTop,
      P n ((X n) ⁻¹' oscillates δ ε) < ENNReal.ofReal η) :
    ∃ (Q : Measure (ℕ → ℝ)) (Y : (ℕ → ℝ) → C(T,ℝ)), IsProbabilityMeasure Q ∧
      Measurable Y ∧ IsProjectiveLimit (α:=fun _ : ℕ ↦ ℝ) Q (finiteFamily (fun i j ↦ K (q i) (q j))) ∧
      (∀ᵐ ω ∂Q, ∀ i, Y ω (q i)=ω i) ∧
      Tendsto (fun n ↦ blDistance ((P n).map (X n)) ((Q.map Y).map toBounded)) atTop (𝓝 0) := by
  let law n := (P n).map (X n)
  have lawP n : IsProbabilityMeasure (law n) := (Measure.isProbabilityMeasure_map_iff (hc n).measurable.aemeasurable).mpr inferInstance
  have fi (S : Finset ℕ) : TendstoInDistribution (fun _ (x : BoundedPath T) (i : S) ↦ x (q i))
      atTop id law (finiteFamily (fun i j ↦ K (q i) (q j)) S) := by
    have hm : Measurable (fun (x : BoundedPath T) (i : S) ↦ x (q i)) := measurable_pi_iff.mpr fun i ↦ (eval_cont _).measurable
    refine ⟨fun _ ↦ hm.aemeasurable,measurable_id.aemeasurable,?_⟩
    apply (finite S).tendsto.congr; intro n; apply Subtype.ext
    exact (Measure.map_map hm (hc n).measurable).symm
  have mod' (ε η : ℝ) (he : 0<ε) (ha : 0<η) := osc ε η he ha
  obtain ⟨Q,Y,hQ,hy,proj,agrees,_,_,H⟩ := ConstructedFunctionalLimits.exists_tight_functional_limit law id q hq
    (fun _ ↦ id) (fun _ t ↦ (eval_cont t).measurable) _ (finite_family_projective _ psd) fi
    (fun ε η he ha ↦ by
      obtain ⟨d,hd,h⟩ := mod' ε η he ha
      refine ⟨d,hd,?_⟩; filter_upwards [h] with n hn
      exact (Measure.map_apply (hc n).measurable (open_oscillates d ε).measurableSet).le.trans_lt hn)
  have hY : IsProbabilityMeasure (Q.map Y) := (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).mpr hQ
  refine ⟨Q,Y,hQ,hy,proj,agrees,weak_to_bl P (Q.map Y) X toBounded hc to_bounded_isometry.continuous ?_⟩
  refine ⟨fun n ↦ (hc n).measurable.aemeasurable,to_bounded_isometry.continuous.measurable.aemeasurable,?_⟩
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr; intro f
  have mt := to_bounded_isometry (T:=T) |>.continuous.measurable
  have right : (∫ x, f x ∂((Q.map Y).map toBounded)) = ∫ ω, f (indexedPath id (Y ω)) ∂Q := by
    rw [Measure.map_map mt hy,integral_map (mt.comp hy).aemeasurable f.continuous.measurable.aestronglyMeasurable]
    rfl
  change Tendsto (fun n ↦ ∫ x, f x ∂law n) atTop (𝓝 (∫ x, f x ∂((Q.map Y).map toBounded)))
  rw [right]
  apply (H f).congr; intro n
  exact OuterWeakConvergence.bounded_upper_mean_eq_integral (law n) id f f.continuous.measurable

theorem unique {q : ℕ → T} (hq : DenseRange q) (K : ℕ → ℕ → ℝ)
    {Q₁ Q₂ : Measure (ℕ → ℝ)} (p₁ : IsProjectiveLimit (α:=fun _ : ℕ ↦ ℝ) Q₁ (finiteFamily K))
    (p₂ : IsProjectiveLimit (α:=fun _ : ℕ ↦ ℝ) Q₂ (finiteFamily K))
    (Y₁ Y₂ : (ℕ → ℝ) → C(T,ℝ)) (h₁ : ∀ᵐ z ∂Q₁, ∀ i, Y₁ z (q i)=z i)
    (h₂ : ∀ᵐ z ∂Q₂, ∀ i, Y₂ z (q i)=z i) :
    (Q₁.map Y₁).map toBounded = (Q₂.map Y₂).map toBounded := by
  have e := p₁.unique p₂
  subst Q₂; congr 1; apply Measure.map_congr
  filter_upwards [h₁,h₂] with z ha hb
  apply DFunLike.ext'; exact hq.equalizer (Y₁ z).continuous (Y₂ z).continuous
    (funext fun i ↦ (ha i).trans (hb i).symm)


end Paths
end P0.FibrePathLaw
