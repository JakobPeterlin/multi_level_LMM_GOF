import ResidualProcesses.FiniteDimCLT
import ResidualProcesses.MarkedVectorCLT

/-! Joint finite-dimensional limits with unbounded fixed-effect score
coordinates. Only second moments, iid sampling, and the identified
Gaussian candidate's moments are inputs to the general CLT. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset WithLp
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace JointVectorCLT

/-- A coordinate version of the iid multivariate CLT. In particular,
unmarked sample-mean coordinates need not be bounded. -/
theorem centered_vector_clt
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (X : ℕ → Ω → ι → ℝ) (Y : Ω' → ι → ℝ)
    (hX : ∀ n i, Measurable (fun ω ↦ X n ω i))
    (hY : ∀ i, Measurable (fun ω ↦ Y ω i))
    (hi : iIndepFun X P) (hd : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hLp : ∀ i, MemLp (fun ω ↦ X 0 ω i) 2 P)
    (hmean : ∀ i, (∫ ω, X 0 ω i ∂P) = 0)
    (hYG : ∀ a : ι → ℝ, HasGaussianLaw (fun ω ↦ ∑ i, a i*Y ω i) P')
    (hYmean : ∀ i, (∫ ω, Y ω i ∂P') = 0)
    (hcov : ∀ i j, cov[fun ω ↦ Y ω i,fun ω ↦ Y ω j;P'] =
      cov[fun ω ↦ X 0 ω i,fun ω ↦ X 0 ω j;P]) :
    TendstoInDistribution
      (fun (n : ℕ) ω i ↦ (√n)⁻¹*∑ j ∈ range n, X j ω i) atTop Y (fun _ ↦ P) P' := by
  classical
  have hYLp (i : ι) : MemLp (fun ω ↦ Y ω i) 2 P' := by
    have h := (hYG (fun j ↦ if j = i then 1 else 0)).memLp_two
    simpa using h
  have hscalar (a : ι → ℝ) : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (√n)⁻¹*∑ j ∈ range n, ∑ i, a i*X j ω i)
      atTop (fun ω ↦ ∑ i, a i*Y ω i) (fun _ ↦ P) P' := by
    let f : (ι → ℝ) → ℝ := fun x ↦ ∑ i, a i*x i
    have hf : Measurable f := by fun_prop
    have hxLp : MemLp (fun ω ↦ ∑ i, a i*X 0 ω i) 2 P :=
      memLp_finsetSum _ (fun i _ ↦ (hLp i).const_mul (a i))
    have hxmean : (∫ ω, ∑ i, a i*X 0 ω i ∂P) = 0 := by
      rw [integral_finsetSum _ (fun i _ ↦ ((hLp i).integrable (by norm_num)).const_mul (a i))]
      simp only [integral_const_mul,hmean,mul_zero,sum_const_zero]
    have hymean : (∫ ω, ∑ i, a i*Y ω i ∂P') = 0 := by
      rw [integral_finsetSum _ (fun i _ ↦ ((hYLp i).integrable (by norm_num)).const_mul (a i))]
      simp only [integral_const_mul,hYmean,mul_zero,sum_const_zero]
    have hv : Var[fun ω ↦ ∑ i, a i*Y ω i;P'] = Var[fun ω ↦ ∑ i, a i*X 0 ω i;P] := by
      rw [variance_fun_sum (fun i ↦ (hYLp i).const_mul (a i)),
        variance_fun_sum (fun i ↦ (hLp i).const_mul (a i))]
      simp only [covariance_const_mul_left,covariance_const_mul_right,hcov]
    have hLaw : HasLaw (fun ω ↦ ∑ i, a i*Y ω i)
        (gaussianReal 0 (Var[fun ω ↦ ∑ i, a i*X 0 ω i;P]).toNNReal) P' :=
      ⟨(hYG a).aemeasurable,by rw [(hYG a).map_eq_gaussianReal,hymean,hv]⟩
    have hc := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub
      (X := fun n ω ↦ ∑ i, a i*X n ω i) hLaw hxLp
      (hi.comp (fun _ ↦ f) (fun _ ↦ hf)) (fun n ↦ (hd n).comp hf)
    simpa only [hxmean,mul_zero,sub_zero] using hc
  have hv : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (toLp 2 (fun i ↦ (√n)⁻¹*∑ j ∈ range n, X j ω i) : EuclideanSpace ℝ ι))
      atTop (fun ω ↦ (toLp 2 (Y ω) : EuclideanSpace ℝ ι)) (fun _ ↦ P) P' := by
    apply TendstoInDistribution.of_inner
      ((WithLp.measurable_toLp 2 _).comp (Measurable.of_eval hY)).aemeasurable
      (fun n ↦ ((WithLp.measurable_toLp 2 _).comp (Measurable.of_eval (fun i ↦
        (Finset.measurable_sum _ (fun j _ ↦ hX j i)).const_mul _))).aemeasurable)
    intro a
    convert hscalar (fun i ↦ a i) using 1
    · funext n ω
      simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,
        star_trivial,Function.comp_apply]
      simp_rw [mul_sum,← mul_assoc]
      rw [sum_comm]
      apply sum_congr rfl
      intro j hj
      apply sum_congr rfl
      intro i hi
      ring
    · funext ω
      simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,
        star_trivial,Function.comp_apply]
  exact hv.continuous_comp (PiLp.continuous_ofLp 2 (fun _ : ι ↦ ℝ))

theorem marked_memLp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (C η : Ω → ℝ) (g : ℝ → ℝ) (K : ℝ)
    (hC : Measurable C) (hη : Measurable η) (hg : Measurable g)
    (hgK : ∀ x, |g x| ≤ K) (hηLp : MemLp η 2 P) :
    MemLp (fun ω ↦ η ω*g (C ω)) 2 P := by
  apply MemLp.of_le_mul hηLp (hη.mul (hg.comp hC)).aestronglyMeasurable
  filter_upwards [] with ω
  change |η ω*g (C ω)| ≤ K*|η ω|
  rw [abs_mul]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hgK (C ω)) (abs_nonneg (η ω))

theorem marked_mean_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (C η : Ω → ℝ) (g : ℝ → ℝ)
    (hC : Measurable C) (hη : Measurable η) (hg : Measurable g)
    (hi : IndepFun C η P) (hηmean : (∫ ω, η ω ∂P) = 0) :
    (∫ ω, η ω*g (C ω) ∂P) = 0 := by
  have h := hi.symm.integral_comp_mul_comp hη.aemeasurable hC.aemeasurable
    measurable_id.aestronglyMeasurable hg.aestronglyMeasurable
  simpa only [Pi.mul_apply,Function.comp_apply,id_eq,hηmean,zero_mul] using h

/-- All marked cross-moments come from the ordering weights; the
normal mark has second moment one. -/
theorem marked_cross_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (C η : Ω → ℝ) (f g : ℝ → ℝ)
    (hC : Measurable C) (hη : Measurable η) (hf : Measurable f) (hg : Measurable g)
    (hi : IndepFun C η P) (hηLaw : HasLaw η (gaussianReal 0 1) P) :
    (∫ ω, (η ω*f (C ω))*(η ω*g (C ω)) ∂P) = ∫ ω, f (C ω)*g (C ω) ∂P := by
  have hm : (∫ ω, η ω ∂P) = 0 := by rw [hηLaw.integral_eq]; simp
  have hs : (∫ ω, (η ω)^2 ∂P) = 1 := by
    have hv := hηLaw.variance_eq
    simpa [variance_eq_sub (hηLaw.memLp (memLp_id_gaussianReal 2)),hm] using hv
  have h := hi.symm.integral_comp_mul_comp hη.aemeasurable hC.aemeasurable
    (measurable_id.pow_const 2).aestronglyMeasurable (hf.mul hg).aestronglyMeasurable
  change (∫ ω, (η ω)^2*(f (C ω)*g (C ω)) ∂P) =
    (∫ ω, (η ω)^2 ∂P)*(∫ ω, f (C ω)*g (C ω) ∂P) at h
  rw [hs,one_mul] at h
  convert h using 1
  congr 1; funext ω; ring

/-- An unmarked score may depend on the same ordering coordinate.
The centered independent mark still makes the cross-moment zero. -/
theorem marked_unmarked_cross_moment
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (C η : Ω → ℝ) (f q : ℝ → ℝ)
    (hC : Measurable C) (hη : Measurable η) (hf : Measurable f) (hq : Measurable q)
    (hi : IndepFun C η P) (hηmean : (∫ ω, η ω ∂P) = 0) :
    (∫ ω, (η ω*f (C ω))*q (C ω) ∂P) = 0 := by
  have h := marked_mean_zero C η (fun x ↦ f x*q x) hC hη (hf.mul hq) hi hηmean
  simpa only [mul_assoc] using h

noncomputable def feature {ι : Type*} (q : ℝ → ℝ) (g : ι → ℝ → ℝ)
    (x z : ℝ) : Option ι → ℝ
  | none => q x
  | some i => z*g i x

noncomputable def featureCov {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (C : Ω → ℝ) (q : ℝ → ℝ) (g : ι → ℝ → ℝ) :
    Option ι → Option ι → ℝ
  | none, none => Var[fun ω ↦ q (C ω);P]
  | some i, some j => ∫ ω, g i (C ω)*g j (C ω) ∂P
  | _, _ => 0

theorem feature_covariance
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (C η : Ω → ℝ) (q : ℝ → ℝ) (g : ι → ℝ → ℝ) (K : ι → ℝ)
    (hC : Measurable C) (hη : Measurable η) (hq : Measurable q)
    (hg : ∀ i, Measurable (g i)) (hK : ∀ i x, |g i x| ≤ K i)
    (hqLp : MemLp (fun ω ↦ q (C ω)) 2 P)
    (hi : IndepFun C η P) (hηLaw : HasLaw η (gaussianReal 0 1) P) (i j : Option ι) :
    cov[fun ω ↦ feature q g (C ω) (η ω) i,fun ω ↦ feature q g (C ω) (η ω) j;P] =
      featureCov P C q g i j := by
  have hηmean : (∫ ω, η ω ∂P) = 0 := by rw [hηLaw.integral_eq]; simp
  have hLp (i : ι) := marked_memLp C η (g i) (K i) hC hη (hg i) (hK i)
    (hηLaw.memLp (memLp_id_gaussianReal 2))
  have hmean (i : ι) := marked_mean_zero C η (g i) hC hη (hg i) hi hηmean
  have hcross (i : ι) : cov[fun ω ↦ η ω*g i (C ω),fun ω ↦ q (C ω);P] = 0 := by
    rw [covariance_eq_sub (hLp i) hqLp,hmean,zero_mul,sub_zero]
    exact marked_unmarked_cross_moment C η (g i) q hC hη (hg i) hq hi hηmean
  cases i with
  | none =>
    cases j with
    | none => exact covariance_self hqLp.aestronglyMeasurable.aemeasurable
    | some j => simpa only [feature,featureCov,covariance_comm] using hcross j
  | some i =>
    cases j with
    | none => exact hcross i
    | some j =>
      change cov[fun ω ↦ η ω*g i (C ω),fun ω ↦ η ω*g j (C ω);P] = _
      rw [covariance_eq_sub (hLp i) (hLp j),hmean,hmean,zero_mul,sub_zero]
      exact marked_cross_moment C η (g i) (g j) hC hη (hg i) (hg j) hi hηLaw

/-- Add an unmarked score to any finite family of marked weights.
The mixed covariances and the iid feature-vector law are derived. -/
theorem marked_score_clt
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (C η : ℕ → Ω → ℝ) (q : ℝ → ℝ) (g : ι → ℝ → ℝ) (K : ι → ℝ)
    (hC : ∀ n, Measurable (C n)) (hη : ∀ n, Measurable (η n)) (hq : Measurable q)
    (hg : ∀ i, Measurable (g i)) (hK : ∀ i x, |g i x| ≤ K i)
    (hqLp : MemLp (fun ω ↦ q (C 0 ω)) 2 P) (hqmean : (∫ ω, q (C 0 ω) ∂P) = 0)
    (hi : iIndepFun (fun n ω ↦ (C n ω,η n ω)) P)
    (hd : ∀ n, IdentDistrib (fun ω ↦ (C n ω,η n ω)) (fun ω ↦ (C 0 ω,η 0 ω)) P P)
    (hCη : IndepFun (C 0) (η 0) P) (hηLaw : HasLaw (η 0) (gaussianReal 0 1) P)
    (Y : Ω' → Option ι → ℝ) (hY : ∀ i, Measurable (fun ω ↦ Y ω i))
    (hYG : ∀ a : Option ι → ℝ, HasGaussianLaw (fun ω ↦ ∑ i, a i*Y ω i) P')
    (hYmean : ∀ i, (∫ ω, Y ω i ∂P') = 0)
    (hYcov : ∀ i j, cov[fun ω ↦ Y ω i,fun ω ↦ Y ω j;P'] = featureCov P (C 0) q g i j) :
    TendstoInDistribution
      (fun (n : ℕ) ω i ↦ (√n)⁻¹*∑ j ∈ range n, feature q g (C j ω) (η j ω) i)
      atTop Y (fun _ ↦ P) P' := by
  have hfeature : Measurable (fun p : ℝ × ℝ ↦ feature q g p.1 p.2) := by
    apply Measurable.of_eval
    intro i
    cases i with
    | none => exact hq.comp measurable_fst
    | some i => exact measurable_snd.mul ((hg i).comp measurable_fst)
  apply centered_vector_clt _ Y
  · intro n i
    cases i with
    | none => exact hq.comp (hC n)
    | some i => exact (hη n).mul ((hg i).comp (hC n))
  · exact hY
  · exact hi.comp (fun _ p ↦ feature q g p.1 p.2) (fun _ ↦ hfeature)
  · exact fun n ↦ (hd n).comp hfeature
  · intro i
    cases i with
    | none => exact hqLp
    | some i =>
      exact marked_memLp (C 0) (η 0) (g i) (K i) (hC 0) (hη 0) (hg i) (hK i)
        (hηLaw.memLp (memLp_id_gaussianReal 2))
  · intro i
    cases i with
    | none => exact hqmean
    | some i =>
      exact marked_mean_zero (C 0) (η 0) (g i) (hC 0) (hη 0) (hg i) hCη
        (by rw [hηLaw.integral_eq]; simp)
  · exact hYG
  · exact hYmean
  · intro i j
    exact (hYcov i j).trans
      (feature_covariance (C 0) (η 0) q g K (hC 0) (hη 0) hq hg hK hqLp hCη hηLaw i j).symm

end JointVectorCLT
end ResidualProcesses
