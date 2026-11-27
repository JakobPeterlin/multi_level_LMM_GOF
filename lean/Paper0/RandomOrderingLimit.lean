import Paper0.MixedOrderings
import Paper0.SphericalLeverage

/-! The fitted- and oracle-weight hypotheses of Theorem 6 on the compact
threshold interval. The two experiments need only share the limiting kernel. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset Set
open scoped ENNReal
namespace P0.RandomOrderingLimit
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
open ResidualProcesses BoundedProcesses ContinuousPaths RandomLMMKernels GaussianLinear
  FiniteGaussianLaws GeneralProjection
open ConditionalPaths MixedOrderings SmoothFamily
variable {Ω J : Type*} [MeasurableSpace Ω] [MetricSpace J] [Fintype J] [Nonempty J]
  [MeasurableSpace (BoundedPath (J × Time))] [BorelSpace (BoundedPath (J × Time))]
variable (D : Family Ω J) (P : Measure Ω) [IsProbabilityMeasure P] (K : Target Ω J)

noncomputable def kernel (n : ℕ) (x : Ω) (s t : J × Time) :=
  (D.N n:ℝ)⁻¹ * (D.weight n x s ⬝ᵥ (residualMatrix (D.design n x) *ᵥ D.weight n x t))

noncomputable def scaleFlag (L : ℝ) (n : ℕ) (x : Ω) (j : J) : ℝ := if |D.scale n x j|≤L then 0 else 1

noncomputable def cdfError (f : ℝ → ℝ) (n : ℕ) (x : Ω) (j : J) :=
  ⨆ t : Time, |indicatorCdf (D.order n x j) t.val-f t.val|

theorem cdf_bound (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) (n : ℕ) (x : Ω) (j : J) (t : Time) :
    |indicatorCdf (D.order n x j) t.val-f t.val| ≤ cdfError D f n x j := by
  have hc : Continuous (fun u : Time ↦ f u.val) := continuousOn_iff_continuous_domRestrict.mp hf
  obtain ⟨C,hC⟩ := (isCompact_range hc).isBounded.exists_norm_le
  apply le_ciSup _ t
  refine ⟨1+C,?_⟩
  rintro _ ⟨u,rfl⟩
  have b := indicator_cdf_bounds (D.order n x j) u.val
  exact (abs_sub _ _).trans (add_le_add (by simpa only [abs_of_nonneg b.1] using b.2) (hC _ ⟨u,rfl⟩))

/-- Regularity is required separately for each of the two column types.
The CDF discrepancy is the actual supremum on the threshold interval. -/
structure Conditions where
  gram : ∀ s t, TendstoInMeasure P (fun n x ↦ kernel D n x s t) atTop (fun x ↦ K.cov x s t)
  L : ℝ
  nonneg : 0≤L
  scales : ∀ j, D.indicator j=false → TendstoInMeasure P (fun n x ↦ scaleFlag D L n x j) atTop (fun _ ↦ 0)
  cdf : Ω → J → ℝ → ℝ
  continuous : ∀ᵐ x ∂P, ∀ j, D.indicator j=true → ContinuousOn (cdf x j) (Icc 0 1)
  uniform : ∀ j, D.indicator j=true → TendstoInMeasure P (fun n x ↦ cdfError D (cdf x j) n x j) atTop (fun _ ↦ 0)

variable (H : Conditions D P K)
include H
noncomputable def control (j : J) (n : ℕ) (x : Ω) : ℝ :=
  if D.indicator j then cdfError D (H.cdf x j) n x j else scaleFlag D H.L n x j

theorem control_cv (j : J) : TendstoInMeasure P (control D P K H j) atTop (fun _ ↦ 0) := by
  change TendstoInMeasure P (fun n x ↦ control D P K H j n x) atTop (fun _ ↦ 0)
  cases hj : D.indicator j with
  | false => simpa only [control,hj,Bool.false_eq_true,ite_false] using H.scales j hj
  | true => simpa only [control,hj,ite_true] using H.uniform j hj

theorem realized (x : Ω) (s : ℕ → ℕ) (hc : ∀ j, D.indicator j=true → ContinuousOn (H.cdf x j) (Icc 0 1))
    (h : ∀ j, Tendsto (fun n ↦ control D P K H j (s n) x) atTop (𝓝 0)) :
    (∀ j, D.indicator j=false → ∃ L≥0, ∀ᶠ n in atTop, |D.scale (s n) x j|≤L) ∧
    ∀ j, D.indicator j=true → TendstoUniformlyOn (fun n ↦ indicatorCdf (D.order (s n) x j)) (H.cdf x j) atTop (Icc 0 1) := by
  constructor
  · intro j hj; refine ⟨H.L,H.nonneg,?_⟩
    filter_upwards [(h j).eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with n hn
    by_contra hn'; simp [control,scaleFlag,hj,hn'] at hn
  · intro j hj; apply Metric.tendstoUniformlyOn_iff.mpr; intro ε he
    filter_upwards [(h j).eventually (gt_mem_nhds he)] with n hn t ht
    simpa only [Real.dist_eq,abs_sub_comm] using
      (cdf_bound D _ (hc j hj) (s n) x j ⟨t,ht⟩).trans_lt (by simpa only [control,hj,ite_true] using hn)

theorem actual_gram (i j : ℕ) : TendstoInMeasure P
    (fun n x ↦ D.experiment.row n x (K.q i) ⬝ᵥ D.experiment.row n x (K.q j)) atTop
    (fun x ↦ K.cov x (K.q i) (K.q j)) := by
  have eq n x : D.experiment.row n x (K.q i) ⬝ᵥ D.experiment.row n x (K.q j)=kernel D n x (K.q i) (K.q j) := by
    change (∑ a, D.row n x (K.q i) a * D.row n x (K.q j) a) = _
    unfold Family.row kernel
    exact OracleContrasts.gram (n:=D.N n) (K:=fun _ ↦ Fin (D.width n)) (D.design n x) _ _
  simp_rw [eq]; exact H.gram (K.q i) (K.q j)

theorem gaussian :
    (∀ᵐ x ∂P, DenseLaw K x) ∧ TendstoInMeasure P (gap K D.experiment (fun n ↦ standardNormalLaw (Fin (D.N n)))) atTop (fun _ ↦ 0) := by
  obtain ⟨q,hq⟩ := exists_surjective_nat J
  let : ∀ n, IsProbabilityMeasure (standardNormalLaw (Fin (D.N n))) := fun n ↦ standardNormalLaw_probability _
  apply converges K D.experiment P (fun n ↦ standardNormalLaw (Fin (D.N n))) (fun i ↦ control D P K H (q i)) (fun _ _ ↦ 0)
    (fun i ↦ control_cv D P K H (q i)) (actual_gram D P K H)
  · exact ae_of_all _ (fun x s _ _ gram ↦ gaussian_fidi K D.experiment x s gram)
  · filter_upwards [H.continuous] with x hc
    intro s _ good ε η he ha
    have inputs := realized D P K H x s hc (fun j ↦ by obtain ⟨i,rfl⟩ := hq j; exact good i)
    apply D.modulus x s _ (fun _ i ↦ (standard_normal_coordinate_law i).hasGaussianLaw.memLp_two)
      (fun _ ↦ SphericalLeverage.normal_iso) inputs.1 _ he ha
    intro j hj
    refine ⟨fun _ ↦ standard_normal_independent _,⟨1,by norm_num,fun n i ↦ ?_⟩,H.cdf x j,hc j hj,inputs.2 j hj⟩
    simpa using GaussianChaining.gaussian_subgaussian (standard_normal_coordinate_law i)

/-- On smooth columns the law of a fresh draw enters only through its first
two moments. A sub-Gaussian MGF bound is needed only if a column is an indicator. -/
theorem fresh (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ∫ z, z ∂μ=0) (v : ∫ z, z^2 ∂μ=1)
    (subG : ∀ j, D.indicator j=true → ∃ M>0, HasSubgaussianMGF id (Real.toNNReal (M^2)) μ)
    (diffuse : ℕ → Ω → ℝ) (diffuse_cv : TendstoInMeasure P diffuse atTop (fun _ ↦ 0))
    (diffuse_bound : ∀ n x t i, |D.row n x t i| ≤ diffuse n x) :
    (∀ᵐ x ∂P, DenseLaw K x) ∧ TendstoInMeasure P (gap K D.experiment (fun n ↦ Measure.pi fun _ : Fin (D.N n) ↦ μ)) atTop (fun _ ↦ 0) := by
  let F (n : ℕ) := Measure.pi fun _ : Fin (D.N n) ↦ μ
  let : ∀ n, IsProbabilityMeasure (F n) := fun n ↦ by dsimp [F]; infer_instance
  have law n (i : Fin (D.N n)) : HasLaw (fun z : Fin (D.N n) → ℝ ↦ z i) μ (F n) :=
    (measurePreserving_eval (fun _ : Fin (D.N n) ↦ μ) i).hasLaw
  have hi n : iIndepFun (fun i (z : Fin (D.N n) → ℝ) ↦ z i) (F n) := iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
  have sec n (i : Fin (D.N n)) : (∫ z, z i^2 ∂F n)=1 :=
    ((law n i).integral_comp (show AEStronglyMeasurable (fun z : ℝ ↦ z^2) μ by fun_prop)).trans v
  have lp n (i : Fin (D.N n)) : MemLp (fun z : Fin (D.N n) → ℝ ↦ z i) 2 (F n) := by
    apply (memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).mpr
    by_contra bad; simpa [integral_undef bad] using sec n i
  have iso n (i j : Fin (D.N n)) : (∫ z, z i*z j ∂F n)=if i=j then 1 else 0 := by
    by_cases h : i=j
    · subst j; simpa [sq] using sec n i
    · rw [ite_eq_right h,((hi n).indepFun h).integral_fun_mul_eq_mul_integral
        (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable,
        (law n i).integral_eq,(law n j).integral_eq,m,zero_mul]
  obtain ⟨q,hq⟩ := exists_surjective_nat J
  let b : ℕ → ℕ → Ω → ℝ := fun i ↦ Nat.casesOn i diffuse (fun j ↦ control D P K H (q j))
  apply converges K D.experiment P F b (fun _ _ ↦ 0)
    (fun i ↦ Nat.casesOn i diffuse_cv (fun j ↦ control_cv D P K H (q j))) (actual_gram D P K H)
  · refine ae_of_all _ (fun x s _ good gram ↦ fresh_fidi K D.experiment μ m v x s gram ?_)
    intro i ε he
    filter_upwards [(good 0).eventually (ge_mem_nhds he)] with n hn g
    exact (diffuse_bound _ _ _ _).trans hn
  · filter_upwards [H.continuous] with x hc
    intro s _ good ε η he ha
    have inputs := realized D P K H x s hc (fun j ↦ by obtain ⟨i,rfl⟩ := hq j; exact good (i+1))
    apply D.modulus x s F lp iso inputs.1 _ he ha
    intro j hj; obtain ⟨M,hM,mg⟩ := subG j hj
    refine ⟨hi,⟨M,hM,fun n i ↦ ?_⟩,H.cdf x j,hc j hj,inputs.2 j hj⟩
    apply (HasSubgaussianMGF.id_map_iff (law n i).aemeasurable).mp; rwa [(law n i).map_eq]

end P0.RandomOrderingLimit
