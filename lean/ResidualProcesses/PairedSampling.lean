import ResidualProcesses.ProductSampling

/-! Derive the paired example's sampling laws from its independent
random intercepts and observation errors, before invoking any estimator
or empirical-process result. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace PairedSampling

/-- Coordinates 0, 1, 2 are the random intercept and the two errors. -/
noncomputable def pairMean (a : ℝ) (x : Fin 3 → ℝ) : ℝ := a+(x 0+(x 1+x 2)/2)
noncomputable def pairDifference (β : ℝ) (x : Fin 3 → ℝ) : ℝ := β+(x 1-x 2)/2

theorem observation_transformation (a β : ℝ) (x : Fin 3 → ℝ) :
    ((a+β+x 0+x 1)+(a-β+x 0+x 2))/2 = pairMean a x ∧
    ((a+β+x 0+x 1)-(a-β+x 0+x 2))/2 = pairDifference β x := by
  constructor <;> dsimp [pairMean,pairDifference] <;> ring

/-- A sum of independent normals has the convolution law, as a HasLaw
statement usable in subsequent transformations. -/
theorem normal_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {a b : ℝ} {v w : ℝ≥0}
    (hi : IndepFun X Y P) (hX : HasLaw X (gaussianReal a v) P)
    (hY : HasLaw Y (gaussianReal b w) P) :
    HasLaw (fun ω ↦ X ω+Y ω) (gaussianReal (a+b) (v+w)) P :=
  ⟨hX.aemeasurable.add hY.aemeasurable,gaussianReal_add_gaussianReal_of_indepFun hi hX hY⟩

/-- Equal error variances make the transformed pair independent; its
marginal variances are derived from the three primitive Gaussian laws. -/
theorem one_pair_laws
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin 3 → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (b e : ℝ≥0) (hB : HasLaw (X 0) (gaussianReal 0 b) P)
    (hplus : HasLaw (X 1) (gaussianReal 0 e) P)
    (hminus : HasLaw (X 2) (gaussianReal 0 e) P) (a β : ℝ) :
    HasLaw (fun ω ↦ pairMean a (fun i ↦ X i ω)) (gaussianReal a (b+e/2)) P ∧
    HasLaw (fun ω ↦ pairDifference β (fun i ↦ X i ω)) (gaussianReal β (e/2)) P ∧
    IndepFun (fun ω ↦ pairMean a (fun i ↦ X i ω))
      (fun ω ↦ pairDifference β (fun i ↦ X i ω)) P := by
  let A := fun ω ↦ (X 1 ω+X 2 ω)/2
  let D := fun ω ↦ (X 1 ω-X 2 ω)/2
  have h12 : IndepFun (X 1) (X 2) P := hi.indepFun (by decide)
  have hA : HasLaw A (gaussianReal 0 (e/2)) P := by
    have h := gaussianReal_const_mul (normal_add h12 hplus hminus) (1/2:ℝ)
    convert h using 1
    · funext ω; dsimp [A]; ring
    · congr 1
      · ring
      · ext; simp only [NNReal.coe_mul,NNReal.coe_mk,NNReal.coe_add,NNReal.coe_div,NNReal.coe_ofNat]; ring
  have hD : HasLaw D (gaussianReal 0 (e/2)) P := by
    have hn := gaussianReal_neg hminus
    have hsum := normal_add (h12.comp measurable_id measurable_neg) hplus hn
    have h := gaussianReal_const_mul hsum (1/2:ℝ)
    convert h using 1
    · funext ω; dsimp [D]; ring
    · congr 1
      · ring
      · ext; simp only [NNReal.coe_mul,NNReal.coe_mk,NNReal.coe_add,NNReal.coe_div,NNReal.coe_ofNat]; ring
  have hpairB := (hi.indepFun_prodMk hX 1 2 0 (by decide) (by decide)).symm
  have hBA : IndepFun (X 0) A P := hpairB.comp measurable_id (show Measurable (fun z : ℝ × ℝ ↦ (z.1+z.2)/2) by fun_prop)
  have hBD : IndepFun (X 0) D P := hpairB.comp measurable_id (show Measurable (fun z : ℝ × ℝ ↦ (z.1-z.2)/2) by fun_prop)
  have hAD : IndepFun A D P := Probability.gaussian_average_difference_independent
    (h12.hasGaussianLaw hplus.hasGaussianLaw hminus.hasGaussianLaw) (by
      rw [hplus.variance_eq,hminus.variance_eq])
  have hsum : HasLaw (fun ω ↦ X 0 ω+A ω) (gaussianReal 0 (b+e/2)) P := by
    simpa only [zero_add] using normal_add hBA hB hA
  refine ⟨by simpa only [zero_add,pairMean,A] using gaussianReal_const_add hsum a,
    by simpa only [zero_add,pairDifference,D] using gaussianReal_const_add hD β,?_⟩
  have hG : ∀ i, HasGaussianLaw (X i) P := by
    intro i
    fin_cases i
    · exact hB.hasGaussianLaw
    · exact hplus.hasGaussianLaw
    · exact hminus.hasGaussianLaw
  let eval (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ := eval 0+(1/2:ℝ) • (eval 1+eval 2)
  let R : (Fin 3 → ℝ) →L[ℝ] ℝ := (1/2:ℝ) • (eval 1-eval 2)
  have hjoint : HasGaussianLaw (fun ω ↦ (X 0 ω+A ω,D ω)) P := by
    convert (hi.hasGaussianLaw hG).map_fun (L.prod R) using 1
    funext ω
    apply Prod.ext <;> simp only [L,R,eval,A,D,ContinuousLinearMap.prod_apply,
      add_apply,sub_apply,smul_apply,
      ContinuousLinearMap.proj_apply,smul_eq_mul] <;> ring
  have hcov : cov[fun ω ↦ X 0 ω+A ω,D; P] = 0 := by
    change cov[X 0+A,D; P] = 0
    rw [covariance_add_left hB.hasGaussianLaw.memLp_two hA.hasGaussianLaw.memLp_two
      hD.hasGaussianLaw.memLp_two,
      hBD.covariance_eq_zero hB.hasGaussianLaw.memLp_two hD.hasGaussianLaw.memLp_two,
      hAD.covariance_eq_zero hA.hasGaussianLaw.memLp_two hD.hasGaussianLaw.memLp_two,add_zero]
  exact (hjoint.indepFun_of_covariance_eq_zero hcov).comp
    (measurable_const.add measurable_id) (measurable_const.add measurable_id)

/-- The two complete transformed samples are independent iid Gaussian
sequences. The only independence input concerns the original primitive
random intercepts and errors indexed by group and component. -/
theorem original_array_sampling_laws
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ × Fin 3 → Ω → ℝ) (hX : ∀ p, Measurable (X p)) (hi : iIndepFun X P)
    (b e : ℝ≥0) (hB : ∀ j, HasLaw (X (j,0)) (gaussianReal 0 b) P)
    (hplus : ∀ j, HasLaw (X (j,1)) (gaussianReal 0 e) P)
    (hminus : ∀ j, HasLaw (X (j,2)) (gaussianReal 0 e) P) (a β : ℝ) :
    let M := fun j ω ↦ pairMean a (fun i ↦ X (j,i) ω)
    let D := fun j ω ↦ pairDifference β (fun i ↦ X (j,i) ω)
    (∀ j, HasLaw (M j) (gaussianReal a (b+e/2)) P) ∧
    (∀ j, HasLaw (D j) (gaussianReal β (e/2)) P) ∧
    iIndepFun M P ∧ iIndepFun D P ∧
    IndepFun (fun ω j ↦ M j ω) (fun ω j ↦ D j ω) P := by
  dsimp only
  have hrow := ProductSampling.independent_rows X hX hi
  have hm : Measurable (pairMean a) := by unfold pairMean; fun_prop
  have hd : Measurable (pairDifference β) := by unfold pairDifference; fun_prop
  have hp (j : ℕ) := one_pair_laws (fun i ↦ X (j,i)) (fun i ↦ hX (j,i))
    (hi.precomp (fun _ _ h ↦ (Prod.mk.inj h).2)) b e (hB j) (hplus j) (hminus j) a β
  have hip := hrow.comp (fun _ x ↦ (pairMean a x,pairDifference β x)) (fun _ ↦ hm.prodMk hd)
  refine ⟨fun j ↦ (hp j).1,fun j ↦ (hp j).2.1,
    hrow.comp (fun _ ↦ pairMean a) (fun _ ↦ hm),
    hrow.comp (fun _ ↦ pairDifference β) (fun _ ↦ hd),?_⟩
  exact ProductSampling.independent_processes_of_pairs _ _
    (fun j ↦ hm.comp (.of_eval fun i ↦ hX (j,i)))
    (fun j ↦ hd.comp (.of_eval fun i ↦ hX (j,i))) hip (fun j ↦ (hp j).2.2)

end PairedSampling
end ResidualProcesses
