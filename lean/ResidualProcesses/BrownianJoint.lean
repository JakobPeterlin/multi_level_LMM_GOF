import ResidualProcesses.BrownianProperties
import ResidualProcesses.ProductSampling

/-! The oracle process and the two fixed-effect limits on one explicitly
constructed probability space. The pair-difference score uses the same
Brownian endpoint as the indicator process. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal BigOperators Real

namespace ResidualProcesses
namespace BrownianJoint

open BrownianProperties

noncomputable def markedCandidate {ι : Type*} (σ : ℝ) (l r : ι → Time)
    (f : Time → ℝ) : Option ι → ℝ
  | none => σ*f endpoint
  | some i => (f (l i)-f (r i))/2

noncomputable def jointCandidate {ι : Type*} (σ : ℝ) (l r : ι → Time)
    (f : Time → ℝ) (z : ℝ) : Option (Option ι) → ℝ
  | none => z
  | some i => markedCandidate σ l r f i

theorem marked_candidate_measurable {ι : Type*} (σ : ℝ) (l r : ι → Time) (i : Option ι) :
    Measurable (fun f : Time → ℝ ↦ markedCandidate σ l r f i) := by
  cases i with
  | none => change Measurable (fun f : Time → ℝ ↦ σ*f endpoint); fun_prop
  | some i => change Measurable (fun f : Time → ℝ ↦ (f (l i)-f (r i))/2); fun_prop

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y : Ω → Time → ℝ}

theorem marked_projection_gaussian (h : HasBrownianLaws Y P)
    (d : ℕ) (l r : Fin d → Time) (σ : ℝ) (a : Option (Fin d) → ℝ) :
    HasGaussianLaw (fun ω ↦ ∑ i, a i*markedCandidate σ l r (Y ω) i) P := by
  have hg := (h (d+d+1) (Fin.cons endpoint (Fin.append l r))
    (Fin.cons (a none*σ)
      (Fin.append (fun i ↦ a (some i)/2) (fun i ↦ -(a (some i)/2))))).hasGaussianLaw
  convert hg using 1
  funext ω
  simp only [Fintype.sum_option,markedCandidate,Fin.sum_univ_succ,Fin.cons_zero,
    Fin.cons_succ,Fin.sum_univ_add,Fin.append_left,Fin.append_right,neg_mul,sum_neg_distrib]
  rw [← sub_eq_add_neg,← sum_sub_distrib]
  congr 1
  · ring
  · apply sum_congr rfl
    intro i hi
    ring

theorem marked_mean [IsProbabilityMeasure P] (h : HasBrownianLaws Y P)
    {ι : Type*} (l r : ι → Time) (σ : ℝ) (i : Option ι) :
    (∫ ω, markedCandidate σ l r (Y ω) i ∂P) = 0 := by
  cases i with
  | none => simp [markedCandidate,integral_const_mul,eval_mean h]
  | some i =>
    change (∫ ω, (Y ω (l i)-Y ω (r i))/2 ∂P) = 0
    rw [integral_div,integral_sub (eval_law h _).hasGaussianLaw.integrable
      (eval_law h _).hasGaussianLaw.integrable,eval_mean h,eval_mean h]
    norm_num

theorem marked_memLp [IsProbabilityMeasure P] (h : HasBrownianLaws Y P)
    {ι : Type*} (l r : ι → Time) (σ : ℝ) (i : Option ι) :
    MemLp (fun ω ↦ markedCandidate σ l r (Y ω) i) 2 P := by
  cases i with
  | none => exact (eval_law h endpoint).hasGaussianLaw.memLp_two.const_mul σ
  | some i =>
    simpa only [markedCandidate,Pi.sub_apply,div_eq_mul_inv] using ((eval_law h (l i)).hasGaussianLaw.memLp_two.sub
      (eval_law h (r i)).hasGaussianLaw.memLp_two).mul_const (2:ℝ)⁻¹

theorem endpoint_increment_covariance [IsProbabilityMeasure P]
    (h : HasBrownianLaws Y P) (l r : Time) (σ : ℝ) :
    cov[fun ω ↦ σ*Y ω endpoint,fun ω ↦ (Y ω l-Y ω r)/2;P] =
      σ*(l.val-r.val)/2 := by
  have hlp (t : Time) := (eval_law h t).hasGaussianLaw.memLp_two
  simp only [div_eq_mul_inv,covariance_const_mul_left,covariance_mul_const_right]
  rw [covariance_fun_sub_right (hlp endpoint) (hlp l) (hlp r)]
  simp only [eval_covariance h,endpoint,min_eq_right l.property.2,min_eq_right r.property.2]

theorem joint_projection_gaussian [IsProbabilityMeasure P]
    (h : HasBrownianLaws Y P)
    (T : Ω → ℝ) (hT : HasGaussianLaw T P) (hi : IndepFun T Y P)
    (d : ℕ) (l r : Fin d → Time) (σ : ℝ) (a : Option (Option (Fin d)) → ℝ) :
    HasGaussianLaw (fun ω ↦ ∑ i, a i*jointCandidate σ l r (Y ω) (T ω) i) P := by
  let f : (Time → ℝ) → ℝ := fun y ↦ ∑ i, a (some i)*markedCandidate σ l r y i
  have hf : Measurable f := by
    apply Finset.measurable_sum
    intro i hi
    apply Measurable.const_mul
    cases i with
    | none =>
      change Measurable (fun y : Time → ℝ ↦ σ*y endpoint)
      fun_prop
    | some i =>
      change Measurable (fun y : Time → ℝ ↦ (y (l i)-y (r i))/2)
      fun_prop
  have hG := marked_projection_gaussian h d l r σ (fun i ↦ a (some i))
  have hind := hi.comp (measurable_id.const_mul (a none)) hf
  have hTG : HasGaussianLaw (fun ω ↦ a none*T ω) P := by
    simpa only [smul_eq_mul] using hT.fun_smul (a none)
  have hh := (hind.hasGaussianLaw hTG hG).fun_add
  simpa only [Fintype.sum_option,jointCandidate] using hh

/-- Brownian paths and an independent Gaussian score are constructed
on a product probability space. No joint Gaussian limit is assumed. -/
theorem exists_brownian_independent_normal (v : ℝ≥0) :
    ∃ (P : Measure ((ℕ → ℝ) × ℝ)) (Y : ((ℕ → ℝ) × ℝ) → C(Time,ℝ))
      (T : ((ℕ → ℝ) × ℝ) → ℝ),
      IsProbabilityMeasure P ∧ Measurable Y ∧ Measurable T ∧
      HasBrownianLaws (fun ω t ↦ Y ω t) P ∧ HasLaw T (gaussianReal 0 v) P ∧
      IndepFun T (fun ω t ↦ Y ω t) P := by
  obtain ⟨P,Y,hP,hY,hB⟩ := BrownianConstruction.exists_continuous_brownian
  let := hP
  let Q := P.prod (gaussianReal 0 v)
  have hf := (measurePreserving_fst (μ := P) (ν := gaussianReal 0 v)).hasLaw
  have hs := (measurePreserving_snd (μ := P) (ν := gaussianReal 0 v)).hasLaw
  refine ⟨Q,fun p ↦ Y p.1,Prod.snd,inferInstance,hY.comp measurable_fst,
    measurable_snd,?_,hs,?_⟩
  · intro d t a
    exact (hB d t a).comp hf
  · exact (indepFun_prod (Measurable.of_eval fun t ↦
      (continuous_eval_const t).measurable.comp hY) measurable_id).symm

end BrownianJoint
end ResidualProcesses
