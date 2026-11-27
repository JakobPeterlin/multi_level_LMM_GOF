import ResidualProcesses.GridLocalisation
import ResidualProcesses.PairedSampling

/-! Cell slopes are derived from the independent Gaussian coefficient
arrays. Correlation between an intercept and its slope is unrestricted. -/

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace ResidualProcesses
namespace GaussianSlopeLaws

open ComponentRecovery SlopeActivity

variable {Ω I L C : Type*} [MeasurableSpace Ω]

/-- Heterogeneous finite sums, including deterministic zero-variance terms. -/
theorem normal_finite_sum [DecidableEq I] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : I → Ω → ℝ) (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (v : I → ℝ≥0) (hLaw : ∀ i, HasLaw (X i) (gaussianReal 0 (v i)) P) (S : Finset I) :
    HasLaw (fun ω ↦ ∑ i ∈ S, X i ω) (gaussianReal 0 (∑ i ∈ S, v i)) P := by
  induction S using Finset.induction_on with
  | empty =>
    simpa using hasLaw_dirac_of_ae_eq (P := P) (X := fun _ : Ω ↦ (0 : ℝ))
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  | @insert i S hnot ih =>
    have hind : IndepFun (fun ω ↦ ∑ j ∈ S, X j ω) (X i) P := by
      have he : (fun ω ↦ ∑ j ∈ S, X j ω)=∑ j ∈ S, X j := by
        funext ω
        simp
      rw [he]
      exact hi.indepFun_finsetSum_of_notMem hX hnot
    have h := PairedSampling.normal_add hind.symm (hLaw i) ih
    simpa only [Finset.sum_insert hnot,zero_add] using h

/-- A coordinate law follows from the Gaussian vector law and its actual
mean and variance, rather than being a cell-slope premise. -/
theorem coefficient_coordinate_law (P : Measure Ω) [IsProbabilityMeasure P]
    (b : Ω → Fin 2 → ℝ) (hG : HasGaussianLaw b P) (v : ℝ≥0)
    (hm : (∫ ω, b ω 1 ∂P)=0) (hv : Var[fun ω ↦ b ω 1; P]=(v : ℝ)) :
    HasLaw (fun ω ↦ b ω 1) (gaussianReal 0 v) P := by
  have h := hG.map_fun (ContinuousLinearMap.proj (1 : Fin 2))
  have he := h.map_eq_gaussianReal
  change P.map (fun ω ↦ b ω 1)=gaussianReal (∫ ω, b ω 1 ∂P)
    (Var[fun ω ↦ b ω 1; P]).toNNReal at he
  rw [hm,hv,Real.toNNReal_coe] at he
  exact ⟨h.aemeasurable,he⟩

variable [Fintype L] [DecidableEq L] [Fintype C] {m : L → ℕ}

/-- The primitive coefficient-vector array implies the common cell-slope
law, regardless of repeated memberships and dependencies between cells. -/
theorem full_cell_slope_law (P : Measure Ω) [IsProbabilityMeasure P]
    (b : ((l : L) × Fin (m l)) → Ω → Fin 2 → ℝ)
    (hb : ∀ i, Measurable (b i)) (hi : iIndepFun b P)
    (hG : ∀ i, HasGaussianLaw (b i) P) (v : L → ℝ≥0)
    (hm : ∀ i, (∫ ω, b i ω 1 ∂P)=0)
    (hv : ∀ i, Var[fun ω ↦ b i ω 1; P]=(v i.1 : ℝ))
    (g : (l : L) → C → Fin (m l)) (β : ℝ) (c : C) :
    HasLaw (fun ω ↦ coefficient g univ β (fun l k ↦ b ⟨l,k⟩ ω 1) c)
      (gaussianReal β (∑ l, v l)) P := by
  have hinj : Function.Injective (fun l : L ↦ (⟨l,g l c⟩ : (l : L) × Fin (m l))) := by
    intro l k h
    exact congrArg Sigma.fst h
  have hind := (hi.precomp hinj).comp (fun _ ↦ fun z : Fin 2 → ℝ ↦ z 1)
    (fun _ ↦ measurable_pi_apply _)
  have hmeas (l : L) : Measurable (fun ω ↦ b ⟨l,g l c⟩ ω 1) :=
    (measurable_pi_apply _).comp (hb _)
  have hsum := normal_finite_sum P (fun l ω ↦ b ⟨l,g l c⟩ ω 1) hmeas hind v
    (fun l ↦ coefficient_coordinate_law P (b ⟨l,g l c⟩) (hG _) (v l) (hm _) (hv _)) univ
  simpa only [coefficient,zero_add] using gaussianReal_const_add hsum β

/-- Weighted sums of primitive independent normal coordinates. -/
theorem weighted_slope_law [Fintype I] [DecidableEq I]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : I → Ω → ℝ)
    (hX : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (v w : I → ℝ≥0) (hLaw : ∀ i, HasLaw (X i) (gaussianReal 0 (v i)) P) (β : ℝ) :
    HasLaw (fun ω ↦ β+∑ i, (w i : ℝ)*X i ω)
      (gaussianReal β (∑ i, (w i)^2*v i)) P := by
  have hind := hi.comp (fun i ↦ fun x : ℝ ↦ (w i : ℝ)*x) (fun _ ↦ by fun_prop)
  have hmeas i : Measurable (fun ω ↦ (w i : ℝ)*X i ω) := measurable_const.mul (hX i)
  have hl i : HasLaw (fun ω ↦ (w i : ℝ)*X i ω) (gaussianReal 0 ((w i)^2*v i)) P := by
    have h := gaussianReal_const_mul (hLaw i) (w i : ℝ)
    have hw : (NNReal.mk ((w i : ℝ)^2) (sq_nonneg _))=(w i)^2 := by
      apply NNReal.coe_injective
      simp
    simpa only [mul_zero,hw] using h
  have hs := normal_finite_sum P _ hmeas hind _ hl univ
  simpa using gaussianReal_const_add hs β

noncomputable def targetWeight (g : (l : L) → C → Fin (m l)) (S : Finset L) (c : C)
    (i : (l : L) × Fin (m l)) : ℝ≥0 :=
  if i.1 ∈ S then (if i.2=g i.1 c then 1 else 0) else 1/(m i.1 : ℝ≥0)

/-- The centered partial target is a weighted sum of the original slope
coefficients, including the omitted groups' finite sample means. -/
theorem partial_target_sum (g : (l : L) → C → Fin (m l)) (S : Finset L) (c : C)
    (β : ℝ) (b : (l : L) → Fin (m l) → ℝ) :
    target g S β b c=β+∑ i : (l : L) × Fin (m l), (targetWeight g S c i : ℝ)*b i.1 i.2 := by
  classical
  rw [target_eq,coefficient,Fintype.sum_sigma]
  have hsum (l : L) : (∑ k : Fin (m l), (targetWeight g S c ⟨l,k⟩ : ℝ)*b l k)=
      if l ∈ S then b l (g l c) else ComponentRecovery.average (b l) := by
    by_cases hl : l ∈ S
    · simp only [targetWeight,if_pos hl,apply_ite,NNReal.coe_one,NNReal.coe_zero,
        ite_mul,one_mul,zero_mul]
      simp
    · simp only [targetWeight,if_neg hl,NNReal.coe_div,NNReal.coe_one,NNReal.coe_natCast,
        ← Finset.mul_sum,ComponentRecovery.average,Fintype.card_fin]
      ring
  simp_rw [hsum]
  rw [Finset.sum_ite]
  have hf : univ.filter (fun l ↦ l ∉ S)=univ \ S := by ext; simp
  rw [hf]
  simp [add_assoc]

/-- The variance of the centered partial target is derived exactly. -/
theorem partial_target_variance (g : (l : L) → C → Fin (m l)) (S : Finset L)
    (c : C) (v : L → ℝ≥0) (hm : ∀ l, 0 < m l) :
    (∑ i : (l : L) × Fin (m l), (targetWeight g S c i)^2*v i.1)=
      (∑ l ∈ S, v l)+∑ l ∈ univ \ S, v l/(m l : ℝ≥0) := by
  classical
  rw [Fintype.sum_sigma]
  have hsum (l : L) : (∑ k : Fin (m l), (targetWeight g S c ⟨l,k⟩)^2*v l)=
      if l ∈ S then v l else v l/(m l : ℝ≥0) := by
    by_cases hl : l ∈ S
    · simp [targetWeight,hl]
    · have hm0 : (m l : ℝ≥0) ≠ 0 := by exact_mod_cast (hm l).ne'
      simp [targetWeight,hl]
      field_simp
  simp_rw [hsum]
  rw [Finset.sum_ite]
  have hf : univ.filter (fun l ↦ l ∉ S)=univ \ S := by ext; simp
  rw [hf]
  simp

/-- The actual centered level-specific slope target is Gaussian, with the
finite-group omitted-mean correction included in its variance. -/
theorem partial_cell_slope_law (P : Measure Ω) [IsProbabilityMeasure P]
    (b : ((l : L) × Fin (m l)) → Ω → Fin 2 → ℝ)
    (hb : ∀ i, Measurable (b i)) (hi : iIndepFun b P)
    (hG : ∀ i, HasGaussianLaw (b i) P) (v : L → ℝ≥0)
    (hbmean : ∀ i, (∫ ω, b i ω 1 ∂P)=0)
    (hv : ∀ i, Var[fun ω ↦ b i ω 1; P]=(v i.1 : ℝ)) (hm : ∀ l, 0 < m l)
    (g : (l : L) → C → Fin (m l)) (S : Finset L) (β : ℝ) (c : C) :
    HasLaw (fun ω ↦ target g S β (fun l k ↦ b ⟨l,k⟩ ω 1) c)
      (gaussianReal β ((∑ l ∈ S, v l)+∑ l ∈ univ \ S, v l/(m l : ℝ≥0))) P := by
  have hind := hi.comp (fun _ ↦ fun z : Fin 2 → ℝ ↦ z 1) (fun _ ↦ measurable_pi_apply _)
  have hmeas i : Measurable (fun ω ↦ b i ω 1) := (measurable_pi_apply _).comp (hb i)
  have h := weighted_slope_law P (fun i ω ↦ b i ω 1) hmeas hind (fun i ↦ v i.1)
    (targetWeight g S c) (fun i ↦ coefficient_coordinate_law P (b i) (hG i) (v i.1) (hbmean i) (hv i)) β
  rw [partial_target_variance g S c v hm] at h
  convert h using 1
  funext ω
  exact partial_target_sum g S c β (fun l k ↦ b ⟨l,k⟩ ω 1)

/-- Gaussian coefficient vectors imply the full-ordering slope-activity
condition, with fixed or growing group counts and arbitrary cell weights. -/
theorem full_slope_activity (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (m : ℕ → L → ℕ) (c : ℕ → ℕ)
    (b : (n : ℕ) → ((l : L) × Fin (m n l)) → Ω → Fin 2 → ℝ)
    (hb : ∀ n i, Measurable (b n i)) (hi : ∀ n, iIndepFun (b n) (P n))
    (hG : ∀ n i, HasGaussianLaw (b n i) (P n)) (v : L → ℝ≥0)
    (hbmean : ∀ n i, (∫ ω, b n i ω 1 ∂P n)=0)
    (hv : ∀ n i, Var[fun ω ↦ b n i ω 1; P n]=(v i.1 : ℝ))
    (g : (n : ℕ) → (l : L) → Fin (c n) → Fin (m n l)) (β : ℝ)
    (hactive : β ≠ 0 ∨ (∑ l, v l) ≠ 0)
    (p : (n : ℕ) → Fin (c n) → ℝ) (hmass : ∀ n, ∑ j, p n j=1) :
    Activity P c p (fun n ω j ↦ coefficient (g n) univ β (fun l k ↦ b n ⟨l,k⟩ ω 1) j) := by
  apply activity_of_gaussian_marginals P β (∑ l, v l) hactive c p hmass
  intro n j
  exact full_cell_slope_law (P n) (b n) (hb n) (hi n) (hG n) v (hbmean n) (hv n) (g n) β j

end GaussianSlopeLaws
end ResidualProcesses
