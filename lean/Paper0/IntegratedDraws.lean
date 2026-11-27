import Paper0.IntegratedSignal
import Paper0.FittedDrawMoments

/-! Conditional root CvM bounds for any probability measure on the
thresholds at the fitted data. This includes empirical probability masses. -/
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal
namespace P0.IntegratedDraws
open ResidualProcesses GeneralProjection FittedDrawMoments
variable {A T : Type*} [MeasurableSpace A] [MeasurableSpace T]

theorem moment (P : Measure A) [IsProbabilityMeasure P] (Q : Measure T) [IsProbabilityMeasure Q]
    (f : T → A → ℝ) (mf : Measurable (Function.uncurry f)) {C : ℝ}
    (h : ∀ t, Integrable (fun a ↦ (f t a)^2) P ∧ (∫ a, (f t a)^2 ∂P)≤C) :
    let e := fun a ↦ ∫ t, (f t a)^2 ∂Q
    Integrable e P ∧ (∫ a, e a ∂P)≤C := by
  intro e
  let F := fun z : T × A ↦ (f z.1 z.2)^2
  have mF : Measurable F := mf.pow_const 2
  have hi : Integrable F (Q.prod P) := by
    apply (integrable_prod_iff mF.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun t ↦ (h t).1),?_⟩
    have m := mF.norm.stronglyMeasurable.integral_prod_right' (ν:=P)
    apply Integrable.mono' (integrable_const C) m.aestronglyMeasurable
    apply ae_of_all; intro t
    change |∫ a, |(f t a)^2| ∂P| ≤ C
    simp_rw [abs_of_nonneg (sq_nonneg (f t _))]
    rw [abs_of_nonneg (integral_nonneg (fun a : A ↦ sq_nonneg (f t a)))]
    exact (h t).2
  constructor
  · exact hi.integral_prod_right
  · change (∫ a, ∫ t, F (t,a) ∂Q ∂P) ≤ C
    rw [← integral_prod_symm F hi,integral_prod F hi]
    exact (integral_mono hi.integral_prod_left (integrable_const C) (fun t ↦ (h t).2)).trans_eq (by simp)

theorem tail (P : Measure A) [IsProbabilityMeasure P] (Q : Measure T) [IsProbabilityMeasure Q]
    (f : T → A → ℝ) (mf : Measurable (Function.uncurry f)) {C : ℝ}
    (h : ∀ t, Integrable (fun a ↦ (f t a)^2) P ∧ (∫ a, (f t a)^2 ∂P)≤C)
    {b : ℝ} (hb : 0<b) :
    P.real {a | b ≤ IntegratedSignal.root Q (fun t ↦ f t a)} ≤ C/b^2 := by
  obtain ⟨integ,bound⟩ := moment P Q f mf h
  have pos a : 0≤ ∫ t, (f t a)^2 ∂Q := integral_nonneg (fun _ ↦ sq_nonneg _)
  have mark := mul_meas_ge_le_integral_of_nonneg (ae_of_all P pos) integ (b^2)
  rw [le_div_iff₀ (sq_pos_of_pos hb),mul_comm]
  apply (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg b)).trans (mark.trans bound)
  intro a ha
  exact (Real.le_sqrt hb.le (pos a)).mp ha

theorem units {n : ℕ} {J L : Type*} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    {I : J → Type*} [∀ j,Fintype (I j)]
    (P : Measure A) [IsProbabilityMeasure P] (Q : Measure T) [IsProbabilityMeasure Q]
    (G : Matrix (Fin n) L ℝ) (ids : (Σ j,I j) ≃ Fin n) (g : Fin n → ℝ)
    (draw : A → J → ℝ) (md : Measurable draw) (w : T → Fin n → ℝ) (mw : Measurable w)
    (hw : ∀ t i, 0≤w t i ∧ w t i≤1)
    (lp : ∀ j, MemLp (fun a ↦ draw a j) 2 P)
    (iso : ∀ i j, (∫ a, draw a i*draw a j ∂P)=if i=j then 1 else 0)
    {D : ℝ} (hD : 0≤D) (bound : ∀ j, ∑ i, (g (ids ⟨j,i⟩))^2 ≤ D)
    (hn : 0<n) {c : ℝ} (hc : 0<c) :
    P.real {a | c*Real.sqrt n ≤ IntegratedSignal.root Q (fun t ↦ (Real.sqrt n)⁻¹*(w t ⬝ᵥ projected G ids g draw a))} ≤ D/(c^2*n) := by
  have nn : 0<(n:ℝ) := by exact_mod_cast hn
  have m : Measurable (fun p : T × A ↦ (Real.sqrt n)⁻¹*(w p.1 ⬝ᵥ projected G ids g draw p.2)) := by
    unfold projected mulVec dotProduct; fun_prop
  have h t := contrast_moment G ids g draw lp iso hD bound (w t)
  have en t : (∑ i, (w t i)^2) ≤ (n:ℝ) := by
    have hh i : (w t i)^2≤1 := by nlinarith [(hw t i).1,(hw t i).2,mul_nonneg (hw t i).1 (sub_nonneg.mpr (hw t i).2)]
    simpa using sum_le_sum (s:=univ) (fun i _ ↦ hh i)
  have res := tail P Q (fun t a ↦ (Real.sqrt n)⁻¹*(w t ⬝ᵥ projected G ids g draw a)) m (C:=D) (fun t ↦ by
    simp only [mul_pow,inv_pow,Real.sq_sqrt nn.le]
    refine ⟨(h t).1.const_mul _,?_⟩
    rw [integral_const_mul]
    have z := (h t).2.trans (mul_le_mul_of_nonneg_left (en t) hD)
    calc _ ≤ (n:ℝ)⁻¹*(D*n) := by gcongr
         _ = _ := by field_simp) (b:=c*Real.sqrt n) (mul_pos hc (Real.sqrt_pos.mpr nn))
  simpa only [mul_pow,Real.sq_sqrt nn.le] using res
end P0.IntegratedDraws
