import Paper0.BalancedUnitMoments
import Paper0.RepeatedLayout

/-! A unit may consist of several complete profiles. The unit score uses
only errors inside that unit. For independent observation errors the
largest fraction of observations in a unit controls the fourth moments. -/
open MeasureTheory ProbabilityTheory Matrix Finset
namespace P0.GroupedProfiles
open ResidualProcesses GeneralProjection RepeatedLayout
variable {I U G D L Ω : Type*} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
  [Fintype G] [DecidableEq G] [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L] [MeasurableSpace Ω]

theorem observed (groups : Finset G) (x f : D → ℝ) (load : G → L → ℝ) (b : Bool ⊕ L → ℝ)
    (e : G × D → ℝ) :
    let A := design x load
    (∑ g ∈ groups, ∑ h, (residualMatrix A *ᵥ (fun p ↦ f p.2)) (g,h) *
      (residualMatrix A *ᵥ (A *ᵥ b+e)) (g,h)) = ∑ g ∈ groups, ∑ h, contrast x f h*e (g,h) := by
  exact sum_congr rfl (fun g _ ↦ RepeatedLayout.observed x f load b e g)

omit [DecidableEq I] in
theorem size_bound (unit : I → U) (w : I → ℝ) (K n h : ℝ) (hn : 0<n) (hK : 0≤K) (nw : ∀ i, (w i)^2≤K) (N : (Fintype.card I:ℝ)=n)
    (largest : ∀ u, ((univ.filter (fun i ↦ unit i=u)).card:ℝ)/n≤h) :
    let a := fun u i ↦ if unit i=u then w i/Real.sqrt n else 0
    (∀ u, ∑ i, (a u i)^2≤h*K) ∧ (∑ u, ∑ i, (a u i)^2)≤K := by
  intro a
  have per (u : U) : (∑ i, (a u i)^2)=(∑ i ∈ univ.filter (fun i ↦ unit i=u), (w i)^2)/n := by
    rw [sum_div,sum_filter]; apply sum_congr rfl; intro i _
    by_cases h : unit i=u <;> simp [a,h,div_pow,Real.sq_sqrt hn.le]
  have sum_le (s : Finset I) : (∑ i ∈ s, (w i)^2)≤(s.card:ℝ)*K :=
    (sum_le_sum (fun i _ ↦ nw i)).trans_eq (by simp)
  constructor
  · intro u; rw [per]
    calc _ ≤ _ := div_le_div_of_nonneg_right (sum_le _) hn.le
         _ = (_/n)*K := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (largest u) hK
  · simp_rw [per, sum_filter]
    rw [← sum_div,sum_comm]
    simp only [sum_ite_eq,mem_univ,ite_true]
    apply (div_le_div_of_nonneg_right (sum_le univ) hn.le).trans
    simp [N,hn.ne']

theorem fourth_sum (unit : I → U) (w : I → ℝ) (K n h : ℝ) (hn : 0<n) (hK : 0≤K) (hh : 0≤h)
    (nw : ∀ i, (w i)^2≤K) (N : (Fintype.card I:ℝ)=n)
    (largest : ∀ u, ((univ.filter (fun i ↦ unit i=u)).card:ℝ)/n≤h)
    (P : Measure Ω) [IsProbabilityMeasure P] (e : I → Ω → ℝ) (me : ∀ i, Measurable (e i))
    (ind : iIndepFun e P) (int : ∀ i, Integrable (fun z ↦ e i z^4) P)
    (mean : ∀ i, ∫ z, e i z ∂P=0) (v M : ℝ) (hM : 0≤M) (var : ∀ i, ∫ z, e i z^2 ∂P=v)
    (m4 : ∀ i, ∫ z, e i z^4 ∂P≤M) :
    let a := fun u i ↦ if unit i=u then w i/Real.sqrt n else 0
    (∑ u, ∫ z,(∑ i,a u i*e i z)^4 ∂P) ≤ ((8*M+10*v^2)*K^2)*h := by
  intro a
  obtain ⟨hu,ht⟩ := size_bound unit w K n h hn hK nw N largest
  exact (BalancedUnitMoments.partition P e me ind int mean v M hM var m4 a (h*K) K (mul_nonneg hh hK) hu ht).trans_eq (by ring)
end P0.GroupedProfiles
