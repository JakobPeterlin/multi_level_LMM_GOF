import Paper0.PrefixMoment
import ResidualProcesses.RandomInterceptVerification

/-! Conditional second moments of the actual secondary processes under an
alternative. Fix the fit and number the observations in fitted order. A
bijection records the partition into units, including unequal unit sizes. -/
open Matrix Finset MeasureTheory
open scoped ENNReal
namespace P0.FittedDrawMoments
open ResidualProcesses GeneralProjection PrefixMoment
variable {n : ℕ} {J L : Type*} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
  {I : J → Type*} [∀ j, Fintype (I j)]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

def padded (v : Fin n → ℝ) (i : ℕ) := if h : i<n then v ⟨i,h⟩ else 0

def block (n a k : ℕ) (i : Fin n) : ℝ := if a ≤ i.val ∧ i.val<a+k then 1 else 0

theorem partial_eq (v : Fin n → ℝ) (a k : ℕ) :
    partialSum (padded v) a k = block n a k ⬝ᵥ v := by
  induction k with
  | zero => simp [partialSum,block,dotProduct,show ∀ i : Fin n, ¬(a ≤ i.val ∧ i.val<a) by intro i; omega]
  | succ k ih =>
    have add (i : Fin n) : block n a (k+1) i = block n a k i + (if i.val=a+k then 1 else 0) := by
      unfold block
      split_ifs <;> norm_num <;> omega
    simp only [partialSum,sum_range_succ] at ih ⊢
    rw [ih]; simp only [dotProduct,add,add_mul,sum_add_distrib]
    congr 1
    by_cases h : a+k<n
    · let j : Fin n := ⟨a+k,h⟩
      have e (i : Fin n) : i.val=a+k ↔ i=j := ⟨fun h ↦ Fin.ext h,fun h ↦ congrArg Fin.val h⟩
      simp [e,j,padded,h,ite_mul]
    · have ne (i : Fin n) : i.val≠a+k := by omega
      simp [padded,h,ne]

variable (G : Matrix (Fin n) L ℝ) (units : (Σ j,I j) ≃ Fin n) (g : Fin n → ℝ)
    (draw : Ω → J → ℝ)

/-- Reordering only renumbers the fitted design and the stored residuals. -/
noncomputable def projected (ω : Ω) : Fin n → ℝ :=
  residualMatrix G *ᵥ (fun i ↦ g i*draw ω (units.symm i).1)

theorem score_eq (w : Fin n → ℝ) (ω : Ω) :
    w ⬝ᵥ projected G units g draw ω =
    ProfileValidity.contrast (fun j ↦ ∑ i, (residualMatrix G *ᵥ w) (units ⟨j,i⟩)*g (units ⟨j,i⟩)) (draw ω) := by
  rw [projected,dotProduct_mulVec,← mulVec_transpose,residual_matrix_symmetric]
  unfold ProfileValidity.contrast dotProduct
  rw [← units.sum_comp,Fintype.sum_sigma]
  simp only [Equiv.symm_apply_apply,sum_mul,mul_assoc]

variable (lp : ∀ i, MemLp (fun ω ↦ draw ω i) 2 P)
    (iso : ∀ i j, (∫ ω, draw ω i * draw ω j ∂P)=if i=j then 1 else 0)
    {D : ℝ} (hD : 0 ≤ D) (bound : ∀ j, ∑ i, (g (units ⟨j,i⟩))^2 ≤ D)

include lp iso hD bound in
theorem contrast_moment (w : Fin n → ℝ) :
    Integrable (fun ω ↦ (w ⬝ᵥ projected G units g draw ω)^2) P ∧
    (∫ ω, (w ⬝ᵥ projected G units g draw ω)^2 ∂P) ≤ D*(∑ i, (w i)^2) := by
  simp_rw [score_eq]
  let a := fun j (i : I j) ↦ (residualMatrix G *ᵥ w) (units ⟨j,i⟩)
  let v := fun j (i : I j) ↦ g (units ⟨j,i⟩)
  refine ⟨(memLp_finsetSum univ (fun j _ ↦ (lp j).const_mul (∑ i, a j i*v j i))).integrable_sq,?_⟩
  have h := ReferenceMoments.unit_contrast draw lp iso a v D bound
  have en : (∑ j, ∑ i, (a j i)^2) = ∑ i, ((residualMatrix G *ᵥ w) i)^2 := by
    rw [← units.sum_comp (fun i ↦ ((residualMatrix G *ᵥ w) i)^2),Fintype.sum_sigma]
  rw [en] at h
  exact h.trans ((mul_le_mul_of_nonneg_right (RandomInterceptVerification.residual_sum_sq_le G w) hD).trans_eq (mul_comm _ _))

include lp iso hD bound in
theorem block_moment (a k : ℕ) :
    let x := fun ω ↦ padded (projected G units g draw ω)
    let m := padded (fun _ : Fin n ↦ (1:ℝ))
    Integrable (fun ω ↦ (partialSum (x ω) a k)^2) P ∧
      (∫ ω, (partialSum (x ω) a k)^2 ∂P) ≤ D*partialSum m a k := by
  dsimp only; simp_rw [partial_eq]
  obtain ⟨hi,he⟩ := contrast_moment G units g draw lp iso hD bound (block n a k)
  refine ⟨hi,he.trans_eq ?_⟩; congr 1
  unfold dotProduct; apply sum_congr rfl; intro i _; unfold block; split <;> norm_num

theorem padded_mass (q : ℕ) (hq : n≤2^q) :
    partialSum (padded (fun _ : Fin n ↦ (1:ℝ))) 0 (2^q)=n := by
  rw [partial_eq]; simp [dotProduct,block,fun i : Fin n ↦ i.isLt.trans_le hq]

include lp iso hD bound in
theorem ks (q : ℕ) (hn : 0<n) (hq : n≤2^q) {T : Type*} (w : T → ℕ → ℝ)
    (hw : ∀ t i, 0 ≤ w t i ∧ w t i ≤ 1) (hm : ∀ t, Antitone (w t)) :
    (∫⁻ ω, ⨆ t, ENNReal.ofReal ((∑ i ∈ range n, w t i*padded (projected G units g draw ω) i)^2/n) ∂P) ≤
      ENNReal.ofReal (((q:ℝ)+1)^2*D) := by
  let m := padded (fun _ : Fin n ↦ (1:ℝ))
  apply PrefixMoment.ks_moment _ m D _ q n hn hq _ w hw hm
  · exact fun a k ↦ block_moment G units g draw lp iso hD bound a (2^k)
  · exact padded_mass q hq

include lp iso hD bound in
/-- Conditional probability of a secondary process crossing a fixed multiple
of the observed signal scale. The dyadic majorant is measurable even for a
threshold chosen from an uncountable set. -/
theorem crossing (q : ℕ) (hn : 0<n) (hq : n≤2^q) {T : Type*} (w : T → ℕ → ℝ)
    (hw : ∀ t i, 0 ≤ w t i ∧ w t i ≤ 1) (hm : ∀ t, Antitone (w t)) {c : ℝ} (hc : 0<c) :
    P.real {ω | ∃ t, c*n ≤ |∑ i ∈ range n, w t i*padded (projected G units g draw ω) i|} ≤
      ((q:ℝ)+1)^2*D/(c^2*n) := by
  let x := fun ω ↦ padded (projected G units g draw ω)
  obtain ⟨hi,he⟩ := energy_mean x (padded (fun _ : Fin n ↦ (1:ℝ))) D
    (fun a k ↦ block_moment G units g draw lp iso hD bound a (2^k)) q 0
  rw [padded_mass q hq] at he
  let F := fun ω ↦ ((q:ℝ)+1)*energy (x ω) q 0
  have nonneg ω : 0≤F ω := mul_nonneg (by positivity) (energy_nonneg _ _ _)
  have boundF (ω) (t) : |∑ i ∈ range n, w t i*x ω i| ≤ Real.sqrt (F ω) := by
    apply weighted_le _ _ _ _ (Real.sqrt_nonneg _) (hw t) (hm t)
    intro k hk; rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (prefix_sq _ q 0 k (hk.trans hq))
  have incl : {ω | ∃ t, c*n ≤ |∑ i ∈ range n, w t i*x ω i|} ⊆ {ω | (c*n)^2 ≤ F ω} := by
    rintro ω ⟨t,ht⟩
    exact ((sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mpr (ht.trans (boundF ω t))).trans_eq
      (Real.sq_sqrt (nonneg _))
  have nn : 0 < (n:ℝ) := by exact_mod_cast hn
  have mark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ nonneg) (hi.const_mul ((q:ℝ)+1)) ((c*n)^2)
  change (c*n)^2*P.real {ω | (c*n)^2 ≤ F ω} ≤ ∫ ω, ((q:ℝ)+1)*energy (x ω) q 0 ∂P at mark
  rw [integral_const_mul] at mark
  apply (measureReal_mono incl).trans
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right (a:=(n:ℝ)) _ nn
  nlinarith only [mark, mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (q:ℝ)+1)]

end P0.FittedDrawMoments
