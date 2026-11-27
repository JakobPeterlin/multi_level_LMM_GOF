import Paper0.FittedQuintic

/-! Stability of the empirical central range, including interpolated quantiles.
The rank characterization uses a strict and a weak count to admit ties. -/
open Finset
namespace P0.RelativeOrder
variable {I : Type*} [Fintype I]

def AtRank (x : I → ℝ) (k : ℕ) (q : ℝ) : Prop :=
  (univ.filter (fun i ↦ x i < q)).card < k ∧ k ≤ (univ.filter (fun i ↦ x i ≤ q)).card

theorem rank_upper {x y : I → ℝ} {k : ℕ} {q r h : ℝ} (hx : AtRank x k q)
    (hy : AtRank y k r) (near : ∀ i, y i ≤ x i+h) : r ≤ q+h := by
  by_contra! hbad
  have sub : univ.filter (fun i ↦ x i ≤ q) ⊆ univ.filter (fun i ↦ y i < r) := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, by linarith [(mem_filter.mp hi).2,near i]⟩
  exact (hx.2.trans (card_le_card sub)).not_gt hy.1

theorem rank_lipschitz {x y : I → ℝ} {k : ℕ} {q r h : ℝ} (hx : AtRank x k q)
    (hy : AtRank y k r) (near : ∀ i, |y i-x i| ≤ h) : |r-q| ≤ h := by
  rw [abs_le]
  have hu := rank_upper hx hy (fun i ↦ by linarith [(abs_le.mp (near i)).2])
  have hl := rank_upper hy hx (fun i ↦ by linarith [(abs_le.mp (near i)).1])
  constructor <;> linarith

theorem interpolation {q r q' r' t h : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hq : |q'-q| ≤ h) (hr : |r'-r| ≤ h) :
    |((1-t)*q'+t*r')-((1-t)*q+t*r)| ≤ h := by
  rw [show ((1-t)*q'+t*r')-((1-t)*q+t*r)=(1-t)*(q'-q)+t*(r'-r) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
  linarith [mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hr ht.1]

theorem range_error {q r q' r' h : ℝ} (hq : |q'-q| ≤ h) (hr : |r'-r| ≤ h) :
    |(r'-q')-(r-q)| ≤ 2*h := by
  rw [show (r'-q')-(r-q)=(r'-r)-(q'-q) by ring]
  linarith [abs_sub (r'-r) (q'-q)]

theorem scale_error {a b m : ℝ} (c : ℝ) (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |c/a-c/b| ≤ (|c|/m^2)*|a-b| := by
  have hp : 0<a := hm.trans_le ha
  have hq : 0<b := hm.trans_le hb
  rw [show c/a-c/b=c*(b-a)/(a*b) by field_simp, abs_div,abs_mul,
    abs_sub_comm b a, abs_of_pos (mul_pos hp hq), div_mul_eq_mul_div]
  gcongr
  simpa [sq] using mul_le_mul ha hb hm.le hp.le

/-- One extra constant column suffices when the bandwidth changes as well as the slope. -/
theorem argument_change {J : Type*} [Fintype J] (z g g' : J → ℝ) (l l' t : ℝ) :
    l'*((∑ j, z j*g' j)-t) - l*((∑ j, z j*g j)-t) =
      (∑ j, (l'*g' j-l*g j)*z j)-(l'-l)*t := by
  rw [mul_sub,mul_sub,show ∀ a b c d : ℝ, a-b-(c-d)=(a-c)-(b-d) by intros; ring, ← sub_mul]
  congr 1
  simp only [mul_sum,← sum_sub_distrib]; apply sum_congr rfl; intro j _; ring
end P0.RelativeOrder
