import Paper0.RelativeOrder

/-! From a change of the fitted slope to the exact affine argument of the
quintic, using an empirical central range separated from zero. -/
open Finset
namespace P0.SlopeArguments
open RelativeOrder FittedQuintic
variable {J : Type*} [Fintype J] {n : ℕ}

def row (Z : Fin n → J → ℝ) (i : Fin n) : Option J → ℝ
  | none => 1
  | some j => Z i j

def coefficient (g g' : J → ℝ) (l l' t : ℝ) : Option J → ℝ
  | none => -(l'-l)*t
  | some j => l'*g' j-l*g j

theorem actual_shift (Z : Fin n → J → ℝ) (g g' : J → ℝ) (l l' t : ℝ) (i : Fin n) :
    l*((∑ j, Z i j*g j)-t) + shift (row Z) (coefficient g g' l l' t) i =
      l'*((∑ j, Z i j*g' j)-t) := by
  have h := argument_change (Z i) g g' l l' t
  simp only [shift,Fintype.sum_option,row,coefficient,mul_one]; linarith

theorem predictor_error (z g g' : J → ℝ) {B d : ℝ} (hz : ∀ j, |z j| ≤ B)
    (hg : ∀ j, |g' j-g j| ≤ d) :
    |(∑ j, z j*g' j)-(∑ j, z j*g j)| ≤ (Fintype.card J:ℝ)*(B*d) := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ _j : J, B*d := sum_le_sum (fun j _ ↦ by
         rw [← mul_sub,abs_mul]; exact mul_le_mul (hz j) (hg j) (abs_nonneg _) ((abs_nonneg _).trans (hz j)))
       _ = _ := by simp

/-- Fixed dimension, bounded predictors and coefficients, and a positive lower
bound for both ranges give one deterministic Lipschitz constant on all of T.
The two range endpoints can be interpolated quantiles. -/
theorem relative_bound (g g' : J → ℝ) (c t : ℝ) {q r q' r' m H G T d : ℝ}
    (hm : 0 < m) (hr : m ≤ r-q) (hr' : m ≤ r'-q') (hH : 0 ≤ H) (hd : 0 ≤ d)
    (hq : |q'-q| ≤ H*d) (hqr : |r'-r| ≤ H*d)
    (hg : ∀ j, |g j| ≤ G) (hfit : ∀ j, |g' j-g j| ≤ d) (ht : |t| ≤ T)
    (hG : 0 ≤ G) (j : Option J) :
    |coefficient g g' (c/(r-q)) (c/(r'-q')) t j| ≤
      (|c|/m+2*H*(|c|/m^2)*(G+T))*d := by
  let l := c/(r-q)
  let l' := c/(r'-q')
  have hs : |l'-l| ≤ (2*H*(|c|/m^2))*d := by
    calc _ ≤ (|c|/m^2)*|(r'-q')-(r-q)| := scale_error c hm hr' hr
         _ ≤ (|c|/m^2)*(2*(H*d)) := mul_le_mul_of_nonneg_left (range_error hq hqr) (by positivity)
         _ = _ := by ring
  have hb : |l'| ≤ |c|/m := by
    dsimp [l']; rw [abs_div,abs_of_pos (hm.trans_le hr')]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hm hr'
  have hT := (abs_nonneg _).trans ht
  have hC : 0 ≤ 2*H*(|c|/m^2) := by positivity
  cases j with
  | none =>
    change |-(l'-l)*t| ≤ _
    rw [abs_mul,abs_neg]
    have h := mul_le_mul hs ht (abs_nonneg _) (mul_nonneg hC hd)
    nlinarith [mul_nonneg (div_nonneg (abs_nonneg c) hm.le) hd,mul_nonneg (mul_nonneg hC hG) hd]
  | some j =>
    change |l'*g' j-l*g j| ≤ _
    rw [show l'*g' j-l*g j=l'*(g' j-g j)+(l'-l)*g j by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have h1 := mul_le_mul hb (hfit j) (abs_nonneg _) (div_nonneg (abs_nonneg _) hm.le)
    have h2 := mul_le_mul hs (hg j) (abs_nonneg _) (mul_nonneg hC hd)
    nlinarith [mul_nonneg (mul_nonneg hC hT) hd]
end P0.SlopeArguments
