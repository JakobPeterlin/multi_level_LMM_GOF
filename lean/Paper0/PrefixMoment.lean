import Paper0.ReferenceMoments
import Mathlib.Algebra.BigOperators.Module

/-! A dyadic maximum inequality for the sorted projected multipliers in the
power theorem. No independence of the projected coordinates is required. -/
open Finset MeasureTheory
namespace P0.PrefixMoment

def partialSum (x : ℕ → ℝ) (a k : ℕ) : ℝ := ∑ i ∈ range k, x (a+i)

def energy (x : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0,a => (x a)^2
  | q+1,a => (partialSum x a (2^(q+1)))^2 + energy x q a + energy x q (a+2^q)

theorem energy_nonneg (x : ℕ → ℝ) (q a : ℕ) : 0 ≤ energy x q a := by
  induction q generalizing a with
  | zero => exact sq_nonneg _
  | succ q ih => simpa only [energy] using add_nonneg (add_nonneg (sq_nonneg _) (ih a)) (ih _)

theorem full_le (x : ℕ → ℝ) (q a : ℕ) :
    (partialSum x a (2^q))^2 ≤ energy x q a := by
  cases q with
  | zero => simp [partialSum,energy]
  | succ q => simp only [energy]; linarith [energy_nonneg x q a,energy_nonneg x q (a+2^q)]

theorem split_sum (x : ℕ → ℝ) (a l k : ℕ) :
    partialSum x a (l+k) = partialSum x a l + partialSum x (a+l) k := by
  simp [partialSum,sum_range_add,Nat.add_assoc]

/-- A prefix takes at most one block on each level. The quadratic inequality
2ys ≤ y²+s² charges each selected block once. -/
theorem prefix_dual (x : ℕ → ℝ) (q a k : ℕ) (hk : k ≤ 2^q) (y : ℝ) :
    2*y*partialSum x a k ≤ ((q:ℝ)+1)*y^2 + energy x q a := by
  induction q generalizing a k with
  | zero =>
    have hk1 : k≤1 := by simpa using hk
    interval_cases k <;> simp [energy,partialSum] <;> nlinarith [sq_nonneg (x a-y),sq_nonneg (x a),sq_nonneg y]
  | succ q ih =>
    have hr := sq_nonneg (partialSum x a (2^(q+1)))
    rw [energy,Nat.cast_succ]
    by_cases hleft : k ≤ 2^q
    · linarith [ih a k hleft, energy_nonneg x q (a+2^q),sq_nonneg y]
    · have hk' : k-2^q ≤ 2^q := by rw [pow_succ] at hk; omega
      have heq : k = 2^q + (k-2^q) := by omega
      conv_lhs => rw [heq,split_sum]
      nlinarith [ih (a+2^q) (k-2^q) hk',full_le x q a,sq_nonneg (partialSum x a (2^q)-y)]

theorem prefix_sq (x : ℕ → ℝ) (q a k : ℕ) (hk : k ≤ 2^q) :
    (partialSum x a k)^2 ≤ ((q:ℝ)+1)*energy x q a := by
  have h := prefix_dual x q a k hk (partialSum x a k/((q:ℝ)+1))
  have hp : 0 < (q:ℝ)+1 := by positivity
  field_simp [hp.ne'] at h
  nlinarith

/-- Abel summation for any sorted smoothing or indicator weights, including all ties. -/
theorem weighted_le (x w : ℕ → ℝ) (n : ℕ) (M : ℝ) (hM : 0≤M)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (mono : Antitone w)
    (pref : ∀ k ≤ n, |partialSum x 0 k| ≤ M) :
    |∑ i ∈ range n, w i*x i| ≤ M := by
  cases n with
  | zero => simpa using hM
  | succ n =>
    have e := sum_range_by_parts w x (n+1)
    simp only [smul_eq_mul,Nat.add_sub_cancel] at e
    rw [e]
    have first : |w n * ∑ i ∈ range (n+1), x i| ≤ w n*M := by
      rw [abs_mul,abs_of_nonneg (hw n).1]
      apply mul_le_mul_of_nonneg_left _ (hw n).1
      simpa [partialSum] using pref (n+1) le_rfl
    have dif i : 0 ≤ w i-w (i+1) := sub_nonneg.mpr (mono (Nat.le_succ _))
    have term i (hi : i<n) : |(w (i+1)-w i)*(∑ j ∈ range (i+1), x j)| ≤ (w i-w (i+1))*M := by
      rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr (mono (Nat.le_succ _))),neg_sub]
      apply mul_le_mul_of_nonneg_left _ (dif i)
      simpa [partialSum] using pref (i+1) (by omega)
    have total := (abs_sum_le_sum_abs _ (range n)).trans (sum_le_sum fun i hi ↦ term i (mem_range.mp hi))
    rw [← sum_mul, sum_range_sub'] at total
    linarith [abs_sub (w n*(∑ i ∈ range (n+1), x i)) (∑ i ∈ range n,
      (w (i+1)-w i)*(∑ j ∈ range (i+1), x j)),mul_le_mul_of_nonneg_right (hw 0).2 hM]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

theorem energy_mean (x : Ω → ℕ → ℝ) (m : ℕ → ℝ) (D : ℝ)
    (moment : ∀ a q, Integrable (fun ω ↦ (partialSum (x ω) a (2^q))^2) P ∧
        (∫ ω, (partialSum (x ω) a (2^q))^2 ∂P) ≤ D*partialSum m a (2^q))
    (q a : ℕ) : Integrable (fun ω ↦ energy (x ω) q a) P ∧
      (∫ ω, energy (x ω) q a ∂P) ≤ ((q:ℝ)+1)*D*partialSum m a (2^q) := by
  induction q generalizing a with
  | zero => simpa [partialSum,energy] using moment a 0
  | succ q ih =>
    obtain ⟨i1,h1⟩ := ih a
    obtain ⟨i2,h2⟩ := ih (a+2^q)
    obtain ⟨ir,hr⟩ := moment a (q+1)
    refine ⟨(ir.add i1).add i2,?_⟩
    simp only [energy,Nat.cast_succ]
    rw [integral_add (f:=fun ω ↦ (partialSum (x ω) a (2^(q+1)))^2+energy (x ω) q a)
      (ir.add i1) i2,integral_add ir i1]
    have eq : partialSum m a (2^(q+1)) = partialSum m a (2^q)+partialSum m (a+2^q) (2^q) := by
      rw [pow_succ,Nat.mul_two,split_sum]
    rw [eq] at hr ⊢
    linarith
/-- All thresholds at once, for any conditional multiplier law with the block
second-moment bound. Padding contributes no variance when the mass of the
unpadded coordinates is n. -/
theorem ks_moment {T : Type*} (x : Ω → ℕ → ℝ) (mass : ℕ → ℝ) (D : ℝ)
    (moment : ∀ a q, Integrable (fun ω ↦ (partialSum (x ω) a (2^q))^2) P ∧
        (∫ ω, (partialSum (x ω) a (2^q))^2 ∂P) ≤ D*partialSum mass a (2^q))
    (q n : ℕ) (hn : 0<n) (hnq : n ≤ 2^q) (hmass : partialSum mass 0 (2^q) = n)
    (w : T → ℕ → ℝ) (hw : ∀ t i, 0 ≤ w t i ∧ w t i ≤ 1) (hm : ∀ t, Antitone (w t)) :
    (∫⁻ ω, ⨆ t, ENNReal.ofReal ((∑ i ∈ range n, w t i*x ω i)^2/n) ∂P) ≤
      ENNReal.ofReal (((q:ℝ)+1)^2*D) := by
  have ni : 0 < (n:ℝ) := by exact_mod_cast hn
  let C : ℝ := ((q:ℝ)+1)/n
  have hC : 0≤C := by dsimp [C]; positivity
  obtain ⟨hi,hmean⟩ := energy_mean x mass D moment q 0
  have env (ω) (t) : (∑ i ∈ range n, w t i*x ω i)^2/n ≤ C*energy (x ω) q 0 := by
    let A := ((q:ℝ)+1)*energy (x ω) q 0
    have hA : 0 ≤ A := mul_nonneg (by positivity) (energy_nonneg _ _ _)
    have pref k (hk : k≤n) : |partialSum (x ω) 0 k| ≤ Real.sqrt A := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (prefix_sq _ q 0 k (hk.trans hnq))
    have hh := weighted_le (x ω) (w t) n _ (Real.sqrt_nonneg _) (hw t) (hm t) pref
    have hsq := (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr hh
    rw [sq_abs,Real.sq_sqrt hA] at hsq
    simpa [C,A,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using
      (div_le_div_of_nonneg_right hsq ni.le)
  apply (lintegral_mono (fun ω ↦ iSup_le (fun t ↦ ENNReal.ofReal_le_ofReal (env ω t)))).trans
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul C)
    (ae_of_all _ (fun ω ↦ mul_nonneg hC (energy_nonneg _ _ _))),integral_const_mul]
  apply ENNReal.ofReal_le_ofReal
  rw [hmass] at hmean
  calc C*(∫ ω, energy (x ω) q 0 ∂P) ≤ C*(((q:ℝ)+1)*D*n) :=
       mul_le_mul_of_nonneg_left hmean hC
       _ = _ := by dsimp [C]; field_simp
end P0.PrefixMoment
