import Paper0.QuinticTaylor
import Paper0.ScoreEnvelope

/-! Taylor expansion of the *whole* score. Coefficients of the perturbation
may depend on all observations and the threshold. Interchanging finite sums
puts the random coefficients outside the deterministic derivative scores. -/
open Finset MeasureTheory Filter Topology
open scoped BigOperators ENNReal
namespace P0.FittedQuintic
open ScoreEnvelope ResidualProcesses.QuinticSmoothing ResidualProcesses.StochasticBounds
variable {n : ℕ} {J : Type*} [Fintype J]

def shift (Z : Fin n → J → ℝ) (a : J → ℝ) (i : Fin n) := ∑ j, a j * Z i j

theorem expand (r u : Fin n → ℝ) (Z : Fin n → J → ℝ) (a : J → ℝ) :
    score r (fun i ↦ baseFirst (u i)*shift Z a i + baseSecond (u i)/2*(shift Z a i)^2) =
    (∑ j, a j * score r (fun i ↦ baseFirst (u i)*Z i j)) +
    ∑ j, ∑ k, a j*a k * score r (fun i ↦ baseSecond (u i)/2*Z i j*Z i k) := by
  unfold score shift
  simp only [sq, sum_mul_sum, mul_sum, sum_mul, add_mul, sum_add_distrib]
  congr 1
  · rw [sum_comm]; apply sum_congr rfl; intro j _; apply sum_congr rfl; intro i _; ring
  · rw [sum_comm]; apply sum_congr rfl; intro j _; rw [sum_comm]
    apply sum_congr rfl; intro k _; apply sum_congr rfl; intro i _; ring

theorem path_error (r u : Fin n → ℝ) (Z : Fin n → J → ℝ) (a : J → ℝ)
    {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) (hZ : ∀ i j, |Z i j| ≤ B)
    (ha : ∀ j, |a j| ≤ D) (U : J → ℝ) (V : J → J → ℝ)
    (hU : ∀ j, |score r (fun i ↦ baseFirst (u i)*Z i j)| ≤ U j)
    (hV : ∀ j k, |score r (fun i ↦ baseSecond (u i)/2*Z i j*Z i k)| ≤ V j k) :
    |score r (fun i ↦ base (u i + shift Z a i)) - score r (fun i ↦ base (u i))| ≤
    D*(∑ j, U j) + D^2*(∑ j, ∑ k, V j k) +
    60*((Fintype.card J:ℝ)*B*D)^3 * ∑ i, |r i| := by
  let d := shift Z a
  let q := fun i ↦ baseFirst (u i)*d i + baseSecond (u i)/2*(d i)^2
  let rem := fun i ↦ base (u i+d i)-base (u i)-q i
  have hd (i) : |d i| ≤ (Fintype.card J:ℝ)*B*D := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc ∑ j, |a j*Z i j| ≤ ∑ _j : J, B*D := sum_le_sum (fun j _ ↦ by
            rw [abs_mul, mul_comm B]; gcongr; exacts [ha j, hZ i j])
         _ = _ := by simp; ring
  have hrem i : |rem i| ≤ 60*((Fintype.card J:ℝ)*B*D)^3 := by
    have he : rem i = base (u i+d i)-base (u i)-baseFirst (u i)*d i-baseSecond (u i)*(d i)^2/2 := by
      dsimp [rem,q]; ring
    rw [he]
    exact (QuinticTaylor.base_cubic_taylor (u i) (d i)).trans (by gcongr; exact hd i)
  have h1 : |∑ j, a j * score r (fun i ↦ baseFirst (u i)*Z i j)| ≤ D * ∑ j, U j := by
    rw [mul_sum]; apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun j _ ↦ by rw [abs_mul]; exact mul_le_mul (ha j) (hU j) (abs_nonneg _) hD
  have h2 : |∑ j, ∑ k, a j*a k * score r (fun i ↦ baseSecond (u i)/2*Z i j*Z i k)| ≤
      D^2 * ∑ j, ∑ k, V j k := by
    rw [mul_sum]; apply (abs_sum_le_sum_abs _ _).trans; apply sum_le_sum; intro j _
    rw [mul_sum]; apply (abs_sum_le_sum_abs _ _).trans; apply sum_le_sum; intro k _
    rw [abs_mul, abs_mul]
    exact mul_le_mul (by rw [sq]; exact mul_le_mul (ha j) (ha k) (abs_nonneg _) hD)
      (hV j k) (abs_nonneg _) (sq_nonneg D)
  have eq : score r (fun i ↦ base (u i+d i)) - score r (fun i ↦ base (u i)) =
      score r q + score r rem := by
    rw [score_sub]; unfold score; rw [← sum_add_distrib]; apply sum_congr rfl; intro i _
    dsimp [rem]; ring
  rw [eq]
  apply (abs_add_le _ _).trans
  apply add_le_add _ (abs_score_le r _ hrem)
  change |score r (fun i ↦ baseFirst (u i)*shift Z a i+baseSecond (u i)/2*shift Z a i^2)| ≤ _
  rw [expand]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

end P0.FittedQuintic
