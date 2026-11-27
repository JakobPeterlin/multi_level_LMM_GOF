import Paper0.SlopeArguments
import ResidualProcesses.QuantileMeasurability

/-! Empirical percentiles of a finite vector. The ranks and interpolation
fraction can depend on sample size. This permits the inverse cdf and
linearly interpolated percentiles, with arbitrary ties. -/
open Finset MeasureTheory
namespace P0.EmpiricalPercentile
open RelativeOrder
variable {n : ℕ}

theorem sorted_rank (x : Fin n → ℝ) (k : Fin n) : AtRank x (k.val+1) (x (Tuple.sort x k)) := by
  let f := x ∘ Tuple.sort x
  let a := x (Tuple.sort x k)
  have count (p : ℝ → Prop) [DecidablePred p] :
      (univ.filter (fun i ↦ p (f i))).card = (univ.filter (fun i ↦ p (x i))).card := by
    apply card_equiv (Tuple.sort x); intro i; simp [f]
  have hle := (Tuple.lt_card_le_iff_apply_le_of_monotone (f:=f) (j:=k) (a:=a)
    (Tuple.monotone_sort x)).mpr (le_refl _)
  have hlt : ¬ k.val < (univ.filter (fun i ↦ f i < a)).card :=
    fun h ↦ (lt_irrefl a) ((Tuple.lt_card_lt_iff_apply_lt_of_monotone (Tuple.monotone_sort x)).mp h)
  rw [count (· ≤ a)] at hle
  rw [count (· < a)] at hlt
  exact ⟨Nat.lt_succ_of_le (not_lt.mp hlt),hle⟩

structure Rule (n : ℕ) where
  left : Fin n
  right : Fin n
  fraction : Set.Icc (0:ℝ) 1

noncomputable def value (q : Rule n) (x : Fin n → ℝ) : ℝ :=
  (1-q.fraction.val)*x (Tuple.sort x q.left)+q.fraction.val*x (Tuple.sort x q.right)

theorem stable (q : Rule n) (x y : Fin n → ℝ) {d : ℝ} (h : ∀ i, |y i-x i| ≤ d) :
    |value q y-value q x| ≤ d :=
  interpolation q.fraction.property (rank_lipschitz (sorted_rank x _) (sorted_rank y _) h)
    (rank_lipschitz (sorted_rank x _) (sorted_rank y _) h)

theorem affine (q : Rule n) (x : Fin n → ℝ) (a b : ℝ) (hb : 0 ≤ b) :
    value q (fun i ↦ a+b*x i) = a+b*value q x := by
  let y := fun i ↦ a+b*x i
  have mono : Monotone (y ∘ Tuple.sort x) :=
    fun i j hij ↦ add_le_add le_rfl (mul_le_mul_of_nonneg_left (Tuple.monotone_sort x hij) hb)
  have h := (Tuple.comp_sort_eq_comp_iff_monotone (f:=y)).mpr mono
  have eq i : y (Tuple.sort y i) = a+b*x (Tuple.sort x i) := congrFun h.symm i
  change (1-_)*y (Tuple.sort y _)+_*y (Tuple.sort y _)=_
  rw [eq,eq]; unfold value; ring

theorem span_affine (lo hi : Rule n) (x : Fin n → ℝ) (a b : ℝ) (hb : 0 ≤ b) :
    value hi (fun i ↦ a+b*x i)-value lo (fun i ↦ a+b*x i) =
      b*(value hi x-value lo x) := by rw [affine _ _ _ _ hb,affine _ _ _ _ hb]; ring

theorem span_stable (lo hi : Rule n) (x y : Fin n → ℝ) {d : ℝ} (h : ∀ i, |y i-x i|≤d) :
    |(value hi y-value lo y)-(value hi x-value lo x)| ≤ 2*d :=
  range_error (stable lo x y h) (stable hi x y h)

theorem measurable_value (q : Rule n) : Measurable (value q) :=
  ((ResidualProcesses.QuantileMeasurability.sorted_value_measurable q.left).const_mul _).add
    ((ResidualProcesses.QuantileMeasurability.sorted_value_measurable q.right).const_mul _)
end P0.EmpiricalPercentile
