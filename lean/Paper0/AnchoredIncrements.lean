import ResidualProcesses.AnchoredSupremum

/-! Lemma S11 for general sub-Gaussian increments on either printed index
class. No independent linear representation of the process is required. -/
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
namespace P0.AnchoredIncrements
open ResidualProcesses GaussianChaining
variable {T Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem tail (F : T → ℝ) (h0 : ∀ t, 0≤F t) (h1 : ∀ t, F t≤1)
    (ρ : T → T → ℝ) (nn : ∀ s t, 0≤ρ s t) (sym : ∀ s t, ρ s t=ρ t s)
    (tri : ∀ s t u, ρ s u ≤ ρ s t+ρ t u) (dom : ∀ s t, (ρ s t)^2 ≤ |F s-F t|)
    (X : T → Ω → ℝ) (inc : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω-X t ω) (Real.toNNReal ((ρ s t)^2)) P)
    (anchor : T) (zero : ∀ ω, X anchor ω=0)
    (indices : Countable T ∨ ∃ (m : ℕ) (lab : T → Fin m), ∀ s t, lab s=lab t → ρ s t=0 ∧ ∀ ω, X s ω=X t ω)
    (k : ℕ) :
    P {ω | ∃ t, 96*(k:ℝ)+160 < |X t ω|} ≤ ENNReal.ofReal (60/(2:ℝ)^k) := by
  let r := dyadicRadius k
  have hr : 0<r := dyadic_radius_pos k
  have small : r ≤ 1 := by
    dsimp [r,dyadicRadius]
    exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  let d := fun s t ↦ r*ρ s t
  let Y := fun s ω ↦ r*X s ω
  have yd s t : HasSubgaussianMGF (fun ω ↦ Y s ω-Y t ω) (Real.toNNReal ((d s t)^2)) P := by
    have h := (inc s t).const_mul r
    have eq : Real.toNNReal (r^2) * Real.toNNReal ((ρ s t)^2) = Real.toNNReal ((d s t)^2) := by
      rw [← Real.toNNReal_mul (sq_nonneg _), ← mul_pow]
    rw [← eq]; convert h using 1
    · funext ω; exact (mul_sub ..).symm
    · congr 1; ext; exact max_eq_left (sq_nonneg r)
  have dn s t : 0≤d s t := mul_nonneg hr.le (nn s t)
  have ds s t : d s t=d t s := congrArg (r*·) (sym s t)
  have dt s t u : d s u ≤ d s t+d t u := by simpa [d,mul_add] using mul_le_mul_of_nonneg_left (tri s t u) hr.le
  have dd s t : (d s t)^2 ≤ |F s-F t| := by
    apply (pow_le_pow_left₀ (dn s t) (mul_le_of_le_one_left (nn s t) small) 2).trans (dom s t)
  have bound : P {ω | ∃ s t, d s t ≤ r ∧ 2*chainBudget k+2*dyadicBudget k < |Y s ω-Y t ω|} ≤
      chainFailure k+ENNReal.ofReal (20*(1/2:ℝ)^k) := by
    rcases indices with h | ⟨m,lab,patterns⟩
    · exact GaussianRegularity.countable_gaussian_modulus F h0 h1 d dn ds dt dd Y yd k
    · have : Nonempty T := ⟨anchor⟩
      exact finite_pattern_gaussian_modulus lab F h0 h1 d dn ds dt dd Y
        (fun s t he ↦ ⟨by simp [d,(patterns s t he).1],fun ω ↦ congrArg (r*·) ((patterns s t he).2 ω)⟩) yd k
  rw [modulus_failure_eq] at bound
  apply (measure_mono ?_).trans bound
  rintro ω ⟨t,h⟩
  have v := dom t anchor
  have rangeBound : |F t-F anchor|≤1 := by rw [abs_le]; constructor <;> linarith [h0 t,h0 anchor,h1 t,h1 anchor]
  have diam : ρ t anchor ≤ 1 := by nlinarith [nn t anchor]
  refine ⟨t,anchor,mul_le_of_le_one_right hr.le diam,?_⟩
  simp only [Y,zero,mul_zero,sub_zero,abs_mul,abs_of_pos hr,modulus_budget_eq]
  simpa [r,dyadicRadius,div_eq_mul_inv,mul_comm] using mul_lt_mul_of_pos_left h hr

end P0.AnchoredIncrements
