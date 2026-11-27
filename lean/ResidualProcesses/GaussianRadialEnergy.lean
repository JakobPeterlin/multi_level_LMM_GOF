import ResidualProcesses.ProjectedMoments

/-! Finite, dimension-explicit concentration of the actual projected
Gaussian radius. The error bound derives from sampling moments and rank. -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter
open scoped BigOperators ENNReal

namespace ResidualProcesses
namespace GaussianRadialEnergy

open PredictionMatrices ProjectedMoments RandomLMMKernels

/-- The full Gaussian squared radius has the derived fourth-moment bound. -/
theorem normal_energy_tail (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 < a) :
    (standardNormalLaw (Fin n)).real {z | a < |sqNorm z/(n : ℝ)-1|} ≤
      normalSquareVariance/((n : ℝ)*a^2) := by
  let P := standardNormalLaw (Fin n)
  let U := fun z : Fin n → ℝ ↦ sqNorm z/(n : ℝ)-1
  have hlp : MemLp U 2 P := by
    have h := normal_energy_memLp (fun i (z : Fin n → ℝ) ↦ z i) standard_normal_coordinate_law
    convert (h.mul_const ((n : ℝ)⁻¹)).sub (memLp_const (1 : ℝ)) using 1
    funext z
    simp only [U,sqNorm,Pi.sub_apply,div_eq_mul_inv]
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun z ↦ sq_nonneg (U z))) hlp.integrable_sq (a^2)
  have he : (∫ z, (U z)^2 ∂P)=normalSquareVariance/(n : ℝ) := normal_energy_normalized_square n hn.ne'
  rw [he] at hm
  have hb : P.real {z | a^2 ≤ (U z)^2} ≤ normalSquareVariance/(n : ℝ)/a^2 :=
    (le_div_iff₀ (sq_pos_of_pos ha)).mpr (by simpa only [mul_comm] using hm)
  have hsub : {z | a < |U z|} ⊆ {z | a^2 ≤ (U z)^2} := by
    intro z hz
    change a^2 ≤ (U z)^2
    change a < |U z| at hz
    nlinarith [sq_abs (U z)]
  have hh := (measureReal_mono (μ := P) hsub (measure_ne_top P _)).trans hb
  simpa only [U,P,div_div] using hh

/-- The discarded projected energy has a rank-controlled Markov bound. -/
theorem structured_energy_tail (n : ℕ) (hn : 0 < n)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.transpose=S) (hi : S*S=S)
    (a : ℝ) (ha : 0 < a) :
    (standardNormalLaw (Fin n)).real {z | a < sqNorm (S *ᵥ z)/(n : ℝ)} ≤
      (S.rank : ℝ)/((n : ℝ)*a) := by
  let P := standardNormalLaw (Fin n)
  let V := fun z : Fin n → ℝ ↦ sqNorm (S *ᵥ z)/(n : ℝ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun z ↦ div_nonneg (sqNorm_nonneg _) hnR.le))
    ((gaussian_projection_energy_integrable S).div_const (n : ℝ)) a
  rw [integral_div,gaussian_projection_energy_rank S hS hi] at hm
  have hb : P.real {z | a ≤ V z} ≤ (S.rank : ℝ)/(n : ℝ)/a :=
    (le_div_iff₀ ha).mpr (by simpa only [P,V,mul_comm] using hm)
  have hsub : {z | a < V z} ⊆ {z | a ≤ V z} := by
    intro z hz
    change a < V z at hz
    change a ≤ V z
    exact hz.le
  have hh := (measureReal_mono (μ := P) hsub (measure_ne_top P _)).trans hb
  simpa only [P,V,div_div] using hh

/-- The actual residual radius concentrates at one whenever n grows and
the discarded rank is o(n). This finite bound also controls its zero event. -/
theorem residual_energy_tail (n : ℕ) (hn : 0 < n)
    (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.transpose=S) (hi : S*S=S)
    (a : ℝ) (ha : 0 < a) :
    (standardNormalLaw (Fin n)).real {z | a < |sqNorm ((1-S) *ᵥ z)/(n : ℝ)-1|} ≤
      normalSquareVariance/((n : ℝ)*(a/2)^2)+(S.rank : ℝ)/((n : ℝ)*(a/2)) := by
  let P := standardNormalLaw (Fin n)
  let U := fun z : Fin n → ℝ ↦ sqNorm z/(n : ℝ)-1
  let V := fun z : Fin n → ℝ ↦ sqNorm (S *ᵥ z)/(n : ℝ)
  have he z : sqNorm ((1-S) *ᵥ z)/(n : ℝ)-1=U z-V z := by
    rw [complementary_projection_energy S hS hi]
    dsimp only [U,V]
    ring
  have hV z : 0 ≤ V z := div_nonneg (sqNorm_nonneg _) (Nat.cast_nonneg _)
  have hsub : {z | a < |sqNorm ((1-S) *ᵥ z)/(n : ℝ)-1|} ⊆
      {z | a/2 < |U z|} ∪ {z | a/2 < V z} := by
    intro z hz
    by_contra hh
    have hU : |U z| ≤ a/2 := le_of_not_gt (fun h ↦ hh (Or.inl h))
    have hV' : V z ≤ a/2 := le_of_not_gt (fun h ↦ hh (Or.inr h))
    change a < |sqNorm ((1-S) *ᵥ z)/(n : ℝ)-1| at hz
    rw [he] at hz
    have hb := abs_sub (U z) (V z)
    rw [abs_of_nonneg (hV z)] at hb
    linarith
  exact ((measureReal_mono (μ := P) hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)).trans
    (add_le_add (normal_energy_tail n hn (a/2) (by positivity))
      (structured_energy_tail n hn S hS hi (a/2) (by positivity)))

/-- The square-root transform is uniformly controlled near unit energy. -/
theorem sqrt_unit_gap (w : ℝ) (hw : 0 ≤ w) : |Real.sqrt w-1| ≤ |w-1| := by
  have hs := Real.sq_sqrt hw
  have he : w-1=(Real.sqrt w-1)*(Real.sqrt w+1) := by nlinarith
  rw [he,abs_mul]
  apply le_mul_of_one_le_right (abs_nonneg _)
  rw [abs_of_nonneg (by positivity : 0 ≤ Real.sqrt w+1)]
  linarith [Real.sqrt_nonneg w]

end GaussianRadialEnergy
end ResidualProcesses
