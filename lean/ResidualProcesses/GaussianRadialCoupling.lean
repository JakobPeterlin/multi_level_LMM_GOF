import ResidualProcesses.GaussianRadialEnergy
import ResidualProcesses.GaussianLowVariance

/-! A dimension-uniform, finite probability bound for replacing a projected
Gaussian by its observed-radius normalization. Both the process tightness
and Gaussian radius error are derived from their sampling assumptions. -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter
open scoped BigOperators ENNReal

namespace ResidualProcesses
namespace GaussianRadialCoupling

open GaussianRadialEnergy GaussianLinear GaussianLowVariance PredictionMatrices
  ProjectedMoments RandomLMMKernels

/-- A local scalar estimate used in the actual radius normalization. -/
theorem radial_ratio_gap (w d δ : ℝ) (hw : 0 ≤ w) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1/4)
    (hw1 : |w-1| ≤ δ) (hd : |d-1| ≤ δ) : |d/Real.sqrt w-1| ≤ 4*δ := by
  have hs : |Real.sqrt w-1| ≤ δ := (sqrt_unit_gap w hw).trans hw1
  have hl := (abs_le.mp hs).1
  have hr : 0 < Real.sqrt w := by linarith
  have hn : |d-Real.sqrt w| ≤ 2*δ := by
    have h := abs_sub_le d 1 (Real.sqrt w)
    rw [abs_sub_comm 1] at h
    linarith
  have he : d/Real.sqrt w-1=(d-Real.sqrt w)/Real.sqrt w := by field_simp
  rw [he,abs_div,abs_of_pos hr]
  apply (div_le_iff₀ hr).mpr
  have hp : 0 ≤ δ*(Real.sqrt w-1/2) := mul_nonneg hδ (by linarith)
  nlinarith

/-- Uniform coupling bound for every bounded coefficient process with
the paper's entropy geometry. The same fresh Gaussian vector determines
both its direction and its radius; no independence between them is assumed
or needed by this estimate. The displayed rank term is an actual moment. -/
theorem uniform_radial_process_bound (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧
      ∀ {T : Type*} [Fintype T] [Nonempty T] (n : ℕ), 0 < n →
      ∀ (S : Matrix (Fin n) (Fin n) ℝ), S.transpose=S → S*S=S →
      ∀ (a : T → EuclideanSpace ℝ (Fin n)) (F : T → ℝ),
      (∀ t, 0 ≤ F t) → (∀ t, F t ≤ 1) →
      (∀ s t, (dist (a s) (a t))^2 ≤ |F s-F t|) →
      (∀ t, ‖a t‖ ≤ 1) → ∀ d : ℝ, |d-1| ≤ δ →
      (standardNormalLaw (Fin n)).real {z |
        ε < ‖(d/Real.sqrt (sqNorm ((1-S) *ᵥ z)/(n : ℝ))) •
          (fun t ↦ linearProcess a (fun i z ↦ z i) t z)-
          (fun t ↦ linearProcess a (fun i z ↦ z i) t z)‖} ≤
        η+normalSquareVariance/((n : ℝ)*(δ/2)^2)+(S.rank : ℝ)/((n : ℝ)*(δ/2)) := by
  obtain ⟨M,hM,hTail⟩ := uniform_supremum_tight hη
  let δ := min (1/4) (ε/(8*M))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ1 : δ ≤ 1/4 := min_le_left _ _
  have hδM : 4*δ*M ≤ ε/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 8*M)).mp (min_le_right (1/4) (ε/(8*M)))
    change δ*(8*M) ≤ ε at h
    nlinarith
  refine ⟨δ,hδ,hδ1,?_⟩
  intro T _ _ n hn S hS hi a F h0 h1 hdom ha d hd
  let P := standardNormalLaw (Fin n)
  let X : (Fin n → ℝ) → T → ℝ := fun z t ↦ linearProcess a (fun i z ↦ z i) t z
  let W := fun z ↦ sqNorm ((1-S) *ᵥ z)/(n : ℝ)
  have hTailR : P.real {z | ∃ t, M < |X z t|}<η := by
    have hh := (ENNReal.toReal_lt_toReal (by finiteness) ENNReal.ofReal_ne_top).mpr
      (hTail P (fun i z ↦ z i) (standard_normal_independent _) standard_normal_coordinate_law a F h0 h1 hdom ha)
    simpa only [Measure.real,ENNReal.toReal_ofReal hη.le] using hh
  have hsub : {z | ε < ‖(d/Real.sqrt (W z)) • X z-X z‖} ⊆
      {z | ∃ t, M < |X z t|} ∪ {z | δ < |W z-1|} := by
    intro z hz
    by_contra hh
    have hnX : ‖X z‖ ≤ M := by
      apply (pi_norm_le_iff_of_nonneg hM.le).mpr
      intro t
      have hb : |X z t| ≤ M := le_of_not_gt (fun h ↦ hh (Or.inl ⟨t,h⟩))
      simpa only [Real.norm_eq_abs] using hb
    have hw : |W z-1| ≤ δ := le_of_not_gt (fun h ↦ hh (Or.inr h))
    have hw0 : 0 ≤ W z := div_nonneg (sqNorm_nonneg _) (Nat.cast_nonneg n)
    have hr := radial_ratio_gap (W z) d δ hw0 hδ.le hδ1 hw hd
    have he : (d/Real.sqrt (W z)) • X z-X z=(d/Real.sqrt (W z)-1) • X z := by
      rw [sub_smul,one_smul]
    have hb : ‖(d/Real.sqrt (W z)) • X z-X z‖ ≤ 4*δ*M := by
      rw [he,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul hr hnX (norm_nonneg _) (by positivity)
    change ε < ‖(d/Real.sqrt (W z)) • X z-X z‖ at hz
    linarith
  have hh := (measureReal_mono (μ := P) hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  have hR := residual_energy_tail n hn S hS hi δ hδ
  have htotal := add_le_add hTailR.le hR
  exact hh.trans (by simpa only [add_assoc] using htotal)

end GaussianRadialCoupling
end ResidualProcesses
