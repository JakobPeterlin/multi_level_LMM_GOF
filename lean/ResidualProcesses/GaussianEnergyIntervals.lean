import ResidualProcesses.GaussianDirectionSplit
import ResidualProcesses.GaussianQuadraticConditioning

/-! Actual finite weighted Gaussian energies: algebraic direction splitting
and dimension-free interval bounds from the sampling law. -/

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace ResidualProcesses
namespace GaussianEnergyIntervals

open GaussianDirectionSplit GaussianMaxSections GaussianLinear

variable {Ω ι T : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype T]

noncomputable def energy (p : T → ℝ) (a : T → EuclideanSpace ℝ ι) (z : ι → ℝ) : ℝ :=
  ∑ t, p t*(∑ i, a t i*z i)^2

noncomputable def quadratic (p : T → ℝ) (a : T → EuclideanSpace ℝ ι)
    (u : EuclideanSpace ℝ ι) : ℝ := ∑ t, p t*(inner ℝ (a t) u)^2

noncomputable def linearTerm (p : T → ℝ) (a : T → EuclideanSpace ℝ ι)
    (u : EuclideanSpace ℝ ι) (r : ι → ℝ) : ℝ :=
  ∑ t, 2*p t*(inner ℝ (a t) u)*(∑ i, a t i*r i)

theorem energy_measurable (p : T → ℝ) (a : T → EuclideanSpace ℝ ι) :
    Measurable (energy p a) := by unfold energy; fun_prop

theorem linearTerm_measurable (p : T → ℝ) (a : T → EuclideanSpace ℝ ι)
    (u : EuclideanSpace ℝ ι) : Measurable (linearTerm p a u) := by
  unfold linearTerm; fun_prop

/-- Exact quadratic expansion; no distributional premise. -/
theorem energy_decomposition (p : T → ℝ) (a : T → EuclideanSpace ℝ ι)
    (u : EuclideanSpace ℝ ι) (Z : ι → Ω → ℝ) (ω : Ω) :
    energy p a (fun i ↦ Z i ω)=quadratic p a u*(coordinate u Z ω)^2+
      linearTerm p a u (residual u Z ω)*coordinate u Z ω+energy p a (residual u Z ω) := by
  classical
  have hd t : (∑ i, a t i*Z i ω)=(inner ℝ (a t) u)*coordinate u Z ω+
      ∑ i, a t i*residual u Z ω i := process_decomposition u a Z t ω
  simp only [energy,quadratic,linearTerm,Finset.sum_mul,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  rw [hd t]
  ring

/-- Actual iid standard Gaussian input gives a quadratic interval bound
whenever one unit coefficient direction has positive integrated energy. -/
theorem energy_interval (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ι → Ω → ℝ) (hmZ : ∀ i, Measurable (Z i)) (hi : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (p : T → ℝ) (a : T → EuclideanSpace ℝ ι)
    (u : EuclideanSpace ℝ ι) (hu : ‖u‖=1)
    (q₀ x h : ℝ) (hq₀ : 0 < q₀) (hq : q₀ ≤ quadratic p a u) (hh : 0 ≤ h) :
    P.real {ω | x ≤ energy p a (fun i ↦ Z i ω) ∧ energy p a (fun i ↦ Z i ω) ≤ x+h} ≤
      2*Real.sqrt (h/q₀)*upperDensity := by
  classical
  let ν := P.map (residual u Z)
  letI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (residual_measurable u Z hmZ).aemeasurable).mpr inferInstance
  have hLaw := direction_joint_law P u hu Z hmZ hi hZ
  have hS : MeasurableSet {z : ℝ × (ι → ℝ) |
      x ≤ quadratic p a u*z.1^2+linearTerm p a u z.2*z.1+energy p a z.2 ∧
      quadratic p a u*z.1^2+linearTerm p a u z.2*z.1+energy p a z.2 ≤ x+h} := by
    have hB := linearTerm_measurable p a u
    have hC := energy_measurable p a
    measurability
  have he := hLaw.measureReal_eq hS
  simp only [← energy_decomposition] at he
  rw [he]
  exact GaussianQuadraticConditioning.product_quadratic_interval ν (linearTerm p a u) (energy p a)
    (linearTerm_measurable p a u) (energy_measurable p a) 0 (quadratic p a u) q₀ x h hq₀ hq hh

/-- The entropy and integrated-variance assumptions supply the needed
direction, with a uniform constant and no spectral lower-bound premise. -/
theorem geometric_energy_interval (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ι → Ω → ℝ) (hmZ : ∀ i, Measurable (Z i)) (hi : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (hsum : ∑ t, p t=1)
    (a : T → EuclideanSpace ℝ ι) (ha : ∀ t, ‖a t‖ ≤ 1)
    (F : T → ℝ) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1)
    (hdom : ∀ s t, (dist (a s) (a t))^2 ≤ |F s-F t|)
    (v : ℝ) (hv : 0 < v) (henergy : v^2 ≤ ∑ t, p t*‖a t‖^2)
    (x h : ℝ) (hh : 0 ≤ h) :
    P.real {ω | x ≤ energy p a (fun i ↦ Z i ω) ∧ energy p a (fun i ↦ Z i ω) ≤ x+h} ≤
      2*Real.sqrt (h/(v^4/(32*(GaussianEnergyDirection.bins v : ℝ))))*upperDensity := by
  classical
  obtain ⟨u,hu,hq⟩ := GaussianEnergyDirection.nondegenerate_direction p hp hsum a ha F h0 h1 hdom v hv henergy
  have hpos : (0 : ℝ) < GaussianEnergyDirection.bins v := by exact_mod_cast GaussianEnergyDirection.bins_pos v
  exact energy_interval P Z hmZ hi hZ p a u hu _ x h (by positivity) hq hh

end GaussianEnergyIntervals
end ResidualProcesses
