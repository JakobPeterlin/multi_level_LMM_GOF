import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! Lipschitz envelopes for bounded continuous test functions. These
deterministic approximations upgrade bounded-Lipschitz outer-expectation
limits to the bounded continuous tests of Hoffmann--Jørgensen convergence.
The approximation is pointwise, so no uniform continuity of the test
function on the (possibly noncompact) process space is required. -/

open Filter Topology

namespace ResidualProcesses
namespace LipschitzApproximation

variable {S : Type*} [PseudoMetricSpace S]

/-- Infimal Lipschitz envelope, at slope `k+1`. -/
noncomputable def lowerEnvelope (f : S → ℝ) (k : ℕ) (x : S) : ℝ :=
  ⨅ y, f y+((k:ℝ)+1)*dist x y

theorem envelope_bddBelow (f : S → ℝ) (hf0 : ∀ x, 0 ≤ f x) (k : ℕ) (x : S) :
    BddBelow (Set.range (fun y ↦ f y+((k:ℝ)+1)*dist x y)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨y,rfl⟩
  exact add_nonneg (hf0 y) (by positivity)

theorem lower_envelope_nonneg (f : S → ℝ) (hf0 : ∀ x, 0 ≤ f x) (k : ℕ) (x : S) :
    0 ≤ lowerEnvelope f k x := by
  let : Nonempty S := ⟨x⟩
  apply le_ciInf
  intro y
  exact add_nonneg (hf0 y) (by positivity)

theorem lower_envelope_le (f : S → ℝ) (hf0 : ∀ x, 0 ≤ f x) (k : ℕ) (x : S) :
    lowerEnvelope f k x ≤ f x := by
  have h := ciInf_le (envelope_bddBelow f hf0 k x) x
  simpa [lowerEnvelope] using h

theorem lower_envelope_lipschitz (f : S → ℝ) (hf0 : ∀ x, 0 ≤ f x) (k : ℕ) :
    LipschitzWith (Real.toNNReal ((k:ℝ)+1)) (lowerEnvelope f k) := by
  apply LipschitzWith.of_le_add_mul'
  intro x y
  let : Nonempty S := ⟨x⟩
  apply sub_le_iff_le_add.mp
  change lowerEnvelope f k x-((k:ℝ)+1)*dist x y ≤
    ⨅ z, f z+((k:ℝ)+1)*dist y z
  apply le_ciInf
  intro z
  have h := ciInf_le (envelope_bddBelow f hf0 k x) z
  change lowerEnvelope f k x ≤ f z+((k:ℝ)+1)*dist x z at h
  have hd := mul_le_mul_of_nonneg_left (dist_triangle x y z)
    (by positivity : 0 ≤ (k:ℝ)+1)
  nlinarith

/-- The lower envelopes approach every continuous test pointwise. -/
theorem lower_envelope_tendsto (f : S → ℝ) (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (x : S) :
    Tendsto (fun k ↦ lowerEnvelope f k x) atTop (𝓝 (f x)) := by
  let : Nonempty S := ⟨x⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hf.continuousAt (ε/2) (by positivity)
  obtain ⟨K,hK⟩ := exists_nat_gt (1/δ)
  filter_upwards [eventually_ge_atTop K] with k hk
  have hslope : 1 ≤ ((k:ℝ)+1)*δ := by
    have hk' : (K:ℝ) ≤ k := by exact_mod_cast hk
    have h := (div_lt_iff₀ hδ).mp hK
    nlinarith
  have hlo : f x-ε/2 ≤ lowerEnvelope f k x := by
    apply le_ciInf
    intro y
    by_cases hxy : dist y x < δ
    · have hclose := hd hxy
      rw [Real.dist_eq,abs_lt] at hclose
      have hp : 0 ≤ ((k:ℝ)+1)*dist x y := by positivity
      linarith [hclose.2]
    · have hxy' : δ ≤ dist x y := by simpa only [dist_comm] using le_of_not_gt hxy
      have h := mul_le_mul_of_nonneg_left hxy' (by positivity : 0 ≤ (k:ℝ)+1)
      linarith [hf0 y,hf1 x]
  have hhi := lower_envelope_le f hf0 k x
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

/-- Reflection gives a Lipschitz majorant while retaining the unit range. -/
noncomputable def upperEnvelope (f : S → ℝ) (k : ℕ) (x : S) : ℝ :=
  1-lowerEnvelope (fun y ↦ 1-f y) k x

theorem envelope_bounds (f : S → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (k : ℕ) (x : S) :
    0 ≤ lowerEnvelope f k x ∧ lowerEnvelope f k x ≤ f x ∧
      f x ≤ upperEnvelope f k x ∧ upperEnvelope f k x ≤ 1 := by
  have h0 : ∀ y, 0 ≤ 1-f y := fun y ↦ sub_nonneg.mpr (hf1 y)
  have ha := lower_envelope_nonneg (fun y ↦ 1-f y) h0 k x
  have hb := lower_envelope_le (fun y ↦ 1-f y) h0 k x
  refine ⟨lower_envelope_nonneg f hf0 k x,lower_envelope_le f hf0 k x,?_,?_⟩ <;>
    unfold upperEnvelope <;> linarith

theorem upper_envelope_lipschitz (f : S → ℝ) (hf1 : ∀ x, f x ≤ 1) (k : ℕ) :
    LipschitzWith (Real.toNNReal ((k:ℝ)+1)) (upperEnvelope f k) := by
  have h := lower_envelope_lipschitz (fun y ↦ 1-f y)
    (fun y ↦ sub_nonneg.mpr (hf1 y)) k
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [upperEnvelope,dist_sub_left] using h.dist_le_mul x y

theorem upper_envelope_tendsto (f : S → ℝ) (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (x : S) :
    Tendsto (fun k ↦ upperEnvelope f k x) atTop (𝓝 (f x)) := by
  have h := lower_envelope_tendsto (fun y ↦ 1-f y) (continuous_const.sub hf)
    (fun y ↦ sub_nonneg.mpr (hf1 y)) (fun y ↦ by linarith [hf0 y]) x
  simpa only [upperEnvelope,sub_sub_cancel] using h.const_sub 1

end LipschitzApproximation
end ResidualProcesses
