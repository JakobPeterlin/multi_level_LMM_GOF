import ResidualProcesses.MonotoneWeightGeometry
import ResidualProcesses.FiniteIntervalBins

/-! A positive integrated Gaussian variance and the monotone-weight
entropy geometry produce a uniformly nondegenerate quadratic direction. -/

open Finset
open scoped BigOperators

namespace ResidualProcesses
namespace GaussianEnergyDirection

variable {T ι : Type*} [Fintype T] [DecidableEq T] [Fintype ι]

noncomputable def active (a : T → EuclideanSpace ℝ ι) (v : ℝ) : Finset T := by
  classical
  exact univ.filter (fun t ↦ v/2 ≤ ‖a t‖)

theorem active_mass (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (hsum : ∑ t, p t=1)
    (a : T → EuclideanSpace ℝ ι) (ha : ∀ t, ‖a t‖ ≤ 1)
    (v : ℝ) (hv : 0 < v) (henergy : v^2 ≤ ∑ t, p t*‖a t‖^2) :
    v^2/2 ≤ ∑ t ∈ active a v, p t := by
  classical
  have hpoint t : p t*‖a t‖^2 ≤ (if v/2 ≤ ‖a t‖ then p t else 0)+p t*(v^2/4) := by
    by_cases ht : v/2 ≤ ‖a t‖
    · rw [if_pos ht]
      have hsq : ‖a t‖^2 ≤ 1 := by nlinarith [norm_nonneg (a t),ha t]
      have hh := mul_le_mul_of_nonneg_left hsq (hp t)
      nlinarith [mul_nonneg (hp t) (sq_nonneg v)]
    · rw [if_neg ht,zero_add]
      apply mul_le_mul_of_nonneg_left _ (hp t)
      have hh := lt_of_not_ge ht
      nlinarith [norm_nonneg (a t)]
  have hh := sum_le_sum (fun t (_ : t ∈ univ) ↦ hpoint t)
  rw [sum_add_distrib,← Finset.sum_mul,hsum,one_mul] at hh
  have he : (∑ t ∈ active a v, p t)=∑ t, if v/2 ≤ ‖a t‖ then p t else 0 := by
    simp only [active,sum_filter]
  rw [he]
  nlinarith [sq_nonneg v]

noncomputable def bins (v : ℝ) : ℕ := FiniteIntervalBins.gridBins (1/2) (v^2/4)

theorem bins_pos (v : ℝ) : 0 < bins v := FiniteIntervalBins.grid_bins_pos _ _

theorem bins_cover (v : ℝ) (hv : 0 < v) : 1 ≤ (bins v : ℝ)*(v^2/16) := by
  have h := FiniteIntervalBins.grid_bins_cover (1/2) (v^2/4) (by positivity)
  change 2*(1/2 : ℝ) ≤ (bins v : ℝ)*(v^2/4/4) at h
  convert h using 1 <;> ring

set_option maxHeartbeats 1000000 in
/-- Integrated variance does not spread into arbitrarily many irrelevant
directions under the actual entropy geometry. A concrete positive Rayleigh
bound follows from finite binning and a normalized observed coefficient. -/
theorem nondegenerate_direction (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (hsum : ∑ t, p t=1)
    (a : T → EuclideanSpace ℝ ι) (ha : ∀ t, ‖a t‖ ≤ 1)
    (F : T → ℝ) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1)
    (hdom : ∀ s t, (dist (a s) (a t))^2 ≤ |F s-F t|)
    (v : ℝ) (hv : 0 < v) (henergy : v^2 ≤ ∑ t, p t*‖a t‖^2) :
    ∃ u : EuclideanSpace ℝ ι, ‖u‖=1 ∧
      v^4/(32*(bins v : ℝ)) ≤ ∑ t, p t*(inner ℝ (a t) u)^2 := by
  classical
  let H := bins v
  have hH : 0 < H := bins_pos v
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  let b := fun t ↦ FiniteIntervalBins.bin 0 (v^2/16) H hH (F t)
  obtain ⟨j,hj⟩ := FiniteIntervalBins.exists_heavy_bin (active a v) p H hH b
  let S := (active a v).filter (fun t ↦ b t=j)
  have hmass : v^2/(2*(H : ℝ)) ≤ ∑ t ∈ S, p t := by
    have hh := div_le_div_of_nonneg_right (active_mass p hp hsum a ha v hv henergy) hHR.le
    have heq : v^2/2/(H : ℝ)=v^2/(2*(H : ℝ)) := by ring
    rw [heq] at hh
    exact hh.trans hj
  have hmasspos : 0 < ∑ t ∈ S, p t := (div_pos (sq_pos_of_pos hv) (by positivity)).trans_le hmass
  have hSne : S.Nonempty := Finset.nonempty_of_sum_ne_zero hmasspos.ne'
  obtain ⟨t₀,ht₀⟩ := hSne
  have hactive t (ht : t ∈ S) : v/2 ≤ ‖a t‖ :=
    (mem_filter.mp ((mem_filter.mp ht).1)).2
  have hnorm0 : 0 < ‖a t₀‖ := (by positivity : 0 < v/2).trans_le (hactive t₀ ht₀)
  let u := ‖a t₀‖⁻¹ • a t₀
  have hu : ‖u‖=1 := by simp [u,norm_smul,abs_of_pos hnorm0,hnorm0.ne']
  have hbase : inner ℝ (a t₀) u=‖a t₀‖ := by
    simp only [u,inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp [hnorm0.ne']
  have hinner t (ht : t ∈ S) : v/4 ≤ inner ℝ (a t) u := by
    have hsame : b t=b t₀ := (mem_filter.mp ht).2.trans (mem_filter.mp ht₀).2.symm
    have hF := FiniteIntervalBins.same_bin_distance 0 (v^2/16) H hH (by positivity)
      (F t) (F t₀) (h0 t) (by linarith [h1 t,bins_cover v hv])
      (h0 t₀) (by linarith [h1 t₀,bins_cover v hv]) hsame
    have hdist : dist (a t) (a t₀) ≤ v/4 := by
      have hh := (hdom t t₀).trans hF
      nlinarith [dist_nonneg (x := a t) (y := a t₀)]
    have herr := abs_real_inner_le_norm (a t-a t₀) u
    rw [hu,mul_one,inner_sub_left,hbase,← dist_eq_norm] at herr
    have he := (abs_le.mp herr).1
    linarith [hactive t₀ ht₀]
  refine ⟨u,hu,?_⟩
  have hsmall : (v^2/16)*(∑ t ∈ S, p t) ≤ ∑ t ∈ S, p t*(inner ℝ (a t) u)^2 := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro t ht
    have hh : v^2/16 ≤ (inner ℝ (a t) u)^2 := by nlinarith [hinner t ht]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hh (hp t)
  have hfull : (∑ t ∈ S, p t*(inner ℝ (a t) u)^2) ≤ ∑ t, p t*(inner ℝ (a t) u)^2 :=
    sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun t _ _ ↦ mul_nonneg (hp t) (sq_nonneg _))
  have hmul := mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ v^2/16)
  have heq : (v^2/16)*(v^2/(2*(H : ℝ)))=v^4/(32*(H : ℝ)) := by ring
  rw [heq] at hmul
  exact hmul.trans (hsmall.trans hfull)

end GaussianEnergyDirection
end ResidualProcesses
