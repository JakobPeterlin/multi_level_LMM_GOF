import Mathlib.Tactic

/-! The finite grid behind the paper's Gaussian chaining estimate. This is
the `C = α = 1` case used for the indicator and smooth-weight covariance
metrics, including when the ordering cdf has atoms. -/

open Finset
open scoped BigOperators

namespace ResidualProcesses
namespace Covering

/-- For any map into `[0,1]`, one can choose at most `N+1` representatives
whose images are within `1/N` of every image value. The construction uses
occupied bins, so it also handles atoms and unattained endpoints. -/
theorem finite_cdf_grid_on {ι : Type*} [Nonempty ι]
    (F : ι → ℝ) (h0 : ∀ t, 0 ≤ F t)
    (h1 : ∀ t, F t ≤ 1) (N : ℕ) (hN : 0 < N) :
    ∃ T : Finset ι, T.card ≤ N+1 ∧
      ∀ t : ι, ∃ s ∈ T, |F t-F s| ≤ 1/(N:ℝ) := by
  classical
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  let b (t : ι) : ℕ := ⌊(N : ℝ)*F t⌋₊
  have hbnd (t : ι) : b t < N+1 := by
    have hmul := mul_le_mul_of_nonneg_left (h1 t) hNr.le
    exact (Nat.floor_lt (mul_nonneg hNr.le (h0 t))).2 (by norm_num at hmul ⊢; linarith)
  let rep (k : ℕ) : ι := if hk : ∃ t, b t = k then Classical.choose hk
    else Classical.choice ‹Nonempty ι›
  let T := (range (N+1)).image rep
  refine ⟨T, (card_image_le).trans (by simp), ?_⟩
  intro t
  let k := b t
  have hex : ∃ u, b u = k := ⟨t, rfl⟩
  have hrep : b (rep k) = k := by simp [rep, hex, Classical.choose_spec hex]
  refine ⟨rep k, mem_image.mpr ⟨k, mem_range.mpr (hbnd t), rfl⟩, ?_⟩
  have ht0 : 0 ≤ (N : ℝ)*F t := mul_nonneg hNr.le (h0 t)
  have hs0 : 0 ≤ (N : ℝ)*F (rep k) := mul_nonneg hNr.le (h0 (rep k))
  have htl : (k : ℝ) ≤ (N : ℝ)*F t := Nat.floor_le ht0
  have htu : (N : ℝ)*F t < (k : ℝ)+1 := Nat.lt_floor_add_one _
  have hsl : (k : ℝ) ≤ (N : ℝ)*F (rep k) := by
    calc
      (k : ℝ) = (b (rep k) : ℝ) := by exact_mod_cast hrep.symm
      _ ≤ (N : ℝ)*F (rep k) := Nat.floor_le hs0
  have hsu : (N : ℝ)*F (rep k) < (k : ℝ)+1 := by
    calc
      (N : ℝ)*F (rep k) < (b (rep k) : ℝ)+1 := Nat.lt_floor_add_one _
      _ = (k : ℝ)+1 := by rw [hrep]
  have hleft : (F (rep k)-F t) * (N : ℝ) ≤ 1 := by nlinarith
  have hright : (F t-F (rep k)) * (N : ℝ) ≤ 1 := by nlinarith
  rw [abs_le]
  constructor
  · have hd := (le_div_iff₀ hNr).2 hleft
    linarith
  · exact (le_div_iff₀ hNr).2 hright

/-- The real-indexed version used in the manuscript. -/
theorem finite_cdf_grid (F : ℝ → ℝ) (h0 : ∀ t, 0 ≤ F t)
    (h1 : ∀ t, F t ≤ 1) (N : ℕ) (hN : 0 < N) :
    ∃ T : Finset ℝ, T.card ≤ N+1 ∧
      ∀ t : ℝ, ∃ s ∈ T, |F t-F s| ≤ 1/(N:ℝ) :=
  finite_cdf_grid_on F h0 h1 N hN

/-- Choose a map to a finite cdf grid, retaining both its cardinal bound
and its approximation guarantee. -/
theorem finite_cdf_map {ι : Type*} [Nonempty ι]
    (F : ι → ℝ) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1)
    (N : ℕ) (hN : 0 < N) :
    ∃ (S : Finset ι) (π : ι → ι), S.card ≤ N+1 ∧
      (∀ t, π t ∈ S) ∧ (∀ t, |F t-F (π t)| ≤ 1/(N:ℝ)) := by
  classical
  obtain ⟨S,hcard,hnet⟩ := finite_cdf_grid_on F h0 h1 N hN
  choose π hπmem hπerr using hnet
  exact ⟨S, π, hcard, hπmem, hπerr⟩

/-- Dyadic grids for a finite index set can be chosen to become the identity
eventually. This discharges the approximation premise of finite-process
chaining without imposing any regularity of the sample paths. -/
theorem finite_dyadic_cdf_maps {ι : Type*} [Fintype ι] [Nonempty ι]
    (F : ι → ℝ) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1) :
    ∃ (S : ℕ → Finset ι) (π : ℕ → ι → ι),
      (∀ k, (S k).card ≤ 4^k+1) ∧
      (∀ k t, π k t ∈ S k) ∧
      (∀ k t, |F t-F (π k t)| ≤ 1/(4:ℝ)^k) ∧
      (∀ k, Fintype.card ι ≤ k → π k = id) := by
  classical
  have hgrid (k : ℕ) := finite_cdf_map F h0 h1 (4^k) (by positivity)
  choose S π hcard hmem herr using hgrid
  let S' (k : ℕ) := if Fintype.card ι ≤ k then Finset.univ else S k
  let π' (k : ℕ) := if Fintype.card ι ≤ k then id else π k
  refine ⟨S', π', ?_, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : Fintype.card ι ≤ k
    · have hpow : k ≤ 4^k := (Nat.lt_pow_self (by norm_num : 1 < 4)).le
      simp only [S', hk, ↓reduceIte, Finset.card_univ]
      omega
    · simpa [S', hk] using hcard k
  · intro k t
    by_cases hk : Fintype.card ι ≤ k <;> simp [S', π', hk, hmem]
  · intro k t
    by_cases hk : Fintype.card ι ≤ k
    · simp [π', hk]
    · simpa [π', hk] using herr k t
  · intro k hk
    simp [π', hk]

/-- The universal covariance modulus therefore has a deterministic
finite grid with at most `N+1` points and squared radius `1/N`. -/
theorem finite_covariance_grid (F : ℝ → ℝ) (h0 : ∀ t, 0 ≤ F t)
    (h1 : ∀ t, F t ≤ 1) (ρ : ℝ → ℝ → ℝ)
    (hρ : ∀ s t, ρ s t ^ 2 ≤ |F s-F t|)
    (N : ℕ) (hN : 0 < N) :
    ∃ T : Finset ℝ, T.card ≤ N+1 ∧
      ∀ t : ℝ, ∃ s ∈ T, ρ t s ^ 2 ≤ 1/(N:ℝ) := by
  obtain ⟨T,hcard,hnet⟩ := finite_cdf_grid F h0 h1 N hN
  refine ⟨T,hcard,?_⟩
  intro t
  obtain ⟨s,hs,herr⟩ := hnet t
  exact ⟨s,hs,(hρ t s).trans herr⟩

/-- In the paper's indicator case, the covariance semimetric is totally
bounded in the concrete finite-net sense. The result makes no continuity
or atomlessness assumption on the ordering cdf. -/
theorem covariance_metric_finite_nets (F : ℝ → ℝ)
    (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1)
    (ρ : ℝ → ℝ → ℝ)
    (hρ : ∀ s t, ρ s t ^ 2 ≤ |F s-F t|) :
    ∀ ε : ℝ, 0 < ε → ∃ T : Finset ℝ,
      ∀ t : ℝ, ∃ s ∈ T, ρ t s < ε := by
  intro ε hε
  have hεsq : 0 < ε^2 := sq_pos_of_pos hε
  obtain ⟨N,hNbig⟩ := exists_nat_gt (1/ε^2)
  have hN : 0 < N := by
    have hpos : (0:ℝ) < N := lt_trans (one_div_pos.mpr hεsq) hNbig
    exact_mod_cast hpos
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  have hmesh : 1/(N:ℝ) < ε^2 := by
    have hmul := (div_lt_iff₀ hεsq).1 hNbig
    apply (div_lt_iff₀ hNr).2
    nlinarith
  obtain ⟨T,_,hnet⟩ := finite_covariance_grid F h0 h1 ρ hρ N hN
  refine ⟨T,?_⟩
  intro t
  obtain ⟨s,hs,hbound⟩ := hnet t
  refine ⟨s,hs,?_⟩
  nlinarith

end Covering
end ResidualProcesses
