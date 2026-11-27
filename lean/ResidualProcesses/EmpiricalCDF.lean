import ResidualProcesses.Probability
import Mathlib.Topology.Order.IntermediateValue

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped BigOperators

namespace ResidualProcesses
namespace EmpiricalCDF

/-- A finite quantile grid controls the entire cdf, including both tails. -/
theorem quantile_grid_bound (F Fn : ℝ → ℝ) (q : ℕ → ℝ)
    (N : ℕ) (hN : 0 < N) (δ : ℝ) (hδ : 0 ≤ δ)
    (hF : StrictMono F) (hF0 : ∀ t, 0 ≤ F t) (hF1 : ∀ t, F t < 1)
    (hFn : Monotone Fn) (hFn0 : ∀ t, 0 ≤ Fn t) (hFn1 : ∀ t, Fn t ≤ 1)
    (hq : ∀ k, 0 < k → k < N → F (q k) = (k : ℝ) / N)
    (herr : ∀ k, 0 < k → k < N → |Fn (q k) - F (q k)| ≤ δ) (t : ℝ) :
    |Fn t - F t| ≤ δ + 1 / N := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  let k := ⌊(N : ℝ) * F t⌋₊
  have hk0 : (0 : ℝ) ≤ (N : ℝ) * F t := mul_nonneg hNr.le (hF0 t)
  have hklo : (k : ℝ) ≤ (N : ℝ) * F t := Nat.floor_le hk0
  have hkhi : (N : ℝ) * F t < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hkN : k < N := (Nat.floor_lt hk0).2 (by nlinarith [hF1 t])
  have hlow : (k : ℝ) / N ≤ F t := (div_le_iff₀ hNr).2 (by nlinarith)
  have hupp : F t < ((k : ℝ) + 1) / N := (lt_div_iff₀ hNr).2 (by nlinarith)
  have hadd : ((k : ℝ) + 1) / N = (k : ℝ) / N + 1 / N := add_div _ _ _
  rw [abs_le]
  constructor
  · by_cases hk : k = 0
    · have ht0 := hFn0 t
      simp only [hk, Nat.cast_zero, zero_add] at hupp
      linarith
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have hqt : q k ≤ t := by
        by_contra h
        have hcontra := hF (lt_of_not_ge h)
        rw [hq k hkpos hkN] at hcontra
        linarith
      have hbound := hFn hqt
      have he := (abs_le.mp (herr k hkpos hkN)).1
      rw [hq k hkpos hkN] at he
      linarith
  · by_cases hkn : k + 1 < N
    · have htq : t ≤ q (k+1) := by
        by_contra h
        have hcontra := hF (lt_of_not_ge h)
        rw [hq (k+1) (by omega) hkn] at hcontra
        push_cast at hcontra
        linarith
      have hbound := hFn htq
      have he := (abs_le.mp (herr (k+1) (by omega) hkn)).2
      rw [hq (k+1) (by omega) hkn] at he
      push_cast at he
      linarith
    · have heq : k + 1 = N := by omega
      have heqr : (k : ℝ) + 1 = N := by exact_mod_cast heq
      have hdiv : (k : ℝ) / N + 1 / N = 1 := by
        rw [← add_div, heqr, div_self hNr.ne']
      linarith [hFn1 t]

/-- Quantiles in the open unit interval exist from continuity and the two tail limits. -/
theorem quantile_exists (F : ℝ → ℝ) (hF : Continuous F)
    (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1))
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : ∃ x, F x = p := by
  have hl : ∀ᶠ x in atBot, F x < p := (tendsto_order.1 h0).2 p hp0
  have hr : ∀ᶠ x in atTop, p < F x := (tendsto_order.1 h1).1 p hp1
  obtain ⟨a, ha⟩ := hl.exists
  obtain ⟨b, hb⟩ := hr.exists
  exact intermediate_value_univ a b hF ⟨ha.le, hb.le⟩

/-- The finite grids can be fixed deterministically, before observing any data. -/
theorem quantile_grids_exist (F : ℝ → ℝ) (hF : Continuous F)
    (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1)) :
    ∃ q : ℕ → ℕ → ℝ, ∀ N k, 0 < k → k < N → F (q N k) = (k : ℝ) / N := by
  classical
  have hex : ∀ N k : ℕ, ∃ x, (0 < k → k < N → F x = (k : ℝ) / N) := by
    intro N k
    by_cases hk : 0 < k ∧ k < N
    · have hNr : 0 < (N : ℝ) := by exact_mod_cast (lt_trans hk.1 hk.2)
      obtain ⟨x, hx⟩ := quantile_exists F hF h0 h1 ((k : ℝ)/N)
        (div_pos (by exact_mod_cast hk.1) hNr)
        ((div_lt_one hNr).2 (by exact_mod_cast hk.2))
      exact ⟨x, fun _ _ ↦ hx⟩
    · exact ⟨0, fun hk0 hkN ↦ False.elim (hk ⟨hk0, hkN⟩)⟩
  choose q hq using hex
  exact ⟨q,hq⟩

/-- Pólya's uniform-cdf principle in a form that also applies to the random
affine threshold maps in the paired example, after fixing a sample point.
The convergence assumption is only pointwise; uniform convergence is proved
with the finite quantile grid above. -/
theorem uniform_of_pointwise_cdf (Fn : ℕ → ℝ → ℝ) (F : ℝ → ℝ)
    (hF : Continuous F) (hstrict : StrictMono F)
    (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1))
    (hF0 : ∀ t, 0 ≤ F t) (hF1 : ∀ t, F t < 1)
    (hmono : ∀ᶠ n in atTop, Monotone (Fn n))
    (hFn0 : ∀ᶠ n in atTop, ∀ t, 0 ≤ Fn n t)
    (hFn1 : ∀ᶠ n in atTop, ∀ t, Fn n t ≤ 1)
    (hpoint : ∀ t, Tendsto (fun n ↦ Fn n t) atTop (𝓝 (F t))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t, |Fn n t - F t| < ε := by
  obtain ⟨q,hq⟩ := quantile_grids_exist F hF h0 h1
  intro ε hε
  have hsmall : ∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) < ε/2 :=
    (tendsto_order.1 tendsto_one_div_atTop_nhds_zero_nat).2 (ε/2) (by linarith)
  obtain ⟨N,hN,hmesh⟩ := ((eventually_gt_atTop 0).and hsmall).exists
  have hfinite : ∀ᶠ n in atTop, ∀ k ∈ range N,
      |Fn n (q N k) - F (q N k)| ≤ ε/2 := by
    apply (eventually_all_finset (range N)).2
    intro k _
    have hk := (Metric.tendsto_nhds.1 (hpoint (q N k))) (ε/2) (by linarith)
    filter_upwards [hk] with n hn
    exact le_of_lt (by simpa only [Real.dist_eq] using hn)
  filter_upwards [hmono, hFn0, hFn1, hfinite] with n hm hz ho hf
  intro t
  have hb := quantile_grid_bound F (Fn n) (q N) N hN (ε/2) (by linarith)
    hstrict hF0 hF1 hm hz ho (hq N)
    (fun k _ hk ↦ hf k (mem_range.2 hk)) t
  linarith

/-- Consistent affine thresholds move a continuous population cdf uniformly,
even though the thresholds themselves differ without a uniform bound over
the entire real line. This is the deterministic ingredient in the paired
indicator-replacement argument. -/
theorem uniform_affine_cdf (F : ℝ → ℝ)
    (hF : Continuous F) (hstrict : StrictMono F)
    (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1))
    (hF0 : ∀ t, 0 ≤ F t) (hF1 : ∀ t, F t < 1)
    (a b : ℝ) (hb : 0 < b) (an bn : ℕ → ℝ)
    (ha : Tendsto an atTop (𝓝 a)) (hbn : Tendsto bn atTop (𝓝 b)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ℝ,
      |F (an n + bn n * t) - F (a + b * t)| < ε := by
  let L : ℝ → ℝ := fun t ↦ F (a + b * t)
  let Ln : ℕ → ℝ → ℝ := fun n t ↦ F (an n + bn n * t)
  have hlinTop : Tendsto (fun t : ℝ ↦ a + b * t) atTop atTop := by
    apply tendsto_atTop.2
    intro y
    filter_upwards [eventually_ge_atTop ((y-a)/b)] with t ht
    have hmul := mul_le_mul_of_nonneg_left ht hb.le
    have heq : b * ((y-a)/b) = y-a := by field_simp
    linarith
  have hlinBot : Tendsto (fun t : ℝ ↦ a + b * t) atBot atBot := by
    apply tendsto_atBot.2
    intro y
    filter_upwards [eventually_le_atBot ((y-a)/b)] with t ht
    have hmul := mul_le_mul_of_nonneg_left ht hb.le
    have heq : b * ((y-a)/b) = y-a := by field_simp
    linarith
  have hLcont : Continuous L := hF.comp (continuous_const.add
    (continuous_const.mul continuous_id))
  have hLstrict : StrictMono L := by
    intro s t hst
    exact hstrict (by nlinarith [mul_lt_mul_of_pos_left hst hb])
  have hLnmono : ∀ᶠ n in atTop, Monotone (Ln n) := by
    have hpos : ∀ᶠ n in atTop, 0 < bn n := (tendsto_order.1 hbn).1 0 hb
    filter_upwards [hpos] with n hn
    intro s t hst
    exact hstrict.monotone (by nlinarith [mul_le_mul_of_nonneg_left hst hn.le])
  have hpoint : ∀ t, Tendsto (fun n ↦ Ln n t) atTop (𝓝 (L t)) := by
    intro t
    exact hF.continuousAt.tendsto.comp (ha.add (hbn.mul_const t))
  exact uniform_of_pointwise_cdf Ln L hLcont hLstrict
    (h0.comp hlinBot) (h1.comp hlinTop)
    (fun t ↦ hF0 _) (fun t ↦ hF1 _)
    hLnmono (Filter.Eventually.of_forall fun n t ↦ hF0 _)
    (Filter.Eventually.of_forall fun n t ↦ (hF1 _).le) hpoint

noncomputable def ecdf {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (t : ℝ) : ℝ :=
  (∑ i ∈ range n, threshold (X i ω) t) / n

theorem ecdf_monotone {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Monotone (ecdf X n ω) := by
  intro s t hst
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  apply Finset.sum_le_sum
  intro i _
  unfold threshold
  split_ifs <;> try norm_num
  all_goals linarith

theorem ecdf_nonneg {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (t : ℝ) :
    0 ≤ ecdf X n ω t := by
  apply div_nonneg _ (Nat.cast_nonneg n)
  apply Finset.sum_nonneg
  intro i _
  unfold threshold
  split_ifs <;> norm_num

theorem ecdf_le_one {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (t : ℝ) :
    ecdf X n ω t ≤ 1 := by
  by_cases hn : n = 0
  · simp [ecdf, hn]
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  apply (div_le_one hn').2
  calc
    _ ≤ ∑ _i ∈ range n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      unfold threshold
      split_ifs <;> norm_num
    _ = n := by simp

/-- Uniform empirical-cdf convergence is *derived* from iid sampling and a
continuous strictly increasing population cdf. No uniform law is a hypothesis. -/
theorem uniform_empirical_cdf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ)
    (hi : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (F : ℝ → ℝ) (hF : Continuous F) (hstrict : StrictMono F)
    (h0 : Tendsto F atBot (𝓝 0)) (h1 : Tendsto F atTop (𝓝 1))
    (hF0 : ∀ t, 0 ≤ F t) (hF1 : ∀ t, F t < 1)
    (hpop : ∀ t, (∫ ω, threshold (X 0 ω) t ∂μ) = F t) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ t : ℝ, |ecdf X n ω t - F t| < ε := by
  obtain ⟨q,hq⟩ := quantile_grids_exist F hF h0 h1
  have hall : ∀ᵐ ω ∂μ, ∀ N k, Tendsto (fun n ↦ ecdf X n ω (q N k))
      atTop (𝓝 (F (q N k))) := by
    apply ae_all_iff.2
    intro N
    apply ae_all_iff.2
    intro k
    simpa only [ecdf, hpop] using Probability.empirical_threshold_strong_law X hi hd (q N k)
  filter_upwards [hall] with ω hω
  intro ε hε
  have hsmall : ∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) < ε/2 :=
    (tendsto_order.1 tendsto_one_div_atTop_nhds_zero_nat).2 (ε/2) (by linarith)
  obtain ⟨N,hN,hmesh⟩ := ((eventually_gt_atTop 0).and hsmall).exists
  have hfinite : ∀ᶠ n in atTop, ∀ k ∈ range N,
      |ecdf X n ω (q N k) - F (q N k)| ≤ ε/2 := by
    apply (eventually_all_finset (range N)).2
    intro k _
    have hk := (Metric.tendsto_nhds.1 (hω N k)) (ε/2) (by linarith)
    filter_upwards [hk] with n hn
    exact le_of_lt (by simpa only [Real.dist_eq] using hn)
  filter_upwards [hfinite] with n hn
  intro t
  have hb := quantile_grid_bound F (ecdf X n ω) (q N) N hN (ε/2) (by linarith)
    hstrict hF0 hF1 (ecdf_monotone X n ω) (ecdf_nonneg X n ω) (ecdf_le_one X n ω)
    (hq N) (fun k _ hk ↦ hn k (mem_range.2 hk)) t
  linarith

end EmpiricalCDF
end ResidualProcesses
