import ResidualProcesses.MonteCarlo
import Mathlib.Probability.Independence.InfinitePi

/-! Growing-reference binomial limits from an actual infinite iid sample
and the strong law. No empirical-cdf approximation is postulated. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
set_option autoImplicit false
namespace ResidualProcesses
namespace BinomialRankLimit
variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- The hit fraction for arbitrary measurable events converges on the
original infinite product sample to its exact event probability. -/
theorem hit_mean (ν : Measure Ξ) [IsProbabilityMeasure ν] (A : Set Ξ) (hA : MeasurableSet A) :
    ∀ᵐ z ∂Measure.infinitePi (fun _ : ℕ ↦ ν),
      Tendsto (fun n ↦ (∑ i ∈ range n, A.indicator (fun _ ↦ (1 : ℝ)) (z i))/(n : ℝ))
        atTop (𝓝 (ν.real A)) := by
  let f := A.indicator (fun _ ↦ (1 : ℝ))
  have hfm : Measurable f := measurable_const.indicator hA
  let Q := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have hl i : HasLaw (fun z : ℕ → Ξ ↦ f (z i)) (ν.map f) Q :=
    (hasLaw_map hfm.aemeasurable).comp (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).hasLaw
  have hd i : IdentDistrib (fun z : ℕ → Ξ ↦ f (z i)) (fun z ↦ f (z 0)) Q Q :=
    ⟨(hl i).aemeasurable,(hl 0).aemeasurable,(hl i).map_eq.trans (hl 0).map_eq.symm⟩
  have hi : iIndepFun (fun i (z : ℕ → Ξ) ↦ f (z i)) Q := iIndepFun_infinitePi (fun _ ↦ hfm)
  have hint : Integrable (fun z : ℕ → Ξ ↦ f (z 0)) Q := by
    apply (integrable_const (1 : ℝ)).mono' (hl 0).aemeasurable.aestronglyMeasurable
    apply Eventually.of_forall
    intro z
    dsimp [f]
    by_cases h : z 0 ∈ A <;> simp [h]
  have hh := strong_law_ae_real (fun i (z : ℕ → Ξ) ↦ f (z i)) hint
    (fun i j hij ↦ hi.indepFun hij) hd
  have he : (∫ z : ℕ → Ξ, f (z 0) ∂Q)=ν.real A := by
    calc
      _ = ∫ x, f x ∂ν := by
        simpa only [Q,Function.comp_def,Function.eval] using
          (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) 0).hasLaw.integral_comp hfm.aestronglyMeasurable
      _ = _ := by
        change (∫ x, A.indicator 1 x ∂ν)=_
        exact integral_indicator_one hA
  rwa [he] at hh

/-- The plus-one convention has the same limit as the empirical hit mean. -/
theorem plus_one_limit (a : ℕ → ℝ) (p : ℝ)
    (h : Tendsto (fun n ↦ a n/(n : ℝ)) atTop (𝓝 p)) :
    Tendsto (fun n ↦ (1+a n)/((n : ℝ)+1)) atTop (𝓝 p) := by
  have hi : Tendsto (fun n : ℕ ↦ 1/((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hh := (h.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hi)).add hi
  simp only [sub_zero,mul_one,add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnr : (n : ℝ)≠0 := by exact_mod_cast (by omega : n≠0)
  have hnp : (n : ℝ)+1≠0 := by positivity
  field_simp
  <;> ring

/-- The actual finite prefix has exactly the B-fold independent draw law. -/
theorem prefix_law (ν : Measure Ξ) [IsProbabilityMeasure ν] (B : ℕ) :
    HasLaw (fun z : ℕ → Ξ ↦ fun i : Fin B ↦ z i.val)
      (Measure.pi (fun _ : Fin B ↦ ν)) (Measure.infinitePi (fun _ : ℕ ↦ ν)) := by
  have hi : iIndepFun (fun i (z : ℕ → Ξ) ↦ z i) (Measure.infinitePi (fun _ : ℕ ↦ ν)) :=
    iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hr := hi.precomp (g := fun i : Fin B ↦ i.val) Fin.val_injective
  exact hr.hasLaw_pi (fun i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i.val).hasLaw)
/-- The binomial rejection function approaches its strict threshold away
from the boundary probability, with the implemented natural floor. -/
theorem binomial_limit (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (A : Set Ξ) (hA : MeasurableSet A) (B : ℕ → ℕ)
    (hB : Tendsto B atTop atTop) (α : ℝ) (hne : ν.real A ≠ α) :
    Tendsto (fun n ↦ MonteCarlo.binomCDF (B n) ⌊α*((B n : ℝ)+1)⌋₊ (ν.real A))
      atTop (𝓝 (if ν.real A < α then 1 else 0)) := by
  classical
  let Q := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let g := fun n (z : ℕ → Ξ) ↦
    (1+∑ i ∈ range n, A.indicator (fun _ ↦ (1 : ℝ)) (z i))/((n : ℝ)+1)
  have hg n : Measurable (g n) := by
    apply Measurable.div_const
    apply measurable_const.add
    exact Finset.measurable_sum _ (fun i _ ↦
      (measurable_const.indicator hA).comp (measurable_pi_apply i))
  let E := fun n ↦ {z : ℕ → Ξ | g (B n) z ≤ α}
  have hE n : MeasurableSet (E n) := measurableSet_le (hg _) measurable_const
  have hconv : ∀ᵐ z ∂Q, Tendsto (fun n ↦ (E n).indicator (fun _ ↦ (1 : ℝ)) z)
      atTop (𝓝 (if ν.real A < α then 1 else 0)) := by
    filter_upwards [hit_mean ν A hA] with z hz
    have hlim := (plus_one_limit _ _ hz).comp hB
    by_cases h : ν.real A < α
    · rw [if_pos h]
      apply tendsto_const_nhds.congr'
      filter_upwards [hlim.eventually (gt_mem_nhds h)] with n hn
      simp only [E,Set.indicator,Set.mem_setOf_eq]
      change g (B n) z < α at hn
      rw [if_pos hn.le]
    · rw [if_neg h]
      have h' : α < ν.real A := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hne)
      apply tendsto_const_nhds.congr'
      filter_upwards [hlim.eventually (lt_mem_nhds h')] with n hn
      simp only [E,Set.indicator,Set.mem_setOf_eq]
      change α < g (B n) z at hn
      rw [if_neg (not_le_of_gt hn)]
  have hint := tendsto_integral_of_dominated_convergence (μ := Q) (fun _ ↦ (1 : ℝ))
    (fun n ↦ (measurable_const.indicator (hE n)).aestronglyMeasurable)
    (integrable_const 1)
    (fun n ↦ Eventually.of_forall (fun z ↦ by
      dsimp only [Set.indicator]
      split_ifs <;> norm_num)) hconv
  simp only [integral_const,probReal_univ,one_smul] at hint
  have heq n : Q.real (E n)=
      MonteCarlo.binomCDF (B n) ⌊α*((B n : ℝ)+1)⌋₊ (ν.real A) := by
    have hs : MeasurableSet {v : Fin (B n) → Ξ |
        (univ.filter (fun i ↦ v i ∈ A)).card < ⌊α*((B n : ℝ)+1)⌋₊} := by
      rw [MonteCarlo.countSet_lt_eq_biUnion (B := B n) A]
      exact Finset.measurableSet_biUnion _ (fun j _ ↦ MonteCarlo.measurableSet_countSet hA j)
    have hm := (prefix_law ν (B n)).measureReal_eq (p := fun v : Fin (B n) → Ξ ↦
        (univ.filter (fun i ↦ v i ∈ A)).card < ⌊α*((B n : ℝ)+1)⌋₊) hs
    have hset : E n={z : ℕ → Ξ |
        (univ.filter (fun i : Fin (B n) ↦ z i.val ∈ A)).card < ⌊α*((B n : ℝ)+1)⌋₊} := by
      ext z
      have hsum : (∑ i ∈ range (B n), A.indicator (fun _ ↦ (1 : ℝ)) (z i))=
          ((univ.filter (fun i : Fin (B n) ↦ z i.val ∈ A)).card : ℝ) := by
        rw [← Fin.sum_univ_eq_sum_range]
        simp only [Set.indicator,Finset.sum_boole]
      change (1+∑ i ∈ range (B n), A.indicator (fun _ ↦ (1 : ℝ)) (z i))/((B n : ℝ)+1) ≤ α ↔ _
      simp only [Set.mem_setOf_eq]
      rw [hsum,div_le_iff₀ (by positivity : (0 : ℝ)<(B n : ℝ)+1)]
      by_cases ha : 0 ≤ α*((B n : ℝ)+1)
      · rw [Nat.lt_iff_add_one_le,Nat.le_floor_iff ha]
        push_cast
        constructor <;> intro h <;> linarith
      · rw [Nat.floor_of_nonpos (le_of_not_ge ha)]
        have hc : (0 : ℝ) ≤ (univ.filter (fun i : Fin (B n) ↦ z i.val ∈ A)).card := by positivity
        constructor <;> intro h
        · linarith
        · omega
    rw [hset,hm]
    exact MonteCarlo.binomial_cdf_law ν hA (B n) _
  convert hint using 1
  funext n
  change _=(∫ a, (E n).indicator 1 a ∂Q)
  rw [integral_indicator_one (hE n),heq n]

/-- Integrating the actual binomial rejection probability gives the ideal
strict-tail rejection probability when its boundary has zero primary mass. -/
theorem integrated_limit (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (B : ℕ → ℕ) (hB : Tendsto B atTop atTop)
    (α : ℝ) (hα0 : 0 ≤ α) (hα : α < 1)
    (hboundary : ∀ᵐ x ∂μ, ν.real {z | x ≤ z} ≠ α) :
    Tendsto (fun n ↦ ∫ x, MonteCarlo.binomCDF (B n) ⌊α*((B n : ℝ)+1)⌋₊
      (ν.real {z | x ≤ z}) ∂μ) atTop (𝓝 (μ.real {x | ν.real {z | x ≤ z} < α})) := by
  have htail : Antitone (fun x : ℝ ↦ ν.real {z | x ≤ z}) := by
    intro x y hxy
    exact measureReal_mono (fun z hz ↦ hxy.trans hz)
  have hk n : ⌊α*((B n : ℝ)+1)⌋₊ ≤ B n+1 := by
    apply Nat.le_of_lt
    apply (Nat.floor_lt (mul_nonneg hα0 (by positivity))).mpr
    push_cast
    nlinarith
  have hlim : ∀ᵐ x ∂μ, Tendsto
      (fun n ↦ MonteCarlo.binomCDF (B n) ⌊α*((B n : ℝ)+1)⌋₊ (ν.real {z | x ≤ z}))
      atTop (𝓝 ({x | ν.real {z | x ≤ z} < α}.indicator (fun _ ↦ (1 : ℝ)) x)) := by
    filter_upwards [hboundary] with x hx
    exact binomial_limit ν {z | x ≤ z} (measurableSet_le measurable_const measurable_id) B hB α hx
  have hh := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ ↦ (1 : ℝ))
    (fun n ↦ ((MonteCarlo.binomCDF_continuous _ _).measurable.comp htail.measurable).aestronglyMeasurable)
    (integrable_const 1) (fun n ↦ Eventually.of_forall (fun x ↦ by
      dsimp only [Function.comp_def]
      rw [Real.norm_eq_abs,abs_of_nonneg (MonteCarlo.binomCDF_nonneg _ _ ⟨measureReal_nonneg,measureReal_le_one⟩)]
      exact MonteCarlo.binomCDF_le_one _ _ (hk n) ⟨measureReal_nonneg,measureReal_le_one⟩)) hlim
  change Tendsto _ _ (𝓝 (∫ x, {x | ν.real {z | x ≤ z} < α}.indicator 1 x ∂μ)) at hh
  rwa [integral_indicator_one (measurableSet_lt htail.measurable measurable_const)] at hh

end BinomialRankLimit
end ResidualProcesses
