import ResidualProcesses.GaussianRankLimit
import ResidualProcesses.ScaleRankPower
import ResidualProcesses.ScalarVarianceReplacement

/-! Design-independent limits of the plus-one scalar rank experiment whose
primary is an absolute normalized F contrast and whose references are
independent absolute standard normals: exact calibration, variance-ratio
limits for fixed and growing B, and consistency under divergence. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal
set_option autoImplicit false
namespace ResidualProcesses
namespace ScalarFLimits
open SingleRankReplacement StochasticBounds LikelihoodPrediction

/-- Absolute standard normal reference law. -/
noncomputable abbrev refLaw : Measure ℝ := (gaussianReal 0 1).map abs

instance refLaw_atomless : NullSingletonClass refLaw :=
  GaussianRankVariance.absolute_atomless 1 one_ne_zero

/-- Uniform cdf approximation of the primary by the reference law gives
exact asymptotic calibration, for arbitrary reference counts and interior
cutoffs, with no rate relation. -/
theorem calibration (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
    (B k : ℕ → ℕ) (hk : ∀ n, 0 < k n) (hkB : ∀ n, k n ≤ B n)
    (hcdf : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x : ℝ,
      |(μ n).real {y | y ≤ x}-refLaw.real {y | y ≤ x}| ≤ η) :
    Tendsto (fun n ↦ ((μ n).prod (Measure.pi (fun _ : Fin (B n) ↦ refLaw))).real
      (rejection (B n) (k n))-(k n : ℝ)/(B n+1 : ℕ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [hcdf (e/2) (by positivity)] with n hn
  rw [Real.dist_eq,sub_zero]
  exact (rank_replacement_bound (μ n) refLaw (B n) (k n) (hk n) (hkB n) (e/2) hn).trans_lt
    (by linarith)

/-- Fixed reference count and implemented cutoff floor(alpha(B+1)). -/
theorem calibration_fixed (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
    (hcdf : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x : ℝ,
      |(μ n).real {y | y ≤ x}-refLaw.real {y | y ≤ x}| ≤ η)
    (B k : ℕ) (hk : 0 < k) (hkB : k ≤ B) :
    Tendsto (fun n ↦ ((μ n).prod (Measure.pi (fun _ : Fin B ↦ refLaw))).real
      (rejection B k)) atTop (𝓝 ((k : ℝ)/(B+1 : ℕ))) := by
  have h := calibration μ (fun _ ↦ B) (fun _ ↦ k) (fun _ ↦ hk) (fun _ ↦ hkB) hcdf
  have hh := h.add_const ((k : ℝ)/(B+1 : ℕ))
  simpa only [sub_add_cancel,zero_add] using hh

/-- Growing reference count: the implemented floor cutoff gives level alpha. -/
theorem calibration_growing (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
    (hcdf : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x : ℝ,
      |(μ n).real {y | y ≤ x}-refLaw.real {y | y ≤ x}| ≤ η)
    (B : ℕ → ℕ) (hB : Tendsto B atTop atTop) (α : ℝ) (hα : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n ↦ ((μ n).prod (Measure.pi (fun _ : Fin (B n) ↦ refLaw))).real
      (rejection (B n) ⌊α*(B n+1 : ℕ)⌋₊)) atTop (𝓝 α) := by
  have hr := RankRounding.rounding_limit B hB α hα.le
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [hcdf (e/2) (by positivity),RankRounding.eventually_interior B hB α hα hα1,
    (Metric.tendsto_nhds.mp hr) (e/2) (by positivity)] with n hn hint hround
  rw [Real.dist_eq] at hround ⊢
  have hb := rank_replacement_bound (μ n) refLaw (B n) ⌊α*(B n+1 : ℕ)⌋₊ hint.1 hint.2 (e/2) hn
  have htri := abs_sub_le (((μ n).prod (Measure.pi (fun _ : Fin (B n) ↦ refLaw))).real
    (rejection (B n) ⌊α*(B n+1 : ℕ)⌋₊)) ((⌊α*(B n+1 : ℕ)⌋₊ : ℝ)/(B n+1 : ℕ)) α
  linarith

/-- Fixed-B variance-ratio limit: the exact Gaussian binomial-tail integral. -/
theorem ratio_fixed (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ]
    (hcdf : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x : ℝ,
      |(μ n).real {y | y ≤ x}-ρ.real {y | y ≤ x}| ≤ η)
    (B k : ℕ) (hk : 0 < k) (hkB : k ≤ B) :
    Tendsto (fun n ↦ ((μ n).prod (Measure.pi (fun _ : Fin B ↦ refLaw))).real
      (rejection B k)) atTop
      (𝓝 (∫ x, MonteCarlo.binomCDF B k (refLaw.real {z | x ≤ z}) ∂ρ)) := by
  have h := GaussianRankVariance.varying_reference μ ρ refLaw (fun _ ↦ B) (fun _ ↦ k)
    (fun _ ↦ hk) (fun _ ↦ hkB) hcdf
  have hh := h.add_const ((ρ.prod (Measure.pi (fun _ : Fin B ↦ refLaw))).real (rejection B k))
  simp only [zero_add,sub_add_cancel] at hh
  rwa [GaussianRankVariance.binomial_probability ρ refLaw B k hk hkB] at hh

/-- Growing-B variance-ratio limit: the normal-tail formula at q/sqrt(v). -/
theorem ratio_growing (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
    (v : ℝ≥0) (hv : v≠0)
    (hcdf : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x : ℝ,
      |(μ n).real {y | y ≤ x}-((gaussianReal 0 v).map abs).real {y | y ≤ x}| ≤ η)
    (B : ℕ → ℕ) (hB : Tendsto B atTop atTop)
    (α q : ℝ) (hα : 0 < α) (hα1 : α < 1) (hq0 : 0 < q)
    (hq : cdf (gaussianReal 0 1) q=1-α/2) :
    Tendsto (fun n ↦ ((μ n).prod (Measure.pi (fun _ : Fin (B n) ↦ refLaw))).real
      (rejection (B n) ⌊α*(B n+1 : ℕ)⌋₊)) atTop
      (𝓝 (2*(1-cdf (gaussianReal 0 1) (q/Real.sqrt v)))) := by
  have hlim := GaussianRankLimit.growing v hv B hB α q hα hα1 hq0 hq
  apply Metric.tendsto_nhds.mpr
  intro e he
  filter_upwards [hcdf (e/2) (by positivity),RankRounding.eventually_interior B hB α hα hα1,
    (Metric.tendsto_nhds.mp hlim) (e/2) (by positivity)] with n hn hint hl
  rw [Real.dist_eq] at hl ⊢
  have hb := GaussianRankVariance.replacement (μ n) ((gaussianReal 0 v).map abs) refLaw (B n)
    ⌊α*(B n+1 : ℕ)⌋₊ hint.1 hint.2 (e/2) hn
  have htri := abs_sub_le (((μ n).prod (Measure.pi (fun _ : Fin (B n) ↦ refLaw))).real
    (rejection (B n) ⌊α*(B n+1 : ℕ)⌋₊))
    ((((gaussianReal 0 v).map abs).prod (Measure.pi (fun _ : Fin (B n) ↦ refLaw))).real
      (rejection (B n) ⌊α*(B n+1 : ℕ)⌋₊))
    (2*(1-cdf (gaussianReal 0 1) (q/Real.sqrt v)))
  linarith

/-! ### Consistency under divergence -/

/-- The scalar-experiment rank equals the plus-one count. -/
theorem array_rank (B : ℕ) (z : ℝ × (Fin B → ℝ)) :
    DataDrivenRanks.rank (FiniteRankCalibration.scaleScore
      (ScaleRankStability.array B (fun _ : Unit ↦ z.1) (fun b _ ↦ z.2 b))) 0=
      1+(univ.filter (fun i ↦ z.1 ≤ z.2 i)).card := by
  have he : FiniteRankCalibration.scaleScore
      (ScaleRankStability.array B (fun _ : Unit ↦ z.1) (fun b _ ↦ z.2 b))=
      fun b ↦ (DataDrivenRanks.rank (fun i ↦
        -ScaleRankStability.array B (fun _ : Unit ↦ z.1) (fun b _ ↦ z.2 b) i ()) b : ℝ) := by
    funext b
    simp only [FiniteRankCalibration.scaleScore]
    rfl
  rw [he,FiniteRankCalibration.rank_of_rank]
  exact ScaleRankPower.primary_count B (fun _ : Unit ↦ z.1) (fun b _ ↦ z.2 b) ()

theorem first_marginal (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (B : ℕ) (K : ℝ) :
    (μ.prod (Measure.pi (fun _ : Fin B ↦ ν))).real {z | z.1 ≤ K}=μ.real {x | x ≤ K} := by
  have he : {z : ℝ × (Fin B → ℝ) | z.1 ≤ K}={x : ℝ | x ≤ K} ×ˢ (Set.univ : Set (Fin B → ℝ)) := by
    ext z; simp
  rw [he,Measure.real,Measure.prod_prod,measure_univ,mul_one]
  rfl

theorem reference_marginal (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (B : ℕ) (b : Fin B) (K : ℝ) :
    (μ.prod (Measure.pi (fun _ : Fin B ↦ ν))).real {z | K < z.2 b}=ν.real {x | K < x} := by
  have he : {z : ℝ × (Fin B → ℝ) | K < z.2 b}=(Set.univ : Set ℝ) ×ˢ {v : Fin B → ℝ | K < v b} := by
    ext z; simp
  rw [he,Measure.real,Measure.prod_prod,measure_univ,one_mul]
  have hp := (measurePreserving_eval (fun _ : Fin B ↦ ν) b).measure_preimage
    (s := {x : ℝ | K < x}) (measurableSet_lt measurable_const measurable_id).nullMeasurableSet
  have hs : {v : Fin B → ℝ | K < v b}=Function.eval b ⁻¹' {x : ℝ | K < x} := rfl
  rw [hs,hp]
  rfl

theorem reference_tight (η : ℝ) (hη : 0 < η) : ∃ K : ℝ, refLaw.real {x | K < x} ≤ η := by
  have ht := StochasticBounds.norm_tail_vanishes refLaw
  have ht' := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp ht
  obtain ⟨n,hn⟩ := (ht'.eventually (ge_mem_nhds (show (0 : ℝ)<η from hη))).exists
  refine ⟨n,?_⟩
  simp only [Function.comp_apply] at hn
  refine le_trans (measureReal_mono ?_ (by finiteness)) hn
  intro x hx
  change (n : ℝ)<‖x‖
  change (n : ℝ)<x at hx
  exact hx.trans_le (le_abs_self x)

/-- Fixed B: divergence of the primary forces rejection at every cutoff k ≥ 1. -/
theorem consistency_fixed (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
    (hdiv : ∀ K : ℝ, Tendsto (fun n ↦ (μ n).real {x | x ≤ K}) atTop (𝓝 0))
    (B k : ℕ) (hk : 0 < k) :
    Tendsto (fun n ↦ ((μ n).prod (Measure.pi (fun _ : Fin B ↦ refLaw))).real
      (rejection B k)) atTop (𝓝 1) := by
  let P := fun n ↦ (μ n).prod (Measure.pi (fun _ : Fin B ↦ refLaw))
  have hf := ScaleRankPower.fixed_power (J := Unit) P B
    (fun _ z _ ↦ z.1) (fun _ z b _ ↦ z.2 b)
    (fun _ K ↦ by simpa only [P,first_marginal] using hdiv K)
    (by
      intro η hη
      obtain ⟨K,hK⟩ := reference_tight η hη
      exact ⟨K,Eventually.of_forall (fun n b _ ↦ by
        simpa only [P,reference_marginal] using hK)⟩)
  have hcover n : (1 : ℝ) ≤ (P n).real (rejection B k)+(P n).real {z : ℝ × (Fin B → ℝ) |
      DataDrivenRanks.rank (FiniteRankCalibration.scaleScore
        (ScaleRankStability.array B (fun _ : Unit ↦ z.1) (fun b _ ↦ z.2 b))) 0≠1} := by
    have hu : rejection B k ∪ {z : ℝ × (Fin B → ℝ) | DataDrivenRanks.rank
        (FiniteRankCalibration.scaleScore
        (ScaleRankStability.array B (fun _ : Unit ↦ z.1) (fun b _ ↦ z.2 b))) 0≠1}=Set.univ := by
      ext z
      simp only [Set.mem_union,Set.mem_univ,iff_true,Set.mem_ofPred_eq]
      by_cases hz : DataDrivenRanks.rank (FiniteRankCalibration.scaleScore
          (ScaleRankStability.array B (fun _ : Unit ↦ z.1) (fun b _ ↦ z.2 b))) 0=1
      · left
        rw [array_rank] at hz
        change 1+(univ.filter (fun i ↦ z.1 ≤ z.2 i)).card ≤ k
        omega
      · exact Or.inr hz
    have h := measureReal_union_le (μ := P n) (rejection B k) {z : ℝ × (Fin B → ℝ) |
      DataDrivenRanks.rank (FiniteRankCalibration.scaleScore
        (ScaleRankStability.array B (fun _ : Unit ↦ z.1) (fun b _ ↦ z.2 b))) 0≠1}
    rwa [hu,probReal_univ] at h
  have hlow := (tendsto_const_nhds (x := (1 : ℝ))).sub hf
  rw [sub_zero] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
  · intro n
    have := hcover n
    dsimp only
    linarith
  · intro n
    exact measureReal_le_one

/-- Growing B: divergence of the primary gives power one at every positive
level, for the implemented floor cutoff, with no rate condition. -/
theorem consistency_growing (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
    (hdiv : ∀ K : ℝ, Tendsto (fun n ↦ (μ n).real {x | x ≤ K}) atTop (𝓝 0))
    (B : ℕ → ℕ) (hB : Tendsto B atTop atTop) (α : ℝ) (hα : 0 < α) :
    Tendsto (fun n ↦ ((μ n).prod (Measure.pi (fun _ : Fin (B n) ↦ refLaw))).real
      (rejection (B n) ⌊α*(B n+1 : ℕ)⌋₊)) atTop (𝓝 1) := by
  let P := fun n ↦ (μ n).prod (Measure.pi (fun _ : Fin (B n) ↦ refLaw))
  have hbound n (K η : ℝ) (hη : 0 ≤ η) (hK : refLaw.real {x | K < x} ≤ η) :
      (P n).real {z : ℝ × (Fin (B n) → ℝ) | α < (DataDrivenRanks.rank
        (FiniteRankCalibration.scaleScore (ScaleRankStability.array (B n)
          (fun _ : Unit ↦ z.1) (fun b _ ↦ z.2 b))) 0 : ℝ)/(B n+1 : ℕ)} ≤
        (μ n).real {x | x ≤ K}+(1/(B n+1 : ℕ)+η)/α := by
    have h := ScaleRankPower.nonrejection_bound (J := Unit) (P n) (B n)
      (fun z _ ↦ z.1) (fun z b _ ↦ z.2 b)
      (by
        apply Measurable.of_eval
        intro b
        apply Measurable.of_eval
        intro _
        exact (measurable_pi_apply b).comp measurable_snd) () K α η hα hη
      (fun b ↦ by simpa only [P,reference_marginal] using hK)
    simpa only [P,first_marginal,Fintype.card_unit,Nat.cast_one,one_mul] using h
  have hN : Tendsto (fun n ↦ ((B n+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hB)
  have hi : Tendsto (fun n ↦ (1 : ℝ)/(B n+1 : ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hN
  have hg : Tendsto (fun n ↦ (P n).real {z : ℝ × (Fin (B n) → ℝ) | α < (DataDrivenRanks.rank
        (FiniteRankCalibration.scaleScore (ScaleRankStability.array (B n)
          (fun _ : Unit ↦ z.1) (fun b _ ↦ z.2 b))) 0 : ℝ)/(B n+1 : ℕ)}) atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      exact Eventually.of_forall (fun n ↦ ha.trans_le measureReal_nonneg)
    · intro ε hε
      let η := ε*α/3
      have hη : 0 < η := by dsimp [η]; positivity
      obtain ⟨K,hK⟩ := reference_tight η hη
      have hd := (hdiv K).eventually (gt_mem_nhds (show (0 : ℝ)<ε/3 by positivity))
      have hi' := hi.eventually (gt_mem_nhds hη)
      filter_upwards [hd,hi'] with n hd hi'
      have hb := hbound n K η hη.le hK
      have hsmall : (1/(B n+1 : ℕ)+η)/α < 2*ε/3 := by
        apply (div_lt_iff₀ hα).mpr
        dsimp only [η] at hi' ⊢
        nlinarith
      linarith
  have hcover n : (1 : ℝ) ≤ (P n).real (rejection (B n) ⌊α*(B n+1 : ℕ)⌋₊)+
      (P n).real {z : ℝ × (Fin (B n) → ℝ) | α < (DataDrivenRanks.rank
        (FiniteRankCalibration.scaleScore (ScaleRankStability.array (B n)
          (fun _ : Unit ↦ z.1) (fun b _ ↦ z.2 b))) 0 : ℝ)/(B n+1 : ℕ)} := by
    have hu : rejection (B n) ⌊α*(B n+1 : ℕ)⌋₊ ∪ {z : ℝ × (Fin (B n) → ℝ) | α < (DataDrivenRanks.rank
        (FiniteRankCalibration.scaleScore (ScaleRankStability.array (B n)
          (fun _ : Unit ↦ z.1) (fun b _ ↦ z.2 b))) 0 : ℝ)/(B n+1 : ℕ)}=Set.univ := by
      ext z
      simp only [Set.mem_union,Set.mem_univ,iff_true,Set.mem_ofPred_eq]
      by_cases hz : α < (DataDrivenRanks.rank (FiniteRankCalibration.scaleScore
          (ScaleRankStability.array (B n) (fun _ : Unit ↦ z.1) (fun b _ ↦ z.2 b))) 0 : ℝ)/(B n+1 : ℕ)
      · exact Or.inr hz
      · left
        rw [array_rank] at hz
        have hp := (RankRounding.pvalue_rejection (B n) α hα.le z.1 z.2).mp (le_of_not_gt hz)
        exact hp
    have h := measureReal_union_le (μ := P n) (rejection (B n) ⌊α*(B n+1 : ℕ)⌋₊)
      {z : ℝ × (Fin (B n) → ℝ) | α < (DataDrivenRanks.rank
        (FiniteRankCalibration.scaleScore (ScaleRankStability.array (B n)
          (fun _ : Unit ↦ z.1) (fun b _ ↦ z.2 b))) 0 : ℝ)/(B n+1 : ℕ)}
    rwa [hu,probReal_univ] at h
  have hlow := (tendsto_const_nhds (x := (1 : ℝ))).sub hg
  rw [sub_zero] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
  · intro n
    have := hcover n
    dsimp only
    linarith
  · intro n
    exact measureReal_le_one

/-! ### Scalar normalized contrasts -/

/-- A Gaussian numerator whose variance converges, divided by the square
root of a consistent fitted scale, has the limiting absolute-normal cdf,
uniformly in the threshold. Numerator and denominator may be dependent. -/
theorem varying_quotient_cdf {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X D : ℕ → Ω → ℝ) (v : ℕ → ℝ) (hv : ∀ n, 0 < v n) (v0 d : ℝ) (hv0 : 0 < v0) (hd : 0 < d)
    (hvlim : Tendsto v atTop (𝓝 v0))
    (hX : ∀ n, HasLaw (X n) (gaussianReal 0 (Real.toNNReal (v n))) (P n))
    (hD : Converges P D d) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x : ℝ,
      |(P n).real {ω | |X n ω/Real.sqrt (D n ω)| ≤ x}-
        (gaussianReal 0 (Real.toNNReal (v0/d))).real {z | |z| ≤ x}| ≤ η := by
  let c := fun n ↦ Real.sqrt (v0/v n)
  have hc n : 0 < c n := Real.sqrt_pos.mpr (div_pos hv0 (hv n))
  have hX' n : HasLaw (fun ω ↦ X n ω*c n) (gaussianReal 0 (Real.toNNReal v0)) (P n) := by
    have h := gaussianReal_mul_const (hX n) (c n)
    have he : (c n)^2*(v n)=v0 := by
      dsimp only [c]
      rw [Real.sq_sqrt (div_pos hv0 (hv n)).le]
      field_simp [(hv n).ne']
    have hv' : NNReal.mk ((c n)^2) (sq_nonneg _)*Real.toNNReal (v n)=Real.toNNReal v0 := by
      apply NNReal.coe_injective
      simp only [NNReal.coe_mul,NNReal.coe_mk,Real.coe_toNNReal _ (hv n).le,
        Real.coe_toNNReal _ hv0.le,he]
    rw [hv',mul_zero] at h
    exact h
  have hratio : Tendsto (fun n ↦ v0/v n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := v0)).div hvlim hv0.ne'
    rwa [div_self hv0.ne'] at h
  have hD' : Converges P (fun n ω ↦ D n ω*(v0/v n)) d := by
    have hr : Converges P (fun n _ ↦ v0/v n) 1 := by
      apply ShrinkingProbabilityBounds.deterministic_small P
      have := hratio.sub (tendsto_const_nhds (x := (1 : ℝ)))
      rwa [sub_self] at this
    have h := mul_converges P D (fun n _ ↦ v0/v n) d 1 hD hr
    rwa [mul_one] at h
  have hh := ScalarVarianceReplacement.gaussian_quotient_cdf P (fun n ω ↦ X n ω*c n)
    (fun n ω ↦ D n ω*(v0/v n)) v0 d hv0 hd hX' hD'
  intro η hη
  filter_upwards [hh η hη] with n hn
  intro x
  have he : (fun ω ↦ |X n ω/Real.sqrt (D n ω)| ≤ x)=
      (fun ω ↦ |X n ω*c n/Real.sqrt (D n ω*(v0/v n))| ≤ x) := by
    funext ω
    rw [Real.sqrt_mul' _ (div_pos hv0 (hv n)).le]
    change _=(|X n ω*c n/(Real.sqrt (D n ω)*c n)| ≤ x)
    rw [mul_div_mul_right _ _ (hc n).ne']
  have hset : {ω | |X n ω/Real.sqrt (D n ω)| ≤ x}={ω | |X n ω*c n/Real.sqrt (D n ω*(v0/v n))| ≤ x} := by
    ext ω
    exact iff_of_eq (congrFun he ω)
  rw [hset]
  exact hn x

end ScalarFLimits
end ResidualProcesses
