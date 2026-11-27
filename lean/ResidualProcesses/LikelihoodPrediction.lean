import ResidualProcesses.StochasticBounds
import ResidualProcesses.ShrinkingProbabilityBounds
import ResidualProcesses.RevisionChecks

/-! Probability steps in the low-rank likelihood and prediction argument.
The likelihood comparison is an explicit finite-sample inequality; neither
consistency of the fitted variance nor a small structured residual is assumed.
The matrix/determinant representation of an actual LMM is a separate obligation.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace LikelihoodPrediction

open StochasticBounds

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Convergence to a real constant in outer probability, allowing triangular laws. -/
def Converges (P : ℕ → Measure Ω) (X : ℕ → Ω → ℝ) (a : ℝ) : Prop :=
  Small P (fun n ω ↦ X n ω - a)

theorem small_of_norm_le_ae (P : ℕ → Measure Ω) (X Y : ℕ → Ω → ℝ)
    (hY : Small P Y) (h : ∀ n, ∀ᵐ ω ∂P n, |X n ω| ≤ |Y n ω|) : Small P X := by
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hY ε hε)
    (fun _ ↦ zero_le)
  intro n
  apply measure_mono_ae
  filter_upwards [h n] with ω hω
  exact fun hx ↦ hx.trans_le hω

theorem small_congr_ae (P : ℕ → Measure Ω) (X Y : ℕ → Ω → ℝ)
    (hY : Small P Y) (h : ∀ n, X n =ᵐ[P n] Y n) : Small P X := by
  apply small_of_norm_le_ae P X Y hY
  intro n
  filter_upwards [h n] with ω hω
  exact le_of_eq (congrArg abs hω)

theorem constant_bounded (P : ℕ → Measure Ω) (a : ℝ) :
    Bounded P (fun _ _ ↦ a) := by
  intro η hη
  refine ⟨|a|+1,by positivity,Eventually.of_forall (fun _ ↦ ?_)⟩
  have he : {ω : Ω | |a|+1 < ‖a‖} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, Set.mem_empty_iff_false, iff_false]
    linarith
  rw [he, measure_empty]
  exact ENNReal.ofReal_pos.mpr hη

theorem bounded_of_converges (P : ℕ → Measure Ω) (X : ℕ → Ω → ℝ) (a : ℝ)
    (hX : Converges P X a) : Bounded P X := by
  simpa only [sub_add_cancel] using bounded_add P
    (fun n ω ↦ X n ω-a) (fun _ _ ↦ a) (small_bounded P _ hX) (constant_bounded P a)

/-- Continuous mapping at a constant, without measurability assumptions on the
random functions (the probabilities in `Small` are outer probabilities). -/
theorem continuous_transfer (P : ℕ → Measure Ω) (X : ℕ → Ω → ℝ) (a : ℝ)
    (hX : Converges P X a) (f : ℝ → ℝ) (hf : ContinuousAt f a) :
    Converges P (fun n ω ↦ f (X n ω)) (f a) := by
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hf ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hX (δ/2) (by positivity)) (fun _ ↦ zero_le)
  intro n
  apply measure_mono
  intro ω hω
  change δ/2 < ‖X n ω-a‖
  by_contra hh
  have hclose : dist (X n ω) a < δ := by
    rw [Real.dist_eq]
    have := not_lt.mp hh
    rw [Real.norm_eq_abs] at this
    linarith
  have h := hd hclose
  rw [Real.dist_eq] at h
  exact (not_lt_of_ge h.le) hω

theorem add_converges (P : ℕ → Measure Ω) (X Y : ℕ → Ω → ℝ) (a b : ℝ)
    (hX : Converges P X a) (hY : Converges P Y b) :
    Converges P (fun n ω ↦ X n ω+Y n ω) (a+b) := by
  have h := small_add P _ _ hX hY
  unfold Converges
  convert h using 1
  funext n ω
  ring

theorem mul_converges (P : ℕ → Measure Ω) (X Y : ℕ → Ω → ℝ) (a b : ℝ)
    (hX : Converges P X a) (hY : Converges P Y b) :
    Converges P (fun n ω ↦ X n ω*Y n ω) (a*b) := by
  have h := small_add P _ _
    (small_mul_bounded P _ Y hX (bounded_of_converges P Y b hY))
    (small_const_mul P _ hY a)
  unfold Converges
  convert h using 1
  funext n ω
  ring

/-- Markov's inequality converts a vanishing first absolute moment into
outer-probability convergence, for a different sampling law at each n. -/
theorem small_of_integral_abs (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → ℝ) (hi : ∀ n, Integrable (X n) (P n))
    (hm : Tendsto (fun n ↦ ∫ ω, |X n ω| ∂P n) atTop (𝓝 0)) : Small P X := by
  intro ε hε
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal ((∫ ω, |X n ω| ∂P n)/ε))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_div, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hm.div_const ε)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
  intro n
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun ω ↦ abs_nonneg (X n ω))) (hi n).abs ε
  have hreal : (P n).real {ω | ε < |X n ω|} ≤ (∫ ω, |X n ω| ∂P n)/ε := by
    apply (le_div_iff₀ hε).mpr
    have hmono : (P n).real {ω | ε < |X n ω|} ≤ (P n).real {ω | ε ≤ |X n ω|} :=
      measureReal_mono (Set.ofPred_subset_ofPred.mpr (fun _ h ↦ h.le))
    nlinarith
  change (P n) {ω | ε < |X n ω|} ≤ ENNReal.ofReal ((∫ ω, |X n ω| ∂P n)/ε)
  calc
    _ = ENNReal.ofReal ((P n).real {ω | ε < |X n ω|}) :=
      (ofReal_measureReal (by finiteness)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hreal

/-- The low-rank determinant envelope vanishes solely from rank/n → 0.
At rank zero the formula is zero, so no positive-rank assumption is hidden. -/
theorem rank_log_penalty (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n)
    (hlim : Tendsto r atTop (𝓝 0)) (C : ℝ) (hC : 0 < C) :
    Tendsto (fun n ↦ r n*Real.log (1+C/r n)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n ↦ Real.log (r n+C)) atTop (𝓝 (Real.log C)) := by
    simpa using ((hlim.add_const C).log (by simpa using hC.ne'))
  have hmul : Tendsto (fun n ↦ r n*Real.log (r n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.comp hlim
  have h := (hlim.mul hlog).sub hmul
  simp only [zero_mul, sub_zero] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  by_cases hn : r n = 0
  · simp [hn]
  have hp : 0 < r n := lt_of_le_of_ne (hr n) (Ne.symm hn)
  have he : 1+C/r n = (r n+C)/r n := by field_simp
  rw [he, Real.log_div (by positivity) hn]
  ring

/-- A square-root likelihood contrast supplies a global separation inequality;
no compact parameter set or unproved uniform argmin theorem is needed. -/
theorem square_root_gap (r : ℝ) (hr : 0 < r) :
    (Real.sqrt r-1)^2 ≤ r-1-Real.log r := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hr)
  rw [Real.log_sqrt hr.le] at h
  nlinarith [Real.sq_sqrt hr.le]

noncomputable def gap (a t : ℝ) : ℝ := Real.log t+a/t-Real.log a-1

theorem gap_nonneg (a t : ℝ) (ha : 0 < a) (ht : 0 < t) : 0 ≤ gap a t := by
  have h := RevisionChecks.noise_objective_minimum a t ha ht
  dsimp [gap]
  linarith

theorem gap_controls_ratio (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    (Real.sqrt (a/t)-1)^2 ≤ gap a t := by
  have h := square_root_gap (a/t) (div_pos ha ht)
  rw [Real.log_div ha.ne' ht.ne'] at h
  dsimp [gap]
  linarith

theorem small_of_square_bound (P : ℕ → Measure Ω) (X Y : ℕ → Ω → ℝ)
    (hY : Small P Y) (h : ∀ n, ∀ᵐ ω ∂P n, (X n ω)^2 ≤ Y n ω) : Small P X := by
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hY (ε^2) (sq_pos_of_pos hε)) (fun _ ↦ zero_le)
  intro n
  apply measure_mono_ae
  filter_upwards [h n] with ω hb
  intro hω
  change ε < |X n ω| at hω
  change ε^2 < |Y n ω|
  nlinarith [sq_abs (X n ω), le_abs_self (Y n ω)]

/-- Noise consistency derived from a vanishing likelihood contrast, not an
assumed variance-estimator rate. All positivity conditions are almost sure. -/
theorem variance_consistency_of_gap (P : ℕ → Measure Ω)
    (a t : ℕ → Ω → ℝ) (s : ℝ)
    (ha : Converges P a s)
    (hpos : ∀ n, ∀ᵐ ω ∂P n, 0 < a n ω ∧ 0 < t n ω)
    (hgap : Small P (fun n ω ↦ gap (a n ω) (t n ω))) :
    Converges P t s := by
  have hu : Converges P (fun n ω ↦ Real.sqrt (a n ω/t n ω)) 1 := by
    apply small_of_square_bound P _ _ hgap
    intro n
    filter_upwards [hpos n] with ω hω
    exact gap_controls_ratio _ _ hω.1 hω.2
  have hf : ContinuousAt (fun u : ℝ ↦ (u^2)⁻¹) 1 := by fun_prop (disch := norm_num)
  have hv := continuous_transfer P _ 1 hu _ hf
  have hh := mul_converges P a _ s _ ha hv
  simp only [one_pow, inv_one, mul_one] at hh
  apply small_congr_ae P _ _ hh
  intro n
  filter_upwards [hpos n] with ω hω
  rw [Real.sq_sqrt (div_pos hω.1 hω.2).le]
  congr 1
  field_simp [hω.1.ne', hω.2.ne']

/-- Global or approximately global likelihood comparison makes both the
noise contrast and the nonnegative structured quadratic small. The input
remainder is the candidate cost plus optimisation error, not an estimator rate. -/
theorem likelihood_comparison (P : ℕ → Measure Ω)
    (a t J z : ℕ → Ω → ℝ) (s : ℝ) (hs : 0 < s)
    (ha : Converges P a s) (hz : Small P z)
    (hfinite : ∀ n, ∀ᵐ ω ∂P n,
      0 < a n ω ∧ 0 < t n ω ∧ 0 ≤ J n ω ∧
      Real.log (t n ω)+a n ω/t n ω+J n ω ≤
        Real.log s+a n ω/s+z n ω) :
    Converges P t s ∧ Small P J := by
  let d : ℝ → ℝ := fun x ↦ Real.log s+x/s-Real.log x-1
  have hdcont : ContinuousAt d s := by dsimp [d]; fun_prop (disch := exact hs.ne')
  have hd := continuous_transfer P a s ha d hdcont
  have hds : d s = 0 := by dsimp [d]; rw [div_self hs.ne']; ring
  rw [hds] at hd
  simp only [Converges, sub_zero] at hd
  have htotal := small_add P _ z hd hz
  have hg : Small P (fun n ω ↦ gap (a n ω) (t n ω)) := by
    apply small_of_norm_le_ae P _ _ htotal
    intro n
    filter_upwards [hfinite n] with ω ⟨ha,ht,hJ,hfit⟩
    rw [abs_of_nonneg (gap_nonneg _ _ ha ht)]
    have := le_abs_self (d (a n ω)+z n ω)
    dsimp [gap,d] at *
    linarith
  refine ⟨variance_consistency_of_gap P a t s ha
    (fun n ↦ (hfinite n).mono fun _ h ↦ ⟨h.1,h.2.1⟩) hg,?_⟩
  apply small_of_norm_le_ae P J _ htotal
  intro n
  filter_upwards [hfinite n] with ω ⟨ha,ht,hJ,hfit⟩
  rw [abs_of_nonneg hJ]
  have hn := gap_nonneg _ _ ha ht
  have := le_abs_self (d (a n ω)+z n ω)
  dsimp [gap,d] at *
  linarith

/-- The stochastic full-prediction argument, including approximate likelihood
optimisation. The finite likelihood comparison and prediction inequality are
explicit inputs; fitted variance and structured-residual consistency are outputs. -/
theorem prediction_consistency (P : ℕ → Measure Ω)
    (a t J z noise mse : ℕ → Ω → ℝ) (s : ℝ) (hs : 0 < s)
    (ha : Converges P a s) (hz : Small P z) (hnoise : Small P noise)
    (hfinite : ∀ n, ∀ᵐ ω ∂P n,
      0 < a n ω ∧ 0 < t n ω ∧ 0 ≤ J n ω ∧
      Real.log (t n ω)+a n ω/t n ω+J n ω ≤
        Real.log s+a n ω/s+z n ω)
    (hpred : ∀ n, ∀ᵐ ω ∂P n,
      0 ≤ mse n ω ∧ mse n ω ≤ 2*s*noise n ω+2*t n ω*J n ω) :
    Converges P t s ∧ Small P J ∧ Small P mse := by
  obtain ⟨ht,hJ⟩ := likelihood_comparison P a t J z s hs ha hz hfinite
  refine ⟨ht,hJ,?_⟩
  have hmul := small_mul_bounded P J t hJ (bounded_of_converges P t s ht)
  have hsum := small_add P _ _ (small_const_mul P noise hnoise (2*s))
    (small_const_mul P _ hmul 2)
  apply small_of_norm_le_ae P mse _ hsum
  intro n
  filter_upwards [hpred n] with ω hω
  rw [abs_of_nonneg hω.1]
  exact hω.2.trans (by nlinarith [le_abs_self (2*s*noise n ω+2*(J n ω*t n ω))])

/-- A moment-based assembly of the likelihood and prediction conclusions.
The only small probabilistic input is the permitted optimisation error.
All other convergence inputs are primitive moments or the deterministic rank
ratio. Finite LMM likelihood/prediction identities must still be supplied. -/
theorem prediction_consistency_of_moments
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (a t J candidate opt noise mse : ℕ → Ω → ℝ)
    (r : ℕ → ℝ) (C s : ℝ) (hC : 0 < C) (hs : 0 < s)
    (hr : ∀ n, 0 ≤ r n) (hrlim : Tendsto r atTop (𝓝 0))
    (haint : ∀ n, Integrable (fun ω ↦ (a n ω-s)^2) (P n))
    (hamom : Tendsto (fun n ↦ ∫ ω, (a n ω-s)^2 ∂P n) atTop (𝓝 0))
    (hcint : ∀ n, Integrable (candidate n) (P n))
    (hcmom : Tendsto (fun n ↦ ∫ ω, |candidate n ω| ∂P n) atTop (𝓝 0))
    (hnint : ∀ n, Integrable (noise n) (P n))
    (hnmom : Tendsto (fun n ↦ ∫ ω, |noise n ω| ∂P n) atTop (𝓝 0))
    (hopt : Small P opt)
    (hfinite : ∀ n, ∀ᵐ ω ∂P n,
      0 < a n ω ∧ 0 < t n ω ∧ 0 ≤ J n ω ∧
      Real.log (t n ω)+a n ω/t n ω+J n ω ≤
        Real.log s+a n ω/s+r n*Real.log (1+C/r n)+candidate n ω+opt n ω)
    (hpred : ∀ n, ∀ᵐ ω ∂P n,
      0 ≤ mse n ω ∧ mse n ω ≤ 2*s*noise n ω+2*t n ω*J n ω) :
    Converges P t s ∧ Small P J ∧ Small P mse := by
  have hasq := small_of_integral_abs P (fun n ω ↦ (a n ω-s)^2) haint
    (by simpa only [abs_pow, sq_abs] using hamom)
  have ha : Converges P a s :=
    small_of_square_bound P _ _ hasq (fun _ ↦ Eventually.of_forall (fun _ ↦ le_rfl))
  have hz := small_add P _ opt (small_add P _ candidate
    (ShrinkingProbabilityBounds.deterministic_small P _ (rank_log_penalty r hr hrlim C hC))
    (small_of_integral_abs P candidate hcint hcmom)) hopt
  apply prediction_consistency P a t J _ noise mse s hs ha hz
    (small_of_integral_abs P noise hnint hnmom) _ hpred
  intro n
  filter_upwards [hfinite n] with ω hω
  refine ⟨hω.1,hω.2.1,hω.2.2.1,?_⟩
  convert hω.2.2.2 using 1
  ring

end LikelihoodPrediction
end ResidualProcesses
