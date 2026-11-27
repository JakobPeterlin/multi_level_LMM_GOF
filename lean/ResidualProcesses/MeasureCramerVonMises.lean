import ResidualProcesses.CramerVonMises
import ResidualProcesses.CDFEquicontinuous

/-! Cramér–von Mises limits for arbitrary fitted probability measures.
The statistic is extended to all bounded paths by an upper integral. It
agrees with the ordinary integral on measurable paths, and is locally
Lipschitz on the full path space. This avoids imposing Borel measurability
of empirical paths as random elements of the supremum-norm space. -/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace ResidualProcesses
namespace MeasureCramerVonMises

open OuterExpectation OuterWeakConvergence BoundedProcesses CramerVonMises

/-- Upper-integral extension of the CvM statistic to every bounded path. -/
noncomputable def measureCvm {I : Type*} [MeasurableSpace I]
    (ν : ProbabilityMeasure I) (w : BoundedPath I) : ℝ :=
  upperMean (ν : Measure I) (fun s ↦ (w s)^2)

theorem measureCvm_eq_integral {I : Type*} [MeasurableSpace I]
    (ν : ProbabilityMeasure I) (w : BoundedPath I) (hw : Measurable (fun s ↦ w s)) :
    measureCvm ν w = ∫ s, (w s)^2 ∂(ν : Measure I) :=
  upper_mean_eq_integral _ _ (hw.pow_const 2) (fun _ ↦ sq_nonneg _)

theorem upper_mean_mono_bounded {I : Type*} [MeasurableSpace I]
    (ν : Measure I) [IsProbabilityMeasure ν] (f g : I → ℝ) {M : ℝ}
    (hg : ∀ s, g s ≤ M) (hfg : ∀ s, f s ≤ g s) : upperMean ν f ≤ upperMean ν g := by
  have hfin : upperIntegral ν (fun s ↦ ENNReal.ofReal (g s)) ≠ ∞ := by
    apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    simpa only [upper_integral_const] using
      (upper_integral_mono (μ := ν) (fun s ↦ ENNReal.ofReal_le_ofReal (hg s)))
  exact ENNReal.toReal_mono hfin
    (upper_integral_mono (fun s ↦ ENNReal.ofReal_le_ofReal (hfg s)))

theorem measureCvm_lipschitz {I : Type*} [MeasurableSpace I]
    (ν : ProbabilityMeasure I) (w w' : BoundedPath I) :
    |measureCvm ν w-measureCvm ν w'| ≤ dist w w'*(‖w‖+‖w'‖) := by
  have bound (w : BoundedPath I) (s : I) : (w s)^2 ≤ ‖w‖^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (w s)) (abs_apply_le_norm w s) 2
  have one (w w' : BoundedPath I) :
      measureCvm ν w ≤ measureCvm ν w'+dist w w'*(‖w‖+‖w'‖) := by
    have hc : 0 ≤ dist w w'*(‖w‖+‖w'‖) := by positivity
    have h := upper_mean_mono_bounded (ν : Measure I) (fun s ↦ (w s)^2)
      (fun s ↦ (w' s)^2+dist w w'*(‖w‖+‖w'‖))
      (fun s ↦ add_le_add (bound w' s) le_rfl)
      (fun s ↦ by linarith [(abs_le.mp (abs_sq_sub_sq_le w w' s)).2])
    rw [upper_mean_add_const _ _ (fun _ ↦ sq_nonneg _) (bound w') hc] at h
    exact h
  rw [abs_sub_le_iff]
  have h1 := one w w'
  have h2 := one w' w
  rw [dist_comm w' w, add_comm ‖w'‖ ‖w‖] at h2
  constructor <;> linarith

theorem measureCvm_continuous {I : Type*} [MeasurableSpace I]
    (ν : ProbabilityMeasure I) : Continuous (measureCvm ν) := by
  rw [continuous_iff_continuousAt]
  intro w
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hden : 0 < 2*‖w‖+1 := by positivity
  refine ⟨min 1 (ε/(2*‖w‖+1)), lt_min one_pos (div_pos hε hden), ?_⟩
  intro w' hw'
  have hd1 : dist w' w < 1 := hw'.trans_le (min_le_left _ _)
  have hdε : dist w' w*(2*‖w‖+1) < ε :=
    (lt_div_iff₀ hden).mp (hw'.trans_le (min_le_right _ _))
  have hn : ‖w'‖ ≤ ‖w‖+1 := by
    have := norm_sub_norm_le w' w
    rw [← dist_eq_norm] at this
    linarith
  rw [Real.dist_eq]
  refine (measureCvm_lipschitz ν w' w).trans_lt ?_
  calc dist w' w*(‖w'‖+‖w‖) ≤ dist w' w*(2*‖w‖+1) := mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
    _ < ε := hdε

/-! ### The good event of hypothesis (H) -/

/-- The good event of hypothesis (H) at tolerance `ε₀` and scale `δ₀`: every
measurable function bounded by one with `(ε₀/3, δ₀)`-modulus has its
integral against the fitted measure within `ε₀` of its `μ`-integral. -/
def goodEvent {I : Type*} [PseudoMetricSpace I] [MeasurableSpace I] (μ : Measure I)
    (ε₀ δ₀ : ℝ) (pts : ProbabilityMeasure I) : Prop :=
  ∀ g : I → ℝ, Measurable g → (∀ s, |g s| ≤ 1) →
    (∀ s s', dist s s' ≤ δ₀ → |g s-g s'| ≤ ε₀/3) →
    |(∫ s, g s ∂(pts : Measure I))-∫ s, g s ∂μ| ≤ ε₀

/-- (D3): on the good event of (H) at suitable tolerance and scale, the
fitted-measure functional is uniformly close to the limiting functional over a
compact set of uniformly continuous paths. -/
theorem cvm_close_on_compact {I : Type*} [PseudoMetricSpace I] [MeasurableSpace I]
    [OpensMeasurableSpace I] (μ : Measure I) (K : Set (BoundedPath I)) (hK : IsCompact K)
    (hKU : ∀ w ∈ K, UniformContinuous (fun s ↦ w s)) {R : ℝ} (hR1 : 1 ≤ R)
    (hKR : ∀ w ∈ K, ‖w‖ ≤ R) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ ε₀ δ₀ : ℝ, 0 < ε₀ ∧ 0 < δ₀ ∧ ∀ (pts : ProbabilityMeasure I), goodEvent μ ε₀ δ₀ pts →
      ∀ w ∈ K, |measureCvm pts w-cvm μ w| ≤ ε₁ := by
  have hR : 0 < R := by linarith
  have hε₀ : 0 < ε₁/R^2 := by positivity
  obtain ⟨δ₀, hδ₀, hmod⟩ :=
    compact_uniformly_equicontinuous K hK hKU (ε := ε₁/R^2*R/6) (by positivity)
  refine ⟨ε₁/R^2, δ₀, hε₀, hδ₀, ?_⟩
  intro pts hgood w hw
  have hwR (s : I) : |w s/R| ≤ 1 := by
    rw [abs_div, abs_of_pos hR, div_le_one hR]
    exact (abs_apply_le_norm w s).trans (hKR w hw)
  have hg := hgood (fun s ↦ (w s/R)^2)
    (((hKU w hw).continuous.measurable.div_const R).pow_const 2)
    (fun s ↦ by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (hwR s))
    (fun s s' hss' ↦ by
      rw [sq_sub_sq, abs_mul]
      have h1 := hmod w hw s s' hss'
      have h2 : |w s/R+w s'/R| ≤ 2 := by
        linarith [abs_add_le (w s/R) (w s'/R), hwR s, hwR s']
      have h3 : |w s/R-w s'/R| = |w s-w s'|/R := by
        rw [← sub_div, abs_div, abs_of_pos hR]
      rw [h3]
      calc (|w s/R+w s'/R|)*(|w s-w s'|/R) ≤ 2*((ε₁/R^2*R/6)/R) :=
            mul_le_mul h2 (div_le_div_of_nonneg_right h1 hR.le) (by positivity) (by norm_num)
        _ = (ε₁/R^2)/3 := by field_simp; ring)
  have hemp : ∫ s, (w s/R)^2 ∂(pts : Measure I) = measureCvm pts w/R^2 := by
    rw [measureCvm_eq_integral pts w ((hKU w hw).continuous.measurable)]
    simp_rw [div_pow]
    exact integral_div _ _
  have hint : ∫ s, (w s/R)^2 ∂μ = cvm μ w/R^2 := by
    unfold cvm
    simp_rw [div_pow]
    exact integral_div _ _
  rw [hemp, hint, ← sub_div, abs_div, abs_of_pos (pow_pos hR 2),
    div_le_iff₀ (pow_pos hR 2), div_mul_cancel₀ _ (pow_pos hR 2).ne'] at hg
  exact hg


/-- (D4): the family of approximating tests. Given a compact set `K` of
uniformly continuous paths bounded by `R ≥ 1` and a tolerance `ε`, there are
a neighbourhood radius `θ`, a Lipschitz constant `L`, and a tolerance and
scale `(ε₀, δ₀)` for the good event of (H), such that every unit-Lipschitz
`h` with values in `[c, 1]` admits an `L`-Lipschitz test `F` with values in
`[c, 1]` that is `ε`-close to `h ∘ cvm μ` on `K` and, on the good event,
`ε`-close to `h ∘ measureCvm pts` on the `θ`-neighbourhood of `K`. All the
constants are chosen before `h`. -/
theorem exists_test_family {I : Type*} [PseudoMetricSpace I] [MeasurableSpace I]
    [OpensMeasurableSpace I] (μ : Measure I) [IsProbabilityMeasure μ]
    (K : Set (BoundedPath I)) (hK : IsCompact K)
    (hKU : ∀ w ∈ K, UniformContinuous (fun s ↦ w s)) {R : ℝ} (hR1 : 1 ≤ R)
    (hKR : ∀ w ∈ K, ‖w‖ ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ L ε₀ δ₀ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 1 ≤ L ∧ 0 < ε₀ ∧ 0 < δ₀ ∧
      ∀ (c : ℝ) (h : ℝ → ℝ), LipschitzWith 1 h → (∀ y, c ≤ h y) → (∀ y, h y ≤ 1) →
        ∃ F : BoundedPath I → ℝ, (∀ w₁ w₂, |F w₁-F w₂| ≤ L*dist w₁ w₂) ∧
          (∀ w, c ≤ F w) ∧ (∀ w, F w ≤ 1) ∧
          (∀ w ∈ K, |F w-h (cvm μ w)| ≤ ε) ∧
          (∀ (pts : ProbabilityMeasure I), goodEvent μ ε₀ δ₀ pts →
            ∀ w', (∃ w ∈ K, dist w' w < θ) → |F w'-h (measureCvm pts w')| ≤ ε) := by
  have hL : 1 ≤ 2*R+1 := by linarith
  have hL0 : 0 < 2*R+1 := by linarith
  have hθ : 0 < min 1 (ε/(8*(2*R+1))) := lt_min one_pos (by positivity)
  have hθ1 : min 1 (ε/(8*(2*R+1))) ≤ 1 := min_le_left _ _
  have hθL : 8*(2*R+1)*min 1 (ε/(8*(2*R+1))) ≤ ε := by
    have := min_le_right 1 (ε/(8*(2*R+1)))
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  obtain ⟨ε₀, δ₀, hε₀, hδ₀, hgood⟩ := cvm_close_on_compact μ K hK hKU hR1 hKR (half_pos hε)
  obtain ⟨t, htK, htfin, hcover⟩ := finite_cover_balls_of_compact hK hθ
  refine ⟨min 1 (ε/(8*(2*R+1))), 2*R+1, ε₀, δ₀, hθ, hθ1, hL, hε₀, hδ₀, ?_⟩
  set θ := min 1 (ε/(8*(2*R+1))) with hθdef
  set L := 2*R+1 with hLdef
  intro c h hl hc h1
  set S := htfin.toFinset with hSdef
  have hSK : ∀ w ∈ S, w ∈ K := fun w hw ↦ htK (htfin.mem_toFinset.mp hw)
  have hnet : ∀ w ∈ K, ∃ w₀ ∈ S, dist w w₀ < θ := by
    intro w hw
    have := hcover hw
    simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop] at this
    obtain ⟨w₀, hw₀, hd⟩ := this
    exact ⟨w₀, htfin.mem_toFinset.mpr hw₀, hd⟩
  have hlip : ∀ a b, |h a-h b| ≤ |a-b| := fun a b ↦ by
    simpa [Real.dist_eq] using hl.dist_le_mul a b
  have hmeas : ∀ w ∈ K, Measurable (fun s ↦ w s) := fun w hw ↦ (hKU w hw).continuous.measurable
  have hc1 : c ≤ 1 := (hc 0).trans (h1 0)
  refine ⟨netTest μ S L c h, netTest_lipschitz μ S L c h hL0.le, le_netTest_c μ S L c h,
    fun w ↦ netTest_le μ S L c h w hc1 (fun w₀ _ ↦ by
      linarith [h1 (cvm μ w₀), mul_nonneg hL0.le (dist_nonneg (x := w) (y := w₀))]), ?_, ?_⟩
  · -- closeness to `h ∘ cvm μ` on `K`
    intro w hw
    have hcv : ∀ w₀ ∈ S, |h (cvm μ w₀)-h (cvm μ w)| ≤ L*dist w w₀ := by
      intro w₀ hw₀
      refine (hlip _ _).trans ((cvm_lipschitz μ w₀ w (hmeas w₀ (hSK w₀ hw₀)) (hmeas w hw)).trans ?_)
      calc dist w₀ w*(‖w₀‖+‖w‖) ≤ dist w₀ w*L := by
            gcongr
            linarith [hKR w₀ (hSK w₀ hw₀), hKR w hw]
        _ = L*dist w w₀ := by rw [dist_comm, mul_comm]
    have hup : netTest μ S L c h w ≤ h (cvm μ w) := by
      apply netTest_le μ S L c h w (hc _)
      intro w₀ hw₀
      linarith [(abs_le.mp (hcv w₀ hw₀)).2]
    obtain ⟨w₀, hw₀, hd⟩ := hnet w hw
    have hlow := le_netTest_of_mem μ S L c h w hw₀
    have hcv' := (abs_le.mp (hcv w₀ hw₀)).1
    have hdθ : L*dist w w₀ ≤ L*θ := mul_le_mul_of_nonneg_left hd.le hL0.le
    rw [abs_le]
    constructor <;> linarith
  · -- closeness to `h ∘ measureCvm pts` on the neighbourhood, on the good event
    intro pts hg w' ⟨w, hw, hd⟩
    have hclose := hgood pts hg
    have hw'R : ‖w'‖ ≤ R+1 := by
      have := norm_sub_norm_le w' w
      rw [← dist_eq_norm] at this
      linarith [hKR w hw]
    have hcv' : ∀ w₀ ∈ S, |h (cvm μ w₀)-h (measureCvm pts w')| ≤ ε/2+L*dist w' w₀ := by
      intro w₀ hw₀
      refine (hlip _ _).trans ?_
      calc |cvm μ w₀-measureCvm pts w'| ≤ |cvm μ w₀-measureCvm pts w₀|+|measureCvm pts w₀-measureCvm pts w'| :=
            abs_sub_le _ _ _
        _ ≤ ε/2+dist w₀ w'*(‖w₀‖+‖w'‖) := by
            rw [abs_sub_comm]
            exact add_le_add (hclose w₀ (hSK w₀ hw₀)) (measureCvm_lipschitz pts w₀ w')
        _ ≤ ε/2+dist w₀ w'*L := by
            gcongr
            linarith [hKR w₀ (hSK w₀ hw₀)]
        _ = ε/2+L*dist w' w₀ := by rw [dist_comm, mul_comm]
    have hup : netTest μ S L c h w' ≤ h (measureCvm pts w')+ε/2 := by
      apply netTest_le μ S L c h w' (by linarith [hc (measureCvm pts w')])
      intro w₀ hw₀
      linarith [(abs_le.mp (hcv' w₀ hw₀)).2]
    obtain ⟨w₀, hw₀, hd₀⟩ := hnet w hw
    have hlow := le_netTest_of_mem μ S L c h w' hw₀
    have hcv'' := (abs_le.mp (hcv' w₀ hw₀)).1
    have hdd : dist w' w₀ ≤ 2*θ := by
      linarith [dist_triangle w' w w₀]
    have hdθ : L*dist w' w₀ ≤ L*(2*θ) := mul_le_mul_of_nonneg_left hdd hL0.le
    rw [abs_le]
    constructor <;> linarith



/-! ### The primary statement -/

/-- The primary Cramér--von Mises limit for unit-Lipschitz tests with values
in `[0,1]`, against the Borel version of the limit statistic. -/
theorem cvm_primary_unit {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [PseudoMetricSpace I] [MeasurableSpace I] [OpensMeasurableSpace I]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (μ : Measure I) [IsProbabilityMeasure μ]
    (pts : ℕ → Ω → ProbabilityMeasure I)
    (What : ℕ → Ω → BoundedPath I) (Y : Ω' → BoundedPath I) (hY : Measurable Y)
    (htY : IsTightMeasureSet {Q'.map Y}) (hYU : ∀ᵐ x ∂Q', UniformContinuous (fun s ↦ Y x s))
    (hconv : ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
      Tendsto (fun m ↦ boundedUpperMean P (What m) f) atTop (𝓝 (∫ x, f (Y x) ∂Q')))
    (hH : ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      Tendsto (fun m ↦ P {ω | ¬ goodEvent μ ε δ (pts m ω)}) atTop (𝓝 0))
    (h : ℝ → ℝ) (hl : LipschitzWith 1 h) (h0 : ∀ y, 0 ≤ h y) (h1 : ∀ y, h y ≤ 1) :
    Tendsto (fun m ↦ upperMean P (fun ω ↦ h (measureCvm (pts m ω) (What m ω)))) atTop
      (𝓝 (∫ x, h (cvmU μ (Y x)) ∂Q')) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  have hε : 0 < min (η/10) (1/2) := lt_min (by positivity) (by norm_num)
  have hε1 : min (η/10) (1/2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hεη : 9*min (η/10) (1/2) < η := by linarith [min_le_left (η/10) (1/2)]
  set ε := min (η/10) (1/2) with hεdef
  obtain ⟨K, hK, hKU, hKne, hKtail⟩ := exists_compact_uniformContinuous Q' Y hY htY hYU hε hε1
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  have hR1 : 1 ≤ max C 1 := le_max_right _ _
  have hKR : ∀ w ∈ K, ‖w‖ ≤ max C 1 := fun w hw ↦ (hC w hw).trans (le_max_left _ _)
  obtain ⟨θ, L, ε₀, δ₀, hθ, hθ1, hL, hε₀, hδ₀, hfam⟩ := exists_test_family μ K hK hKU hR1 hKR hε
  obtain ⟨F, hFlip, hF0, hF1, hFK, hFgood⟩ := hfam 0 h hl h0 h1
  have hFcont : Continuous F := (LipschitzWith.of_dist_le' (fun w₁ w₂ ↦ by
    rw [Real.dist_eq]
    exact hFlip w₁ w₂)).continuous
  let Fb : BoundedContinuousFunction (BoundedPath I) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup F hFcont 1 (fun w ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF0 w)]
      exact hF1 w)
  have hFb (w : BoundedPath I) : Fb w = F w := rfl
  have hFb0 (w : BoundedPath I) : 0 ≤ Fb w := hF0 w
  have hFb1 (w : BoundedPath I) : Fb w ≤ 1 := hF1 w
  let gK : BoundedContinuousFunction (BoundedPath I) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun w ↦ min θ (Metric.infDist w K))
      (continuous_const.min (Metric.continuous_infDist_pt K)) 1 (fun w ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min hθ.le Metric.infDist_nonneg)]
        exact (min_le_left _ _).trans hθ1)
  have hgK (w : BoundedPath I) : gK w = min θ (Metric.infDist w K) := rfl
  have hgK0 (w : BoundedPath I) : 0 ≤ gK w := le_min hθ.le Metric.infDist_nonneg
  have hgK1 (w : BoundedPath I) : gK w ≤ 1 := (min_le_left _ _).trans hθ1
  have hgKθ (w : BoundedPath I) : gK w ≤ θ := min_le_left _ _
  have hgK_mem {w : BoundedPath I} (hw : w ∈ K) : gK w = 0 := by
    rw [hgK, Metric.infDist_zero_of_mem hw, min_eq_right hθ.le]
  have hgK_far {w : BoundedPath I} (hw : θ ≤ Metric.infDist w K) : gK w = θ := by
    rw [hgK, min_eq_left hw]
  have hnear : ∀ w : BoundedPath I, w ∉ {w : BoundedPath I | θ ≤ Metric.infDist w K} →
      ∃ w₀ ∈ K, dist w w₀ < θ :=
    fun w hw ↦ (Metric.infDist_lt_iff hKne).mp (not_le.mp hw)
  have hmeasK : MeasurableSet {x | Y x ∉ K} := hY hK.isClosed.measurableSet.compl
  have hZ : Measurable (fun x ↦ cvmU μ (Y x)) := (cvmU_measurable μ).comp hY
  -- the integral of the far test against the limit law
  have hintg : ∫ x, gK (Y x) ∂Q' ≤ θ*ε := by
    have hb : ∀ x, gK (Y x) ≤ {x | Y x ∉ K}.indicator (fun _ ↦ θ) x := by
      intro x
      by_cases hx : Y x ∈ K
      · rw [Set.indicator_of_notMem (show x ∉ {x | Y x ∉ K} from fun h ↦ h hx), hgK_mem hx]
      · rw [Set.indicator_of_mem (show x ∈ {x | Y x ∉ K} from hx)]
        exact hgKθ _
    calc ∫ x, gK (Y x) ∂Q' ≤ ∫ x, {x | Y x ∉ K}.indicator (fun _ ↦ θ) x ∂Q' :=
          integral_mono (integrable_of_bound Q' _ (gK.continuous.measurable.comp hY) (M := 1)
            (fun x ↦ by
              rw [abs_of_nonneg (hgK0 _)]
              exact hgK1 _)) ((integrable_const θ).indicator hmeasK) hb
      _ = Q'.real {x | Y x ∉ K}*θ := by rw [integral_indicator_const θ hmeasK, smul_eq_mul]
      _ ≤ θ*ε := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hKtail hθ.le
  -- outer probability of the far event
  have hfar_bound (m : ℕ) : θ*P.real {ω | What m ω ∈ {w : BoundedPath I | θ ≤ Metric.infDist w K}} ≤
      upperMean P (fun ω ↦ gK (What m ω)) := by
    rw [← upper_mean_indicator, ← upper_mean_mul P _ hθ]
    apply upper_mean_mono P _ _ (fun ω ↦ hgK1 _)
    intro ω
    by_cases hω : ω ∈ {ω | What m ω ∈ {w : BoundedPath I | θ ≤ Metric.infDist w K}}
    · rw [Set.indicator_of_mem hω, mul_one,
        hgK_far (show θ ≤ Metric.infDist (What m ω) K from hω)]
    · rw [Set.indicator_of_notMem hω, mul_zero]
      exact hgK0 _
  -- comparison of the statistic with the fixed test
  have hcmp (m : ℕ) : |upperMean P (fun ω ↦ h (measureCvm (pts m ω) (What m ω)))-
      upperMean P (fun ω ↦ Fb (What m ω))| ≤
      ε+P.real ({ω | What m ω ∈ {w : BoundedPath I | θ ≤ Metric.infDist w K}} ∪
        {ω | ¬ goodEvent μ ε₀ δ₀ (pts m ω)}) := by
    apply upper_mean_abs_sub_le P _ _ (fun ω ↦ h0 _) (fun ω ↦ h1 _) (fun ω ↦ hFb0 _)
      (fun ω ↦ hFb1 _) hε.le
    intro ω hω
    have hω1 : What m ω ∉ {w : BoundedPath I | θ ≤ Metric.infDist w K} :=
      fun hf ↦ hω (Set.mem_union_left _ hf)
    have hω2 : goodEvent μ ε₀ δ₀ (pts m ω) := by
      by_contra hg
      exact hω (Set.mem_union_right _ hg)
    rw [abs_sub_comm, hFb]
    exact hFgood (pts m ω) hω2 (What m ω) (hnear _ hω1)
  -- comparison of the limits
  have hlimcmp : |(∫ x, Fb (Y x) ∂Q')-∫ x, h (cvmU μ (Y x)) ∂Q'| ≤ ε+1*Q'.real {x | Y x ∉ K} := by
    apply abs_integral_sub_le Q' (fun x ↦ Fb (Y x)) (fun x ↦ h (cvmU μ (Y x)))
      (integrable_of_bound Q' (fun x ↦ Fb (Y x)) (Fb.continuous.measurable.comp hY) (M := 1)
        (fun x ↦ by
          rw [abs_of_nonneg (hFb0 _)]
          exact hFb1 _))
      (integrable_of_bound Q' (fun x ↦ h (cvmU μ (Y x))) (hl.continuous.measurable.comp hZ)
        (M := 1) (fun x ↦ by
          rw [abs_of_nonneg (h0 _)]
          exact h1 _)) _ hmeasK hε.le
    · intro x
      rw [abs_le]
      constructor <;> linarith [hFb0 (Y x), hFb1 (Y x), h0 (cvmU μ (Y x)), h1 (cvmU μ (Y x))]
    · intro x hx
      have hx' : Y x ∈ K := not_not.mp hx
      rw [hFb, cvmU_of_uniformContinuous μ (hKU _ hx')]
      exact hFK _ hx'
  -- combine
  have hlimF := Metric.tendsto_nhds.mp (hconv Fb) ε hε
  have hlimg := Metric.tendsto_nhds.mp (hconv gK) (θ*ε) (by positivity)
  have hbad := Metric.tendsto_nhds.mp (real_tendsto_zero P _ (hH ε₀ δ₀ hε₀ hδ₀)) ε hε
  filter_upwards [hlimF, hlimg, hbad] with m hmF hmg hmb
  rw [Real.dist_eq, ← upper_mean_eq_bounded P (What m) Fb hFb0] at hmF
  rw [Real.dist_eq, ← upper_mean_eq_bounded P (What m) gK hgK0] at hmg
  rw [Real.dist_eq, sub_zero] at hmb
  rw [Real.dist_eq]
  have hunion := measureReal_union_le (μ := P)
    {ω | What m ω ∈ {w : BoundedPath I | θ ≤ Metric.infDist w K}} {ω | ¬ goodEvent μ ε₀ δ₀ (pts m ω)}
  have hfar2 : P.real {ω | What m ω ∈ {w : BoundedPath I | θ ≤ Metric.infDist w K}} ≤ 2*ε := by
    have h1 := hfar_bound m
    have h2 := (abs_lt.mp hmg).2
    have h3 : θ*P.real {ω | What m ω ∈ {w : BoundedPath I | θ ≤ Metric.infDist w K}} ≤ θ*(2*ε) := by
      linarith
    exact le_of_mul_le_mul_left h3 hθ
  have hb := (abs_lt.mp hmb).2
  have e1 := abs_le.mp (hcmp m)
  have e2 := abs_lt.mp hmF
  have e3 := abs_le.mp hlimcmp
  rw [abs_lt]
  constructor <;> linarith

theorem bad_event_eq {Ω I : Type*} [PseudoMetricSpace I] [MeasurableSpace I]
    (μ : Measure I) (pts : ℕ → Ω → ProbabilityMeasure I) (ε δ : ℝ) (m : ℕ) :
    {ω | ¬ goodEvent μ ε δ (pts m ω)} = {ω | ∃ g : I → ℝ, Measurable g ∧ (∀ s, |g s| ≤ 1) ∧
      (∀ s s', dist s s' ≤ δ → |g s-g s'| ≤ ε/3) ∧
      ε < |(∫ s, g s ∂(pts m ω : Measure I))-∫ s, g s ∂μ|} := by
  ext ω
  simp only [Set.mem_ofPred_eq, goodEvent]
  push Not
  rfl

/-- **Proposition `prop:pvalues`**, part (ii), primary statement: the
Cramér--von Mises statistic of the primary process inherits the outer weak
limit of the process, with limit statistic `∫ Y(s)² dμ(s)`, under
tightness, almost surely uniformly continuous limit paths, and the uniform
convergence (H) of the fitted probability measure over equicontinuous
classes. -/
theorem cvm_primary {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [PseudoMetricSpace I] [MeasurableSpace I] [OpensMeasurableSpace I]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (μ : Measure I) [IsProbabilityMeasure μ]
    (pts : ℕ → Ω → ProbabilityMeasure I)
    (What : ℕ → Ω → BoundedPath I) (Y : Ω' → BoundedPath I) (hY : Measurable Y)
    (htY : IsTightMeasureSet {Q'.map Y}) (hYU : ∀ᵐ x ∂Q', UniformContinuous (fun s ↦ Y x s))
    (hconv : ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
      Tendsto (fun m ↦ boundedUpperMean P (What m) f) atTop (𝓝 (∫ x, f (Y x) ∂Q')))
    (hH : ∀ ε δ : ℝ, 0 < ε → 0 < δ → Tendsto (fun m ↦ P {ω | ∃ g : I → ℝ, Measurable g ∧
      (∀ s, |g s| ≤ 1) ∧ (∀ s s', dist s s' ≤ δ → |g s-g s'| ≤ ε/3) ∧
      ε < |(∫ s, g s ∂(pts m ω : Measure I))-∫ s, g s ∂μ|}) atTop (𝓝 0))
    (h : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun m ↦ boundedUpperMean P (fun ω ↦ measureCvm (pts m ω) (What m ω)) h) atTop
      (𝓝 (∫ x, h (cvm μ (Y x)) ∂Q')) := by
  have hH' : ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      Tendsto (fun m ↦ P {ω | ¬ goodEvent μ ε δ (pts m ω)}) atTop (𝓝 0) := by
    intro ε δ hε hδ
    simp_rw [bad_event_eq μ pts ε δ]
    exact hH ε δ hε hδ
  have hZ : Measurable (fun x ↦ cvmU μ (Y x)) := (cvmU_measurable μ).comp hY
  have hae : (fun x ↦ h (cvmU μ (Y x))) =ᵐ[Q'] (fun x ↦ h (cvm μ (Y x))) := by
    filter_upwards [hYU] with x hx
    rw [cvmU_of_uniformContinuous μ hx]
  rw [← integral_congr_ae hae]
  apply bounded_continuous_limit_of_lipschitz (fun _ ↦ P) Q'
    (fun m ω ↦ measureCvm (pts m ω) (What m ω)) (fun x ↦ cvmU μ (Y x))
    (fun g hg ↦ hg.measurable.comp hZ) ?_ h
  intro f hf hf0 hf1
  rw [upper_mean_eq_integral Q' (fun x ↦ f (cvmU μ (Y x))) (hf.continuous.measurable.comp hZ)
    (fun x ↦ hf0 _)]
  exact cvm_primary_unit P Q' μ pts What Y hY htY hYU hconv hH' f hf hf0 hf1


/-! ### The conditional statement -/

/-- The deterministic core of the conditional statement, for one multiplier
space: on the good event of (H), and when all unit bounded-Lipschitz
expectations of the secondary path are within `ε'` of those of the limit
path, the conditional bounded-Lipschitz gap of the Cramér--von Mises
statistic is at most `9 ε`. All constants are those of `exists_test_family`
and do not depend on the test `h`. -/
theorem conditional_bound {Ξ Ω' I : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω']
    [PseudoMetricSpace I] [MeasurableSpace I] [OpensMeasurableSpace I]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (μ : Measure I) [IsProbabilityMeasure μ]
    (K : Set (BoundedPath I)) (hK : IsCompact K) (hKU : ∀ w ∈ K, UniformContinuous (fun s ↦ w s))
    (hKne : K.Nonempty) (G : Ω' → BoundedPath I) (hG : Measurable G)
    {ε : ℝ} (hε : 0 < ε) (hKtail : Q'.real {x | G x ∉ K} ≤ ε)
    {θ L : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hL : 1 ≤ L)
    (F : BoundedPath I → ℝ) (hFlip : ∀ w₁ w₂, |F w₁-F w₂| ≤ L*dist w₁ w₂)
    (hF0 : ∀ w, -1 ≤ F w) (hF1 : ∀ w, F w ≤ 1)
    (h : ℝ → ℝ) (hl : LipschitzWith 1 h) (hb : ∀ y, |h y| ≤ 1)
    (hFK : ∀ w ∈ K, |F w-h (cvm μ w)| ≤ ε)
    (pts : ProbabilityMeasure I)
    (hFgood : ∀ w', (∃ w ∈ K, dist w' w < θ) → |F w'-h (measureCvm pts w')| ≤ ε)
    (W : Ξ → BoundedPath I) (hW : Measurable W)
    {ε' : ℝ} (hLε' : L*ε' ≤ ε) (hε'θ : ε' ≤ θ*ε)
    (hBL : ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ, LipschitzWith 1 f →
      (∀ y, |f y| ≤ 1) → |(∫ ξ, f (W ξ) ∂ν)-∫ x, f (G x) ∂Q'| ≤ ε') :
    |(∫ ξ, h (measureCvm pts (W ξ)) ∂ν)-∫ x, h (cvmU μ (G x)) ∂Q'| ≤ 9*ε := by
  have hL0 : 0 < L := by linarith
  have hFcont : Continuous F := (LipschitzWith.of_dist_le' (fun w₁ w₂ ↦ by
    rw [Real.dist_eq]
    exact hFlip w₁ w₂)).continuous
  -- the scaled test `F / L` is a unit bounded-Lipschitz test
  let Fd : BoundedContinuousFunction (BoundedPath I) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun w ↦ F w/L) (hFcont.div_const L) 1
      (fun w ↦ by
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hL0, div_le_one hL0]
        exact (abs_le.mpr ⟨hF0 w, hF1 w⟩).trans hL)
  have hFd (w : BoundedPath I) : Fd w = F w/L := rfl
  have hFdlip : LipschitzWith 1 Fd := by
    apply LipschitzWith.of_dist_le_mul
    intro w₁ w₂
    rw [Real.dist_eq, NNReal.coe_one, one_mul, hFd, hFd, ← sub_div, abs_div, abs_of_pos hL0,
      div_le_iff₀ hL0, mul_comm]
    exact hFlip w₁ w₂
  have hFdb (w : BoundedPath I) : |Fd w| ≤ 1 := by
    rw [hFd, abs_div, abs_of_pos hL0, div_le_one hL0]
    exact (abs_le.mpr ⟨hF0 w, hF1 w⟩).trans hL
  have hFint : |(∫ ξ, F (W ξ) ∂ν)-∫ x, F (G x) ∂Q'| ≤ ε := by
    have h := hBL Fd hFdlip hFdb
    simp only [hFd] at h
    rw [integral_div, integral_div, ← sub_div, abs_div, abs_of_pos hL0, div_le_iff₀ hL0] at h
    linarith
  -- the far test
  let gK : BoundedContinuousFunction (BoundedPath I) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun w ↦ min θ (Metric.infDist w K))
      (continuous_const.min (Metric.continuous_infDist_pt K)) 1 (fun w ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min hθ.le Metric.infDist_nonneg)]
        exact (min_le_left _ _).trans hθ1)
  have hgK (w : BoundedPath I) : gK w = min θ (Metric.infDist w K) := rfl
  have hgK0 (w : BoundedPath I) : 0 ≤ gK w := le_min hθ.le Metric.infDist_nonneg
  have hgK1 (w : BoundedPath I) : gK w ≤ 1 := (min_le_left _ _).trans hθ1
  have hgKθ (w : BoundedPath I) : gK w ≤ θ := min_le_left _ _
  have hgK_mem {w : BoundedPath I} (hw : w ∈ K) : gK w = 0 := by
    rw [hgK, Metric.infDist_zero_of_mem hw, min_eq_right hθ.le]
  have hgK_far {w : BoundedPath I} (hw : θ ≤ Metric.infDist w K) : gK w = θ := by
    rw [hgK, min_eq_left hw]
  have hgKlip : LipschitzWith 1 gK := (Metric.lipschitz_infDist_pt K).const_min θ
  have hgKb (w : BoundedPath I) : |gK w| ≤ 1 := by
    rw [abs_of_nonneg (hgK0 w)]
    exact hgK1 w
  have hnear : ∀ w : BoundedPath I, w ∉ {w : BoundedPath I | θ ≤ Metric.infDist w K} →
      ∃ w₀ ∈ K, dist w w₀ < θ :=
    fun w hw ↦ (Metric.infDist_lt_iff hKne).mp (not_le.mp hw)
  have hFarClosed : IsClosed {w : BoundedPath I | θ ≤ Metric.infDist w K} :=
    isClosed_le continuous_const (Metric.continuous_infDist_pt K)
  have hmeasFar : MeasurableSet (W ⁻¹' {w : BoundedPath I | θ ≤ Metric.infDist w K}) :=
    hW hFarClosed.measurableSet
  have hmeasK : MeasurableSet {x | G x ∉ K} := hG hK.isClosed.measurableSet.compl
  -- integral of the far test against the limit law
  have hintg : ∫ x, gK (G x) ∂Q' ≤ θ*ε := by
    have hb : ∀ x, gK (G x) ≤ {x | G x ∉ K}.indicator (fun _ ↦ θ) x := by
      intro x
      by_cases hx : G x ∈ K
      · rw [Set.indicator_of_notMem (show x ∉ {x | G x ∉ K} from fun h ↦ h hx), hgK_mem hx]
      · rw [Set.indicator_of_mem (show x ∈ {x | G x ∉ K} from hx)]
        exact hgKθ _
    calc ∫ x, gK (G x) ∂Q' ≤ ∫ x, {x | G x ∉ K}.indicator (fun _ ↦ θ) x ∂Q' :=
          integral_mono (integrable_of_bound Q' (fun x ↦ gK (G x))
            (gK.continuous.measurable.comp hG) (M := 1) (fun x ↦ hgKb _))
            ((integrable_const θ).indicator hmeasK) hb
      _ = Q'.real {x | G x ∉ K}*θ := by rw [integral_indicator_const θ hmeasK, smul_eq_mul]
      _ ≤ θ*ε := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hKtail hθ.le
  -- probability of the far event under the multiplier law
  have hfar : ν.real (W ⁻¹' {w : BoundedPath I | θ ≤ Metric.infDist w K}) ≤ 2*ε := by
    have hlow : θ*ν.real (W ⁻¹' {w : BoundedPath I | θ ≤ Metric.infDist w K}) ≤
        ∫ ξ, gK (W ξ) ∂ν := by
      have hb : ∀ ξ, (W ⁻¹' {w : BoundedPath I | θ ≤ Metric.infDist w K}).indicator
          (fun _ ↦ θ) ξ ≤ gK (W ξ) := by
        intro ξ
        by_cases hξ : ξ ∈ W ⁻¹' {w : BoundedPath I | θ ≤ Metric.infDist w K}
        · rw [Set.indicator_of_mem hξ, hgK_far (show θ ≤ Metric.infDist (W ξ) K from hξ)]
        · rw [Set.indicator_of_notMem hξ]
          exact hgK0 _
      have h := integral_mono ((integrable_const θ).indicator hmeasFar)
        (integrable_of_bound ν (fun ξ ↦ gK (W ξ)) (gK.continuous.measurable.comp hW) (M := 1)
          (fun ξ ↦ hgKb _)) hb
      rwa [integral_indicator_const θ hmeasFar, smul_eq_mul, mul_comm] at h
    have h := hBL gK hgKlip hgKb
    have h2 := (abs_le.mp h).2
    have h3 : θ*ν.real (W ⁻¹' {w : BoundedPath I | θ ≤ Metric.infDist w K}) ≤ θ*(2*ε) := by
      linarith
    exact le_of_mul_le_mul_left h3 hθ
  -- first comparison: the statistic against the fixed test, under `ν`
  have hcmp1 : |(∫ ξ, h (measureCvm pts (W ξ)) ∂ν)-∫ ξ, F (W ξ) ∂ν| ≤
      ε+2*ν.real (W ⁻¹' {w : BoundedPath I | θ ≤ Metric.infDist w K}) := by
    apply abs_integral_sub_le ν (fun ξ ↦ h (measureCvm pts (W ξ))) (fun ξ ↦ F (W ξ))
      (integrable_of_bound ν (fun ξ ↦ h (measureCvm pts (W ξ)))
        (hl.continuous.measurable.comp ((measureCvm_continuous pts).measurable.comp hW)) (M := 1)
        (fun ξ ↦ hb _))
      (integrable_of_bound ν (fun ξ ↦ F (W ξ)) (hFcont.measurable.comp hW) (M := 1)
        (fun ξ ↦ abs_le.mpr ⟨hF0 _, hF1 _⟩)) _ hmeasFar hε.le
    · intro ξ
      have := abs_le.mp (hb (measureCvm pts (W ξ)))
      rw [abs_le]
      constructor <;> linarith [hF0 (W ξ), hF1 (W ξ)]
    · intro ξ hξ
      rw [abs_sub_comm]
      exact hFgood (W ξ) (hnear _ hξ)
  -- third comparison: the fixed test against the limit statistic, under `Q'`
  have hcmp3 : |(∫ x, F (G x) ∂Q')-∫ x, h (cvmU μ (G x)) ∂Q'| ≤ ε+2*Q'.real {x | G x ∉ K} := by
    apply abs_integral_sub_le Q' (fun x ↦ F (G x)) (fun x ↦ h (cvmU μ (G x)))
      (integrable_of_bound Q' (fun x ↦ F (G x)) (hFcont.measurable.comp hG) (M := 1)
        (fun x ↦ abs_le.mpr ⟨hF0 _, hF1 _⟩))
      (integrable_of_bound Q' (fun x ↦ h (cvmU μ (G x)))
        (hl.continuous.measurable.comp ((cvmU_measurable μ).comp hG)) (M := 1) (fun x ↦ hb _))
      _ hmeasK hε.le
    · intro x
      have := abs_le.mp (hb (cvmU μ (G x)))
      rw [abs_le]
      constructor <;> linarith [hF0 (G x), hF1 (G x)]
    · intro x hx
      have hx' : G x ∈ K := not_not.mp hx
      rw [cvmU_of_uniformContinuous μ (hKU _ hx')]
      exact hFK _ hx'
  have e1 := abs_le.mp hcmp1
  have e2 := abs_le.mp hFint
  have e3 := abs_le.mp hcmp3
  rw [abs_le]
  constructor <;> linarith

/-- **Proposition `prop:pvalues`**, part (ii), conditional statement: the
conditional bounded-Lipschitz limit of the secondary process, with a fixed
tight limit law with almost surely uniformly continuous paths, transfers to
the secondary Cramér--von Mises statistic under the uniform convergence (H)
of the fitted probability measure over equicontinuous classes, with the
conditional limit law of the statistic `∫ G(s)² dμ(s)`. -/
theorem cvm_conditional {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [PseudoMetricSpace I] [MeasurableSpace I] [OpensMeasurableSpace I]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    {Ξ : ℕ → Type*} [∀ m, MeasurableSpace (Ξ m)]
    (P : Measure Ω) (ν : (m : ℕ) → Measure (Ξ m)) [∀ m, IsProbabilityMeasure (ν m)]
    (Q' : Measure Ω') [IsProbabilityMeasure Q'] (μ : Measure I) [IsProbabilityMeasure μ]
    (pts : ℕ → Ω → ProbabilityMeasure I)
    (Wsec : (m : ℕ) → Ω → Ξ m → BoundedPath I) (hWsec : ∀ m ω, Measurable (Wsec m ω))
    (G : Ω' → BoundedPath I) (hG : Measurable G) (htG : IsTightMeasureSet {Q'.map G})
    (hGU : ∀ᵐ x ∂Q', UniformContinuous (fun s ↦ G x s))
    (hcond : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ f : BoundedContinuousFunction (BoundedPath I) ℝ, LipschitzWith 1 f ∧ (∀ y, |f y| ≤ 1) ∧
        ε < |(∫ ξ, f (Wsec m ω ξ) ∂ν m)-(∫ x, f (G x) ∂Q')|}) atTop (𝓝 0))
    (hH : ∀ ε δ : ℝ, 0 < ε → 0 < δ → Tendsto (fun m ↦ P {ω | ∃ g : I → ℝ, Measurable g ∧
      (∀ s, |g s| ≤ 1) ∧ (∀ s s', dist s s' ≤ δ → |g s-g s'| ≤ ε/3) ∧
      ε < |(∫ s, g s ∂(pts m ω : Measure I))-∫ s, g s ∂μ|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (measureCvm (pts m ω) (Wsec m ω ξ)) ∂ν m)-(∫ x, h (cvm μ (G x)) ∂Q')|})
      atTop (𝓝 0) := by
  intro η hη
  have hε : 0 < min (η/10) (1/2) := lt_min (by positivity) (by norm_num)
  have hε1 : min (η/10) (1/2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hεη : 9*min (η/10) (1/2) < η := by linarith [min_le_left (η/10) (1/2)]
  set ε := min (η/10) (1/2) with hεdef
  obtain ⟨K, hK, hKU, hKne, hKtail⟩ := exists_compact_uniformContinuous Q' G hG htG hGU hε hε1
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  have hR1 : 1 ≤ max C 1 := le_max_right _ _
  have hKR : ∀ w ∈ K, ‖w‖ ≤ max C 1 := fun w hw ↦ (hC w hw).trans (le_max_left _ _)
  obtain ⟨θ, L, ε₀, δ₀, hθ, hθ1, hL, hε₀, hδ₀, hfam⟩ := exists_test_family μ K hK hKU hR1 hKR hε
  have hL0 : 0 < L := by linarith
  have hε' : 0 < θ*ε/L := by positivity
  have hLε' : L*(θ*ε/L) ≤ ε := by
    rw [mul_div_cancel₀ _ hL0.ne']
    nlinarith
  have hε'θ : θ*ε/L ≤ θ*ε := by
    rw [div_le_iff₀ hL0]
    nlinarith [mul_nonneg hθ.le hε.le]
  have hH' := hH ε₀ δ₀ hε₀ hδ₀
  simp_rw [← bad_event_eq μ pts ε₀ δ₀] at hH'
  have hsum := (hcond (θ*ε/L) hε').add hH'
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le)
    (fun m ↦ ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  rintro ω ⟨h, hl, hb, hgap⟩
  by_contra hω
  have hBL : ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ, LipschitzWith 1 f →
      (∀ y, |f y| ≤ 1) → |(∫ ξ, f (Wsec m ω ξ) ∂ν m)-∫ x, f (G x) ∂Q'| ≤ θ*ε/L := by
    intro f hf hfb
    by_contra hlt
    exact hω (Set.mem_union_left _ ⟨f, hf, hfb, not_le.mp hlt⟩)
  have hgood : goodEvent μ ε₀ δ₀ (pts m ω) := by
    by_contra hg
    exact hω (Set.mem_union_right _ hg)
  obtain ⟨F, hFlip, hF0, hF1, hFK, hFgood⟩ := hfam (-1) h hl
    (fun y ↦ (abs_le.mp (hb y)).1) (fun y ↦ (abs_le.mp (hb y)).2)
  have hbound := conditional_bound (ν m) Q' μ K hK hKU hKne G hG hε hKtail hθ hθ1 hL F hFlip
    hF0 hF1 h hl hb hFK (pts m ω) (hFgood (pts m ω) hgood) (Wsec m ω) (hWsec m ω)
    hLε' hε'θ hBL
  have hae : (fun x ↦ h (cvm μ (G x))) =ᵐ[Q'] (fun x ↦ h (cvmU μ (G x))) := by
    filter_upwards [hGU] with x hx
    rw [cvmU_of_uniformContinuous μ hx]
  rw [integral_congr_ae hae] at hgap
  linarith


end MeasureCramerVonMises
end ResidualProcesses
