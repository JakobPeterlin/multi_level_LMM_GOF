import ResidualProcesses.PValues
import ResidualProcesses.LimitIdentification
import Mathlib.MeasureTheory.Measure.Tight

/-! Cramér--von Mises statistics (Proposition `prop:pvalues`, part (ii)).
The finite-sample statistic averages the squared path over the fitted
points; the limiting statistic integrates the squared path against the
limiting fitted measure `μ`. Both are controlled on a compact set of
uniformly continuous paths by a finite net: the sample statistic is close
to the limit on the net by the uniform convergence hypothesis (H) of the
fitted empirical measure over equicontinuous classes, and both functionals
are Lipschitz in the supremum norm on bounded sets. This yields fixed
Lipschitz test functions on the path space that approximate `h ∘ cvm` on
the compact set and `h ∘ cvmEmp` on its neighbourhood, so the process
limits (outer weak, and conditional bounded-Lipschitz) transfer to the
statistic. -/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace ResidualProcesses
namespace CramerVonMises

open OuterExpectation OuterWeakConvergence BoundedProcesses

/-! ### The statistics -/

/-- The empirical Cramér--von Mises functional: the average of the squared
path over the fitted points. -/
noncomputable def cvmEmp {I : Type*} {n : ℕ} (pts : Fin n → I) (w : BoundedPath I) : ℝ :=
  (∑ i, (w (pts i))^2) / (n : ℝ)

/-- The limiting Cramér--von Mises functional against the limiting fitted
measure `μ`. -/
noncomputable def cvm {I : Type*} [MeasurableSpace I] (μ : Measure I) (w : BoundedPath I) : ℝ :=
  ∫ s, (w s)^2 ∂μ

theorem abs_apply_le_norm {I : Type*} (w : BoundedPath I) (s : I) : |w s| ≤ ‖w‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero w s

theorem abs_sq_sub_sq_le {I : Type*} (w w' : BoundedPath I) (s : I) :
    |(w s)^2-(w' s)^2| ≤ dist w w'*(‖w‖+‖w'‖) := by
  rw [sq_sub_sq, abs_mul, mul_comm]
  have h1 : |w s-w' s| ≤ dist w w' := (path_dist_le_iff w w' dist_nonneg).mp le_rfl s
  have h2 : |w s+w' s| ≤ ‖w‖+‖w'‖ :=
    (abs_add_le _ _).trans (add_le_add (abs_apply_le_norm w s) (abs_apply_le_norm w' s))
  exact mul_le_mul h1 h2 (abs_nonneg _) dist_nonneg

theorem abs_avg_le {n : ℕ} (a : Fin n → ℝ) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, |a i| ≤ C) :
    |(∑ i, a i)/(n : ℝ)| ≤ C := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp [hC]
  · have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
    calc |∑ i, a i| ≤ ∑ i, |a i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ Finset.univ.card • C := Finset.sum_le_card_nsmul _ _ _ (fun i _ ↦ h i)
      _ = C*n := by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- (D1) for the empirical functional: Lipschitz in the supremum norm on
bounded sets, for every finite point configuration. -/
theorem cvmEmp_lipschitz {I : Type*} {n : ℕ} (pts : Fin n → I) (w w' : BoundedPath I) :
    |cvmEmp pts w-cvmEmp pts w'| ≤ dist w w'*(‖w‖+‖w'‖) := by
  unfold cvmEmp
  rw [← sub_div, ← Finset.sum_sub_distrib]
  exact abs_avg_le _ (mul_nonneg dist_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    (fun i ↦ abs_sq_sub_sq_le w w' (pts i))

theorem cvm_integrable {I : Type*} [MeasurableSpace I] (μ : Measure I) [IsFiniteMeasure μ]
    (w : BoundedPath I) (hw : Measurable (fun s ↦ w s)) : Integrable (fun s ↦ (w s)^2) μ :=
  Integrable.of_bound (hw.pow_const 2).aestronglyMeasurable (‖w‖^2)
    (Eventually.of_forall fun s ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_norm w s) 2)

/-- (D1) for the limiting functional, on measurable paths. -/
theorem cvm_lipschitz {I : Type*} [MeasurableSpace I] (μ : Measure I) [IsProbabilityMeasure μ]
    (w w' : BoundedPath I) (hw : Measurable (fun s ↦ w s)) (hw' : Measurable (fun s ↦ w' s)) :
    |cvm μ w-cvm μ w'| ≤ dist w w'*(‖w‖+‖w'‖) := by
  unfold cvm
  rw [← integral_sub (cvm_integrable μ w hw) (cvm_integrable μ w' hw')]
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun s ↦ (w s)^2-(w' s)^2)
    (C := dist w w'*(‖w‖+‖w'‖)) (Eventually.of_forall fun s ↦ by
      rw [Real.norm_eq_abs]
      exact abs_sq_sub_sq_le w w' s)
  simpa [Real.norm_eq_abs, probReal_univ] using h

/-- Evaluation at a point is continuous on the supremum-norm space. -/
theorem apply_continuous {I : Type*} (s : I) : Continuous (fun w : BoundedPath I ↦ w s) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun w w' ↦ by
    rw [Real.dist_eq, NNReal.coe_one, one_mul]
    exact (path_dist_le_iff w w' dist_nonneg).mp le_rfl s).continuous

theorem cvmEmp_continuous {I : Type*} {n : ℕ} (pts : Fin n → I) :
    Continuous (cvmEmp (I := I) pts) := by
  unfold cvmEmp
  apply Continuous.div_const
  apply continuous_finsetSum
  intro i _
  exact (apply_continuous (pts i)).pow 2

/-! ### Uniform equicontinuity on compact sets -/

/-- (D2): a compact set of uniformly continuous bounded paths is uniformly
equicontinuous. -/
theorem compact_uniformly_equicontinuous {I : Type*} [PseudoMetricSpace I]
    (K : Set (BoundedPath I)) (hK : IsCompact K)
    (hKU : ∀ w ∈ K, UniformContinuous (fun s ↦ w s)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ K, ∀ s s', dist s s' ≤ δ → |w s-w s'| ≤ ε := by
  refine hK.induction_on
    (p := fun t ↦ ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ t, ∀ s s', dist s s' ≤ δ → |w s-w s'| ≤ ε)
    ⟨1, one_pos, fun w hw ↦ absurd hw (Set.notMem_empty w)⟩ ?_ ?_ ?_
  · rintro s t hst ⟨δ, hδ, h⟩
    exact ⟨δ, hδ, fun w hw ↦ h w (hst hw)⟩
  · rintro s t ⟨δ₁, hδ₁, h₁⟩ ⟨δ₂, hδ₂, h₂⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    rintro w (hw | hw) s s' hss'
    · exact h₁ w hw s s' (hss'.trans (min_le_left _ _))
    · exact h₂ w hw s s' (hss'.trans (min_le_right _ _))
  · intro x hx
    obtain ⟨δ, hδ, hxδ⟩ := Metric.uniformContinuous_iff.mp (hKU x hx) (ε/3) (by positivity)
    refine ⟨Metric.ball x (ε/3),
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (by positivity)), δ/2, by positivity, ?_⟩
    intro w hw s s' hss'
    have hd : dist s s' < δ := by linarith
    have h3 := hxδ hd
    rw [Real.dist_eq] at h3
    have hpt (c : I) : |w c-x c| ≤ dist w x := (path_dist_le_iff w x dist_nonneg).mp le_rfl c
    have h1 := hpt s
    have h2 := hpt s'
    have hwx : dist w x < ε/3 := hw
    calc |w s-w s'| = |(w s-x s)+(x s-x s')+(x s'-w s')| := by ring_nf
      _ ≤ |w s-x s|+|x s-x s'|+|x s'-w s'| := abs_add_three _ _ _
      _ ≤ ε := by
        rw [abs_sub_comm (x s')]
        linarith

/-! ### The good event of hypothesis (H) -/

/-- The good event of hypothesis (H) at tolerance `ε₀` and scale `δ₀`: every
measurable function bounded by one with `(ε₀/3, δ₀)`-modulus has empirical
average over the fitted points within `ε₀` of its `μ`-integral. -/
def goodEvent {I : Type*} [PseudoMetricSpace I] [MeasurableSpace I] (μ : Measure I)
    (ε₀ δ₀ : ℝ) {n : ℕ} (pts : Fin n → I) : Prop :=
  ∀ g : I → ℝ, Measurable g → (∀ s, |g s| ≤ 1) →
    (∀ s s', dist s s' ≤ δ₀ → |g s-g s'| ≤ ε₀/3) →
    |(∑ i, g (pts i))/(n : ℝ)-∫ s, g s ∂μ| ≤ ε₀

/-- (D3): on the good event of (H) at suitable tolerance and scale, the
empirical functional is uniformly close to the limiting functional over a
compact set of uniformly continuous paths. -/
theorem cvm_close_on_compact {I : Type*} [PseudoMetricSpace I] [MeasurableSpace I]
    [OpensMeasurableSpace I] (μ : Measure I) (K : Set (BoundedPath I)) (hK : IsCompact K)
    (hKU : ∀ w ∈ K, UniformContinuous (fun s ↦ w s)) {R : ℝ} (hR1 : 1 ≤ R)
    (hKR : ∀ w ∈ K, ‖w‖ ≤ R) {ε₁ : ℝ} (hε₁ : 0 < ε₁) :
    ∃ ε₀ δ₀ : ℝ, 0 < ε₀ ∧ 0 < δ₀ ∧ ∀ (n : ℕ) (pts : Fin n → I), goodEvent μ ε₀ δ₀ pts →
      ∀ w ∈ K, |cvmEmp pts w-cvm μ w| ≤ ε₁ := by
  have hR : 0 < R := by linarith
  have hε₀ : 0 < ε₁/R^2 := by positivity
  obtain ⟨δ₀, hδ₀, hmod⟩ :=
    compact_uniformly_equicontinuous K hK hKU (ε := ε₁/R^2*R/6) (by positivity)
  refine ⟨ε₁/R^2, δ₀, hε₀, hδ₀, ?_⟩
  intro n pts hgood w hw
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
  have hemp : (∑ i, (w (pts i)/R)^2)/(n:ℝ) = cvmEmp pts w/R^2 := by
    unfold cvmEmp
    simp_rw [div_pow]
    rw [← Finset.sum_div, div_right_comm]
  have hint : ∫ s, (w s/R)^2 ∂μ = cvm μ w/R^2 := by
    unfold cvm
    simp_rw [div_pow]
    exact integral_div _ _
  rw [hemp, hint, ← sub_div, abs_div, abs_of_pos (pow_pos hR 2),
    div_le_iff₀ (pow_pos hR 2), div_mul_cancel₀ _ (pow_pos hR 2).ne'] at hg
  exact hg

/-! ### Finite-net Lipschitz tests -/

/-- The finite-net test `w' ↦ max (c, max_{w ∈ S} (h (cvm μ w) - L dist w' w))`,
an `L`-Lipschitz function on the path space with values in `[c, 1]` when
`c ≤ h ≤ 1`. -/
noncomputable def netTest {I : Type*} [MeasurableSpace I] (μ : Measure I)
    (S : Finset (BoundedPath I)) (L c : ℝ) (h : ℝ → ℝ) (w' : BoundedPath I) : ℝ :=
  sSup (insert c ((fun w ↦ h (cvm μ w)-L*dist w' w) '' (S : Set (BoundedPath I))))

section netTest

variable {I : Type*} [MeasurableSpace I]
  (μ : Measure I) (S : Finset (BoundedPath I)) (L c : ℝ) (h : ℝ → ℝ)

theorem netTest_bddAbove (w' : BoundedPath I) :
    BddAbove (insert c ((fun w ↦ h (cvm μ w)-L*dist w' w) '' (S : Set (BoundedPath I)))) :=
  ((S.finite_toSet.image _).insert c).bddAbove

theorem le_netTest_c (w' : BoundedPath I) : c ≤ netTest μ S L c h w' :=
  le_csSup (netTest_bddAbove μ S L c h w') (Set.mem_insert _ _)

theorem le_netTest_of_mem (w' : BoundedPath I) {w : BoundedPath I} (hw : w ∈ S) :
    h (cvm μ w)-L*dist w' w ≤ netTest μ S L c h w' :=
  le_csSup (netTest_bddAbove μ S L c h w') (Set.mem_insert_of_mem _ ⟨w, hw, rfl⟩)

theorem netTest_le (w' : BoundedPath I) {b : ℝ} (hc : c ≤ b)
    (hS : ∀ w ∈ S, h (cvm μ w)-L*dist w' w ≤ b) : netTest μ S L c h w' ≤ b := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro y (rfl | ⟨w, hw, rfl⟩)
  · exact hc
  · exact hS w hw

theorem netTest_le_add (hL : 0 ≤ L) (w₁ w₂ : BoundedPath I) :
    netTest μ S L c h w₁ ≤ netTest μ S L c h w₂+L*dist w₁ w₂ := by
  apply netTest_le
  · linarith [le_netTest_c μ S L c h w₂, mul_nonneg hL (dist_nonneg (x := w₁) (y := w₂))]
  · intro w hw
    have h1 := le_netTest_of_mem μ S L c h w₂ hw
    have htri : dist w₂ w ≤ dist w₁ w₂+dist w₁ w := by
      rw [dist_comm w₁ w₂]
      exact dist_triangle _ _ _
    linarith [mul_le_mul_of_nonneg_left htri hL]

theorem netTest_lipschitz (hL : 0 ≤ L) (w₁ w₂ : BoundedPath I) :
    |netTest μ S L c h w₁-netTest μ S L c h w₂| ≤ L*dist w₁ w₂ := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [netTest_le_add μ S L c h hL w₁ w₂]
  · rw [dist_comm]
    linarith [netTest_le_add μ S L c h hL w₂ w₁]

end netTest

/-- (D4): the family of approximating tests. Given a compact set `K` of
uniformly continuous paths bounded by `R ≥ 1` and a tolerance `ε`, there are
a neighbourhood radius `θ`, a Lipschitz constant `L`, and a tolerance and
scale `(ε₀, δ₀)` for the good event of (H), such that every unit-Lipschitz
`h` with values in `[c, 1]` admits an `L`-Lipschitz test `F` with values in
`[c, 1]` that is `ε`-close to `h ∘ cvm μ` on `K` and, on the good event,
`ε`-close to `h ∘ cvmEmp pts` on the `θ`-neighbourhood of `K`. All the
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
          (∀ (n : ℕ) (pts : Fin n → I), goodEvent μ ε₀ δ₀ pts →
            ∀ w', (∃ w ∈ K, dist w' w < θ) → |F w'-h (cvmEmp pts w')| ≤ ε) := by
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
  · -- closeness to `h ∘ cvmEmp pts` on the neighbourhood, on the good event
    intro n pts hg w' ⟨w, hw, hd⟩
    have hclose := hgood n pts hg
    have hw'R : ‖w'‖ ≤ R+1 := by
      have := norm_sub_norm_le w' w
      rw [← dist_eq_norm] at this
      linarith [hKR w hw]
    have hcv' : ∀ w₀ ∈ S, |h (cvm μ w₀)-h (cvmEmp pts w')| ≤ ε/2+L*dist w' w₀ := by
      intro w₀ hw₀
      refine (hlip _ _).trans ?_
      calc |cvm μ w₀-cvmEmp pts w'| ≤ |cvm μ w₀-cvmEmp pts w₀|+|cvmEmp pts w₀-cvmEmp pts w'| :=
            abs_sub_le _ _ _
        _ ≤ ε/2+dist w₀ w'*(‖w₀‖+‖w'‖) := by
            rw [abs_sub_comm]
            exact add_le_add (hclose w₀ (hSK w₀ hw₀)) (cvmEmp_lipschitz pts w₀ w')
        _ ≤ ε/2+dist w₀ w'*L := by
            gcongr
            linarith [hKR w₀ (hSK w₀ hw₀)]
        _ = ε/2+L*dist w' w₀ := by rw [dist_comm, mul_comm]
    have hup : netTest μ S L c h w' ≤ h (cvmEmp pts w')+ε/2 := by
      apply netTest_le μ S L c h w' (by linarith [hc (cvmEmp pts w')])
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


/-! ### Auxiliary probabilistic facts -/

/-- Outer probability is the upper expectation of the indicator. -/
theorem upper_mean_indicator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : Set Ω) :
    upperMean P (s.indicator (fun _ ↦ (1:ℝ))) = P.real s := by
  unfold upperMean
  have heq : (fun ω ↦ ENNReal.ofReal (s.indicator (fun _ ↦ (1:ℝ)) ω)) =
      s.indicator (fun _ ↦ (1:ℝ≥0∞)) := by
    ext ω
    by_cases h : ω ∈ s <;> simp [h]
  rw [heq, upper_integral_indicator, measureReal_def]

theorem upper_mean_eq_bounded {Ω S : Type*} [MeasurableSpace Ω] [TopologicalSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → S) (f : BoundedContinuousFunction S ℝ)
    (hf0 : ∀ y, 0 ≤ f y) : upperMean P (fun ω ↦ f (X ω)) = boundedUpperMean P X f := by
  rw [bounded_upper_mean_valid_shift P X f (M := 0) (fun ω ↦ by simpa using hf0 (X ω))]
  simp

theorem real_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : ℕ → Set Ω)
    (h : Tendsto (fun m ↦ P (s m)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ P.real (s m)) atTop (𝓝 0) := by
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simpa [measureReal_def, Function.comp_def] using this

theorem integrable_of_bound {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsFiniteMeasure Q]
    (f : Ω' → ℝ) (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) : Integrable f Q :=
  Integrable.of_bound hf.aestronglyMeasurable M (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]
    exact hM x)

/-- Two integrable functions that are uniformly close off a set differ in
integral by at most the closeness plus the uniform gap times the measure of
the set. -/
theorem abs_integral_sub_le {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω')
    [IsProbabilityMeasure Q] (f g : Ω' → ℝ) (hf : Integrable f Q) (hg : Integrable g Q)
    (s : Set Ω') (hs : MeasurableSet s) {ε M : ℝ} (hε : 0 ≤ ε) (hM : ∀ x, |f x-g x| ≤ M)
    (hclose : ∀ x, x ∉ s → |f x-g x| ≤ ε) :
    |(∫ x, f x ∂Q)-∫ x, g x ∂Q| ≤ ε+M*Q.real s := by
  rw [← integral_sub hf hg]
  have hb : ∀ x, ‖f x-g x‖ ≤ ε+s.indicator (fun _ ↦ M) x := by
    intro x
    rw [Real.norm_eq_abs]
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      linarith [hM x]
    · rw [Set.indicator_of_notMem hx, add_zero]
      exact hclose x hx
  have hint : Integrable (fun x ↦ ε+s.indicator (fun _ ↦ M) x) Q :=
    (integrable_const ε).add ((integrable_const M).indicator hs)
  have h := norm_integral_le_of_norm_le hint (Eventually.of_forall hb)
  rw [Real.norm_eq_abs, integral_add (integrable_const ε) ((integrable_const M).indicator hs),
    integral_const, integral_indicator_const M hs] at h
  simp only [probReal_univ, smul_eq_mul] at h
  linarith

/-- Tightness together with almost surely uniformly continuous paths gives a
compact set of uniformly continuous paths carrying most of the law. -/
theorem exists_compact_uniformContinuous {Ω' I : Type*} [MeasurableSpace Ω']
    [PseudoMetricSpace I] [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    (Q : Measure Ω') [IsProbabilityMeasure Q] (Y : Ω' → BoundedPath I) (hY : Measurable Y)
    (htY : IsTightMeasureSet {Q.map Y}) (hYU : ∀ᵐ x ∂Q, UniformContinuous (fun s ↦ Y x s))
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ∃ K : Set (BoundedPath I), IsCompact K ∧ (∀ w ∈ K, UniformContinuous (fun s ↦ w s)) ∧
      K.Nonempty ∧ Q.real {x | Y x ∉ K} ≤ η := by
  obtain ⟨C, hC, hprob⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htY
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  have hU : IsClosed {w : BoundedPath I | UniformContinuous (fun s ↦ w s)} :=
    LimitIdentification.uniformContinuous_isClosed
  set K := C ∩ {w : BoundedPath I | UniformContinuous (fun s ↦ w s)} with hKdef
  have hp := hprob (Q.map Y) (Set.mem_singleton _)
  rw [Measure.map_apply hY hC.isClosed.measurableSet.compl] at hp
  have hnull : Q {x | ¬ UniformContinuous (fun s ↦ Y x s)} = 0 := ae_iff.mp hYU
  have hsub : {x | Y x ∉ K} ⊆ Y ⁻¹' Cᶜ ∪ {x | ¬ UniformContinuous (fun s ↦ Y x s)} := by
    intro x hx
    simp only [hKdef, Set.mem_ofPred_eq, Set.mem_inter_iff, not_and] at hx
    by_cases h : Y x ∈ C
    · exact Or.inr (hx h)
    · exact Or.inl h
  have hle : Q {x | Y x ∉ K} ≤ ENNReal.ofReal η := by
    calc _ ≤ Q (Y ⁻¹' Cᶜ ∪ {x | ¬ UniformContinuous (fun s ↦ Y x s)}) := measure_mono hsub
      _ ≤ Q (Y ⁻¹' Cᶜ)+Q {x | ¬ UniformContinuous (fun s ↦ Y x s)} := measure_union_le _ _
      _ ≤ ENNReal.ofReal η := by
        rw [hnull, add_zero]
        exact hp
  have hreal : Q.real {x | Y x ∉ K} ≤ η := by
    rw [measureReal_def]
    exact ((ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hle).trans
      (ENNReal.toReal_ofReal hη.le).le
  refine ⟨K, hC.inter_right hU, fun w hw ↦ hw.2, ?_, hreal⟩
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  rw [hne] at hreal
  simp only [Set.notMem_empty, not_false_eq_true, Set.ofPred_true, probReal_univ] at hreal
  linarith

/-- The limiting functional, set to zero off the closed set of uniformly
continuous paths; this Borel version is used to write the limit expectation
of the statistic as an ordinary integral. -/
noncomputable def cvmU {I : Type*} [PseudoMetricSpace I] [MeasurableSpace I] (μ : Measure I)
    (w : BoundedPath I) : ℝ :=
  {w : BoundedPath I | UniformContinuous (fun s ↦ w s)}.indicator (cvm μ) w

theorem cvmU_of_uniformContinuous {I : Type*} [PseudoMetricSpace I] [MeasurableSpace I]
    (μ : Measure I) {w : BoundedPath I} (hw : UniformContinuous (fun s ↦ w s)) :
    cvmU μ w = cvm μ w :=
  Set.indicator_of_mem (show w ∈ {w : BoundedPath I | UniformContinuous (fun s ↦ w s)} from hw) _

theorem cvm_continuousOn {I : Type*} [PseudoMetricSpace I] [MeasurableSpace I]
    [OpensMeasurableSpace I] (μ : Measure I) [IsProbabilityMeasure μ] :
    ContinuousOn (cvm μ) {w : BoundedPath I | UniformContinuous (fun s ↦ w s)} := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  have hb' : UniformContinuous (fun s ↦ b s) := hb
  refine ⟨min 1 (ε/(2*‖b‖+2)), lt_min one_pos (by positivity), ?_⟩
  intro a ha hab
  have ha' : UniformContinuous (fun s ↦ a s) := ha
  have hab1 : dist a b < 1 := hab.trans_le (min_le_left _ _)
  have hab2 : dist a b < ε/(2*‖b‖+2) := hab.trans_le (min_le_right _ _)
  have hna : ‖a‖ ≤ ‖b‖+dist a b := by
    have := norm_sub_norm_le a b
    rw [← dist_eq_norm] at this
    linarith
  rw [Real.dist_eq]
  calc |cvm μ a-cvm μ b| ≤ dist a b*(‖a‖+‖b‖) :=
        cvm_lipschitz μ a b ha'.continuous.measurable hb'.continuous.measurable
    _ ≤ dist a b*(2*‖b‖+2) := mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
    _ < ε := by rwa [lt_div_iff₀ (by positivity)] at hab2

theorem cvmU_measurable {I : Type*} [PseudoMetricSpace I] [MeasurableSpace I]
    [OpensMeasurableSpace I] [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    (μ : Measure I) [IsProbabilityMeasure μ] : Measurable (cvmU μ) := by
  classical
  have hU : IsClosed {w : BoundedPath I | UniformContinuous (fun s ↦ w s)} :=
    LimitIdentification.uniformContinuous_isClosed
  have h := (cvm_continuousOn μ).measurable_piecewise (g := fun _ ↦ (0:ℝ)) continuousOn_const
    hU.measurableSet
  convert h using 1
  ext w
  by_cases hw : w ∈ {w : BoundedPath I | UniformContinuous (fun s ↦ w s)}
  · rw [cvmU, Set.indicator_of_mem hw, Set.piecewise_eq_of_mem _ _ _ hw]
  · rw [cvmU, Set.indicator_of_notMem hw, Set.piecewise_eq_of_notMem _ _ _ hw]

/-! ### The primary statement -/

/-- The primary Cramér--von Mises limit for unit-Lipschitz tests with values
in `[0,1]`, against the Borel version of the limit statistic. -/
theorem cvm_primary_unit {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [PseudoMetricSpace I] [MeasurableSpace I] [OpensMeasurableSpace I]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (μ : Measure I) [IsProbabilityMeasure μ]
    (N : ℕ → ℕ) (pts : (m : ℕ) → Ω → Fin (N m) → I)
    (What : ℕ → Ω → BoundedPath I) (Y : Ω' → BoundedPath I) (hY : Measurable Y)
    (htY : IsTightMeasureSet {Q'.map Y}) (hYU : ∀ᵐ x ∂Q', UniformContinuous (fun s ↦ Y x s))
    (hconv : ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
      Tendsto (fun m ↦ boundedUpperMean P (What m) f) atTop (𝓝 (∫ x, f (Y x) ∂Q')))
    (hH : ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      Tendsto (fun m ↦ P {ω | ¬ goodEvent μ ε δ (pts m ω)}) atTop (𝓝 0))
    (h : ℝ → ℝ) (hl : LipschitzWith 1 h) (h0 : ∀ y, 0 ≤ h y) (h1 : ∀ y, h y ≤ 1) :
    Tendsto (fun m ↦ upperMean P (fun ω ↦ h (cvmEmp (pts m ω) (What m ω)))) atTop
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
  have hcmp (m : ℕ) : |upperMean P (fun ω ↦ h (cvmEmp (pts m ω) (What m ω)))-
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
    exact hFgood (N m) (pts m ω) hω2 (What m ω) (hnear _ hω1)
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
    (μ : Measure I) (N : ℕ → ℕ) (pts : (m : ℕ) → Ω → Fin (N m) → I) (ε δ : ℝ) (m : ℕ) :
    {ω | ¬ goodEvent μ ε δ (pts m ω)} = {ω | ∃ g : I → ℝ, Measurable g ∧ (∀ s, |g s| ≤ 1) ∧
      (∀ s s', dist s s' ≤ δ → |g s-g s'| ≤ ε/3) ∧
      ε < |(∑ i, g (pts m ω i))/(N m : ℝ)-∫ s, g s ∂μ|} := by
  ext ω
  simp only [Set.mem_ofPred_eq, goodEvent]
  push Not
  rfl

/-- **Proposition `prop:pvalues`**, part (ii), primary statement: the
Cramér--von Mises statistic of the primary process inherits the outer weak
limit of the process, with limit statistic `∫ Y(s)² dμ(s)`, under
tightness, almost surely uniformly continuous limit paths, and the uniform
convergence (H) of the fitted empirical measure over equicontinuous
classes. -/
theorem cvm_primary {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [PseudoMetricSpace I] [MeasurableSpace I] [OpensMeasurableSpace I]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (μ : Measure I) [IsProbabilityMeasure μ]
    (N : ℕ → ℕ) (pts : (m : ℕ) → Ω → Fin (N m) → I)
    (What : ℕ → Ω → BoundedPath I) (Y : Ω' → BoundedPath I) (hY : Measurable Y)
    (htY : IsTightMeasureSet {Q'.map Y}) (hYU : ∀ᵐ x ∂Q', UniformContinuous (fun s ↦ Y x s))
    (hconv : ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
      Tendsto (fun m ↦ boundedUpperMean P (What m) f) atTop (𝓝 (∫ x, f (Y x) ∂Q')))
    (hH : ∀ ε δ : ℝ, 0 < ε → 0 < δ → Tendsto (fun m ↦ P {ω | ∃ g : I → ℝ, Measurable g ∧
      (∀ s, |g s| ≤ 1) ∧ (∀ s s', dist s s' ≤ δ → |g s-g s'| ≤ ε/3) ∧
      ε < |(∑ i, g (pts m ω i))/(N m : ℝ)-∫ s, g s ∂μ|}) atTop (𝓝 0))
    (h : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun m ↦ boundedUpperMean P (fun ω ↦ cvmEmp (pts m ω) (What m ω)) h) atTop
      (𝓝 (∫ x, h (cvm μ (Y x)) ∂Q')) := by
  have hH' : ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      Tendsto (fun m ↦ P {ω | ¬ goodEvent μ ε δ (pts m ω)}) atTop (𝓝 0) := by
    intro ε δ hε hδ
    simp_rw [bad_event_eq μ N pts ε δ]
    exact hH ε δ hε hδ
  have hZ : Measurable (fun x ↦ cvmU μ (Y x)) := (cvmU_measurable μ).comp hY
  have hae : (fun x ↦ h (cvmU μ (Y x))) =ᵐ[Q'] (fun x ↦ h (cvm μ (Y x))) := by
    filter_upwards [hYU] with x hx
    rw [cvmU_of_uniformContinuous μ hx]
  rw [← integral_congr_ae hae]
  apply bounded_continuous_limit_of_lipschitz (fun _ ↦ P) Q'
    (fun m ω ↦ cvmEmp (pts m ω) (What m ω)) (fun x ↦ cvmU μ (Y x))
    (fun g hg ↦ hg.measurable.comp hZ) ?_ h
  intro f hf hf0 hf1
  rw [upper_mean_eq_integral Q' (fun x ↦ f (cvmU μ (Y x))) (hf.continuous.measurable.comp hZ)
    (fun x ↦ hf0 _)]
  exact cvm_primary_unit P Q' μ N pts What Y hY htY hYU hconv hH' f hf hf0 hf1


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
    {n : ℕ} (pts : Fin n → I)
    (hFgood : ∀ w', (∃ w ∈ K, dist w' w < θ) → |F w'-h (cvmEmp pts w')| ≤ ε)
    (W : Ξ → BoundedPath I) (hW : Measurable W)
    {ε' : ℝ} (hLε' : L*ε' ≤ ε) (hε'θ : ε' ≤ θ*ε)
    (hBL : ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ, LipschitzWith 1 f →
      (∀ y, |f y| ≤ 1) → |(∫ ξ, f (W ξ) ∂ν)-∫ x, f (G x) ∂Q'| ≤ ε') :
    |(∫ ξ, h (cvmEmp pts (W ξ)) ∂ν)-∫ x, h (cvmU μ (G x)) ∂Q'| ≤ 9*ε := by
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
  have hcmp1 : |(∫ ξ, h (cvmEmp pts (W ξ)) ∂ν)-∫ ξ, F (W ξ) ∂ν| ≤
      ε+2*ν.real (W ⁻¹' {w : BoundedPath I | θ ≤ Metric.infDist w K}) := by
    apply abs_integral_sub_le ν (fun ξ ↦ h (cvmEmp pts (W ξ))) (fun ξ ↦ F (W ξ))
      (integrable_of_bound ν (fun ξ ↦ h (cvmEmp pts (W ξ)))
        (hl.continuous.measurable.comp ((cvmEmp_continuous pts).measurable.comp hW)) (M := 1)
        (fun ξ ↦ hb _))
      (integrable_of_bound ν (fun ξ ↦ F (W ξ)) (hFcont.measurable.comp hW) (M := 1)
        (fun ξ ↦ abs_le.mpr ⟨hF0 _, hF1 _⟩)) _ hmeasFar hε.le
    · intro ξ
      have := abs_le.mp (hb (cvmEmp pts (W ξ)))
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
of the fitted empirical measure over equicontinuous classes, with the
conditional limit law of the statistic `∫ G(s)² dμ(s)`. -/
theorem cvm_conditional {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [PseudoMetricSpace I] [MeasurableSpace I] [OpensMeasurableSpace I]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    {Ξ : ℕ → Type*} [∀ m, MeasurableSpace (Ξ m)]
    (P : Measure Ω) (ν : (m : ℕ) → Measure (Ξ m)) [∀ m, IsProbabilityMeasure (ν m)]
    (Q' : Measure Ω') [IsProbabilityMeasure Q'] (μ : Measure I) [IsProbabilityMeasure μ]
    (N : ℕ → ℕ) (pts : (m : ℕ) → Ω → Fin (N m) → I)
    (Wsec : (m : ℕ) → Ω → Ξ m → BoundedPath I) (hWsec : ∀ m ω, Measurable (Wsec m ω))
    (G : Ω' → BoundedPath I) (hG : Measurable G) (htG : IsTightMeasureSet {Q'.map G})
    (hGU : ∀ᵐ x ∂Q', UniformContinuous (fun s ↦ G x s))
    (hcond : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ f : BoundedContinuousFunction (BoundedPath I) ℝ, LipschitzWith 1 f ∧ (∀ y, |f y| ≤ 1) ∧
        ε < |(∫ ξ, f (Wsec m ω ξ) ∂ν m)-(∫ x, f (G x) ∂Q')|}) atTop (𝓝 0))
    (hH : ∀ ε δ : ℝ, 0 < ε → 0 < δ → Tendsto (fun m ↦ P {ω | ∃ g : I → ℝ, Measurable g ∧
      (∀ s, |g s| ≤ 1) ∧ (∀ s s', dist s s' ≤ δ → |g s-g s'| ≤ ε/3) ∧
      ε < |(∑ i, g (pts m ω i))/(N m : ℝ)-∫ s, g s ∂μ|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ h : BoundedContinuousFunction ℝ ℝ, LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (cvmEmp (pts m ω) (Wsec m ω ξ)) ∂ν m)-(∫ x, h (cvm μ (G x)) ∂Q')|})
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
  simp_rw [← bad_event_eq μ N pts ε₀ δ₀] at hH'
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
    hF0 hF1 h hl hb hFK (pts m ω) (hFgood (N m) (pts m ω) hgood) (Wsec m ω) (hWsec m ω)
    hLε' hε'θ hBL
  have hae : (fun x ↦ h (cvm μ (G x))) =ᵐ[Q'] (fun x ↦ h (cvmU μ (G x))) := by
    filter_upwards [hGU] with x hx
    rw [cvmU_of_uniformContinuous μ hx]
  rw [integral_congr_ae hae] at hgap
  linarith

end CramerVonMises
end ResidualProcesses
