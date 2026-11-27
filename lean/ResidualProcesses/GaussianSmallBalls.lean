import ResidualProcesses.GaussianSlopeLaws

/-! Uniform small-ball bounds for Gaussian slopes with varying variances,
including a variance approaching zero when the fixed slope is nonzero. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace ResidualProcesses
namespace GaussianSmallBalls

/-- The normal density is bounded by its value at the mean. -/
theorem density_bound (β : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal β v x ≤ (Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹ := by
  unfold gaussianPDFReal
  have he : Real.exp (-(x-β)^2/(2*(v : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  simpa using mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹)

/-- A finite Gaussian interval probability is bounded directly from its
actual density, for every positive variance. -/
theorem interval_density_bound (β : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (δ : ℝ) (hδ : 0 ≤ δ) :
    (gaussianReal β v).real {x | |x| ≤ δ} ≤ 2*δ/(Real.sqrt (2*Real.pi*(v : ℝ))) := by
  have he : {x : ℝ | |x| ≤ δ}=Set.Icc (-δ) δ := by ext x; simp [abs_le]
  rw [he,Measure.real,gaussianReal_apply_eq_integral β hv]
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun x ↦ gaussianPDFReal_nonneg β v x))]
  haveI : IsFiniteMeasure (volume.restrict (Set.Icc (-δ) δ)) := ⟨by simp [Real.volume_Icc]⟩
  have h := integral_mono_ae (integrable_gaussianPDFReal β v).restrict
    (integrable_const (μ := volume.restrict (Set.Icc (-δ) δ)) ((Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹))
    (Filter.Eventually.of_forall (density_bound β v))
  calc
    _ ≤ ∫ _x in Set.Icc (-δ) δ, (Real.sqrt (2*Real.pi*(v : ℝ)))⁻¹ := h
    _ = _ := by
      rw [integral_const,Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith)]
      simp only [smul_eq_mul]
      ring

/-- If the variance is bounded below, interval concentration vanishes
uniformly with the interval width. -/
theorem variance_lower_bound (β : ℝ) (v : ℝ≥0) (a δ : ℝ)
    (ha : 0 < a) (hav : a ≤ (v : ℝ)) (hδ : 0 ≤ δ) :
    (gaussianReal β v).real {x | |x| ≤ δ} ≤ 2*δ/(Real.sqrt (2*Real.pi*a)) := by
  have hv : v ≠ 0 := by intro h; rw [h] at hav; simp at hav; linarith
  apply (interval_density_bound β v hv δ hδ).trans
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hav (by positivity))

/-- Away from a zero mean, small variances are controlled by Chebyshev,
including a point mass at the nonzero mean. -/
theorem nonzero_mean_small_variance (β : ℝ) (hβ : β ≠ 0) (v : ℝ≥0) (δ : ℝ)
    (hδ : δ ≤ |β|/2) :
    (gaussianReal β v).real {x | |x| ≤ δ} ≤ 4*(v : ℝ)/β^2 := by
  have hpos : 0 < |β|/2 := by positivity
  have hcheb := meas_ge_le_variance_div_sq (μ := gaussianReal β v)
    (memLp_id_gaussianReal 2) hpos
  simp only [integral_id_gaussianReal,variance_id_gaussianReal,id_eq] at hcheb
  have hsub : {x : ℝ | |x| ≤ δ} ⊆ {x | |β|/2 ≤ |x-β|} := by
    intro x hx
    have h := abs_add_le (β-x) x
    rw [sub_add_cancel,abs_sub_comm β x] at h
    change |x| ≤ δ at hx
    change |β|/2 ≤ |x-β|
    linarith
  have hh := (measure_mono hsub).trans hcheb
  have hreal := ENNReal.toReal_mono (by finiteness : ENNReal.ofReal ((v : ℝ)/(|β|/2)^2) ≠ ⊤) hh
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  have he : (v : ℝ)/(|β|/2)^2=4*(v : ℝ)/β^2 := by rw [div_pow,sq_abs]; ring
  simpa only [Measure.real,he] using hreal

/-- With nonzero mean, small-ball probabilities vanish uniformly over
all nonnegative variances, including variances tending to zero. -/
theorem uniform_smallballs_nonzero_mean (β : ℝ) (hβ : β ≠ 0) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ v : ℝ≥0,
      (gaussianReal β v).real {x | |x| ≤ δ}<η := by
  intro η hη
  let a := η*β^2/16
  have ha : 0 < a := by dsimp [a]; positivity
  let r := Real.sqrt (2*Real.pi*a)
  have hr : 0 < r := by dsimp [r]; positivity
  let δ := min (|β|/2) (η*r/8)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,?_⟩
  intro v
  by_cases hv : a ≤ (v : ℝ)
  · have h := variance_lower_bound β v a δ ha hv hδ.le
    have hδr : δ ≤ η*r/8 := min_le_right _ _
    have hsmall : 2*δ/r ≤ η/4 := by
      apply (div_le_iff₀ hr).mpr
      nlinarith
    exact (h.trans hsmall).trans_lt (by linarith)
  · have h := nonzero_mean_small_variance β hβ v δ (min_le_left _ _)
    have hvsmall : (v : ℝ) < a := lt_of_not_ge hv
    have hsmall : 4*(v : ℝ)/β^2 < η/4 := by
      apply (div_lt_iff₀ (sq_pos_of_ne_zero hβ)).mpr
      dsimp [a] at hvsmall
      nlinarith
    exact h.trans_lt (hsmall.trans (by linarith))

/-- With a positive variance lower bound, the same uniform conclusion
holds even when the mean is zero. -/
theorem uniform_smallballs_positive_variance (β a : ℝ) (ha : 0 < a) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ v : ℝ≥0, a ≤ (v : ℝ) →
      (gaussianReal β v).real {x | |x| ≤ δ}<η := by
  intro η hη
  let r := Real.sqrt (2*Real.pi*a)
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨η*r/4,by positivity,?_⟩
  intro v hv
  have h := variance_lower_bound β v a (η*r/4) ha hv (by positivity)
  have he : 2*(η*r/4)/r=η/2 := by field_simp; ring
  change _ ≤ 2*(η*r/4)/r at h
  rw [he] at h
  linarith

/-- The weighted activity condition for a varying Gaussian marginal law,
without assuming a fixed limiting slope distribution. -/
theorem activity_varying_gaussian {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (β : ℝ) (v : ℕ → ℝ≥0)
    (hactive : β ≠ 0 ∨ ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, a ≤ (v n : ℝ))
    (c : ℕ → ℕ) (p : (n : ℕ) → Fin (c n) → ℝ) (hmass : ∀ n, ∑ j, p n j=1)
    (B : (n : ℕ) → Ω → Fin (c n) → ℝ)
    (hB : ∀ n j, HasLaw (fun ω ↦ B n ω j) (gaussianReal β (v n)) (P n)) :
    SlopeActivity.Activity P c p B := by
  intro η hη
  rcases hactive with hβ | ⟨a,ha,hva⟩
  · obtain ⟨δ,hδ,hbound⟩ := uniform_smallballs_nonzero_mean β hβ η hη
    refine ⟨δ,hδ,Filter.Eventually.of_forall (fun n ↦ ?_)⟩
    rw [SlopeActivity.common_law_mass (P n) (gaussianReal β (v n)) (p n) (hmass n)
      (fun j ω ↦ B n ω j) (hB n)]
    exact hbound (v n)
  · obtain ⟨δ,hδ,hbound⟩ := uniform_smallballs_positive_variance β a ha η hη
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hva] with n hn
    rw [SlopeActivity.common_law_mass (P n) (gaussianReal β (v n)) (p n) (hmass n)
      (fun j ω ↦ B n ω j) (hB n)]
    exact hbound (v n) hn

/-- The primitive independent Gaussian coefficient model implies (LS),
including omitted finite-group sample means and zero component variances. -/
theorem partial_slope_activity {Ω L : Type*} [MeasurableSpace Ω] [Fintype L] [DecidableEq L]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (m : ℕ → L → ℕ) (hm : ∀ n l, 0 < m n l) (c : ℕ → ℕ)
    (b : (n : ℕ) → ((l : L) × Fin (m n l)) → Ω → Fin 2 → ℝ)
    (hb : ∀ n i, Measurable (b n i)) (hi : ∀ n, iIndepFun (b n) (P n))
    (hG : ∀ n i, HasGaussianLaw (b n i) (P n)) (v : L → ℝ≥0)
    (hbmean : ∀ n i, (∫ ω, b n i ω 1 ∂P n)=0)
    (hv : ∀ n i, Var[fun ω ↦ b n i ω 1; P n]=(v i.1 : ℝ))
    (g : (n : ℕ) → (l : L) → Fin (c n) → Fin (m n l)) (S : Finset L) (β : ℝ)
    (hactive : β ≠ 0 ∨ ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop,
      a ≤ ((∑ l ∈ S, v l)+∑ l ∈ Finset.univ \ S, v l/(m n l : ℝ≥0) : ℝ≥0))
    (p : (n : ℕ) → Fin (c n) → ℝ) (hmass : ∀ n, ∑ j, p n j=1) :
    SlopeActivity.Activity P c p (fun n ω j ↦
      ComponentRecovery.target (g n) S β (fun l k ↦ b n ⟨l,k⟩ ω 1) j) := by
  apply activity_varying_gaussian P β
    (fun n ↦ (∑ l ∈ S, v l)+∑ l ∈ Finset.univ \ S, v l/(m n l : ℝ≥0)) hactive c p hmass
  intro n j
  exact GaussianSlopeLaws.partial_cell_slope_law (P n) (b n) (hb n) (hi n) (hG n) v
    (hbmean n) (hv n) (hm n) (g n) S β j

end GaussianSmallBalls
end ResidualProcesses
