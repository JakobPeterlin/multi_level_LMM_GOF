import Paper0.AssembledRadial
import Paper0.PrimaryOrderingLimit

/-! **Lemma `lem:radial-conditioning`, part (b)** (sections/si-exact.tex), for a general scale.

Printed (b): with `C_J = 2(6J)^{1/2}`, conditionally on `𝒜_n` the primary process vector
`(Z_nj)_j` can be coupled with a vector having the conditional law of the Gaussian process
vector `(G_nj)_j` given the data so that the conditional mean of the maximal supremum distance is
at most `C_J(|d_n − 1| + r_n^{-1/2})`; in particular the bounded-Lipschitz distance of the two
conditional laws, in the product supremum norm, is at most the same.

`P0.OrderedGaussianBound.general_scale` bounds the mean supremum distance of the
common-direction coupling by `(|d − 1| + √(2/r))√(2J)` for fixed `d` and weights, in the
coordinates `noiseProjection W (noFixed N)` of the tilde calibration.  Here:

* `noiseProjection_complement`, `noiseDimension_complement`: every orthogonal projection `R` is
  `noiseProjection (1 − R) (noFixed N)`, with `noiseDimension = rank R`;
* `radial_path_eq_direction`: the coupled primary path of `RadialGeneral` (the variable of the
  conditional kernel `RadialGeneral.processKernel`, `radialFactor • G`) is
  `d • paths(√r U)` with the uniform direction `U` of `general_scale`, for every draw;
* `blDistance_le_integral_dist`: a coupling bounds the bounded-Lipschitz distance by the mean
  distance (no separability needed);
* `radial_conditioning_b`: the printed (b) at every value of the summaries, for a general `d`;
* `radial_conditioning_b_conditional`: the same together with the identification of
  `processKernel` as the conditional law of the primary process vector given `𝒜_n`
  (`RadialGeneral.process_conditional_kernel`, part 1 of `RadialGeneral.radial_conditioning`).

The weights of each column are nonincreasing in that column's ordering values (`mono`), as for
the indicator and quintic weights in the printed proof. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal NNReal

namespace P0.AssembledLimitRadial

open ResidualProcesses ResidualProcesses.BoundedProcesses ResidualProcesses.RadialGeneral
  ResidualProcesses.PredictionMatrices ResidualProcesses.RandomLMMKernels
  ResidualProcesses.ProjectedLikelihood ResidualProcesses.GaussianSubspaces
  P0.TildeRepresentation P0.TildeCalibration P0.AssembledRadial

variable {N : ℕ}

/-- Every orthogonal projection is the noise projection of its complement. -/
theorem noiseProjection_complement (R : Matrix (Fin N) (Fin N) ℝ) (hs : R.transpose = R)
    (hi : R*R = R) : noiseProjection (1-R) (noFixed N) = R := by
  rw [PrimaryOrderingLimit.append_empty, residual_eq R hs hi]

/-- Its noise dimension is the rank of the projection. -/
theorem noiseDimension_complement (R : Matrix (Fin N) (Fin N) ℝ) (hs : R.transpose = R)
    (hi : R*R = R) : noiseDimension (1-R) (noFixed N) = R.rank := by
  have h1 : ((noiseDimension (1-R) (noFixed N) : ℕ) : ℝ) =
      (noiseProjection (1-R) (noFixed N)).trace := by
    rw [← noise_basis_spans, Matrix.trace_mul_comm, noise_basis_orthonormal, Matrix.trace_one,
      Fintype.card_fin]
  rw [noiseProjection_complement R hs hi, projection_trace_rank R hi] at h1
  exact_mod_cast h1

/-- A coupling bounds the bounded-Lipschitz distance of the two laws by the mean distance. -/
theorem blDistance_le_integral_dist {E D : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace D]
    (ν : Measure D) [IsProbabilityMeasure ν] (X Y : D → E) (hX : Measurable X)
    (hY : Measurable Y) (hint : Integrable (fun z ↦ dist (X z) (Y z)) ν) :
    blDistance (ν.map X) (ν.map Y) ≤ ∫ z, dist (X z) (Y z) ∂ν := by
  have : Nonempty {f : E → ℝ // LipschitzWith 1 f ∧ ∀ x, |f x| ≤ 1} :=
    ⟨⟨fun _ ↦ 0,(LipschitzWith.const 0).weaken zero_le_one,fun _ ↦ by simp⟩⟩
  apply ciSup_le
  rintro ⟨f,hf,hb⟩
  have hfm : Measurable f := hf.continuous.measurable
  have hbound : ∀ x, ‖f x‖ ≤ 1 := fun x ↦ by simpa only [Real.norm_eq_abs] using hb x
  have hiX : Integrable (fun z ↦ f (X z)) ν :=
    Integrable.of_bound (hfm.comp hX).aestronglyMeasurable 1
      (Eventually.of_forall (fun z ↦ hbound _))
  have hiY : Integrable (fun z ↦ f (Y z)) ν :=
    Integrable.of_bound (hfm.comp hY).aestronglyMeasurable 1
      (Eventually.of_forall (fun z ↦ hbound _))
  change |∫ x, f x ∂(ν.map X)-∫ x, f x ∂(ν.map Y)| ≤ _
  rw [integral_map hX.aemeasurable hfm.aestronglyMeasurable,
    integral_map hY.aemeasurable hfm.aestronglyMeasurable,← integral_sub hiX hiY]
  calc
    |∫ z, (f (X z)-f (Y z)) ∂ν| ≤ ∫ z, |f (X z)-f (Y z)| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ z, dist (X z) (Y z) ∂ν := by
      refine integral_mono (hiX.sub hiY).abs hint (fun z ↦ ?_)
      show |f (X z)-f (Y z)| ≤ dist (X z) (Y z)
      have h := hf.dist_le_mul (X z) (Y z)
      simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using h

/-- The printed constant: `(a + √(2/r))√(2J) ≤ 2√(6J)(a + r^{-1/2})`. -/
theorem constant_le (J r a : ℝ) (hJ : 0 ≤ J) (hr : 0 < r) (ha : 0 ≤ a) :
    (a+Real.sqrt (2/r))*Real.sqrt (2*J) ≤ 2*Real.sqrt (6*J)*(a+(Real.sqrt r)⁻¹) := by
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have h24 : Real.sqrt (24*J) = 2*Real.sqrt (6*J) := by
    rw [show 24*J = 2^2*(6*J) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hA : Real.sqrt (2*J) ≤ 2*Real.sqrt (6*J) := by
    rw [← h24]
    exact Real.sqrt_le_sqrt (by linarith)
  have hB : Real.sqrt (2/r)*Real.sqrt (2*J) ≤ 2*Real.sqrt (6*J)*(Real.sqrt r)⁻¹ := by
    rw [← Real.sqrt_mul (by positivity), ← div_eq_mul_inv, le_div_iff₀ hsr,
      ← Real.sqrt_mul (by positivity), ← h24]
    apply Real.sqrt_le_sqrt
    have : 2/r*(2*J)*r = 4*J := by field_simp; ring
    rw [this]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hA ha]

variable {J T : Type*} [Fintype J]

omit [Fintype J] in
/-- The coupled primary path of `RadialGeneral` is `d • paths(√r U)`, `U` the direction of
`R ξ`, for every draw `ξ`. -/
theorem radial_path_eq_direction (R : Matrix (Fin N) (Fin N) ℝ) (hs : R.transpose = R)
    (hi : R*R = R) (hr : 0 < R.rank) (S : ((Fin N → ℝ) × ℝ) → ℝ) (q : (Fin N → ℝ) × ℝ)
    (s : J → T → Fin N → ℝ) (h01 : ∀ j t i, 0 ≤ s j t i ∧ s j t i ≤ 1) (ξ : Fin N → ℝ) :
    radialFactor R S q ξ • gaussianPath R s h01 ξ =
      radialRatio R S q • OrderedGaussianBound.paths (fun a : J × T ↦ s a.1 a.2)
        (fun a i ↦ h01 a.1 a.2 i)
        (Real.sqrt (noiseDimension (1-R) (noFixed N) : ℝ) • direction (1-R) ξ) := by
  rw [noiseDimension_complement R hs hi]
  unfold direction
  rw [noiseProjection_complement R hs hi, smul_smul, map_smul, smul_smul,
    radialFactor_eq R hr S q ξ, Real.sqrt_div' _ (Nat.cast_nonneg _), div_div_eq_mul_div]
  change _ • OrderedGaussianBound.paths _ _ (R *ᵥ ξ) = _
  congr 1
  ring

/-- Coordinates of a standard Gaussian vector are integrable. -/
theorem coord_integrable (i : Fin N) :
    Integrable (fun ξ : Fin N → ℝ ↦ ξ i) (standardNormalLaw (Fin N)) := by
  have h1 : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)
  exact (measurePreserving_eval (fun _ : Fin N ↦ gaussianReal 0 1) i).integrable_comp_of_integrable h1

/-- **Lemma `lem:radial-conditioning`(b), for a general scale, at fixed summaries.**  `R` is an
orthogonal projection of rank `r ≥ 1`; the scale `S` and the `J` weight families `w` are
functions of the summary `q` (they are `𝒜_n`-measurable), the weights of each column lie in
`[0,1]` and are nonincreasing in that column's ordering values `u`.  With `d = radialRatio R S q`
(`d_n = ‖R y‖/(s_n √r)`), the coupling `ξ ↦ (radialFactor • G(ξ), G(ξ))` of the primary process
vector (whose law is the conditional kernel `processKernel`, in coordinates) and the Gaussian
process vector `G(ξ) = (n^{-1/2} σ(v_j, t)ᵀ R ξ)_{j,t}` satisfies, in the supremum norm over
`J × T`,

  `E dist ≤ 2(6J)^{1/2}(|d − 1| + r^{-1/2})`  and  `d_BL ≤ 2(6J)^{1/2}(|d − 1| + r^{-1/2})`.

Combines `P0.OrderedGaussianBound.general_scale` (through `noiseProjection_complement`,
`noiseDimension_complement`, `radial_path_eq_direction`) with `blDistance_le_integral_dist`, and
`P0.AssembledRadial.processKernel_eq_map` for the identification of the conditional kernel. -/
theorem radial_conditioning_b [MeasurableSpace (BoundedPath (J × T))]
    [BorelSpace (BoundedPath (J × T))]
    (R : Matrix (Fin N) (Fin N) ℝ) (hs : R.transpose = R) (hi : R*R = R) (hr : 0 < R.rank)
    (S : ((Fin N → ℝ) × ℝ) → ℝ) (hS : Measurable S)
    (w : ((Fin N → ℝ) × ℝ) → J → T → Fin N → ℝ) (hw : Measurable w)
    (h01 : ∀ q j t i, 0 ≤ w q j t i ∧ w q j t i ≤ 1)
    (u : ((Fin N → ℝ) × ℝ) → J → Fin N → ℝ)
    (mono : ∀ q j t i l, u q j i ≤ u q j l → w q j t l ≤ w q j t i)
    (q : (Fin N → ℝ) × ℝ) :
    let d := radialRatio R S q
    let ν := standardNormalLaw (Fin N)
    let G := gaussianPath R (w q) (h01 q)
    let Z := fun ξ ↦ radialFactor R S q ξ • G ξ
    processKernel R S hS w hw q = (ν.map Z).map (fun f j t ↦ f (j, t)) ∧
    (∫ ξ, dist (Z ξ) (G ξ) ∂ν) ≤
      2*Real.sqrt (6*Fintype.card J)*(|d-1|+(Real.sqrt (R.rank : ℝ))⁻¹) ∧
    blDistance (ν.map Z) (ν.map G) ≤
      2*Real.sqrt (6*Fintype.card J)*(|d-1|+(Real.sqrt (R.rank : ℝ))⁻¹) := by
  intro d ν G Z
  let w' : J × T → Fin N → ℝ := fun a ↦ w q a.1 a.2
  have hw' : ∀ a i, 0 ≤ w' a i ∧ w' a i ≤ 1 := fun a i ↦ h01 q a.1 a.2 i
  let L := OrderedGaussianBound.paths w' hw'
  let W : Matrix (Fin N) (Fin N) ℝ := 1-R
  have hP : noiseProjection W (noFixed N) = R := noiseProjection_complement R hs hi
  have hD : noiseDimension W (noFixed N) = R.rank := noiseDimension_complement R hs hi
  have hr' : 0 < noiseDimension W (noFixed N) := hD ▸ hr
  let ord : J → Fin N ≃ Fin N := fun j ↦ Tuple.sort (u q j)
  have sorted : ∀ j t, Antitone (w' (j,t) ∘ ord j) :=
    fun j t i l hil ↦ mono q j t _ _ (Tuple.monotone_sort (u q j) hil)
  have hgs := OrderedGaussianBound.general_scale w' hw' W hr' ord sorted d
  rw [hP, hD] at hgs
  -- the coupled paths
  have hpt : ∀ ξ, Z ξ = d • L (Real.sqrt (noiseDimension W (noFixed N) : ℝ) • direction W ξ) :=
    fun ξ ↦ radial_path_eq_direction R hs hi hr S q (w q) (h01 q) ξ
  have hG : ∀ ξ, G ξ = L (R *ᵥ ξ) := fun ξ ↦ rfl
  have hdist : ∀ ξ, dist (Z ξ) (G ξ) =
      ‖d • L (Real.sqrt (R.rank : ℝ) • direction W ξ)-L (R *ᵥ ξ)‖ := by
    intro ξ
    rw [dist_eq_norm, hpt, hG, hD]
  -- integrability of the distance
  have hmZ : Measurable Z := by
    have : Z = fun ξ ↦ d • L (Real.sqrt (noiseDimension W (noFixed N) : ℝ) • direction W ξ) :=
      funext hpt
    rw [this]
    exact ((L.continuous.comp (continuous_const_smul _)).const_smul d).measurable.comp
      (direction_measurable W)
  have hmG : Measurable G := gaussianPath_measurable R (w q) (h01 q)
  let K : (Fin N → ℝ) →L[ℝ] BoundedPath (J × T) :=
    L.comp (LinearMap.toContinuousLinearMap (Matrix.mulVecLin R))
  have hK : ∀ ξ, K ξ = L (R *ᵥ ξ) := fun ξ ↦ rfl
  have hdm : Measurable (fun ξ ↦ dist (Z ξ) (G ξ)) := by
    have e : (fun ξ ↦ dist (Z ξ) (G ξ)) =
        fun ξ ↦ ‖L (d • (Real.sqrt (R.rank : ℝ) • direction W ξ)-R *ᵥ ξ)‖ := by
      funext ξ
      rw [hdist]
      simp only [map_sub, map_smul]
    have hm : Measurable (fun ξ ↦ d • (Real.sqrt (R.rank : ℝ) • direction W ξ)-R *ᵥ ξ) :=
      (((direction_measurable W).const_smul (Real.sqrt (R.rank : ℝ))).const_smul d).sub
        (mulVec_measurable R)
    rw [e]
    exact L.continuous.norm.measurable.comp hm
  have hint : Integrable (fun ξ ↦ dist (Z ξ) (G ξ)) ν := by
    refine Integrable.mono' (g := fun ξ ↦ |d| * (‖L‖*Real.sqrt (R.rank : ℝ))+‖K‖*∑ i, |ξ i|)
      ((integrable_const _).add ((integrable_finsetSum Finset.univ
        (fun i _ ↦ (coord_integrable i).abs)).const_mul _))
      hdm.aestronglyMeasurable
      (Eventually.of_forall (fun ξ ↦ ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, hdist]
    have h1 : ‖d • L (Real.sqrt (R.rank : ℝ) • direction W ξ)‖ ≤
        |d| * (‖L‖*Real.sqrt (R.rank : ℝ)) := by
      rw [norm_smul, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply (L.le_opNorm _).trans
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (TildeBL.direction_norm_le W ξ)
    have h2 : ‖L (R *ᵥ ξ)‖ ≤ ‖K‖*∑ i, |ξ i| := by
      rw [← hK]
      apply (K.le_opNorm ξ).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ ↦ abs_nonneg _))).mpr
      intro i
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun i ↦ |ξ i|) (fun i _ ↦ abs_nonneg _)
        (Finset.mem_univ i)
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  -- the mean distance
  have hmean : (∫ ξ, dist (Z ξ) (G ξ) ∂ν) ≤
      2*Real.sqrt (6*Fintype.card J)*(|d-1|+(Real.sqrt (R.rank : ℝ))⁻¹) := by
    simp_rw [hdist]
    refine hgs.trans ?_
    exact constant_le _ _ _ (Nat.cast_nonneg _) (by exact_mod_cast hr) (abs_nonneg _)
  refine ⟨processKernel_eq_map R S hS w hw h01 q, hmean, ?_⟩
  exact (blDistance_le_integral_dist ν Z G hmZ hmG hint).trans hmean

/-- **Lemma `lem:radial-conditioning`(b), with the conditional law.**  Under the hypotheses of
`RadialGeneral.radial_conditioning` for one `n` (`R` an orthogonal projection of rank `r ≥ 1`,
`R y = σ R ε`, `R ε` independent of `(1 − R) y`, the scale and the weight families functions of
the summary `((1 − R) y, ‖R y‖²)`), with weights nonincreasing in the column orderings:
`processKernel` is the conditional law of the primary process vector given `𝒜_n`, and for every
outcome its bounded-Lipschitz distance (as the law of the coupled bounded paths) from the law of
the Gaussian process vector, and the mean coupling distance, are at most
`2(6J)^{1/2}(|d_n − 1| + r^{-1/2})`, `d_n = radialRatio R S (summary R y)`.
Combines `RadialGeneral.process_conditional_kernel` with `radial_conditioning_b`. -/
theorem radial_conditioning_b_conditional {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (BoundedPath (J × T))] [BorelSpace (BoundedPath (J × T))]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (R : Matrix (Fin N) (Fin N) ℝ) (hs : R.transpose = R) (hi : R*R = R) (hr : 0 < R.rank)
    (σ : ℝ) (hσ : 0 ≤ σ) (y ε : Ω → Fin N → ℝ) (hmy : Measurable y) (hmε : Measurable ε)
    (hε : HasLaw ε (standardNormalLaw (Fin N)) P)
    (hRy : ∀ ω, R *ᵥ y ω = σ • (R *ᵥ ε ω))
    (hind : IndepFun (fun ω ↦ R *ᵥ ε ω) (fun ω ↦ (1-R) *ᵥ y ω) P)
    (S : ((Fin N → ℝ) × ℝ) → ℝ) (hS : Measurable S)
    (w : ((Fin N → ℝ) × ℝ) → J → T → Fin N → ℝ) (hw : Measurable w)
    (h01 : ∀ q j t i, 0 ≤ w q j t i ∧ w q j t i ≤ 1)
    (u : ((Fin N → ℝ) × ℝ) → J → Fin N → ℝ)
    (mono : ∀ q j t i l, u q j i ≤ u q j l → w q j t l ≤ w q j t i) :
    let Q := fun ω ↦ summary R (y ω)
    let ν := standardNormalLaw (Fin N)
    (P.map (fun ω ↦ (Q ω, fun j t ↦ (Real.sqrt (N : ℝ))⁻¹*
      (w (Q ω) j t ⬝ᵥ ((S (Q ω))⁻¹ • (R *ᵥ y ω)))))).IsCondKernel
      (processKernel R S hS w hw) ∧
    ∀ ω, processKernel R S hS w hw (Q ω) =
        (ν.map (fun ξ ↦ radialFactor R S (Q ω) ξ • gaussianPath R (w (Q ω)) (h01 (Q ω)) ξ)).map
          (fun f j t ↦ f (j, t)) ∧
      blDistance (ν.map (fun ξ ↦ radialFactor R S (Q ω) ξ •
          gaussianPath R (w (Q ω)) (h01 (Q ω)) ξ))
        (ν.map (gaussianPath R (w (Q ω)) (h01 (Q ω)))) ≤
        2*Real.sqrt (6*Fintype.card J)*(|radialRatio R S (Q ω)-1|+(Real.sqrt (R.rank : ℝ))⁻¹) := by
  intro Q ν
  refine ⟨process_conditional_kernel P R hs hi σ hσ y ε hmy hmε hε hRy hind S hS w hw,
    fun ω ↦ ?_⟩
  obtain ⟨h1, -, h3⟩ := radial_conditioning_b R hs hi hr S hS w hw h01 u mono (Q ω)
  exact ⟨h1, h3⟩

end P0.AssembledLimitRadial
