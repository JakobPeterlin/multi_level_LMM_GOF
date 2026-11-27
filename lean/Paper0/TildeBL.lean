import Paper0.TildeRepresentation
import Mathlib.Probability.Moments.MGFAnalytic

/-! **Proposition `prop:gaussian-O-main` (ii) and Lemma `lem:radial-conditioning` (b): the rate
`r^{-1/2}`, with the constant left as an explicit expectation.**

Given `𝓗`, the primary marks are `√r U` and the Gaussian secondary marks are `d^# √r U'`, with
`U, U'` uniform on the unit sphere of `ran R` and `d^#` independent of `U'`
(`TildeRepresentation`). For any linear map `L` from marks to process vectors (an
`𝓗`-measurable family of orderings and scales gives one; `E` is any normed space, e.g. `J`
columns of bounded paths with the product supremum norm) and any test function `h` bounded by one
and 1-Lipschitz, `bl_radial` shows

  `|E h(L(√r U)) − E h(L(R ξ))| ≤ E|d^# − 1| · E‖L(√r U)‖`,

and `radial_mean_abs_le` shows `E|d^# − 1| ≤ (Var(Z²)/r)^{1/2}` (`Var(Z²) = normalSquareVariance`,
the variance of a squared standard normal; `normalSquareVariance_eq_two` proves that it is `2`,
from `E Z⁴ = 3`, the fourth derivative at `0` of the moment-generating function `exp(t²/2)`).
Hence (`bl_rate_two`) the bounded-Lipschitz distance between the conditional laws of the primary
and a secondary process vector is at most `(2/r)^{1/2} · E‖L(√r U)‖` at every `n`. The complete bound for all
thresholds and all the ordered columns is proved in Paper0.OrderedGaussianBound.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace P0
namespace TildeBL

open ResidualProcesses ProjectedLikelihood GaussianSubspaces PredictionMatrices RandomLMMKernels
  ProjectedMoments TildeCalibration TildeRepresentation DimensionRadialCalibration

set_option linter.unusedSectionVars false

/-- Derivative of `p(t) · exp(t²/2)`. -/
theorem hasDeriv_poly_exp (p p' : ℝ → ℝ) (t : ℝ) (hp : HasDerivAt p (p' t) t) :
    HasDerivAt (fun t ↦ p t * Real.exp (t^2/2)) ((p' t+p t*t)*Real.exp (t^2/2)) t := by
  have he : HasDerivAt (fun t : ℝ ↦ Real.exp (t^2/2)) (Real.exp (t^2/2)*t) t := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t^2/2) t t := by
      have := (hasDerivAt_pow 2 t).div_const 2
      convert this using 1
      push_cast
      ring
    exact h1.exp
  convert hp.mul he using 1
  ring

/-- The fourth moment of a standard normal variable is `3`. -/
theorem fourth_moment : ∫ x, x^4 ∂(gaussianReal 0 1) = 3 := by
  have hmgf : mgf id (gaussianReal 0 1) = fun t ↦ Real.exp (t^2/2) := by
    rw [mgf_id_gaussianReal]
    funext t
    congr 1
    simp
  have h0 : (0 : ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
    rw [integrableExpSet_id_gaussianReal,interior_univ]
    exact Set.mem_univ 0
  have hm := iteratedDeriv_mgf_zero h0 4
  rw [hmgf] at hm
  let f : ℝ → ℝ := fun t ↦ Real.exp (t^2/2)
  have d1 : deriv f = fun t ↦ t*Real.exp (t^2/2) := by
    funext t
    have := hasDeriv_poly_exp (fun _ ↦ 1) (fun _ ↦ 0) t (hasDerivAt_const t 1)
    simp only [one_mul,zero_add] at this
    exact this.deriv
  have d2 : deriv (fun t ↦ t*Real.exp (t^2/2)) = fun t ↦ (1+t^2)*Real.exp (t^2/2) := by
    funext t
    have := hasDeriv_poly_exp (fun t ↦ t) (fun _ ↦ 1) t (hasDerivAt_id t)
    convert this.deriv using 1
    ring
  have d3 : deriv (fun t ↦ (1+t^2)*Real.exp (t^2/2)) = fun t ↦ (3*t+t^3)*Real.exp (t^2/2) := by
    funext t
    have hp : HasDerivAt (fun t : ℝ ↦ 1+t^2) (2*t) t := by
      have := ((hasDerivAt_pow 2 t).const_add 1)
      convert this using 1
      push_cast
      ring
    have := hasDeriv_poly_exp (fun t ↦ 1+t^2) (fun t ↦ 2*t) t hp
    convert this.deriv using 1
    ring
  have d4 : deriv (fun t ↦ (3*t+t^3)*Real.exp (t^2/2)) = fun t ↦ (3+6*t^2+t^4)*Real.exp (t^2/2) := by
    funext t
    have hp : HasDerivAt (fun t : ℝ ↦ 3*t+t^3) (3+3*t^2) t := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 3*t) 3 t := by
        simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ ↦ t^3) (3*t^2) t := by
        simpa using hasDerivAt_pow 3 t
      exact h1.add h2
    have := hasDeriv_poly_exp (fun t ↦ 3*t+t^3) (fun t ↦ 3+3*t^2) t hp
    convert this.deriv using 1
    ring
  have hit : iteratedDeriv 4 f = fun t ↦ (3+6*t^2+t^4)*Real.exp (t^2/2) := by
    rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_one,d1,d2,d3,d4]
  rw [hit] at hm
  simp only [Pi.pow_apply,id_eq] at hm
  rw [← hm]
  norm_num

/-- `Var(Z²) = 2` for a standard normal `Z`. -/
theorem normalSquareVariance_eq_two : ResidualProcesses.ProjectedMoments.normalSquareVariance = 2 := by
  have hLp : MemLp (fun z : ℝ ↦ z^2) 2 (gaussianReal 0 1) :=
    ResidualProcesses.ProjectedMoments.gaussian_square_memLp id
      (HasLaw.id (μ := gaussianReal 0 1)).hasGaussianLaw
  unfold ResidualProcesses.ProjectedMoments.normalSquareVariance
  rw [variance_eq_sub hLp]
  have h2 : ∫ x, x^2 ∂(gaussianReal 0 1) = 1 := by
    have := ResidualProcesses.ProjectedMoments.normal_square_mean id (HasLaw.id (μ := gaussianReal 0 1))
    simpa using this
  have h4 : ∫ x, ((fun z : ℝ ↦ z^2)^2) x ∂(gaussianReal 0 1) = 3 := by
    simp only [Pi.pow_apply]
    rw [← fourth_moment]
    congr 1
    funext x
    ring
  rw [h4,h2]
  norm_num


variable {N k : ℕ}

/-- The direction has supremum norm at most one. -/
theorem direction_norm_le (W : Matrix (Fin N) (Fin k) ℝ) (z : Fin N → ℝ) :
    ‖direction W z‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  set x := noiseProjection W (noFixed N) *ᵥ z with hx
  rw [direction,← hx,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_inv,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  by_cases h : sqNorm x = 0
  · rw [h,Real.sqrt_zero,_root_.inv_zero,zero_mul]
    exact zero_le_one
  · have hpos : 0 < Real.sqrt (sqNorm x) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (sqNorm_nonneg _) (Ne.symm h))
    rw [inv_mul_le_iff₀ hpos,mul_one]
    apply Real.abs_le_sqrt
    unfold sqNorm
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)

/-- The squared radial factor is `‖R z‖²/r`, with an `L²` coordinate law. -/
theorem radial_sq (W : Matrix (Fin N) (Fin k) ℝ) (z : Fin N → ℝ) :
    radial W z^2 = sqNorm (noiseProjection W (noFixed N) *ᵥ z)/(noiseDimension W (noFixed N) : ℝ) := by
  rw [radial,div_pow,Real.sq_sqrt (sqNorm_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)]

theorem radial_nonneg (W : Matrix (Fin N) (Fin k) ℝ) (z : Fin N → ℝ) : 0 ≤ radial W z :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- `(‖R z‖²/r − 1)` is in `L²` with second moment `Var(Z²)/r`. -/
theorem energy_memLp_and_moment (W : Matrix (Fin N) (Fin k) ℝ)
    (hR : 0 < noiseDimension W (noFixed N)) :
    MemLp (fun z ↦ sqNorm (noiseProjection W (noFixed N) *ᵥ z)/(noiseDimension W (noFixed N) : ℝ)-1) 2
        (standardNormalLaw (Fin N)) ∧
      ∫ z, (sqNorm (noiseProjection W (noFixed N) *ᵥ z)/(noiseDimension W (noFixed N) : ℝ)-1)^2
        ∂(standardNormalLaw (Fin N)) = normalSquareVariance/(noiseDimension W (noFixed N) : ℝ) := by
  set r := noiseDimension W (noFixed N)
  let f : (Fin N → ℝ) → (Fin r → ℝ) := fun z ↦ (noiseBasis W (noFixed N)).transpose *ᵥ z
  have hf : Measurable f := by unfold f; fun_prop
  have hlaw : HasLaw f (standardNormalLaw (Fin r)) (standardNormalLaw (Fin N)) :=
    orthonormal_coordinates_law id measurable_id HasLaw.id (noiseBasis W (noFixed N))
      (noise_basis_orthonormal W (noFixed N))
  let g : (Fin r → ℝ) → ℝ := fun w ↦ sqNorm w/(r : ℝ)-1
  have hg : Measurable g := by unfold g sqNorm; fun_prop
  have hcomp : (fun z ↦ sqNorm (noiseProjection W (noFixed N) *ᵥ z)/(r : ℝ)-1) = g ∘ f := by
    funext z
    simp only [Function.comp_apply,g,f,noise_energy_coordinates W (noFixed N) z]
  have hgLp : MemLp g 2 (standardNormalLaw (Fin r)) := by
    have h := normal_energy_memLp (fun i (z : Fin r → ℝ) ↦ z i)
      RandomLMMKernels.standard_normal_coordinate_law
    have h2 := (h.mul_const ((r : ℝ)⁻¹)).sub (memLp_const (1 : ℝ))
    convert h2 using 1
    funext w
    simp [g,sqNorm,div_eq_mul_inv]
  constructor
  · rw [hcomp]
    exact (memLp_map_measure_iff hg.aestronglyMeasurable hf.aemeasurable).mp
      (by rw [hlaw.map_eq]; exact hgLp)
  · have hi : ∫ z, (g (f z))^2 ∂(standardNormalLaw (Fin N)) =
        ∫ w, (g w)^2 ∂(standardNormalLaw (Fin r)) := by
      rw [← hlaw.map_eq,integral_map hf.aemeasurable (hg.pow_const 2).aestronglyMeasurable]
    have he : ∫ z, (sqNorm (noiseProjection W (noFixed N) *ᵥ z)/(r : ℝ)-1)^2
        ∂(standardNormalLaw (Fin N)) = ∫ z, (g (f z))^2 ∂(standardNormalLaw (Fin N)) := by
      congr 1
      funext z
      simp only [g,f,noise_energy_coordinates W (noFixed N) z]
    rw [he,hi]
    exact normal_energy_normalized_square r hR.ne'

/-- `E|d^# − 1| ≤ (Var(Z²)/r)^{1/2}`. -/
theorem radial_mean_abs_le (W : Matrix (Fin N) (Fin k) ℝ) (hR : 0 < noiseDimension W (noFixed N)) :
    ∫ z, |radial W z-1| ∂(standardNormalLaw (Fin N)) ≤
      Real.sqrt (normalSquareVariance/(noiseDimension W (noFixed N) : ℝ)) := by
  obtain ⟨hLp,hmom⟩ := energy_memLp_and_moment W hR
  set X := fun z ↦ sqNorm (noiseProjection W (noFixed N) *ᵥ z)/(noiseDimension W (noFixed N) : ℝ)-1
  have habs : MemLp (fun z ↦ |X z|) 2 (standardNormalLaw (Fin N)) := hLp.abs
  have hvar := variance_nonneg (fun z ↦ |X z|) (standardNormalLaw (Fin N))
  rw [variance_eq_sub habs] at hvar
  have hsq : (∫ z, |X z| ∂(standardNormalLaw (Fin N)))^2 ≤ ∫ z, (X z)^2 ∂(standardNormalLaw (Fin N)) := by
    have : ∫ z, (|X z|)^2 ∂(standardNormalLaw (Fin N)) = ∫ z, (X z)^2 ∂(standardNormalLaw (Fin N)) := by
      congr 1
      funext z
      exact sq_abs _
    simp only [Pi.pow_apply] at hvar
    linarith
  have hle : ∀ z, |radial W z-1| ≤ |X z| := by
    intro z
    have hd := radial_nonneg W z
    have hX : X z = radial W z^2-1 := by rw [radial_sq]
    rw [hX]
    have : radial W z^2-1 = (radial W z-1)*(radial W z+1) := by ring
    rw [this,abs_mul,abs_of_pos (by linarith : (0 : ℝ) < radial W z+1)]
    rcases le_total 0 (radial W z-1) with h | h
    · nlinarith [abs_of_nonneg h]
    · nlinarith [abs_of_nonpos h]
  have hint : Integrable (fun z ↦ |X z|) (standardNormalLaw (Fin N)) :=
    habs.integrable one_le_two
  have hmeas : Measurable (radial W) := radial_measurable W
  calc ∫ z, |radial W z-1| ∂(standardNormalLaw (Fin N))
      ≤ ∫ z, |X z| ∂(standardNormalLaw (Fin N)) :=
        integral_mono_of_nonneg (Eventually.of_forall (fun _ ↦ abs_nonneg _)) hint
          (Eventually.of_forall hle)
    _ ≤ Real.sqrt (∫ z, (X z)^2 ∂(standardNormalLaw (Fin N))) :=
        Real.le_sqrt_of_sq_le hsq
    _ = _ := by rw [hmom]

/-- **The coupling bound given `𝓗`** (Lemma `lem:radial-conditioning` (b) with `d_n = 1`, up to the
Gaussian supremum constant). -/
theorem bl_radial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Matrix (Fin N) (Fin k) ℝ) (hR : 0 < noiseDimension W (noFixed N))
    (L : (Fin N → ℝ) →L[ℝ] E) (h : E → ℝ) (hb : ∀ x, |h x| ≤ 1) (hL : LipschitzWith 1 h) :
    |∫ z, h (L (Real.sqrt (noiseDimension W (noFixed N) : ℝ) • direction W z))
        ∂(standardNormalLaw (Fin N)) -
      ∫ z, h (L (noiseProjection W (noFixed N) *ᵥ z)) ∂(standardNormalLaw (Fin N))| ≤
      (∫ z, |radial W z-1| ∂(standardNormalLaw (Fin N))) *
        ∫ z, ‖L (Real.sqrt (noiseDimension W (noFixed N) : ℝ) • direction W z)‖
          ∂(standardNormalLaw (Fin N)) := by
  set s := Real.sqrt (noiseDimension W (noFixed N) : ℝ)
  set Y := fun z ↦ L (s • direction W z)
  have hmd := direction_measurable W
  have hmr := radial_measurable W
  have hh : Continuous h := hL.continuous
  have hcY : Continuous (fun u : Fin N → ℝ ↦ L (s • u)) := L.continuous.comp (continuous_const_smul s)
  have hm1 : Measurable (fun z ↦ h (Y z)) := (hh.comp hcY).measurable.comp hmd
  have hm2 : Measurable (fun z ↦ h (radial W z • Y z)) := by
    have hc : Continuous (fun q : ℝ × (Fin N → ℝ) ↦ h (q.1 • L (s • q.2))) :=
      hh.comp (continuous_fst.smul (hcY.comp continuous_snd))
    exact hc.measurable.comp (hmr.prodMk hmd)
  have hmn : Measurable (fun z ↦ ‖Y z‖) := (continuous_norm.comp hcY).measurable.comp hmd
  have hma : Measurable (fun z ↦ |radial W z-1|) := continuous_abs.measurable.comp (hmr.sub_const 1)
  have hLR : ∀ z, L (noiseProjection W (noFixed N) *ᵥ z) = radial W z • Y z := by
    intro z
    rw [secondary_marks_eq W hR z,mul_smul,map_smul]
  have hYb : ∀ z, ‖Y z‖ ≤ ‖L‖*s := by
    intro z
    calc ‖Y z‖ ≤ ‖L‖*‖s • direction W z‖ := L.le_opNorm _
      _ ≤ ‖L‖*s := by
          rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
          gcongr
          calc s*‖direction W z‖ ≤ s*1 := by gcongr; exact direction_norm_le W z
            _ = s := mul_one s
  -- integrability
  have hi1 : Integrable (fun z ↦ h (Y z)) (standardNormalLaw (Fin N)) :=
    Integrable.of_bound hm1.aestronglyMeasurable 1
      (Eventually.of_forall (fun z ↦ by rw [Real.norm_eq_abs]; exact hb _))
  have hi2 : Integrable (fun z ↦ h (radial W z • Y z)) (standardNormalLaw (Fin N)) :=
    Integrable.of_bound hm2.aestronglyMeasurable 1
      (Eventually.of_forall (fun z ↦ by rw [Real.norm_eq_abs]; exact hb _))
  obtain ⟨hLp,-⟩ := energy_memLp_and_moment W hR
  have hrad : Integrable (fun z ↦ |radial W z-1|) (standardNormalLaw (Fin N)) := by
    apply (hLp.integrable one_le_two).abs.mono hma.aestronglyMeasurable
    refine Eventually.of_forall (fun z ↦ ?_)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_abs,abs_abs,← radial_sq]
    have hd := radial_nonneg W z
    have : radial W z^2-1 = (radial W z-1)*(radial W z+1) := by ring
    rw [this,abs_mul,abs_of_pos (by linarith : (0 : ℝ) < radial W z+1)]
    rcases le_total 0 (radial W z-1) with h' | h'
    · nlinarith [abs_of_nonneg h']
    · nlinarith [abs_of_nonpos h']
  have hiprod : Integrable (fun z ↦ |radial W z-1| * ‖Y z‖) (standardNormalLaw (Fin N)) := by
    apply (hrad.mul_const (‖L‖*s)).mono (hma.mul hmn).aestronglyMeasurable
    refine Eventually.of_forall (fun z ↦ ?_)
    show ‖|radial W z-1| * ‖Y z‖‖ ≤ ‖|radial W z-1| * (‖L‖*s)‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_abs,abs_norm]
    gcongr
    exact (hYb z).trans (le_abs_self _)
  -- independence of the radius and the direction
  have hind : IndepFun (radial W) (direction W) (standardNormalLaw (Fin N)) := by
    apply (indepFun_iff_map_prod_eq_prod_map_map hmr.aemeasurable hmd.aemeasurable).mpr
    rw [secondary_polar_law W hR,direction_law W hR]
    rfl
  have hind2 : IndepFun (fun z ↦ |radial W z-1|) (fun z ↦ ‖Y z‖) (standardNormalLaw (Fin N)) :=
    hind.comp (continuous_abs.measurable.comp (measurable_id.sub_const 1))
      (continuous_norm.comp hcY).measurable
  simp only [hLR]
  rw [← integral_sub hi1 hi2]
  calc |∫ z, (h (Y z)-h (radial W z • Y z)) ∂(standardNormalLaw (Fin N))|
      ≤ ∫ z, |h (Y z)-h (radial W z • Y z)| ∂(standardNormalLaw (Fin N)) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z, |radial W z-1| * ‖Y z‖ ∂(standardNormalLaw (Fin N)) := by
        apply integral_mono_of_nonneg (Eventually.of_forall (fun _ ↦ abs_nonneg _)) hiprod
        refine Eventually.of_forall (fun z ↦ ?_)
        have hl := hL.dist_le_mul (Y z) (radial W z • Y z)
        rw [NNReal.coe_one,one_mul,Real.dist_eq,dist_eq_norm] at hl
        calc |h (Y z)-h (radial W z • Y z)| ≤ ‖Y z-radial W z • Y z‖ := hl
          _ = |radial W z-1| * ‖Y z‖ := by
              rw [show Y z-radial W z • Y z = (1-radial W z) • Y z by rw [sub_smul,one_smul],
                norm_smul,Real.norm_eq_abs,abs_sub_comm]
    _ = (∫ z, |radial W z-1| ∂(standardNormalLaw (Fin N))) * ∫ z, ‖Y z‖ ∂(standardNormalLaw (Fin N)) :=
        hind2.integral_fun_mul_eq_mul_integral hma.aestronglyMeasurable hmn.aestronglyMeasurable

/-- **Proposition `prop:gaussian-O-main` (ii) up to the constant.** For every `n` with `r ≥ 1`,
every linear process map `L` and every `h` bounded by one and 1-Lipschitz: the conditional
expectations of `h` under the primary and a secondary process vector differ by at most
`(Var(Z²)/r)^{1/2} · E‖L(√r U)‖`. -/
theorem bl_rate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Matrix (Fin N) (Fin k) ℝ) (hR : 0 < noiseDimension W (noFixed N))
    (L : (Fin N → ℝ) →L[ℝ] E) (h : E → ℝ) (hb : ∀ x, |h x| ≤ 1) (hL : LipschitzWith 1 h) :
    |∫ z, h (L (Real.sqrt (noiseDimension W (noFixed N) : ℝ) • direction W z))
        ∂(standardNormalLaw (Fin N)) -
      ∫ z, h (L (noiseProjection W (noFixed N) *ᵥ z)) ∂(standardNormalLaw (Fin N))| ≤
      Real.sqrt (normalSquareVariance/(noiseDimension W (noFixed N) : ℝ))*
        ∫ z, ‖L (Real.sqrt (noiseDimension W (noFixed N) : ℝ) • direction W z)‖
          ∂(standardNormalLaw (Fin N)) := by
  refine (bl_radial W hR L h hb hL).trans ?_
  apply mul_le_mul_of_nonneg_right (radial_mean_abs_le W hR)
  exact integral_nonneg (fun _ ↦ norm_nonneg _)

/-- `prop:gaussian-O-main` (ii) with the numeric radial constant: the distance is at most
`(2/r)^{1/2} · E‖L(√r U)‖`. -/
theorem bl_rate_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Matrix (Fin N) (Fin k) ℝ) (hR : 0 < noiseDimension W (noFixed N))
    (L : (Fin N → ℝ) →L[ℝ] E) (h : E → ℝ) (hb : ∀ x, |h x| ≤ 1) (hL : LipschitzWith 1 h) :
    |∫ z, h (L (Real.sqrt (noiseDimension W (noFixed N) : ℝ) • direction W z))
        ∂(standardNormalLaw (Fin N)) -
      ∫ z, h (L (noiseProjection W (noFixed N) *ᵥ z)) ∂(standardNormalLaw (Fin N))| ≤
      Real.sqrt (2/(noiseDimension W (noFixed N) : ℝ)) *
        ∫ z, ‖L (Real.sqrt (noiseDimension W (noFixed N) : ℝ) • direction W z)‖
          ∂(standardNormalLaw (Fin N)) := by
  simpa only [normalSquareVariance_eq_two] using bl_rate W hR L h hb hL

/-- The Chebyshev bound of `TildeCalibration.tilde_noise_tail` with its numeric constant:
`P(|σ̃²/σ² − 1| > a) ≤ 2/(r a²)`. -/
theorem tilde_noise_tail_two (W : Matrix (Fin N) (Fin k) ℝ)
    (hr : 0 < noiseDimension W (noFixed N)) (a : ℝ) (ha : 0 < a) :
    (standardNormalLaw (Fin N)).real {z | a < |sqNorm (noiseProjection W (noFixed N) *ᵥ z)/
      (noiseDimension W (noFixed N) : ℝ)-1|} ≤ 2/((noiseDimension W (noFixed N) : ℝ)*a^2) := by
  simpa only [normalSquareVariance_eq_two] using tilde_noise_tail W hr a ha

end TildeBL
end P0
