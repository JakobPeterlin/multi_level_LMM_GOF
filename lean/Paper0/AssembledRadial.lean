import Paper0.OrderedGaussianBound
import ResidualProcesses.RadialGeneralConditioning

/-! **Lemma `lem:radial-conditioning`, part (c)** (sections/si-exact.tex), for
the whole threshold set.

Printed (c): if `r_n → ∞` and `d_n → 1` in probability, the bounded-Lipschitz
distance, in the product supremum norm over the `J` families and over all
thresholds, between the conditional law of `(Z_nj)_j` given `𝒜_n` and the
conditional law of `(G_nj)_j` given the data tends to zero in probability.

`ResidualProcesses.RadialGeneral.radial_conditioning_bl` proves this for finite
threshold sets (the process vectors live in `J → T n → ℝ`, a normed space only
for a finite `T n`); for arbitrary threshold sets the library has the coupling
`radial_coupling`, in conditional probability.  Here the two process vectors
are bounded paths on `J × T n` (`BoundedPath`, the supremum norm), for an
arbitrary threshold index set `T n`, e.g. `ℝ`:

* `gaussianPath`: `(G_j(t))_{j,t}` as a bounded path, a continuous linear image
  of `ξ`; `gaussianPath_apply` identifies its coordinates with
  `RadialGeneral.gaussianProcess`;
* `processKernel_eq_map`: the conditional law of the primary process vector
  given `𝒜_n` (`RadialGeneral.processKernel`, formal part (a)) is the
  coordinate image of the law of `d_n √r_n/‖R_n ξ‖ • (G_nj)_j` on bounded paths;
* `blDistance_le_of_coupling_dist`: the coupling bound for the
  bounded-Lipschitz distance on a space that need not be separable;
* `radial_conditioning_bl_paths`: the printed (c).

The Borel σ-field on the path space is a typing input, as elsewhere in the
library. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace P0.AssembledRadial

open ResidualProcesses ResidualProcesses.BoundedProcesses ResidualProcesses.RadialGeneral
  ResidualProcesses.PredictionMatrices ResidualProcesses.RandomLMMKernels

/-! ### Coupling and bounded-Lipschitz distance without separability -/

/-- A coupling controls the bounded-Lipschitz distance of the two laws.  The
proof of `RadialGeneral.blDistance_le_of_coupling`, with the measurability of
the distance as an input in place of second countability of the space. -/
theorem blDistance_le_of_coupling_dist {E D : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace D]
    (ν : Measure D) [IsProbabilityMeasure ν] (X Y : D → E) (hX : Measurable X)
    (hY : Measurable Y) (hXY : Measurable fun z ↦ dist (X z) (Y z)) (e : ℝ) (he : 0 ≤ e) :
    blDistance (ν.map X) (ν.map Y) ≤ e+2*ν.real {z | e < dist (X z) (Y z)} := by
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
  let A := {z | e < dist (X z) (Y z)}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hXY
  change |∫ x, f x ∂(ν.map X)-∫ x, f x ∂(ν.map Y)| ≤ e+2*ν.real A
  rw [integral_map hX.aemeasurable hfm.aestronglyMeasurable,
    integral_map hY.aemeasurable hfm.aestronglyMeasurable,← integral_sub hiX hiY]
  have hpt : ∀ z, |f (X z)-f (Y z)| ≤ e+2*A.indicator (fun _ ↦ (1 : ℝ)) z := by
    intro z
    have hl : |f (X z)-f (Y z)| ≤ dist (X z) (Y z) := by
      have h := hf.dist_le_mul (X z) (Y z)
      simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using h
    have h2 : |f (X z)-f (Y z)| ≤ 2 := by
      have h1 := hb (X z)
      have h2 := hb (Y z)
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith
    by_cases hz : z ∈ A
    · rw [Set.indicator_of_mem hz]
      linarith
    · rw [Set.indicator_of_notMem hz]
      have : dist (X z) (Y z) ≤ e := le_of_not_gt hz
      linarith
  have hiI : Integrable (fun z ↦ e+2*A.indicator (fun _ ↦ (1 : ℝ)) z) ν :=
    (integrable_const e).add
      ((integrable_indicator_iff hA).mpr (integrable_const 1).integrableOn |>.const_mul 2)
  calc
    |∫ z, (f (X z)-f (Y z)) ∂ν| ≤ ∫ z, |f (X z)-f (Y z)| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ z, (e+2*A.indicator (fun _ ↦ (1 : ℝ)) z) ∂ν :=
      integral_mono (hiX.sub hiY).abs hiI hpt
    _ = e+2*ν.real A := by
      rw [integral_add (integrable_const e) ((integrable_indicator_iff hA).mpr
        (integrable_const 1).integrableOn |>.const_mul 2),integral_const,integral_const_mul,
        integral_indicator_const _ hA]
      simp

/-! ### The process vectors as bounded paths -/

section Paths

variable {N : ℕ} {J T : Type*}

/-- The marks-to-paths map of the `J` weight families: a continuous linear map
into the bounded paths on `J × T` (`P0.OrderedGaussianBound.paths`). -/
noncomputable def pathMap (s : J → T → Fin N → ℝ) (h01 : ∀ j t i, 0 ≤ s j t i ∧ s j t i ≤ 1) :
    (Fin N → ℝ) →L[ℝ] BoundedPath (J × T) :=
  P0.OrderedGaussianBound.paths (fun a : J × T ↦ s a.1 a.2) (fun a i ↦ h01 a.1 a.2 i)

/-- The Gaussian process vector `(G_j(t))_{j,t}`, `G_j(t) = n^{-1/2} s_j(t)ᵀ R ξ`,
as a bounded path on `J × T`. -/
noncomputable def gaussianPath (R : Matrix (Fin N) (Fin N) ℝ) (s : J → T → Fin N → ℝ)
    (h01 : ∀ j t i, 0 ≤ s j t i ∧ s j t i ≤ 1) (ξ : Fin N → ℝ) : BoundedPath (J × T) :=
  pathMap s h01 (R *ᵥ ξ)

/-- The coordinates of `gaussianPath` are `RadialGeneral.gaussianProcess`. -/
theorem gaussianPath_apply [Fintype J] (R : Matrix (Fin N) (Fin N) ℝ) (s : J → T → Fin N → ℝ)
    (h01 : ∀ j t i, 0 ≤ s j t i ∧ s j t i ≤ 1) (ξ : Fin N → ℝ) (j : J) (t : T) :
    gaussianPath R s h01 ξ (j, t) = gaussianProcess R s ξ j t :=
  P0.OrderedGaussianBound.eval _ _ _ _

theorem mulVec_measurable (R : Matrix (Fin N) (Fin N) ℝ) :
    Measurable (fun ξ : Fin N → ℝ ↦ R *ᵥ ξ) :=
  MatrixMeasurability.measurable_mulVec (fun _ ↦ R) id measurable_const measurable_id

theorem radialFactor_measurable (R : Matrix (Fin N) (Fin N) ℝ)
    (S : ((Fin N → ℝ) × ℝ) → ℝ) (q : (Fin N → ℝ) × ℝ) :
    Measurable (fun ξ ↦ radialFactor R S q ξ) := by
  unfold radialFactor sqNorm
  apply Measurable.div measurable_const
  apply Measurable.const_mul
  apply Real.continuous_sqrt.measurable.comp
  exact Finset.measurable_sum _
    (fun i _ ↦ ((measurable_pi_apply i).comp (mulVec_measurable R)).pow_const 2)

theorem radial_path_eq (R : Matrix (Fin N) (Fin N) ℝ) (S : ((Fin N → ℝ) × ℝ) → ℝ)
    (q : (Fin N → ℝ) × ℝ) (s : J → T → Fin N → ℝ)
    (h01 : ∀ j t i, 0 ≤ s j t i ∧ s j t i ≤ 1) (ξ : Fin N → ℝ) :
    radialFactor R S q ξ • gaussianPath R s h01 ξ =
      pathMap s h01 (radialFactor R S q ξ • (R *ᵥ ξ)) :=
  (map_smul (pathMap s h01) (radialFactor R S q ξ) (R *ᵥ ξ)).symm

variable [MeasurableSpace (BoundedPath (J × T))] [BorelSpace (BoundedPath (J × T))]

theorem gaussianPath_measurable (R : Matrix (Fin N) (Fin N) ℝ) (s : J → T → Fin N → ℝ)
    (h01 : ∀ j t i, 0 ≤ s j t i ∧ s j t i ≤ 1) : Measurable (gaussianPath R s h01) :=
  (pathMap s h01).continuous.measurable.comp (mulVec_measurable R)

theorem radial_path_measurable (R : Matrix (Fin N) (Fin N) ℝ) (S : ((Fin N → ℝ) × ℝ) → ℝ)
    (q : (Fin N → ℝ) × ℝ) (s : J → T → Fin N → ℝ)
    (h01 : ∀ j t i, 0 ≤ s j t i ∧ s j t i ≤ 1) :
    Measurable (fun ξ ↦ radialFactor R S q ξ • gaussianPath R s h01 ξ) := by
  simp only [radial_path_eq]
  exact (pathMap s h01).continuous.measurable.comp
    ((radialFactor_measurable R S q).smul (mulVec_measurable R))

omit [MeasurableSpace (BoundedPath (J × T))] [BorelSpace (BoundedPath (J × T))] in
theorem radial_path_dist_measurable (R : Matrix (Fin N) (Fin N) ℝ)
    (S : ((Fin N → ℝ) × ℝ) → ℝ) (q : (Fin N → ℝ) × ℝ) (s : J → T → Fin N → ℝ)
    (h01 : ∀ j t i, 0 ≤ s j t i ∧ s j t i ≤ 1) :
    Measurable (fun ξ ↦ dist (radialFactor R S q ξ • gaussianPath R s h01 ξ)
      (gaussianPath R s h01 ξ)) := by
  have e : (fun ξ ↦ dist (radialFactor R S q ξ • gaussianPath R s h01 ξ)
      (gaussianPath R s h01 ξ)) =
      fun ξ ↦ ‖pathMap s h01 (radialFactor R S q ξ • (R *ᵥ ξ) - R *ᵥ ξ)‖ := by
    funext ξ
    rw [dist_eq_norm, radial_path_eq, map_sub]
    rfl
  rw [e]
  exact (pathMap s h01).continuous.norm.measurable.comp
    (((radialFactor_measurable R S q).smul (mulVec_measurable R)).sub (mulVec_measurable R))

/-- Evaluation at a point is measurable on the bounded paths. -/
theorem eval_measurable (a : J × T) : Measurable (fun f : BoundedPath (J × T) ↦ f a) := by
  have h : LipschitzWith 1 (fun f : BoundedPath (J × T) ↦ f a) :=
    LipschitzWith.of_dist_le_mul (fun f g ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      exact (path_dist_le_iff f g dist_nonneg).mp le_rfl a)
  exact h.continuous.measurable

/-- **Link with part (a).**  The conditional law of the primary process vector
given `𝒜_n` (`RadialGeneral.processKernel`; it is the conditional law by
`RadialGeneral.radial_conditioning`) is the coordinate image of the law, on
bounded paths, of `d √r/‖R ξ‖ • (G_j)_j`.

Combines `RadialGeneral.process_kernel_apply` with `gaussianPath_apply`. -/
theorem processKernel_eq_map [Fintype J] (R : Matrix (Fin N) (Fin N) ℝ)
    (S : ((Fin N → ℝ) × ℝ) → ℝ) (hS : Measurable S)
    (w : ((Fin N → ℝ) × ℝ) → J → T → Fin N → ℝ) (hw : Measurable w)
    (h01 : ∀ q j t i, 0 ≤ w q j t i ∧ w q j t i ≤ 1) (q : (Fin N → ℝ) × ℝ) :
    processKernel R S hS w hw q =
      ((standardNormalLaw (Fin N)).map
        (fun ξ ↦ radialFactor R S q ξ • gaussianPath R (w q) (h01 q) ξ)).map
          (fun f j t ↦ f (j, t)) := by
  have hcoord : Measurable (fun (f : BoundedPath (J × T)) (j : J) (t : T) ↦ f (j, t)) :=
    measurable_pi_iff.mpr (fun j ↦ measurable_pi_iff.mpr (fun t ↦ eval_measurable (j, t)))
  rw [process_kernel_apply, Measure.map_map hcoord (radial_path_measurable R S q (w q) (h01 q))]
  congr 1
  funext ξ j t
  simp only [Function.comp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, gaussianPath_apply]

end Paths

/-! ### Part (c) for the whole threshold set -/

/-- **Lemma `lem:radial-conditioning`(c), all thresholds.**  `R_n` is a
deterministic orthogonal projection with `rank R_n → ∞`; the scale
`s_n = S_n(summary)` and the `J` weight families `w_n(summary)` (orderings and
smoothing scales; weights in `[0,1]`, ordered in the threshold) are functions
of the summary `((1 − R_n) y_n, ‖R_n y_n‖²)`; the threshold index sets `T n`
are arbitrary.  If `d_n = ‖R_n y_n‖/(s_n √r_n) → 1` in probability, then the
bounded-Lipschitz distance, in the supremum norm over `J × T n`, between the
law of `d_n √r_n/‖R_n ξ‖ • (G_nj)_j` (the conditional law of the primary
process vector given `𝒜_n`, by part (a) and `processKernel_eq_map`) and the
law of `(G_nj)_j` tends to zero in probability.

Combines `RadialGeneral.radial_coupling` (the coupling for arbitrary threshold
sets) with `blDistance_le_of_coupling_dist`; the proof is that of
`RadialGeneral.radial_conditioning_bl` with bounded paths in place of finite
vectors. -/
theorem radial_conditioning_bl_paths {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)] (N : ℕ → ℕ)
    (R : (n : ℕ) → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (hs : ∀ n, (R n).transpose=R n) (hi : ∀ n, R n*R n=R n)
    (hr : Tendsto (fun n ↦ (R n).rank) atTop atTop)
    (y : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (T : ℕ → Type*) [∀ n, MeasurableSpace (BoundedPath (J × T n))]
    [∀ n, BorelSpace (BoundedPath (J × T n))]
    (S : (n : ℕ) → ((Fin (N n) → ℝ) × ℝ) → ℝ)
    (w : (n : ℕ) → ((Fin (N n) → ℝ) × ℝ) → J → T n → Fin (N n) → ℝ)
    (h01 : ∀ n q j t i, 0 ≤ w n q j t i ∧ w n q j t i ≤ 1)
    (hord : ∀ n q j t t', (∀ i, w n q j t i ≤ w n q j t' i) ∨ (∀ i, w n q j t' i ≤ w n q j t i)) :
    let Q := fun n ω ↦ summary (R n) (y n ω)
    let d := fun n ω ↦ radialRatio (R n) (S n) (Q n ω)
    LikelihoodPrediction.Converges P d 1 → ∀ γ : ℝ, 0 < γ →
      Tendsto (fun n ↦ P n {ω | γ < blDistance
        ((standardNormalLaw (Fin (N n))).map (fun ξ ↦ radialFactor (R n) (S n) (Q n ω) ξ •
          gaussianPath (R n) (w n (Q n ω)) (h01 n (Q n ω)) ξ))
        ((standardNormalLaw (Fin (N n))).map
          (gaussianPath (R n) (w n (Q n ω)) (h01 n (Q n ω))))}) atTop (𝓝 0) := by
  intro Q d hd γ hγ
  have hc := radial_coupling P N R hs hi hr T (fun n ω ↦ w n (Q n ω)) (fun n ω ↦ h01 n (Q n ω))
    (fun n ω ↦ hord n (Q n ω)) d hd (γ/2) (γ/4) (by positivity) (by positivity)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall (fun _ ↦ zero_le))
  filter_upwards [hr.eventually (Filter.eventually_gt_atTop 0)] with n hrn
  apply measure_mono
  intro ω hω
  change γ < _ at hω
  change γ/4 < _
  let ν := standardNormalLaw (Fin (N n))
  let G := fun ξ ↦ gaussianPath (R n) (w n (Q n ω)) (h01 n (Q n ω)) ξ
  let X := fun ξ ↦ radialFactor (R n) (S n) (Q n ω) ξ • G ξ
  have hb := blDistance_le_of_coupling_dist ν X G
    (radial_path_measurable (R n) (S n) (Q n ω) (w n (Q n ω)) (h01 n (Q n ω)))
    (gaussianPath_measurable (R n) (w n (Q n ω)) (h01 n (Q n ω)))
    (radial_path_dist_measurable (R n) (S n) (Q n ω) (w n (Q n ω)) (h01 n (Q n ω)))
    (γ/2) (by positivity)
  have hset : {ξ | γ/2 < dist (X ξ) (G ξ)} ⊆ {ξ | ∃ j t,
      γ/2 < |radialFactor (R n) (S n) (Q n ω) ξ*gaussianProcess (R n) (w n (Q n ω)) ξ j t-
        gaussianProcess (R n) (w n (Q n ω)) ξ j t|} := by
    intro ξ hξ
    change γ/2 < dist (X ξ) (G ξ) at hξ
    obtain ⟨⟨j, t⟩, hjt⟩ := (path_dist_gt_iff (X ξ) (G ξ) (by positivity)).mp hξ
    refine ⟨j, t, ?_⟩
    simpa only [X, G, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, gaussianPath_apply] using hjt
  have hmono := measureReal_mono (μ := ν) hset (measure_ne_top _ _)
  have hrad : ∀ ξ, (radialFactor (R n) (S n) (Q n ω) ξ)=
      d n ω/Real.sqrt (sqNorm (R n *ᵥ ξ)/((R n).rank : ℝ)) :=
    fun ξ ↦ radialFactor_eq (R n) hrn (S n) (Q n ω) ξ
  simp only [hrad] at hmono
  change γ < blDistance (ν.map X) (ν.map G) at hω
  change _ < ν.real _
  linarith

end P0.AssembledRadial
