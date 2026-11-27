import Paper0.RandomOrderingTheorem
import Paper0.OracleOrderingLaw

/-! **Theorem `thm:gauss-path` (sections/theory.tex) for the conditional laws of the model.**

`P0.RandomOrderingTheorem.common` is stated for two abstract families over a conditioning
variable `x` and the law of `path n x z` under an independent standard Gaussian `z`.  Here the
families are built from the Gaussian error null `y = W b + σ ε` (combined design `W = [X, Z]`,
fixed at each sample size; coefficients `b` of arbitrary law independent of `ε ~ N(0, I)`):

* the oracle family has the oracle orderings `y^{O_S} = offset(b) + σ H_S ε` and oracle scales that
  are measurable functions of these orderings (the design is fixed);
* the fitted family has orderings and scales that are measurable functions of the fitting summary
  `Q = (Πy, ‖R y‖²)` (the σ-algebra `𝓗`).

The conditioning variable of `common` is the sample point itself, so the random limiting kernel
`K` is one random kernel on the sample space shared by the oracle and fitted families; this is
the printed hypothesis "both kernels converge pointwise in probability to the same `K`".

The conditional laws of the model are identified by the product identities of
`P0.OracleOrderingLaw.oracle` (the oracle marks `R ε` are independent of all oracle orderings,
with law `N(0, R)`) and `P0.TildeRepresentation.primary_direction_law` (the direction of `R y` is
independent of `𝓗` and uniform on the unit sphere of `ran R`).  The actual oracle and primary path
vectors are the stated functions of (orderings, marks) and of (summary, direction); their
conditional laws are the images of the conditional mark laws under these maps (`oracleLaw`,
`primaryLaw`).  Secondary paths use an independent Gaussian draw `ξ`; their conditional law given
the data is `secondaryLaw` at the summary of the data.  As in the base library, the conditional
law is specified by the product identity, without selecting a disintegration (the path maps into
the non-separable `ℓ^∞` need not be jointly Borel measurable). -/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
namespace P0.AssembledLawPaths
open ResidualProcesses BoundedProcesses ContinuousPaths RandomLMMKernels GeneralProjection
  ProjectedLikelihood LikelihoodSummaries GaussianSubspaces FiniteGaussianLaws QuinticSmoothing
open ConditionalPaths MixedOrderings SmoothFamily RandomOrderingLimit PrimaryOrderingLimit
  TildeRepresentation TildeCalibration LMMOracle

set_option linter.unusedSectionVars false

section Paths
variable {J : Type*} [Fintype J]

/-- Weight of observation `i` at `p = (j, t)` for orderings `o` and scales `s`: the indicator
`1{o_{j,i} ≤ t}` for indicator columns and the quintic `base(s_j o_{j,i} − s_j t)` otherwise
(the weights of `MixedOrderings.Family.weight`). -/
noncomputable def weightAt (ind : J → Bool) {m : ℕ} (o : J → Fin m → ℝ) (s : J → ℝ)
    (p : J × Time) (i : Fin m) : ℝ :=
  if ind p.1 then threshold (o p.1 i) p.2.val else base (s p.1*o p.1 i+(-s p.1)*p.2.val)

theorem weightAt_bounds (ind : J → Bool) {m : ℕ} (o : J → Fin m → ℝ) (s : J → ℝ)
    (p : J × Time) (i : Fin m) : 0 ≤ weightAt ind o s p i ∧ weightAt ind o s p i ≤ 1 := by
  unfold weightAt; split
  · unfold threshold; split <;> norm_num
  · exact base_bounds _

/-- The path vector `t ↦ n^{-1/2} Σ_i w_i(t) v_i` for orderings `o`, scales `s` and marks `v`. -/
noncomputable def pathAt (ind : J → Bool) {m : ℕ} (o : J → Fin m → ℝ) (s : J → ℝ) :
    (Fin m → ℝ) →L[ℝ] BoundedPath (J × Time) :=
  OrderedGaussianBound.paths (weightAt ind o s) (weightAt_bounds ind o s)

end Paths

/-- The Gaussian error null along a sequence of sample sizes: `y_n = W_n b_n + σ_n ε_n` with the
combined design `W_n = [X, Z]` fixed, `ε_n ~ N(0, I)` and `b_n` of arbitrary law independent of
`ε_n`. -/
structure Model (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) where
  N : ℕ → ℕ
  k : ℕ → ℕ
  W : (n : ℕ) → Matrix (Fin (N n)) (Fin (k n)) ℝ
  σ : ℕ → ℝ
  σ_pos : ∀ n, 0 < σ n
  b : (n : ℕ) → Ω → Fin (k n) → ℝ
  ε : (n : ℕ) → Ω → Fin (N n) → ℝ
  mb : ∀ n, Measurable (b n)
  mε : ∀ n, Measurable (ε n)
  law : ∀ n, HasLaw (ε n) (standardNormalLaw (Fin (N n))) P
  indep : ∀ n, IndepFun (b n) (ε n) P

namespace Model
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (M : Model Ω P)

/-- The response. -/
noncomputable def y (n : ℕ) (ω : Ω) : Fin (M.N n) → ℝ := M.W n *ᵥ M.b n ω+M.σ n • M.ε n ω

/-- The fitting summary `(Πy, ‖R y‖²)`, generating `𝓗`. -/
noncomputable def Q (n : ℕ) (ω : Ω) : (Fin (M.N n) → ℝ) × ℝ :=
  summary (M.W n) (noFixed (M.N n)) (M.y n ω)

/-- The residual projection `R = I − Π` of the combined design. -/
noncomputable abbrev R (n : ℕ) : Matrix (Fin (M.N n)) (Fin (M.N n)) ℝ := residualMatrix (M.W n)

/-- The residual rank `r = rank R`. -/
noncomputable abbrev r (n : ℕ) : ℕ := noiseDimension (M.W n) (noFixed (M.N n))

theorem y_meas (n : ℕ) : Measurable (M.y n) := by
  have := M.mb n; have := M.mε n
  unfold y; fun_prop

theorem Q_meas (n : ℕ) : Measurable (M.Q n) := (summary_measurable _ _).comp (M.y_meas n)

end Model

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- An oracle rule: the relative covariances `Λ`, `Λ_S` of each column's random-effect ordering
`y^{O_S} = offset(b) + σ H_S ε` with `H_S = predictor W Λ Λ_S`, and oracle scales that are
measurable functions of the oracle orderings (the design being fixed). -/
structure OracleRule (M : Model Ω P) (J : Type*) where
  Λ : (n : ℕ) → J → Matrix (Fin (M.k n)) (Fin (M.k n)) ℝ
  ΛS : (n : ℕ) → J → Matrix (Fin (M.k n)) (Fin (M.k n)) ℝ
  psd : ∀ n j, (Λ n j).PosSemidef
  offset : (n : ℕ) → (Fin (M.k n) → ℝ) → J → Fin (M.N n) → ℝ
  offset_meas : ∀ n, Measurable (offset n)
  scale : (n : ℕ) → (J → Fin (M.N n) → ℝ) → J → ℝ
  scale_meas : ∀ n, Measurable (scale n)

/-- A fitting rule: fitted orderings and scales that are measurable functions of the fitting
summary `(Πy, ‖R y‖²)` (a feasible fit depending only on these summaries). -/
structure FitRule (M : Model Ω P) (J : Type*) where
  order : (n : ℕ) → (Fin (M.N n) → ℝ) × ℝ → J → Fin (M.N n) → ℝ
  scale : (n : ℕ) → (Fin (M.N n) → ℝ) × ℝ → J → ℝ
  order_meas : ∀ n, Measurable (order n)
  scale_meas : ∀ n, Measurable (scale n)

variable {J : Type*} (M : Model Ω P)

namespace OracleRule
variable {M} (O : OracleRule M J)

/-- The oracle orderings of all columns. -/
noncomputable def order (n : ℕ) (ω : Ω) : J → Fin (M.N n) → ℝ :=
  fun j ↦ O.offset n (M.b n ω) j+M.σ n • (predictor (M.W n) (O.Λ n j) (O.ΛS n j) *ᵥ M.ε n ω)

theorem order_meas (n : ℕ) : Measurable (O.order n) := by
  have := M.mε n
  have m (j : J) : Measurable (fun ω ↦ O.offset n (M.b n ω) j+
      M.σ n • (predictor (M.W n) (O.Λ n j) (O.ΛS n j) *ᵥ M.ε n ω)) :=
    ((measurable_pi_apply j).comp ((O.offset_meas n).comp (M.mb n))).add (by fun_prop)
  exact measurable_pi_iff.mpr m

end OracleRule

/-- The oracle experiment as a `MixedOrderings.Family` over the sample space. -/
noncomputable def oracleFamily (ind : J → Bool) (O : OracleRule M J) : Family Ω J where
  N := M.N
  width := M.k
  design n _ := M.W n
  indicator := ind
  order := O.order
  scale n ω := O.scale n (O.order n ω)
  order_meas n j i := (measurable_pi_apply i).comp ((measurable_pi_apply j).comp (O.order_meas n))
  scale_meas n j := (measurable_pi_apply j).comp ((O.scale_meas n).comp (O.order_meas n))
  projection_meas _ _ _ := measurable_const

/-- The fitted experiment as a `MixedOrderings.Family` over the sample space. -/
noncomputable def fitFamily (ind : J → Bool) (F : FitRule M J) : Family Ω J where
  N := M.N
  width := M.k
  design n _ := M.W n
  indicator := ind
  order n ω := F.order n (M.Q n ω)
  scale n ω := F.scale n (M.Q n ω)
  order_meas n j i := (measurable_pi_apply i).comp ((measurable_pi_apply j).comp
    ((F.order_meas n).comp (M.Q_meas n)))
  scale_meas n j := (measurable_pi_apply j).comp ((F.scale_meas n).comp (M.Q_meas n))
  projection_meas _ _ _ := measurable_const

variable [Fintype J] [MeasurableSpace (BoundedPath (J × Time))] [BorelSpace (BoundedPath (J × Time))]

/-- The actual oracle path vector: oracle weights and the oracle marks `σ⁻¹ R y`. -/
noncomputable def oracleActual (ind : J → Bool) (O : OracleRule M J) (n : ℕ) (ω : Ω) :
    BoundedPath (J × Time) :=
  pathAt ind (O.order n ω) (O.scale n (O.order n ω)) ((M.σ n)⁻¹ • (M.R n *ᵥ M.y n ω))

/-- The conditional law of the oracle path vector given the oracle orderings `o`: the image of
the conditional law `N(0, R)` of the marks under the path map at `o`. -/
noncomputable def oracleLaw (ind : J → Bool) (O : OracleRule M J) (n : ℕ)
    (o : J → Fin (M.N n) → ℝ) : Measure (BoundedPath (J × Time)) :=
  ((standardNormalLaw (Fin (M.N n))).map (fun z ↦ M.R n *ᵥ z)).map (pathAt ind o (O.scale n o))

/-- The actual primary path vector: fitted weights and the primary marks `R y/σ̃`. -/
noncomputable def primaryActual (ind : J → Bool) (F : FitRule M J) (n : ℕ) (ω : Ω) :
    BoundedPath (J × Time) :=
  pathAt ind (F.order n (M.Q n ω)) (F.scale n (M.Q n ω))
    ((Real.sqrt (tildeVar (M.W n) (M.Q n ω)))⁻¹ • (M.R n *ᵥ M.y n ω))

/-- The conditional law of the primary path vector given the summary value `q`: the image of
the uniform law on the unit sphere of `ran R` under `u ↦ path(√r u)` at `q`. -/
noncomputable def primaryLaw (ind : J → Bool) (F : FitRule M J) (n : ℕ)
    (q : (Fin (M.N n) → ℝ) × ℝ) : Measure (BoundedPath (J × Time)) :=
  (sphereLaw (M.W n)).map (fun u ↦ pathAt ind (F.order n q) (F.scale n q)
    (Real.sqrt (M.r n : ℝ) • u))

/-- The conditional law, given data with summary `q`, of the secondary path vector from an
independent Gaussian draw `ξ`, whose marks are `R ξ`. -/
noncomputable def secondaryLaw (ind : J → Bool) (F : FitRule M J) (n : ℕ)
    (q : (Fin (M.N n) → ℝ) × ℝ) : Measure (BoundedPath (J × Time)) :=
  (standardNormalLaw (Fin (M.N n))).map (fun z ↦ pathAt ind (F.order n q) (F.scale n q) (M.R n *ᵥ z))

variable [MetricSpace J] [Nonempty J] [IsProbabilityMeasure P]

omit [MetricSpace J] [Nonempty J] [IsProbabilityMeasure P] in
theorem R_eq (n : ℕ) : M.R n = noiseProjection (M.W n) (noFixed (M.N n)) := (append_empty _).symm

/-- `thm:gauss-path` for a kernel already given as a `Target` (positive semidefinite at every
point); `gauss_path` below derives the `Target` from the printed kernel limit.  Combines `P0.RandomOrderingTheorem.common` (limits for the laws of the paths at a fixed value of
the conditioning variable) with `P0.OracleOrderingLaw.oracle` (the oracle marks are independent of
all oracle orderings, so the conditional law of the oracle path given the orderings is
`oracleLaw`) and `P0.TildeRepresentation.primary_direction_law` with `primary_marks_eq` (the
primary marks are `√r U_0` with `U_0` uniform and independent of `𝓗`, so the conditional law of
the primary path given `𝓗` is `primaryLaw`), and `direction_law` to identify the two laws.

Hypotheses: the Gaussian error null (`M`), oracle scales measurable in the oracle orderings,
fitted orderings and scales measurable in `(Πy, ‖R y‖²)`, `r → ∞`, and the hypotheses `Conditions`
of each family: pointwise convergence in probability of both kernels `n^{-1} w(s)ᵀ R w(t)` to the
same random `K`, uniform convergence in probability of the indicator CDFs to (a.s.) continuous
limits, and smooth scales bounded with probability tending to one; `K` is used through an a.s.
continuous version.  Conclusions: the limit is the centred Gaussian law with kernel `K`; the
oracle product identity and representation, and the BL convergence in probability of the
conditional oracle law; the same for the primary path given `𝓗`; and the BL convergence in
probability of the conditional law of the secondary path from Gaussian draws given the data. -/
theorem gauss_path_target (ind : J → Bool) (O : OracleRule M J) (F : FitRule M J) (K : Target Ω J)
    (continuous : ∀ᵐ x ∂P, Continuous (fun z : (J × Time) × (J × Time) ↦ K.cov x z.1 z.2))
    (ho : Conditions (oracleFamily M ind O) P K) (hf : Conditions (fitFamily M ind F) P K)
    (hr : Tendsto M.r atTop atTop) :
    (∀ᵐ x ∂P, ∀ (m : ℕ) (t : Fin m → J × Time), HasLaw (fun f : C(J × Time,ℝ) ↦ fun i ↦ f (t i))
      (centeredLaw (fun i j ↦ K.cov x (t i) (t j))) ((limit K) x)) ∧
    (∀ n, P.map (fun ω ↦ (O.order n ω, M.R n *ᵥ M.ε n ω)) =
      (P.map (O.order n)).prod ((standardNormalLaw (Fin (M.N n))).map (fun z ↦ M.R n *ᵥ z))) ∧
    (∀ n ω, oracleActual M ind O n ω =
      pathAt ind (O.order n ω) (O.scale n (O.order n ω)) (M.R n *ᵥ M.ε n ω)) ∧
    TendstoInMeasure P (fun n ω ↦ RadialGeneral.blDistance (oracleLaw M ind O n (O.order n ω))
      (((limit K) ω).map toBounded)) atTop (fun _ ↦ 0) ∧
    (∀ n, 0 < M.r n → P.map (fun ω ↦ (M.Q n ω, direction (M.W n) (M.y n ω))) =
      (P.map (M.Q n)).prod (sphereLaw (M.W n))) ∧
    (∀ n ω, primaryActual M ind F n ω = pathAt ind (F.order n (M.Q n ω)) (F.scale n (M.Q n ω))
      (Real.sqrt (M.r n : ℝ) • direction (M.W n) (M.y n ω))) ∧
    TendstoInMeasure P (fun n ω ↦ RadialGeneral.blDistance (primaryLaw M ind F n (M.Q n ω))
      (((limit K) ω).map toBounded)) atTop (fun _ ↦ 0) ∧
    TendstoInMeasure P (fun n ω ↦ RadialGeneral.blDistance (secondaryLaw M ind F n (M.Q n ω))
      (((limit K) ω).map toBounded)) atTop (fun _ ↦ 0) := by
  have hrank : ∀ m : ℕ, Tendsto (fun n ↦ P {x | residualRank (fitFamily M ind F) n x ≤ m})
      atTop (𝓝 0) := by
    intro m
    apply tendsto_const_nhds.congr'
    filter_upwards [hr.eventually_gt_atTop m] with n hn
    have e : {x | residualRank (fitFamily M ind F) n x ≤ m} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hn
    rw [e, measure_empty]
  obtain ⟨fidi, horacle, hprimary, hsecondary⟩ :=
    RandomOrderingTheorem.common P (oracleFamily M ind O) (fitFamily M ind F) K continuous ho hf hrank
  refine ⟨fidi, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact OracleOrderingLaw.oracle P (M.W n) (M.ε n) (M.b n) (M.mε n) (M.mb n) (M.law n)
      (M.indep n) (O.Λ n) (O.ΛS n) (O.psd n) (O.offset n) (O.offset_meas n) (M.σ n)
  · intro n ω
    unfold oracleActual Model.y
    rw [R_eq, projected_combined, smul_smul, inv_mul_cancel₀ (M.σ_pos n).ne', one_smul]
  · apply horacle.congr_left
    intro n
    refine ae_of_all _ (fun ω ↦ ?_)
    have e : oracleLaw M ind O n (O.order n ω) = (standardNormalLaw (Fin (M.N n))).map
        (fun z ↦ pathAt ind (O.order n ω) (O.scale n (O.order n ω)) (M.R n *ᵥ z)) := by
      unfold oracleLaw
      have hg : Measurable (pathAt ind (O.order n ω) (O.scale n (O.order n ω))) :=
        (pathAt ind _ _).continuous.measurable
      have hf : Measurable (fun z : Fin (M.N n) → ℝ ↦ M.R n *ᵥ z) :=
        (M.R n).mulVecLin.toContinuousLinearMap.continuous.measurable
      rw [Measure.map_map hg hf]
      rfl
    show _ = RadialGeneral.blDistance (oracleLaw M ind O n (O.order n ω)) _
    rw [e]
    rfl
  · intro n hn
    exact primary_direction_law P (M.W n) hn (M.σ n) (M.σ_pos n) (M.b n) (M.ε n) (M.mb n)
      (M.mε n) (M.law n) (M.indep n)
  · intro n ω
    unfold primaryActual
    rw [R_eq, Model.Q, primary_marks_eq]
  · apply hprimary.congr' _ EventuallyEq.rfl
    filter_upwards [hr.eventually_gt_atTop 0] with n hn
    refine ae_of_all _ (fun ω ↦ ?_)
    have e : primaryLaw M ind F n (M.Q n ω) = (standardNormalLaw (Fin (M.N n))).map
        (fun z ↦ pathAt ind (F.order n (M.Q n ω)) (F.scale n (M.Q n ω))
          (Real.sqrt (M.r n : ℝ) • direction (M.W n) z)) := by
      unfold primaryLaw
      have hg : Measurable (fun u ↦ pathAt ind (F.order n (M.Q n ω)) (F.scale n (M.Q n ω))
          (Real.sqrt (M.r n : ℝ) • u)) :=
        ((pathAt ind _ _).continuous.comp (continuous_const_smul _)).measurable
      rw [← direction_law (M.W n) hn, Measure.map_map hg (direction_measurable _)]
      rfl
    show _ = RadialGeneral.blDistance (primaryLaw M ind F n (M.Q n ω)) _
    rw [e]
    rfl
  · apply hsecondary.congr_left
    intro n
    exact ae_of_all _ (fun ω ↦ rfl)

/-- The column hypotheses of `RandomOrderingLimit.Conditions` other than the kernel limit:
smooth scales bounded with probability tending to one, and indicator CDFs converging uniformly
in probability to (a.s.) continuous limits. -/
structure ColumnConditions (D : Family Ω J) (P : Measure Ω) where
  L : ℝ
  nonneg : 0 ≤ L
  scales : ∀ j, D.indicator j = false →
    TendstoInMeasure P (fun n x ↦ scaleFlag D L n x j) atTop (fun _ ↦ 0)
  cdf : Ω → J → ℝ → ℝ
  continuous : ∀ᵐ x ∂P, ∀ j, D.indicator j = true → ContinuousOn (cdf x j) (Set.Icc 0 1)
  uniform : ∀ j, D.indicator j = true →
    TendstoInMeasure P (fun n x ↦ cdfError D (cdf x j) n x j) atTop (fun _ ↦ 0)

/-- **Theorem `thm:gauss-path` (theory.tex): oracle, primary and secondary paths.**
Hypotheses as printed: the Gaussian error null (`M`); oracle orderings `offset(b) + σ H_S ε` with
oracle scales measurable in the oracle orderings (fixed design); fitted orderings and scales
measurable in `(Πy, ‖R y‖²)`; `r → ∞`; both kernels `n^{-1} w(s)ᵀ R w(t)` (oracle and fitted
weights) converge pointwise in probability to the same random kernel `Kc`, used through an a.s.
continuous version (`continuous`; `mC` is measurability of the random kernel); column conditions
`ColumnConditions` for both families.  Positive semidefiniteness of the limit is not assumed: it
is derived by `P0.RandomOrderingTheorem.target`.  Conclusion: there is a version `K` of `Kc` such
that the limit `limit K` has centred Gaussian finite-dimensional laws with kernel `Kc`, and
* the oracle marks `R ε` are independent of all oracle orderings with law `N(0, R)`, the actual
  oracle path (`oracleActual`, marks `σ⁻¹ R y`) is the path map at (orderings, `R ε`), and its
  conditional law `oracleLaw` given the orderings approaches `limit K` in BL distance in
  probability;
* `(Q, U_0)` has the product law `law(Q) ⊗ unif`, the actual primary path (`primaryActual`,
  marks `R y/σ̃`) is the path map at `(Q, √r U_0)`, and its conditional law `primaryLaw` given
  `𝓗` approaches `limit K` in BL distance in probability;
* the conditional law `secondaryLaw` of the secondary path from Gaussian draws given the data
  approaches `limit K` in BL distance in probability.
Combines `P0.RandomOrderingTheorem.target`, `P0.RandomOrderingTheorem.common`,
`P0.OracleOrderingLaw.oracle`, `P0.TildeRepresentation.primary_direction_law`,
`primary_marks_eq`, `direction_law` and `TildeCalibration.projected_combined`.
The fresh-draw (non-Gaussian multiplier) clause of the printed theorem is not covered. -/
theorem gauss_path (ind : J → Bool) (O : OracleRule M J) (F : FitRule M J)
    (Kc : Ω → (J × Time) → (J × Time) → ℝ) (mC : ∀ s t, Measurable (fun x ↦ Kc x s t))
    (continuous : ∀ᵐ x ∂P, Continuous (fun z : (J × Time) × (J × Time) ↦ Kc x z.1 z.2))
    (gramO : ∀ s t, TendstoInMeasure P (fun n x ↦ kernel (oracleFamily M ind O) n x s t) atTop
      (fun x ↦ Kc x s t))
    (gramF : ∀ s t, TendstoInMeasure P (fun n x ↦ kernel (fitFamily M ind F) n x s t) atTop
      (fun x ↦ Kc x s t))
    (ho : ColumnConditions (oracleFamily M ind O) P) (hf : ColumnConditions (fitFamily M ind F) P)
    (hr : Tendsto M.r atTop atTop) :
    ∃ K : Target Ω J, (∀ᵐ x ∂P, K.cov x = Kc x) ∧
    (∀ᵐ x ∂P, ∀ (m : ℕ) (t : Fin m → J × Time), HasLaw (fun f : C(J × Time,ℝ) ↦ fun i ↦ f (t i))
      (centeredLaw (fun i j ↦ Kc x (t i) (t j))) ((limit K) x)) ∧
    (∀ n, P.map (fun ω ↦ (O.order n ω, M.R n *ᵥ M.ε n ω)) =
      (P.map (O.order n)).prod ((standardNormalLaw (Fin (M.N n))).map (fun z ↦ M.R n *ᵥ z))) ∧
    (∀ n ω, oracleActual M ind O n ω =
      pathAt ind (O.order n ω) (O.scale n (O.order n ω)) (M.R n *ᵥ M.ε n ω)) ∧
    TendstoInMeasure P (fun n ω ↦ RadialGeneral.blDistance (oracleLaw M ind O n (O.order n ω))
      (((limit K) ω).map toBounded)) atTop (fun _ ↦ 0) ∧
    (∀ n, 0 < M.r n → P.map (fun ω ↦ (M.Q n ω, direction (M.W n) (M.y n ω))) =
      (P.map (M.Q n)).prod (sphereLaw (M.W n))) ∧
    (∀ n ω, primaryActual M ind F n ω = pathAt ind (F.order n (M.Q n ω)) (F.scale n (M.Q n ω))
      (Real.sqrt (M.r n : ℝ) • direction (M.W n) (M.y n ω))) ∧
    TendstoInMeasure P (fun n ω ↦ RadialGeneral.blDistance (primaryLaw M ind F n (M.Q n ω))
      (((limit K) ω).map toBounded)) atTop (fun _ ↦ 0) ∧
    TendstoInMeasure P (fun n ω ↦ RadialGeneral.blDistance (secondaryLaw M ind F n (M.Q n ω))
      (((limit K) ω).map toBounded)) atTop (fun _ ↦ 0) := by
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq (J × Time)
  have rowgram : ∀ D : Family Ω J, (∀ s t, TendstoInMeasure P (fun n x ↦ kernel D n x s t) atTop
      (fun x ↦ Kc x s t)) → ∀ i j, TendstoInMeasure P
      (fun n x ↦ D.row n x (q i) ⬝ᵥ D.row n x (q j)) atTop (fun x ↦ Kc x (q i) (q j)) := by
    intro D h i j
    have eq n x : D.row n x (q i) ⬝ᵥ D.row n x (q j) = kernel D n x (q i) (q j) := by
      change (∑ a, D.row n x (q i) a * D.row n x (q j) a) = _
      unfold Family.row kernel
      exact OracleContrasts.gram (n:=D.N n) (K:=fun _ ↦ Fin (D.width n)) (D.design n x) _ _
    simp_rw [eq]; exact h _ _
  obtain ⟨K, -, hK⟩ := RandomOrderingTheorem.target P (oracleFamily M ind O) q hq Kc
    (fun i j ↦ mC _ _) (rowgram _ gramO)
  have transfer : ∀ D : Family Ω J, (∀ s t, TendstoInMeasure P (fun n x ↦ kernel D n x s t) atTop
      (fun x ↦ Kc x s t)) → ColumnConditions D P → Conditions D P K := fun D h H ↦
    ⟨fun s t ↦ (h s t).congr_right (hK.mono fun x hx ↦ by simp only [hx]),
      H.L, H.nonneg, H.scales, H.cdf, H.continuous, H.uniform⟩
  have hc : ∀ᵐ x ∂P, Continuous (fun z : (J × Time) × (J × Time) ↦ K.cov x z.1 z.2) := by
    filter_upwards [continuous, hK] with x h hx
    rw [hx]; exact h
  obtain ⟨fidi, rest⟩ := gauss_path_target M ind O F K hc (transfer _ gramO ho)
    (transfer _ gramF hf) hr
  refine ⟨K, hK, ?_, rest⟩
  filter_upwards [fidi, hK] with x h hx
  rw [← hx]; exact h

end P0.AssembledLawPaths
