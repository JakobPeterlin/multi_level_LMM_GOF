import ResidualProcesses.SecondarySmooth
import ResidualProcesses.OrderingDomination
import ResidualProcesses.PrecompactFunctionalLimits
import ResidualProcesses.LimitIdentification

/-! Three sufficient conditions stated in the running text of Section 4.4
of the paper (`paper.tex`: the fitted excess `η̂_n^a`, the exact GLS
re-estimate with its trace bound, and the last sentence of the section on
the Lipschitz-type modulus for `A_n^a`; the finite-λ analogue uses the same
text).

1. The fitted-excess route to the covariance domination in (S4): with
`η̂_{n,F} = sup_{s≤t}{F̂_n(t) − F̂_n(s) − C|F₀(t) − F₀(s)|^α}_+ →_p 0` one may
take `ζ̂_n = η̂_{n,F}`, by the universal modulus
`ρ̂²_n(s,t) ≤ F̂_n(t) − F̂_n(s)` (paper `eq:universal-modulus-secondary`).
2. Conditional tightness of the linear GLS re-estimate from its exact
expansion and the covariance bound `n σ̂² tr((Xᵀ V̂⁻¹ X)⁻¹)`.
3. Path regularity of the coefficient limit `A` from a Lipschitz-type
modulus in probability for the fitted coefficient processes. -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology Finset
open scoped ENNReal NNReal Real MatrixOrder

namespace ResidualProcesses
namespace SecondarySufficient

open BoundedProcesses GaussianLinear LMMIndicatorOracle LMMOracle GeneralProjection
open LMMWhitening LMMWhitenedIndicators RandomLMMKernels SecondaryProcesses
open OrderingDomination CDFGeometry SmoothWeights SecondarySmooth

/-! ### The empirical cdf of the fitted ordering as a Stieltjes function -/

section IndicatorStieltjes

theorem threshold_right_continuous (x t : ℝ) :
    ContinuousWithinAt (fun s ↦ threshold x s) (Set.Ici t) t := by
  by_cases hx : x ≤ t
  · apply (continuousWithinAt_const (b := (1:ℝ))).congr
    · intro s hs
      simp only [threshold,hx.trans hs,ite_true]
    · simp only [threshold,hx,ite_true]
  · have hlt : t < x := not_le.mp hx
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0:ℝ)) t).congr
    filter_upwards [Iio_mem_nhds hlt] with s hs
    have hs' : ¬ x ≤ s := not_le.mpr (Set.mem_Iio.mp hs)
    simp only [threshold,hs',ite_false]

theorem indicator_cdf_right_continuous {n : ℕ} (u : Fin n → ℝ) (t : ℝ) :
    ContinuousWithinAt (indicatorCdf u) (Set.Ici t) t := by
  change Tendsto (fun s ↦ (∑ i, threshold (u i) s)/(n:ℝ)) (𝓝[Set.Ici t] t)
    (𝓝 ((∑ i, threshold (u i) t)/(n:ℝ)))
  exact (tendsto_finsetSum _ (fun i _ ↦ threshold_right_continuous (u i) t)).div_const _

/-- The empirical cdf `F̂_n(t) = n⁻¹ ∑ 1{û_i ≤ t}` of the fitted ordering,
as a Stieltjes function (`F̂_n^a` of the paper, defined in (S2)/eq.
fitted-quantities and used for the fitted excess `η̂_n^a` in Section 4.4). -/
noncomputable def indicatorStieltjes {n : ℕ} (u : Fin n → ℝ) : StieltjesFunction ℝ where
  toFun := indicatorCdf u
  mono' := EmpiricalBridge.indicator_cdf_monotone u
  right_continuous' := indicator_cdf_right_continuous u

theorem indicator_stieltjes_apply {n : ℕ} (u : Fin n → ℝ) (t : ℝ) :
    indicatorStieltjes u t = indicatorCdf u t := rfl

theorem indicator_cdf_measurable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (u : Ω → Fin n → ℝ) (hu : Measurable u) (t : ℝ) :
    Measurable (fun ω ↦ indicatorCdf (u ω) t) := by
  apply Measurable.div_const
  exact Finset.measurable_sum _ (fun i _ ↦ ConditionalIndicators.random_threshold_measurable
    (fun ω ↦ u ω i) (fun _ ↦ t) ((measurable_pi_apply i).comp hu) measurable_const)

end IndicatorStieltjes

/-! ### (S4) domination via the fitted excess (Section 4.4 of the paper, the fitted excess `η̂_n^a`) -/

section ExcessDomination

variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The universal modulus `ρ̂²(s,t) ≤ F̂(t) − F̂(s)` together with the
excess bound: `O_S` case, `Q V̂ Q = Q` for every `Λ̂`. -/
theorem projected_semimetric_le_excess (G : Matrix (Fin n) κ ℝ) (Λ : Matrix κ κ ℝ)
    (u : Fin n → ℝ) (F0 : ℝ → ℝ) (C α : ℝ) (hC : 0 ≤ C) (s t : ℝ) :
    secondarySemimetricSq (residualMatrix G) (relativeCovariance G Λ) u s t ≤
      C*|F0 s-F0 t|^α+excess (indicatorStieltjes u) F0 C α := by
  rw [projected_semimetric_eq]
  exact (canonical_metric_domination G u s t).trans
    (excess_dominates (indicatorStieltjes u) F0 C α hC (indicator_cdf_bounds u) s t)

/-- The `F` case, `V̂^{-1/2} V̂ V̂^{-1/2} = I` for positive semidefinite `Λ̂`. -/
theorem whitened_semimetric_le_excess (G : Matrix (Fin n) κ ℝ) (Λ : Matrix κ κ ℝ)
    (hΛ : Λ.PosSemidef) (u : Fin n → ℝ) (F0 : ℝ → ℝ) (C α : ℝ) (hC : 0 ≤ C) (s t : ℝ) :
    secondarySemimetricSq (whitening G Λ) (relativeCovariance G Λ) u s t ≤
      C*|F0 s-F0 t|^α+excess (indicatorStieltjes u) F0 C α := by
  rw [whitened_semimetric_eq G Λ hΛ]
  have h := projected_indicator_domination u (ContinuousLinearMap.id ℝ _) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) s t
  exact h.trans (excess_dominates (indicatorStieltjes u) F0 C α hC (indicator_cdf_bounds u) s t)

/-- Smooth `O_S` case (finite λ; Section 4.4 of the paper, the fitted excess
`η̂_n^a`). -/
theorem smooth_projected_semimetric_le_excess (w : Weight) (G : Matrix (Fin n) κ ℝ)
    (Λ : Matrix κ κ ℝ) (u : Fin n → ℝ) (F0 : ℝ → ℝ) (C α : ℝ) (hC : 0 ≤ C) (s t : ℝ) :
    smoothSecondarySemimetricSq w (residualMatrix G) (relativeCovariance G Λ) u s t ≤
      C*|F0 s-F0 t|^α+excess (stieltjes w u) F0 C α := by
  rw [smooth_projected_semimetric_eq]
  exact (SmoothMatrices.canonical_metric_domination w G u s t).trans
    (excess_dominates (stieltjes w u) F0 C α hC (mean_bounds w u) s t)

/-- Smooth `F` case (finite λ; Section 4.4 of the paper, the fitted excess
`η̂_n^a`). -/
theorem smooth_whitened_semimetric_le_excess (w : Weight) (G : Matrix (Fin n) κ ℝ)
    (Λ : Matrix κ κ ℝ) (hΛ : Λ.PosSemidef) (u : Fin n → ℝ) (F0 : ℝ → ℝ) (C α : ℝ)
    (hC : 0 ≤ C) (s t : ℝ) :
    smoothSecondarySemimetricSq w (whitening G Λ) (relativeCovariance G Λ) u s t ≤
      C*|F0 s-F0 t|^α+excess (stieltjes w u) F0 C α := by
  rw [smooth_whitened_semimetric_eq w G Λ hΛ]
  exact (SmoothWhitening.metric_domination w u s t).trans
    (excess_dominates (stieltjes w u) F0 C α hC (mean_bounds w u) s t)

end ExcessDomination

section ExcessStochastic

variable {Ω I : Type*} [MeasurableSpace Ω]

/-- The tail condition on `ζ̂` in the shape of the general theorem's (S4). -/
theorem excess_tail_of_small (P : Measure Ω) (ζ : ℕ → Ω → ℝ)
    (hlim : StochasticBounds.Small (fun _ ↦ P) ζ) :
    ∀ r : ℝ, 0 < r → Tendsto (fun m ↦ P {ω | r < ζ m ω}) atTop (𝓝 0) := by
  intro r hr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim r hr) (fun _ ↦ zero_le)
  intro m
  apply measure_mono
  intro ω hω
  change r < ‖ζ m ω‖
  exact (show r < ζ m ω from hω).trans_le (le_abs_self _)

/-- **(S4) via the fitted excess, `O_S` indicator case** (Section 4.4 of the
paper, the fitted excess `η̂_n^a`; `F̂_n^a` is defined in (S2)/eq.
fitted-quantities). With the index `I` carrying the geometry `ρ₀ = cdfDistance F₀ C α`
pulled back along the thresholds `t`, the fitted excess
`ζ̂_m = η̂_{m,F}` of the empirical cdf of the fitted ordering `û_m` is
nonnegative, observed-data-measurable, dominates the fitted secondary
semimetric, and vanishes in probability. -/
theorem projected_indicator_S4_of_excess (N J : ℕ → ℕ) (P : Measure Ω)
    (G : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ) (huhat : ∀ m, Measurable (uhat m))
    (F0 : StieltjesFunction ℝ) (C α : ℝ) (hC : 0 < C) (hα : 0 < α) (hα2 : α ≤ 2) (t : I → ℝ)
    (hlim : StochasticBounds.Small (fun _ ↦ P)
      (fun m ω ↦ excess (indicatorStieltjes (uhat m ω)) F0 C α)) :
    letI := cdfPseudoMetric (fun i : I ↦ F0 (t i)) C α hα hα2
    let ζhat := fun m ω ↦ excess (indicatorStieltjes (uhat m ω)) F0 C α
    (∀ m ω, 0 ≤ ζhat m ω) ∧ (∀ m, Measurable (ζhat m)) ∧
    (∀ m, ∀ᵐ ω ∂P, ∀ s v : I, secondarySemimetricSq (residualMatrix (G m ω))
      (relativeCovariance (G m ω) (Λhat m ω)) (uhat m ω) (t s) (t v) ≤ (dist s v)^2+ζhat m ω) ∧
    (∀ r : ℝ, 0 < r → Tendsto (fun m ↦ P {ω | r < ζhat m ω}) atTop (𝓝 0)) := by
  intro ζhat
  refine ⟨fun m ω ↦ excess_nonneg _ _ _ _ hC.le (indicator_cdf_bounds _),
    fun m ↦ excess_measurable (fun ω ↦ indicatorStieltjes (uhat m ω)) F0 C α hC.le hα
      (fun ω ↦ indicator_cdf_bounds _) (fun s ↦ indicator_cdf_measurable _ (huhat m) s),
    fun m ↦ Eventually.of_forall (fun ω s v ↦ ?_),excess_tail_of_small P ζhat hlim⟩
  change _ ≤ (cdfDistance (fun i : I ↦ F0 (t i)) C α s v)^2+_
  rw [cdf_distance_sq _ C α hC.le]
  exact projected_semimetric_le_excess (G m ω) (Λhat m ω) (uhat m ω) F0 C α hC.le (t s) (t v)

/-- **(S4) via the fitted excess, `F` indicator case.** The whitened
identity `V̂^{-1/2} V̂ V̂^{-1/2} = I` needs `Λ̂ ⪰ 0`, so the domination is
stated on the feasible fits. -/
theorem whitened_indicator_S4_of_excess (N J : ℕ → ℕ) (P : Measure Ω)
    (G : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ) (huhat : ∀ m, Measurable (uhat m))
    (F0 : StieltjesFunction ℝ) (C α : ℝ) (hC : 0 < C) (hα : 0 < α) (hα2 : α ≤ 2) (t : I → ℝ)
    (hlim : StochasticBounds.Small (fun _ ↦ P)
      (fun m ω ↦ excess (indicatorStieltjes (uhat m ω)) F0 C α)) :
    letI := cdfPseudoMetric (fun i : I ↦ F0 (t i)) C α hα hα2
    let ζhat := fun m ω ↦ excess (indicatorStieltjes (uhat m ω)) F0 C α
    (∀ m ω, 0 ≤ ζhat m ω) ∧ (∀ m, Measurable (ζhat m)) ∧
    (∀ m, ∀ᵐ ω ∂P, (Λhat m ω).PosSemidef → ∀ s v : I,
      secondarySemimetricSq (whitening (G m ω) (Λhat m ω))
        (relativeCovariance (G m ω) (Λhat m ω)) (uhat m ω) (t s) (t v) ≤ (dist s v)^2+ζhat m ω) ∧
    (∀ r : ℝ, 0 < r → Tendsto (fun m ↦ P {ω | r < ζhat m ω}) atTop (𝓝 0)) := by
  intro ζhat
  refine ⟨fun m ω ↦ excess_nonneg _ _ _ _ hC.le (indicator_cdf_bounds _),
    fun m ↦ excess_measurable (fun ω ↦ indicatorStieltjes (uhat m ω)) F0 C α hC.le hα
      (fun ω ↦ indicator_cdf_bounds _) (fun s ↦ indicator_cdf_measurable _ (huhat m) s),
    fun m ↦ Eventually.of_forall (fun ω hΛ s v ↦ ?_),excess_tail_of_small P ζhat hlim⟩
  change _ ≤ (cdfDistance (fun i : I ↦ F0 (t i)) C α s v)^2+_
  rw [cdf_distance_sq _ C α hC.le]
  exact whitened_semimetric_le_excess (G m ω) (Λhat m ω) hΛ (uhat m ω) F0 C α hC.le (t s) (t v)

/-- The whitened case with almost surely feasible fits, in exactly the
shape of the (S4) hypothesis of `secondary_whitened_indicator`. -/
theorem whitened_indicator_S4_of_excess_ae (N J : ℕ → ℕ) (P : Measure Ω)
    (G : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (hfeas : ∀ m, ∀ᵐ ω ∂P, (Λhat m ω).PosSemidef)
    (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ) (huhat : ∀ m, Measurable (uhat m))
    (F0 : StieltjesFunction ℝ) (C α : ℝ) (hC : 0 < C) (hα : 0 < α) (hα2 : α ≤ 2) (t : I → ℝ)
    (hlim : StochasticBounds.Small (fun _ ↦ P)
      (fun m ω ↦ excess (indicatorStieltjes (uhat m ω)) F0 C α)) :
    letI := cdfPseudoMetric (fun i : I ↦ F0 (t i)) C α hα hα2
    let ζhat := fun m ω ↦ excess (indicatorStieltjes (uhat m ω)) F0 C α
    (∀ m, ∀ᵐ ω ∂P, ∀ s v : I,
      secondarySemimetricSq (whitening (G m ω) (Λhat m ω))
        (relativeCovariance (G m ω) (Λhat m ω)) (uhat m ω) (t s) (t v) ≤ (dist s v)^2+ζhat m ω) ∧
    (∀ r : ℝ, 0 < r → Tendsto (fun m ↦ P {ω | r < ζhat m ω}) atTop (𝓝 0)) := by
  intro ζhat
  obtain ⟨-,-,hdom,htail⟩ := whitened_indicator_S4_of_excess N J P G Λhat uhat huhat F0 C α
    hC hα hα2 t hlim
  refine ⟨fun m ↦ ?_,htail⟩
  filter_upwards [hdom m,hfeas m] with ω hω hΛ
  exact hω hΛ

/-- **Smooth (S4) via the fitted excess, `O_S` case** (finite λ; Section 4.4
of the paper, the fitted excess `η̂_n^a`): the smooth fitted cdf `F̂_{n,lam}(t) = n⁻¹ ∑ σ_lam(û_i − t)` replaces
the empirical cdf. -/
theorem projected_smooth_S4_of_excess (w : Weight) (N J : ℕ → ℕ) (P : Measure Ω)
    (G : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ) (huhat : ∀ m, Measurable (uhat m))
    (F0 : StieltjesFunction ℝ) (C α : ℝ) (hC : 0 < C) (hα : 0 < α) (hα2 : α ≤ 2) (t : I → ℝ)
    (hlim : StochasticBounds.Small (fun _ ↦ P)
      (fun m ω ↦ excess (stieltjes w (uhat m ω)) F0 C α)) :
    letI := cdfPseudoMetric (fun i : I ↦ F0 (t i)) C α hα hα2
    let ζhat := fun m ω ↦ excess (stieltjes w (uhat m ω)) F0 C α
    (∀ m ω, 0 ≤ ζhat m ω) ∧ (∀ m, Measurable (ζhat m)) ∧
    (∀ m, ∀ᵐ ω ∂P, ∀ s v : I, smoothSecondarySemimetricSq w (residualMatrix (G m ω))
      (relativeCovariance (G m ω) (Λhat m ω)) (uhat m ω) (t s) (t v) ≤ (dist s v)^2+ζhat m ω) ∧
    (∀ r : ℝ, 0 < r → Tendsto (fun m ↦ P {ω | r < ζhat m ω}) atTop (𝓝 0)) := by
  intro ζhat
  refine ⟨fun m ω ↦ excess_nonneg _ _ _ _ hC.le (mean_bounds w _),
    fun m ↦ excess_measurable (fun ω ↦ stieltjes w (uhat m ω)) F0 C α hC.le hα
      (fun ω ↦ mean_bounds w _) (fun s ↦ mean_measurable w _ (huhat m) s),
    fun m ↦ Eventually.of_forall (fun ω s v ↦ ?_),excess_tail_of_small P ζhat hlim⟩
  change _ ≤ (cdfDistance (fun i : I ↦ F0 (t i)) C α s v)^2+_
  rw [cdf_distance_sq _ C α hC.le]
  exact smooth_projected_semimetric_le_excess w (G m ω) (Λhat m ω) (uhat m ω) F0 C α hC.le
    (t s) (t v)

/-- **Smooth (S4) via the fitted excess, `F` case** (finite λ; Section 4.4 of
the paper, the fitted excess `η̂_n^a`). -/
theorem whitened_smooth_S4_of_excess (w : Weight) (N J : ℕ → ℕ) (P : Measure Ω)
    (G : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ) (huhat : ∀ m, Measurable (uhat m))
    (F0 : StieltjesFunction ℝ) (C α : ℝ) (hC : 0 < C) (hα : 0 < α) (hα2 : α ≤ 2) (t : I → ℝ)
    (hlim : StochasticBounds.Small (fun _ ↦ P)
      (fun m ω ↦ excess (stieltjes w (uhat m ω)) F0 C α)) :
    letI := cdfPseudoMetric (fun i : I ↦ F0 (t i)) C α hα hα2
    let ζhat := fun m ω ↦ excess (stieltjes w (uhat m ω)) F0 C α
    (∀ m ω, 0 ≤ ζhat m ω) ∧ (∀ m, Measurable (ζhat m)) ∧
    (∀ m, ∀ᵐ ω ∂P, (Λhat m ω).PosSemidef → ∀ s v : I,
      smoothSecondarySemimetricSq w (whitening (G m ω) (Λhat m ω))
        (relativeCovariance (G m ω) (Λhat m ω)) (uhat m ω) (t s) (t v) ≤ (dist s v)^2+ζhat m ω) ∧
    (∀ r : ℝ, 0 < r → Tendsto (fun m ↦ P {ω | r < ζhat m ω}) atTop (𝓝 0)) := by
  intro ζhat
  refine ⟨fun m ω ↦ excess_nonneg _ _ _ _ hC.le (mean_bounds w _),
    fun m ↦ excess_measurable (fun ω ↦ stieltjes w (uhat m ω)) F0 C α hC.le hα
      (fun ω ↦ mean_bounds w _) (fun s ↦ mean_measurable w _ (huhat m) s),
    fun m ↦ Eventually.of_forall (fun ω hΛ s v ↦ ?_),excess_tail_of_small P ζhat hlim⟩
  change _ ≤ (cdfDistance (fun i : I ↦ F0 (t i)) C α s v)^2+_
  rw [cdf_distance_sq _ C α hC.le]
  exact smooth_whitened_semimetric_le_excess w (G m ω) (Λhat m ω) hΛ (uhat m ω) F0 C α hC.le
    (t s) (t v)

end ExcessStochastic

/-! ### Conditional tightness of the GLS score (Section 4.4 of the paper, exact GLS re-estimate and the trace bound) -/

section GLSScore

variable {n : ℕ} {q : Type*} [Fintype q] [DecidableEq q]

/-- `(Xᵀ V̂⁻¹ X)⁻¹ Xᵀ V̂⁻¹ X = 1` once `X` has full column rank and `V̂` is
positive definite. -/
theorem information_inv_mul (X : Matrix (Fin n) q ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (hV : V.PosDef) (hX : Function.Injective X.mulVec) :
    (X.transpose*V⁻¹*X)⁻¹*(X.transpose*V⁻¹*X) = 1 := by
  have hJ : (X.transpose*V⁻¹*X).PosDef := by
    have h := hV.inv.conjTranspose_mul_mul_same hX
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJ.det_pos.ne')

/-- **The exact expansion of the linear GLS re-estimate** (Section 4.4 of
the paper, exact GLS re-estimate):
`√n(β̂# − β̂) = √n σ̂ (Xᵀ V̂⁻¹ X)⁻¹ Xᵀ V̂⁻¹ V̂^{1/2} ξ`. -/
theorem root_score_exact (X : Matrix (Fin n) q ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (β : q → ℝ) (σ : ℝ) (ξ : Fin n → ℝ)
    (hJ : (X.transpose*V⁻¹*X)⁻¹*(X.transpose*V⁻¹*X) = 1) :
    rootScore X V β σ ξ = Real.sqrt n • σ • (glsMap X V *ᵥ (CFC.sqrt V *ᵥ ξ)) := by
  have hX : glsMap X V*X = 1 := by
    rw [glsMap,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc X.transpose,hJ]
  unfold rootScore reestimate pseudoResidual
  rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,hX,Matrix.one_mulVec,add_sub_cancel_left,
    Matrix.mulVec_smul]

/-- The conditional covariance factor: `(J⁻¹ Xᵀ V̂⁻¹ V̂^{1/2}) (·)ᵀ = J⁻¹`
with `J = Xᵀ V̂⁻¹ X`, for positive definite `V̂`. -/
theorem gls_sqrt_gram (X : Matrix (Fin n) q ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (hV : V.PosDef)
    (hJ : (X.transpose*V⁻¹*X)⁻¹*(X.transpose*V⁻¹*X) = 1) :
    (glsMap X V*CFC.sqrt V)*(glsMap X V*CFC.sqrt V).transpose = (X.transpose*V⁻¹*X)⁻¹ := by
  have hVt : V.transpose = V := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hV.1.eq
  have hVinv : V⁻¹*V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hV.det_pos.ne')
  have hVit : (V⁻¹).transpose = V⁻¹ := by rw [Matrix.transpose_nonsing_inv,hVt]
  have hs := GaussianMatrixLaws.sqrt_gram V hV.posSemidef
  set J := X.transpose*V⁻¹*X with hJdef
  have hJt : J.transpose = J := by
    rw [hJdef,Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hVit,
      Matrix.mul_assoc]
  have hJit : (J⁻¹).transpose = J⁻¹ := by rw [Matrix.transpose_nonsing_inv,hJt]
  have hgl : glsMap X V = J⁻¹*X.transpose*V⁻¹ := rfl
  rw [hgl]
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,hVit,hJit,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (CFC.sqrt V),hs,← Matrix.mul_assoc V⁻¹ V,hVinv,Matrix.one_mul,
    ← Matrix.mul_assoc V⁻¹ X,← Matrix.mul_assoc X.transpose (V⁻¹*X),
    ← Matrix.mul_assoc X.transpose V⁻¹ X,← hJdef,← Matrix.mul_assoc,hJ,Matrix.one_mul]

omit [DecidableEq q] in
theorem coordinate_gaussian (M : Matrix q (Fin n) ℝ) (j : q) :
    HasGaussianLaw (fun z ↦ (M *ᵥ z) j) (standardNormalLaw (Fin n)) := by
  have hid : HasGaussianLaw (fun z : Fin n → ℝ ↦ z) (standardNormalLaw (Fin n)) :=
    iIndepFun.hasGaussianLaw (fun i ↦ (standard_normal_coordinate_law i).hasGaussianLaw)
      (standard_normal_independent (Fin n))
  exact (GaussianMatrixTransforms.matrix_gaussian _ hid M).eval j

omit [DecidableEq q] in
theorem coordinate_sq_integrable (M : Matrix q (Fin n) ℝ) (j : q) :
    Integrable (fun z ↦ ((M *ᵥ z) j)^2) (standardNormalLaw (Fin n)) :=
  (coordinate_gaussian M j).memLp_two.integrable_sq

omit [Fintype q] [DecidableEq q] in
/-- `E_# (M ξ)_j² = (M Mᵀ)_{jj}` under `ξ ~ N(0, I_n)`. -/
theorem coordinate_second_moment (M : Matrix q (Fin n) ℝ) (j : q) :
    ∫ z, ((M *ᵥ z) j)^2 ∂standardNormalLaw (Fin n) = (M*M.transpose) j j := by
  have hcov : cov[fun z ↦ (M *ᵥ z) j,fun z ↦ (M *ᵥ z) j;standardNormalLaw (Fin n)] =
      (M*M.transpose) j j :=
    GaussianMatrixLaws.matrix_covariance M (fun i (z : Fin n → ℝ) ↦ z i) (standard_normal_independent (Fin n))
      standard_normal_coordinate_law j j
  have hmean : (∫ z, (M *ᵥ z) j ∂standardNormalLaw (Fin n)) = 0 :=
    GaussianMatrixLaws.matrix_mean M (fun i (z : Fin n → ℝ) ↦ z i) standard_normal_coordinate_law j
  rw [← hcov,covariance,hmean]
  simp only [sub_zero,sq]

omit [DecidableEq q] in
/-- `E_# ‖M ξ‖₂² = tr(M Mᵀ)`. -/
theorem sum_sq_second_moment (M : Matrix q (Fin n) ℝ) :
    ∫ z, ∑ j, ((M *ᵥ z) j)^2 ∂standardNormalLaw (Fin n) = (M*M.transpose).trace := by
  rw [integral_finsetSum _ (fun j _ ↦ coordinate_sq_integrable M j)]
  simp only [coordinate_second_moment,Matrix.trace,Matrix.diag_apply]

/-- **Chebyshev bound for the GLS score** (Section 4.4 of the paper, the
trace bound): under
`ξ ~ N(0, I_n)`, `E_#‖T#‖² ≤ n σ̂² tr((Xᵀ V̂⁻¹ X)⁻¹)`, hence
`P_#{‖T#‖ > R} ≤ n σ̂² tr((Xᵀ V̂⁻¹ X)⁻¹)/R²`, for the supremum norm on `q → ℝ`. -/
theorem root_score_tail (X : Matrix (Fin n) q ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (β : q → ℝ) (σ : ℝ) (hV : V.PosDef)
    (hJ : (X.transpose*V⁻¹*X)⁻¹*(X.transpose*V⁻¹*X) = 1) (R : ℝ) (hR : 0 < R) :
    standardNormalLaw (Fin n) {ξ | R < ‖rootScore X V β σ ξ‖} ≤
      ENNReal.ofReal ((n:ℝ)*σ^2*((X.transpose*V⁻¹*X)⁻¹).trace/R^2) := by
  set ν := standardNormalLaw (Fin n) with hν
  set M := glsMap X V*CFC.sqrt V with hM
  let f : (Fin n → ℝ) → ℝ := fun z ↦ (n:ℝ)*σ^2*∑ j, ((M *ᵥ z) j)^2
  have hf_nonneg : 0 ≤ᵐ[ν] f := Eventually.of_forall (fun z ↦ by
    simp only [f,Pi.zero_apply]
    positivity)
  have hf_int : Integrable f ν :=
    (integrable_finsetSum _ (fun j _ ↦ coordinate_sq_integrable M j)).const_mul _
  have hf_val : ∫ z, f z ∂ν = (n:ℝ)*σ^2*((X.transpose*V⁻¹*X)⁻¹).trace := by
    simp only [f]
    rw [integral_const_mul,sum_sq_second_moment,hM,gls_sqrt_gram X V hV hJ]
  have hsub : {ξ | R < ‖rootScore X V β σ ξ‖} ⊆ {ξ | R^2 ≤ f ξ} := by
    intro ξ hξ
    change R < ‖rootScore X V β σ ξ‖ at hξ
    change R^2 ≤ f ξ
    rw [root_score_exact X V β σ ξ hJ,Matrix.mulVec_mulVec,← hM] at hξ
    obtain ⟨j,hj⟩ : ∃ j, R < ‖(Real.sqrt n • σ • (M *ᵥ ξ)) j‖ := by
      by_contra h
      push Not at h
      exact absurd ((pi_norm_le_iff_of_nonneg hR.le).mpr h) (not_le.mpr hξ)
    simp only [Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs] at hj
    have hsq : R^2 < (Real.sqrt n*(σ*(M *ᵥ ξ) j))^2 := by
      rw [← sq_abs (Real.sqrt n*(σ*(M *ᵥ ξ) j))]
      exact pow_lt_pow_left₀ hj hR.le two_ne_zero
    refine le_of_lt ?_
    calc R^2 < (Real.sqrt n*(σ*(M *ᵥ ξ) j))^2 := hsq
      _ = (n:ℝ)*σ^2*((M *ᵥ ξ) j)^2 := by
          rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
          ring
      _ ≤ f ξ := by
          simp only [f]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hcheb := mul_meas_ge_le_integral_of_nonneg hf_nonneg hf_int (R^2)
  calc ν {ξ | R < ‖rootScore X V β σ ξ‖} ≤ ν {ξ | R^2 ≤ f ξ} := measure_mono hsub
    _ = ENNReal.ofReal (ν.real {ξ | R^2 ≤ f ξ}) := by
        rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal ((n:ℝ)*σ^2*((X.transpose*V⁻¹*X)⁻¹).trace/R^2) := by
        apply ENNReal.ofReal_le_ofReal
        rw [← hf_val,le_div_iff₀ (by positivity)]
        linarith [hcheb]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The feasible fits: `V̂ ≻ 0` and the information matrix is invertible. -/
def Feasible (X : Matrix (Fin n) q ℝ) (V : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  V.PosDef ∧ (X.transpose*V⁻¹*X)⁻¹*(X.transpose*V⁻¹*X) = 1

/-- The covariance scale `c = n σ̂² tr((Xᵀ V̂⁻¹ X)⁻¹)` of the paper's display. -/
noncomputable def traceScale (X : Matrix (Fin n) q ℝ) (V : Matrix (Fin n) (Fin n) ℝ) (σ : ℝ) :
    ℝ :=
  (n:ℝ)*σ^2*((X.transpose*V⁻¹*X)⁻¹).trace

omit [MeasurableSpace Ω] in
/-- On a feasible fit with `c ≤ K` and `K/R² < η`, the conditional tail
event `{P_#{‖T#‖ > R} > η}` cannot occur. -/
theorem tail_event_subset (X : Ω → Matrix (Fin n) q ℝ) (V : Ω → Matrix (Fin n) (Fin n) ℝ)
    (β : Ω → q → ℝ) (σ : Ω → ℝ) (K η R : ℝ) (hη : 0 < η) (hR : 0 < R) (hKR : K/R^2 < η) :
    {ω | ENNReal.ofReal η < standardNormalLaw (Fin n)
      {ξ | R < ‖rootScore (X ω) (V ω) (β ω) (σ ω) ξ‖}} ⊆
      {ω | ¬ Feasible (X ω) (V ω)} ∪ {ω | K < traceScale (X ω) (V ω) (σ ω)} := by
  intro ω hω
  by_contra hh
  simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not,not_lt] at hh
  obtain ⟨⟨hV,hJ⟩,hc⟩ := hh
  have hb := root_score_tail (X ω) (V ω) (β ω) (σ ω) hV hJ R hR
  change ENNReal.ofReal η < _ at hω
  have hlt : ENNReal.ofReal η < ENNReal.ofReal (traceScale (X ω) (V ω) (σ ω)/R^2) :=
    hω.trans_le hb
  rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hη.le] at hlt
  have hdiv : traceScale (X ω) (V ω) (σ ω)/R^2 ≤ K/R^2 :=
    div_le_div_of_nonneg_right hc (by positivity)
  linarith

/-- A radius `R` with `K/R² < η`. -/
theorem exists_radius (K η : ℝ) (hη : 0 < η) : ∃ R : ℝ, 0 < R ∧ K/R^2 < η := by
  refine ⟨Real.sqrt (max K 0/η)+1,by positivity,?_⟩
  have h0 : 0 ≤ max K 0/η := div_nonneg (le_max_right _ _) hη.le
  have hsq : max K 0/η < (Real.sqrt (max K 0/η)+1)^2 := by
    nlinarith [Real.sq_sqrt h0,Real.sqrt_nonneg (max K 0/η)]
  rw [div_lt_iff₀ (by positivity)]
  calc K ≤ max K 0 := le_max_left _ _
    _ = (max K 0/η)*η := by field_simp
    _ < (Real.sqrt (max K 0/η)+1)^2*η := mul_lt_mul_of_pos_right hsq hη
    _ = η*(Real.sqrt (max K 0/η)+1)^2 := mul_comm _ _

/-- **(S1)-shape conditional tightness of the linear GLS re-estimate.**
If the fit is feasible with probability tending to one and the covariance
scale `n σ̂² tr((Xᵀ V̂⁻¹ X)⁻¹)` is eventually bounded by a constant `K` in
probability, then for every `η > 0` there is a radius `R` with
`P{P_#{‖T#‖ > R} > η} → 0`, the tightness part of (S1) as used by
`secondary_projected_indicator`. -/
theorem gls_score_S1_of_trace_bound (N : ℕ → ℕ) (P : Measure Ω)
    (X : (m : ℕ) → Ω → Matrix (Fin (N m)) q ℝ)
    (V : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (β : (m : ℕ) → Ω → q → ℝ) (σ : ℕ → Ω → ℝ) (K : ℝ)
    (hfit : Tendsto (fun m ↦ P {ω | ¬ Feasible (X m ω) (V m ω)}) atTop (𝓝 0))
    (hK : Tendsto (fun m ↦ P {ω | K < traceScale (X m ω) (V m ω) (σ m ω)}) atTop (𝓝 0)) :
    ∀ η : ℝ, 0 < η → ∃ R : ℝ, Tendsto (fun m ↦ P {ω | ENNReal.ofReal η <
      standardNormalLaw (Fin (N m)) {ξ | R < ‖rootScore (X m ω) (V m ω) (β m ω) (σ m ω) ξ‖}})
      atTop (𝓝 0) := by
  intro η hη
  obtain ⟨R,hR,hKR⟩ := exists_radius K η hη
  refine ⟨R,SecondaryIndicator.transfer_off_bad P _ _ _ (fun m ↦ ?_) hfit hK⟩
  exact tail_event_subset (X m) (V m) (β m) (σ m) K η R hη hR hKR

/-- **Conditional tightness in the `O_p` sense from `c_n = O_p(1)`**
(Section 4.4 of the paper, the trace bound): with only stochastic
boundedness of the
covariance scale, the conditional tail is small outside events of
arbitrarily small probability, the radius depending on both tolerances. -/
theorem gls_score_conditional_tight_of_bounded (N : ℕ → ℕ) (P : Measure Ω)
    (X : (m : ℕ) → Ω → Matrix (Fin (N m)) q ℝ)
    (V : (m : ℕ) → Ω → Matrix (Fin (N m)) (Fin (N m)) ℝ)
    (β : (m : ℕ) → Ω → q → ℝ) (σ : ℕ → Ω → ℝ)
    (hfit : Tendsto (fun m ↦ P {ω | ¬ Feasible (X m ω) (V m ω)}) atTop (𝓝 0))
    (hc : StochasticBounds.Bounded (fun _ ↦ P) (fun m ω ↦ traceScale (X m ω) (V m ω) (σ m ω))) :
    ∀ η η' : ℝ, 0 < η → 0 < η' → ∃ R : ℝ, ∀ᶠ m in atTop, P {ω | ENNReal.ofReal η <
      standardNormalLaw (Fin (N m)) {ξ | R < ‖rootScore (X m ω) (V m ω) (β m ω) (σ m ω) ξ‖}} <
      ENNReal.ofReal η' := by
  intro η η' hη hη'
  obtain ⟨B,-,hB⟩ := hc (η'/2) (by positivity)
  obtain ⟨R,hR,hBR⟩ := exists_radius B η hη
  refine ⟨R,?_⟩
  have hbad := hfit.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < η'/2)))
  filter_upwards [hB,hbad] with m hm hmb
  have hsub := tail_event_subset (X m) (V m) (β m) (σ m) B η R hη hR hBR
  have hsub2 : {ω | B < traceScale (X m ω) (V m ω) (σ m ω)} ⊆
      {ω | B < ‖traceScale (X m ω) (V m ω) (σ m ω)‖} :=
    fun ω hω ↦ (show B < _ from hω).trans_le (le_abs_self _)
  calc P _ ≤ P {ω | ¬ Feasible (X m ω) (V m ω)}+P {ω | B < traceScale (X m ω) (V m ω) (σ m ω)} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ P {ω | ¬ Feasible (X m ω) (V m ω)}+
        P {ω | B < ‖traceScale (X m ω) (V m ω) (σ m ω)‖} := by gcongr
    _ < ENNReal.ofReal (η'/2)+ENNReal.ofReal (η'/2) := ENNReal.add_lt_add hmb hm
    _ = ENNReal.ofReal η' := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end GLSScore

/-! ### Path regularity of the coefficient limit (Section 4.4 of the paper, last sentence: Lipschitz-type modulus for `A_n^a`) -/

section PathRegularity

variable {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [PseudoMetricSpace I]

/-- A Lipschitz-type bound `|A_n(t) − A_n(s)|² ≤ C ρ₀²(s,t) + ζ_n` with
`ζ_n →_p 0` gives the asymptotic modulus in outer probability that the
functional-limit machinery expects. -/
theorem modulus_of_lipschitz_bound (P : Measure Ω) (A : ℕ → Ω → I → ℝ) (C : ℝ)
    (ζ : ℕ → Ω → ℝ) (hζ : StochasticBounds.Small (fun _ ↦ P) ζ)
    (hlip : ∀ n ω s t, |A n ω t-A n ω s|^2 ≤ C*(dist s t)^2+ζ n ω) :
    ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, P {ω | ∃ s t, dist s t ≤ δ ∧ ε < |A n ω s-A n ω t|} <
        ENNReal.ofReal η := by
  intro ε η hε hη
  set M := max C 1 with hMdef
  have hM1 : 1 ≤ M := le_max_right _ _
  have hCM : C ≤ M := le_max_left _ _
  refine ⟨ε/(2*M),by positivity,?_⟩
  have hsmall := (hζ (ε^2/2) (by positivity)).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  filter_upwards [hsmall] with n hn
  refine lt_of_le_of_lt (measure_mono ?_) hn
  rintro ω ⟨s,t,hst,hgt⟩
  change ε^2/2 < ‖ζ n ω‖
  rw [Real.norm_eq_abs]
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  have h1 := hlip n ω t s
  rw [dist_comm] at h1
  have hsq : ε^2 < |A n ω s-A n ω t|^2 := pow_lt_pow_left₀ hgt hε.le two_ne_zero
  have hd2 : (dist s t)^2 ≤ (ε/(2*M))^2 := pow_le_pow_left₀ dist_nonneg hst 2
  have hd : C*(dist s t)^2 ≤ ε^2/4 := by
    calc C*(dist s t)^2 ≤ M*(ε/(2*M))^2 := mul_le_mul hCM hd2 (sq_nonneg _) (by linarith)
      _ = ε^2/(4*M) := by
          field_simp
          ring
      _ ≤ ε^2/4 := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
  have hε2 : 0 < ε^2 := by positivity
  linarith

variable [Nonempty I] [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]

/-- **Path regularity of the coefficient limit** (Section 4.4 of the paper,
last sentence: the Lipschitz-type modulus for `A_n^a`).
If the fitted coefficient processes `A_n` have measurable coordinates,
converge in the finite-dimensional sense to a measurable tight
`A : Ω' → ℓ^∞(I)`, and satisfy `|A_n(t) − A_n(s)|² ≤ C ρ₀²(s,t) + ζ_n`
uniformly in `s,t` with `ζ_n →_p 0`, then almost all paths of `A` are
uniformly `ρ₀`-continuous, the path condition of (S4). -/
theorem limit_uniformContinuous_of_lipschitz_bound
    (htot : TotallyBounded (Set.univ : Set I))
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (A : ℕ → Ω → BoundedPath I) (hA : ∀ n t, Measurable (fun ω ↦ A n ω t))
    (Alim : Ω' → BoundedPath I) (hAlim : Measurable Alim)
    (htight : IsTightMeasureSet {Q.map Alim})
    (hfin : ∀ S : Finset I, TendstoInDistribution (fun n ω (s : S) ↦ A n ω s.val) atTop
      (fun x (s : S) ↦ Alim x s.val) (fun _ ↦ P) Q)
    (C : ℝ) (ζ : ℕ → Ω → ℝ) (hζ : StochasticBounds.Small (fun _ ↦ P) ζ)
    (hlip : ∀ n ω s t, |A n ω t-A n ω s|^2 ≤ C*(dist s t)^2+ζ n ω) :
    ∀ᵐ x ∂Q, UniformContinuous (fun s ↦ Alim x s) := by
  classical
  have hmeas (S : Finset I) : Measurable (fun x (s : S) ↦ Alim x s.val) :=
    measurable_pi_iff.mpr (fun s ↦
      (lp.evalCLM ℝ (fun _ : I ↦ ℝ) ∞ s.val).continuous.measurable.comp hAlim)
  let m : (S : Finset I) → Measure (S → ℝ) := fun S ↦ Q.map (fun x (s : S) ↦ Alim x s.val)
  have : ∀ S, IsProbabilityMeasure (m S) := fun _ ↦ inferInstance
  have hproj : IsProjectiveMeasureFamily (α := fun _ : I ↦ ℝ) m := by
    intro S T hTS
    simp only [m]
    rw [Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : I ↦ ℝ) hTS) (hmeas S)]
    rfl
  have hfin' (S : Finset I) : TendstoInDistribution (fun n ω (s : S) ↦ A n ω s.val) atTop id
      (fun _ ↦ P) (m S) := by
    refine ⟨(hfin S).forall_aemeasurable,aemeasurable_id,?_⟩
    simpa only [m,Measure.map_id] using (hfin S).tendsto
  obtain ⟨Q₀,Z,hQ₀,hZ,htZ,hZuc,-,hlim⟩ :=
    PrecompactFunctionalLimits.exists_precompact_functional_limit htot (fun _ ↦ P) A hA m hproj
      hfin' (modulus_of_lipschitz_bound P (fun n ω t ↦ A n ω t) C ζ hζ hlip)
  exact (LimitIdentification.joint_version_regular P Q₀ Q A hA Z hZ htZ hZuc hlim Alim hAlim
    htight hfin).2.2

/-- The vector-valued coefficient limit `A : Ω' → (q → ℓ^∞(I))`, handled
one coordinate at a time. -/
theorem vector_limit_uniformContinuous_of_lipschitz_bound {q : Type*} [Countable q]
    (htot : TotallyBounded (Set.univ : Set I))
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (A : ℕ → Ω → q → BoundedPath I) (hA : ∀ n j t, Measurable (fun ω ↦ A n ω j t))
    (Alim : Ω' → q → BoundedPath I) (hAlim : ∀ j, Measurable (fun x ↦ Alim x j))
    (htight : ∀ j, IsTightMeasureSet {Q.map (fun x ↦ Alim x j)})
    (hfin : ∀ (j : q) (S : Finset I), TendstoInDistribution (fun n ω (s : S) ↦ A n ω j s.val)
      atTop (fun x (s : S) ↦ Alim x j s.val) (fun _ ↦ P) Q)
    (C : ℝ) (ζ : ℕ → Ω → ℝ) (hζ : StochasticBounds.Small (fun _ ↦ P) ζ)
    (hlip : ∀ n ω j s t, |A n ω j t-A n ω j s|^2 ≤ C*(dist s t)^2+ζ n ω) :
    ∀ᵐ x ∂Q, ∀ j, UniformContinuous (fun s ↦ Alim x j s) := by
  rw [ae_all_iff]
  intro j
  exact limit_uniformContinuous_of_lipschitz_bound htot P Q (fun n ω ↦ A n ω j) (fun n t ↦ hA n j t)
    (fun x ↦ Alim x j) (hAlim j) (htight j) (hfin j) C ζ hζ (fun n ω ↦ hlip n ω j)

end PathRegularity

end SecondarySufficient
end ResidualProcesses
