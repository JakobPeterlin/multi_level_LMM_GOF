import ResidualProcesses.EstimatedSmooth
import ResidualProcesses.JointScaleCorollary
import Paper0.AssembledLimitPValues

/-! **Supplementary Proposition `prop:minp-scales`(b)** (sections/si-shared-limits.tex), fixed
scales, composed for the `O_S` processes with smooth weights.

The rank theorem `JointScaleCorollary.minp_fixed_of_joint_limits` takes the joint primary and
conditional secondary process limits over the scale columns as hypotheses.  Here they are
derived:

* per column `c` (weight `w c`, e.g. the quintic weight at the fixed scale `λ_c`), the oracle
  limit and its uniformly continuous paths from (O2), (O3) by
  `SmoothGlobalOracle.original_global_smooth_limit`;
* the column laws of the joint (E2) limit, and hence the uniform continuity of its columns, by
  `JointScalePrimary.primary_joint` (the argument of `LimitIdentification.joint_version_regular`
  across columns);
* the joint primary limit from the per-column exact plug-in decomposition
  (`EstimatedProcesses.feasible_identity`), (E1), (E2) per column and jointly, (E3), (E4) by
  `JointScalePrimary.estimated_joint_of_oracle_limits`;
* the joint conditional secondary limit by `JointScaleCorollary.secondary_joint_deterministic`,
  with the per-column modulus discharged by `SecondarySmooth.leading_smooth_projected_modulus`
  (the smooth counterpart of `SecondaryProcesses.leading_projected_modulus`) and the per-column
  (S4) domination by `SecondarySmooth.smooth_projected_semimetric_eq`, transferred to the actual
  secondary processes off the infeasible fits (`SecondaryProcesses.path_identity`,
  `SecondaryIndicator.transfer_off_bad`). -/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal NNReal MatrixOrder Real Matrix.Norms.L2Operator

namespace P0.AssembledLimitMinP

open ResidualProcesses BoundedProcesses PrimaryCorrection LMMGlobalOracle LMMIndicatorOracle
  LMMOracle GeneralProjection LMMWhitening LMMWhitenedIndicators SecondaryProcesses LMMFiniteLaws
  LMMFiniteIndicators MixedGaussianConstruction RandomLMMOracle RandomLMMWhitening
  GaussianMatrixTransforms StochasticBounds ProjectionMeasurability EstimatedProcesses
  SecondarySmooth RandomLMMKernels JointScaleIndex JointScaleIndex.JointIndex
  JointScaleStatistics OuterWeakConvergence

/-- **Proposition `prop:minp-scales`(b), fixed scales, `O_S` processes with smooth weights.**
`C` indexes the scale columns, column `c` having the weight `w c`.  Hypotheses: (M1)–(M2)
(`hmodel`); per column (O2) and (O3) (in a common threshold geometry `dist` on `I`); (E1); (E2)
per column and jointly across the columns (the joint finite-dimensional limit of
`((W_c(s))_{(c,s)}, T_n, (A_{n,c}(s))_{(c,s)})`, with a deterministic coefficient limit `A₀`
and a joint limit `𝔾` whose columns are tight, convention 6); (E3), (E4) per column; (S0); (S1);
(S3) jointly across the columns, with the same limit law `Q'`; (S4) per column; 1-Lipschitz
statistic functionals `Φ_c` (e.g. the KS supremum norm); the Markov kernel `L n` of the
conditional law of the secondary statistic vector (typing input); continuity of every limiting
marginal distribution function.  Conclusion: for fixed `B` the rejection probability of the
minimum-`p` rule converges, and its limit lies between
`max{0, k_α + 1 − |C|}/(B + 1)` and `⌊α(B+1)⌋/(B+1)`.

(E1), (E2), (S1), (S4) are in the root-`n` form of the base theorems (convention 9). -/
theorem minp_fixed_projected_smooth
    {Ω I Ω' q C : Type*} {E : ℕ → Type*} [MeasurableSpace Ω] [∀ m, MeasurableSpace (E m)]
    [MeasurableSpace Ω'] [PseudoMetricSpace I] [Nonempty I] [DecidableEq I]
    [Fintype q] [DecidableEq q] [Fintype C] [Nonempty C]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    [MeasurableSpace (q → BoundedPath I)] [BorelSpace (q → BoundedPath I)]
    [MeasurableSpace (BoundedPath (JointIndex C I))] [BorelSpace (BoundedPath (JointIndex C I))]
    [MeasurableSpace (q → BoundedPath (JointIndex C I))]
    [BorelSpace (q → BoundedPath (JointIndex C I))]
    (w : C → SmoothWeights.Weight)
    (htot : TotallyBounded (Set.univ : Set I)) (t : I → ℝ) (N J : ℕ → ℕ)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : (m : ℕ) → Ω → E m) (R : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (hmD : ∀ m, Measurable (D m)) (hmR : ∀ m, Measurable (R m))
    (G : (m : ℕ) → E m → Matrix (Fin (N m)) (Fin (J m)) ℝ)
    (Λ ΛS : (m : ℕ) → E m → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (σ : (m : ℕ) → E m → ℝ) (μ : (m : ℕ) → E m → Fin (N m) → ℝ)
    (hG : ∀ m, Measurable (G m)) (hΛ : ∀ m, Measurable (Λ m))
    (hΛS : ∀ m, Measurable (ΛS m)) (hσ : ∀ m, Measurable (σ m))
    (hμ : ∀ m, Measurable (μ m))
    (hmodel : ∀ m, ∀ᵐ e ∂P.map (D m), (Λ m e).PosSemidef ∧
      (ΛS m e).transpose = ΛS m e ∧ σ m e ≠ 0 ∧
      HasGaussianLaw id (condDistrib (R m) (D m) P e) ∧
      (∀ i, (∫ r : Fin (N m) → ℝ, r i ∂condDistrib (R m) (D m) P e) = 0) ∧
      covarianceMatrix id (condDistrib (R m) (D m) P e) =
        (σ m e)^2 • relativeCovariance (G m e) (Λ m e))
    (K : C → Ω → I → I → ℝ) (hK : ∀ c s v, Measurable (fun ω ↦ K c ω s v))
    (hposK : ∀ c (S : Finset I), ∀ᵐ ω ∂P, (finiteCovariance (K c ω) S).PosSemidef)
    (ζ : C → ℕ → Ω → ℝ)
    (Xd : (m : ℕ) → E m → Matrix (Fin (N m)) q ℝ) (hXd : ∀ m, Measurable (Xd m))
    (dhat : (m : ℕ) → Ω → q → ℝ) (σhat : ℕ → Ω → ℝ) (uhat : (m : ℕ) → Ω → Fin (N m) → ℝ)
    (T : ℕ → Ω → q → ℝ) (hTm : ∀ m, Measurable (T m))
    (A0 : q → BoundedPath (JointIndex C I))
    (Q' : Measure Ω') [IsProbabilityMeasure Q']
    (Gl : Ω' → BoundedPath (JointIndex C I)) (Tlim : Ω' → q → ℝ)
    (hGl : Measurable Gl) (hTlim : Measurable Tlim)
    (htG : ∀ c, IsTightMeasureSet {Q'.map (fun x ↦ slice c (Gl x))})
    (βhat : (m : ℕ) → Ω → q → ℝ) (Λhat : (m : ℕ) → Ω → Matrix (Fin (J m)) (Fin (J m)) ℝ)
    (Tsharp : (m : ℕ) → Ω → (Fin (N m) → ℝ) → q → ℝ)
    (hTsharp : ∀ m ω, Measurable (Tsharp m ω)) (ζhat : C → ℕ → Ω → ℝ)
    (Φ : C → BoundedPath I → ℝ) (hΦ : ∀ c, LipschitzWith 1 (Φ c))
    (L : ℕ → Kernel Ω (C → ℝ)) [∀ n, IsMarkovKernel (L n)]
    (B : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let U := fun m ω ↦ μ m (D m ω)+predictor (G m (D m ω)) (Λ m (D m ω))
      (ΛS m (D m ω)) *ᵥ R m ω
    let Z := fun m ω ↦ ((σ m (D m ω))⁻¹ • residualMatrix (G m (D m ω))) *ᵥ R m ω
    let W := fun c m ω ↦ SmoothMatrices.path (w c) t (U m ω) (Z m ω)
    let Bm := fun m ω ↦ residualMatrix (G m (D m ω))
    let rhat := fun m ω ↦ R m ω-Xd m (D m ω) *ᵥ dhat m ω
    let ebar := fun m ω ↦ (σ m (D m ω))⁻¹ • (Bm m ω *ᵥ rhat m ω)
    let fitted := fun c m ω ↦
      SmoothMatrices.path (w c) t (uhat m ω) ((σhat m ω)⁻¹ • (Bm m ω *ᵥ rhat m ω))
    let An := fun c m ω j ↦ SmoothMatrices.path (w c) t (U m ω)
      (coefficientMarks (Bm m ω) (Xd m (D m ω)) (σ m (D m ω)) j)
    let Rord := fun c m ω ↦ SmoothMatrices.path (w c) t (uhat m ω) (ebar m ω)-
      SmoothMatrices.path (w c) t (U m ω) (ebar m ω)
    let Rcov := fun c m ω ↦ SmoothMatrices.path (w c) t (uhat m ω)
      (((σhat m ω)⁻¹ • Bm m ω-(σ m (D m ω))⁻¹ • Bm m ω) *ᵥ rhat m ω)
    let rootError := fun m ω ↦ Real.sqrt (N m) • dhat m ω
    let Vhat := fun m ω ↦ relativeCovariance (G m (D m ω)) (Λhat m ω)
    let Wlead := fun c m ω ξ ↦
      SmoothMatrices.path (w c) t (uhat m ω) (leadingMarks (Bm m ω) (Vhat m ω) ξ)
    let Wsec := fun c m ω ξ ↦ SmoothMatrices.path (w c) t (uhat m ω)
      (secondaryMarks (Bm m ω) (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ)
    let Ssharp := fun m ω ξ ↦ rootScore (Xd m (D m ω)) (Vhat m ω) (βhat m ω) (σhat m ω) ξ
    let Ahat := fun c m ω j ↦ SmoothMatrices.path (w c) t (uhat m ω)
      (coefficientMarks (Bm m ω) (Xd m (D m ω)) (σhat m ω) j)
    let ν := fun m ↦ standardNormalLaw (Fin (N m))
    let X := fun m ω ↦ join (fun c ↦ fitted c m ω)
    let Xs := fun m ω ξ ↦ join (fun c ↦ Wsec c m ω ξ)
    let Lim := Q'.map (fun x ↦ statVec Φ (Gl x-correction A0 (Tlim x)))
    -- (O2) per column
    (∀ c (S : Finset I), TendstoInMeasure P
      (fun m ω ↦ weightedCovariance (G m (D m ω))
        (SmoothMatrices.weights (w c) (U m ω) (fun s : S ↦ t s.val)))
      atTop (fun ω ↦ finiteCovariance (K c ω) S)) →
    -- (O3) per column
    (∀ c m, ∀ᵐ ω ∂P, ∀ s v,
      (SmoothMatrices.canonicalMetric (w c) (G m (D m ω)) (U m ω) (t s) (t v))^2 ≤
        (dist s v)^2+ζ c m ω) →
    (∀ c (r : ℝ), 0 < r → Tendsto (fun m ↦ P {ω | r < ζ c m ω}) atTop (𝓝 0)) →
    -- (E1)
    TendstoInDistribution T atTop Tlim (fun _ ↦ P) Q' →
    Small (fun _ ↦ P) (fun m ω ↦ rootError m ω-T m ω) →
    -- (E2) per column and jointly across the columns
    (∀ c, Small (fun _ ↦ P) (fun m ω i ↦ An c m ω i-slice c (A0 i))) →
    (∀ S : Finset (JointIndex C I), TendstoInDistribution
      (fun m ω ↦ ((fun s : S ↦ W (scale s.val) m ω (point s.val)), T m ω,
        (fun (s : S) i ↦ An (scale s.val) m ω i (point s.val)))) atTop
      (fun x ↦ ((fun s : S ↦ Gl x s.val), Tlim x, (fun (s : S) i ↦ A0 i s.val)))
      (fun _ ↦ P) Q') →
    -- (E3) and (E4) per column
    (∀ c, Small (fun _ ↦ P) (Rord c)) → (∀ c, Small (fun _ ↦ P) (Rcov c)) →
    -- (S0)
    Tendsto (fun m ↦ P {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}) atTop (𝓝 0) →
    -- (S1)
    (∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | M < ‖Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    (∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun m ↦ P {ω |
      ENNReal.ofReal η < ν m {ξ | ε < ‖Ssharp m ω ξ-Tsharp m ω ξ‖}}) atTop (𝓝 0)) →
    -- (S3) jointly across the columns
    (∀ (S : Finset (JointIndex C I)) (ε : ℝ), 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ f : BoundedContinuousFunction ((S → ℝ) × (q → ℝ)) ℝ,
        LipschitzWith 1 f ∧ (∀ z, |f z| ≤ 1) ∧
        ε < |(∫ ξ, f ((fun s : S ↦ Wlead (scale s.val) m ω ξ (point s.val)), Tsharp m ω ξ)
            ∂ν m)-
          (∫ x, f ((fun s : S ↦ Gl x s.val), Tlim x) ∂Q')|}) atTop (𝓝 0)) →
    -- (S4) per column
    (∀ c, Small (fun _ ↦ P) (fun m ω i ↦ Ahat c m ω i-slice c (A0 i))) →
    (∀ c i, UniformContinuous (fun s ↦ slice c (A0 i) s)) →
    (∀ c m, ∀ᵐ ω ∂P, ∀ s v,
      smoothSecondarySemimetricSq (w c) (Bm m ω) (Vhat m ω) (uhat m ω) (t s) (t v) ≤
        (dist s v)^2+ζhat c m ω) →
    (∀ c (r : ℝ), 0 < r → Tendsto (fun m ↦ P {ω | r < ζhat c m ω}) atTop (𝓝 0)) →
    -- the statistics
    (∀ m, Measurable (fun ω ↦ statVec Φ (X m ω))) →
    (∀ m ω, L m ω = (ν m).map (fun ξ ↦ statVec Φ (Xs m ω ξ))) →
    (∀ c, Continuous (PValues.cdfReal (Lim.map (fun z ↦ z c)))) →
    Tendsto (fun n ↦ (P ⊗ₘ VectorReferenceKernel.rows (L n) B).real
        {z | ScaleRankLaw.pvalue B (statVec Φ (X n z.1), z.2) ≤ α}) atTop
      (𝓝 ((Lim.prod (Measure.pi (fun _ : Fin B ↦ Lim))).real
          {z | ScaleRankLaw.pvalue B z ≤ α})) ∧
    max 0 ((⌊α * (B+1 : ℕ)⌋₊ : ℝ) + 1 - Fintype.card C) / (B+1 : ℕ) ≤
      (Lim.prod (Measure.pi (fun _ : Fin B ↦ Lim))).real {z | ScaleRankLaw.pvalue B z ≤ α} ∧
    (Lim.prod (Measure.pi (fun _ : Fin B ↦ Lim))).real {z | ScaleRankLaw.pvalue B z ≤ α} ≤
      (⌊α * (B+1 : ℕ)⌋₊ : ℝ) / (B+1 : ℕ) := by
  intro U Z W Bm rhat ebar fitted An Rord Rcov rootError Vhat Wlead Wsec Ssharp Ahat ν X Xs Lim
    hconv hcmp hζ hT hroot hAn hjoint hord hcov hfit hS1t hS1l hS3 hA hAc hdom hζhat hXm hL hcdf
  -- measurability of the oracle and coefficient paths
  have hu (m : ℕ) : Measurable (U m) :=
    (ordering_measurable (G m) (Λ m) (ΛS m) (μ m) Prod.snd
      (hG m) (hΛ m) (hΛS m) (hμ m) measurable_snd).comp ((hmD m).prodMk (hmR m))
  have hz (m : ℕ) : Measurable (Z m) :=
    (marks_measurable (G m) (σ m) Prod.snd (hG m) (hσ m) measurable_snd).comp
      ((hmD m).prodMk (hmR m))
  have hWm : ∀ c m s, Measurable (fun ω ↦ W c m ω s) := fun c m s ↦
    SmoothWeights.process_measurable (w c) _ _ (hu m) (hz m) (t s)
  have hAnm : ∀ c m i s, Measurable (fun ω ↦ An c m ω i s) := fun c m i s ↦
    SmoothWeights.process_measurable (w c) _ _ (hu m)
      (coefficient_marks_measurable _ _ _ (residual_matrix_measurable.comp ((hG m).comp (hmD m)))
        ((hXd m).comp (hmD m)) ((hσ m).comp (hmD m)) i) (t s)
  -- per column oracle limits (`thm:oracle`)
  have horacle : ∀ c, ∃ (Q₀ : Measure (ℕ → ℝ)) (Y : (ℕ → ℝ) → BoundedPath I)
      (_ : IsProbabilityMeasure Q₀), Measurable Y ∧ IsTightMeasureSet {Q₀.map Y} ∧
      (∀ x, UniformContinuous (fun s ↦ Y x s)) ∧
      ∀ f : BoundedContinuousFunction (BoundedPath I) ℝ,
        Tendsto (fun m ↦ boundedUpperMean P (W c m) f) atTop (𝓝 (∫ x, f (Y x) ∂Q₀)) := by
    intro c
    obtain ⟨Q₀, Y, hQ, hY, htY, hYuc, -, hWY⟩ := SmoothGlobalOracle.original_global_smooth_limit
      (w c) htot t N J P D R hmD hmR G Λ ΛS σ μ hG hΛ hΛS hσ hμ hmodel (K c) (hK c) (hposK c)
      (ζ c) (hconv c) (hcmp c) (hζ c)
    exact ⟨Q₀, Y, hQ, hY, htY, hYuc, hWY⟩
  choose Q₀ Y₀ hQ₀ hY₀ htY₀ hYuc hWY using horacle
  -- the column laws of the joint limit, and the uniform continuity of its columns
  have hfddW (S : Finset (JointIndex C I)) : TendstoInDistribution
      (fun m ω (s : S) ↦ W (scale s.val) m ω (point s.val)) atTop
      (fun x (s : S) ↦ Gl x s.val) (fun _ ↦ P) Q' :=
    (hjoint S).continuous_comp continuous_fst
  obtain ⟨-, -, hlaw⟩ := JointScalePrimary.primary_joint (Ω₀ := fun _ ↦ (ℕ → ℝ)) (fun _ ↦ P) Q₀ Q'
    W hWm Y₀ hY₀ htY₀ hWY Gl hGl htG hfddW
  have hGcont : ∀ c, ∀ᵐ x ∂Q', UniformContinuous (fun s ↦ slice c (Gl x) s) := by
    intro c
    have hC : MeasurableSet {y : BoundedPath I | UniformContinuous (fun s ↦ y s)} :=
      LimitIdentification.uniformContinuous_isClosed.measurableSet
    have hmS : Measurable (fun x ↦ slice c (Gl x)) := (slice_continuous c).measurable.comp hGl
    have h0 : (Q'.map (fun x ↦ slice c (Gl x)))
        {y : BoundedPath I | UniformContinuous (fun s ↦ y s)}ᶜ = 0 := by
      rw [hlaw c, Measure.map_apply (hY₀ c) hC.compl]
      have hempty : (Y₀ c) ⁻¹' {y : BoundedPath I | UniformContinuous (fun s ↦ y s)}ᶜ = ∅ := by
        ext x
        simp [hYuc c x]
      rw [hempty, measure_empty]
    rw [Measure.map_apply hmS hC.compl] at h0
    exact ae_iff.mpr h0
  -- the joint primary limit (`thm:estimated` across the columns)
  have hid : ∀ c m ω, fitted c m ω =
      W c m ω-correction (An c m ω) (rootError m ω)+Rord c m ω+Rcov c m ω := by
    intro c m ω
    have h := feasible_identity (smoothLinear (w c) t (U m ω)) (smoothLinear (w c) t (uhat m ω))
      (Bm m ω) (Bm m ω) (Xd m (D m ω)) (σ m (D m ω)) (σhat m ω) (R m ω) (dhat m ω)
    have hZ : Z m ω = (σ m (D m ω))⁻¹ • (Bm m ω *ᵥ R m ω) := Matrix.smul_mulVec _ _ _
    change _ = _ at h
    simp only [fitted, W, hZ, Rord, Rcov, An, rootError, ebar, rhat]
    exact h
  obtain ⟨Zl, -, -, hZae, -, hprim⟩ := JointScalePrimary.estimated_joint_of_oracle_limits
    (Ω₀ := fun _ ↦ (ℕ → ℝ)) P Q₀ Q' W fitted Rord Rcov An rootError T (fun _ ↦ A0) Gl
    (fun _ ↦ A0) Tlim Y₀ hY₀ htY₀ hWY hWm hAnm hTm measurable_const hGl measurable_const hTlim
    (fun c ↦ AssembledLimitPValues.tight_const' P _) htG
    (fun c ↦ AssembledLimitPValues.tight_const' Q' _) hT hroot hAn hjoint hord hcov hid
  -- the joint conditional secondary limit (`thm:secondary` across the columns)
  let Bad : ℕ → Set Ω := fun m ↦ {ω | ¬ (0 < σhat m ω ∧ (Λhat m ω).PosSemidef)}
  have hWl : ∀ n ω, Measurable (fun ξ ↦ join (fun c ↦ Wlead c n ω ξ)) := fun n ω ↦
    (join_continuous.comp (continuous_pi (fun c ↦ (smooth_path_continuous (w c) t (uhat n ω)).comp
      (leading_marks_continuous _ _)))).measurable
  have habs := JointScaleCorollary.secondary_joint_deterministic htot P ν Q' Gl Tlim A0 hGl hTlim
    Wlead Ssharp Tsharp Ahat hWl (fun n ω ↦ (root_score_continuous _ _ _ _).measurable) hTsharp
    (fun c m ω s v ↦ SmoothMatrices.canonicalMetric (w c) (G m (D m ω)) (uhat m ω) (t s) (t v))
    ζhat Bad hfit
    (fun c m ω hω K ↦ by
      have hgood : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
        by_contra h
        exact hω h
      exact leading_smooth_projected_modulus (w c) t (G m (D m ω)) (Λhat m ω) hgood.2
        (uhat m ω) K)
    (fun c m ↦ by
      filter_upwards [hdom c m] with ω hω _ s v
      rw [← smooth_projected_semimetric_eq (w c) (G m (D m ω)) (Λhat m ω)]
      exact hω s v)
    hζhat hA hAc hGcont hS1t hS1l hS3
  have hsecproc : ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ P {ω |
      ∃ h : BoundedContinuousFunction (BoundedPath (JointIndex C I)) ℝ,
        LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (Xs m ω ξ) ∂ν m) - ∫ x, h (Gl x - correction A0 (Tlim x)) ∂Q'|}) atTop
        (𝓝 0) := by
    intro ε hε
    refine SecondaryIndicator.transfer_off_bad P _ _ Bad ?_ (habs ε hε) hfit
    intro m ω hω
    by_cases hb : ω ∈ Bad m
    · exact Or.inr hb
    · left
      have hgood : 0 < σhat m ω ∧ (Λhat m ω).PosSemidef := by
        by_contra h
        exact hb h
      obtain ⟨h, hh, hbh, hgt⟩ := hω
      refine ⟨h, hh, hbh, ?_⟩
      have heq : ∀ ξ, Xs m ω ξ =
          join (fun c ↦ Wlead c m ω ξ - correction (Ahat c m ω) (Ssharp m ω ξ)) := by
        intro ξ
        change join (fun c ↦ Wsec c m ω ξ) = _
        congr 1
        funext c
        exact path_identity (smoothLinear (w c) t (uhat m ω)) _ _ _ _ _ hgood.1.ne' ξ
      simp only [heq] at hgt
      exact hgt
  -- the minimum-`p` rule (`JointScaleCorollary.minp_fixed_of_joint_limits`)
  have hXs : ∀ n ω, Measurable (Xs n ω) := fun n ω ↦
    (join_continuous.comp (continuous_pi (fun c ↦ (smooth_path_continuous (w c) t (uhat n ω)).comp
      (secondary_marks_continuous _ _ _ _ _)))).measurable
  exact JointScaleCorollary.minp_fixed_of_joint_limits (fun _ ↦ P) ν Q' Gl A0 Tlim hGl hTlim X Xs
    hXs Zl hZae hprim hsecproc Φ hΦ hXm L hL hcdf B hα0 hα1

end P0.AssembledLimitMinP
