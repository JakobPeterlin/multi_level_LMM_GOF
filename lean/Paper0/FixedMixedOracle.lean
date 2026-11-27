import Paper0.MixedOrderings
import Paper0.OracleExperiments

/-! At fixed design the joint oracle limit can include a fitted-prediction
indicator column alongside the smooth columns. The error coordinates can
have different distributions. Both experiments use the same projected
Gram limit and hence the same law on the full bounded-path space. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset Set
open scoped ENNReal BoundedContinuousFunction MatrixOrder
namespace P0.FixedMixedOracle
open ResidualProcesses BoundedProcesses ContinuousPaths GaussianLinear FiniteGaussianLaws
  GeneralProjection RadialGeneral SmoothFamily OracleExperiments MixedOrderings
variable {J Ω Δ : Type*} [MetricSpace J] [Fintype J] [Nonempty J] [MeasurableSpace Ω] [MeasurableSpace Δ]
  [MeasurableSpace (BoundedPath (J × Time))] [BorelSpace (BoundedPath (J × Time))]
  {k : ℕ → ℕ}

noncomputable abbrev family (G : (n : ℕ) → Matrix (Fin n) (Fin (k n)) ℝ) (ind : J → Bool)
    (u : (n : ℕ) → J → Fin n → ℝ) (l : ℕ → J → ℝ) : Family Unit J where
  N := id
  width := k
  design n _ := G n
  indicator := ind
  order n _ j := u n j
  scale n _ j := l n j
  order_meas _ _ _ := measurable_const
  scale_meas _ _ := measurable_const
  projection_meas _ _ _ := measurable_const

variable (G : (n : ℕ) → Matrix (Fin n) (Fin (k n)) ℝ) (ind : J → Bool)
  (u : (n : ℕ) → J → Fin n → ℝ) (l : ℕ → J → ℝ)
local notation "D" => family G ind u l

private theorem one (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)] (s : Sample P)
    (mom : OraclePath.MomentCondition P s.error)
    (K : (J × Time) → (J × Time) → ℝ)
    (gram : ∀ v w, Tendsto (fun (n:ℕ) ↦ (n:ℝ)⁻¹*((D).weight n () v ⬝ᵥ (residualMatrix (G n) *ᵥ (D).weight n () w))) atTop (𝓝 (K v w)))
    (diff : ∀ t (ε : ℝ), 0<ε → ∀ᶠ n in atTop, ∀ i, |(D).row n () t i|≤ε)
    (smooth : ∀ j, ind j=false → ∃ L≥0, ∀ᶠ n in atTop, |l n j|≤L)
    (cdf : ∀ j, ind j=true → ∃ F : ℝ → ℝ, ContinuousOn F (Icc 0 1) ∧
      TendstoUniformlyOn (fun n ↦ indicatorCdf (u n j)) F atTop (Icc 0 1))
    (subG : ∀ j, ind j=true → ∃ M>0, ∀ n i, HasSubgaussianMGF (fun z ↦ s.error n z i) (Real.toNNReal (M^2)) (P n))
    (q : ℕ → J × Time) (hq : DenseRange q) :
    ∃ (Q : Measure (ℕ → ℝ)) (Y : (ℕ → ℝ) → C(J × Time,ℝ)), IsProbabilityMeasure Q ∧
      Measurable Y ∧ IsProjectiveLimit (α:=fun _ : ℕ ↦ ℝ) Q (finiteFamily (fun i j ↦ K (q i) (q j))) ∧
      (∀ᵐ z ∂Q, ∀ i, Y z (q i)=z i) ∧
      Tendsto (fun n ↦ blDistance ((P n).map (fun z ↦ (D).path n () (s.error n z))) ((Q.map Y).map toBounded)) atTop (𝓝 0) := by
  classical
  have meas n : Measurable (s.error n) := measurable_pi_iff.mpr (s.measurable n)
  let law n := (P n).map (s.error n)
  have prob n : IsProbabilityMeasure (law n) := (Measure.isProbabilityMeasure_map_iff (meas n).aemeasurable).mpr inferInstance
  have fd (S : Finset ℕ) := OraclePath.finite P s.error s.measurable s.independent mom G
    (fun n (i : S) ↦ (D).weight n () (q i)) (fun i j : S ↦ K (q i) (q j)) (fun i j ↦ gram _ _) (fun i ↦ diff _)
  have finite (S : Finset ℕ) : TendstoInDistribution (fun n (z : Fin n → ℝ) (i : S) ↦ (D).path n () z (q i)) atTop
      id law (finiteFamily (fun i j ↦ K (q i) (q j)) S) := by
    have : IsProbabilityMeasure (centeredLaw (fun i j : S ↦ K (q i) (q j))) := centeredLaw_probability _
    let eval := fun n (z : Fin n → ℝ) (i : S) ↦ (D).path n () z (q i)
    have hm n : Measurable (eval n) := by
      apply measurable_pi_iff.mpr; intro i
      simp only [eval,(D).coordinate]; fun_prop
    refine ⟨fun n ↦ (hm n).aemeasurable,measurable_id.aemeasurable,?_⟩
    apply (fd S).2.tendsto.congr; intro n; apply Subtype.ext
    change _=(law n).map (eval n)
    rw [show (law n).map (eval n)=(P n).map (eval n ∘ s.error n) from Measure.map_map (hm n) (meas n)]
    apply Measure.map_congr; apply ae_of_all; intro z; funext i
    rw [show (eval n ∘ s.error n) z i=(D).path n () (s.error n z) (q i) from rfl,(D).coordinate]
    change ScoreEnvelope.score (ProjectedScore.marks (G n) (s.error n z)) ((D).weight n () (q i)) = _
    rw [ProjectedScore.swap]; simp only [ScoreEnvelope.score,MixedOrderings.Family.row,mul_sum,mul_assoc,id_eq]
  have osc := fun (ε η : ℝ) (he : 0<ε) (ha : 0<η) ↦
    MixedColumnModulus.joint (J:=J) (fun n ↦ P n) (fun n z t ↦ (D).path n () (s.error n z) t)
      (fun j ↦ by
        cases h : ind j with
        | false =>
          obtain ⟨L,hL,hl⟩ := smooth j h
          simp_rw [(D).smooth_eq _ _ _ _ h]
          apply MixedColumnModulus.smooth (fun n ↦ P n) G s.error s.lp s.iso _ _ hL
          simpa only [family,abs_neg] using hl
        | true =>
          obtain ⟨M,hM,mg⟩ := subG j h
          obtain ⟨F,hF,cv⟩ := cdf j h
          simp_rw [(D).indicator_eq _ _ _ _ h]
          exact MixedColumnModulus.indicator _ G (fun n ↦ u n j) (fun n i z ↦ s.error n z i)
            s.independent M hM mg F hF cv) he ha
  have cont n : Continuous ((D).path n ()) := (D).experiment.continuous n ()
  obtain ⟨Q,Y,hQ,mY,pQ,aY,lim⟩ := FibrePathLaw.construct law (fun n ↦ (D).path n ()) cont K q hq
    (fun S ↦ (fd S).1) finite (fun ε η he ha ↦ by
      obtain ⟨d,hd,hn⟩ := osc ε η he ha; refine ⟨d,hd,?_⟩
      filter_upwards [hn] with n h
      change (P n).map (s.error n) _ < _
      rwa [Measure.map_apply (meas n) ((cont n).measurable (FibrePathLaw.open_oscillates d ε).measurableSet)])
  refine ⟨Q,Y,hQ,mY,pQ,aY,lim.congr (fun n ↦ ?_)⟩
  exact congrArg (fun ν ↦ blDistance ν ((Q.map Y).map toBounded)) (Measure.map_map (cont n).measurable (meas n))

/-- The two distinct arrays, independent errors and fresh draws, have the
same continuous Gaussian limit for all the selected columns jointly. -/
theorem common (P : ℕ → Measure Ω) [∀ n,IsProbabilityMeasure (P n)] (s : Sample P)
    (M : ℝ) (four : ∀ n i, Integrable (fun z ↦ (s.error n z i)^4) (P n))
    (bound : ∀ n i, ∫ z,(s.error n z i)^4 ∂P n ≤ M)
    (Q : ℕ → Measure Δ) [∀ n,IsProbabilityMeasure (Q n)] (d : Sample Q)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (iid : ∀ n i,(Q n).map (fun z ↦ d.error n z i)=μ)
    (K : (J × Time) → (J × Time) → ℝ)
    (gram : ∀ v w, Tendsto (fun (n:ℕ) ↦ (n:ℝ)⁻¹*((D).weight n () v ⬝ᵥ (residualMatrix (G n) *ᵥ (D).weight n () w))) atTop (𝓝 (K v w)))
    (diff : ∀ t (ε : ℝ), 0<ε → ∀ᶠ n in atTop, ∀ i, |(D).row n () t i|≤ε)
    (smooth : ∀ j, ind j=false → ∃ L≥0, ∀ᶠ n in atTop, |l n j|≤L)
    (cdf : ∀ j, ind j=true → ∃ F : ℝ → ℝ, ContinuousOn F (Icc 0 1) ∧
      TendstoUniformlyOn (fun n ↦ indicatorCdf (u n j)) F atTop (Icc 0 1))
    (obs : ∀ j, ind j=true → ∃ M>0, ∀ n i, HasSubgaussianMGF (fun z ↦ s.error n z i) (Real.toNNReal (M^2)) (P n))
    (draw : ∀ j, ind j=true → ∃ M>0, ∀ n i, HasSubgaussianMGF (fun z ↦ d.error n z i) (Real.toNNReal (M^2)) (Q n))
    (q : ℕ → J × Time) (hq : DenseRange q) :
    ∃ (L : Measure (ℕ → ℝ)) (Y : (ℕ → ℝ) → C(J × Time,ℝ)), IsProbabilityMeasure L ∧ Measurable Y ∧
      IsProjectiveLimit (α:=fun _ : ℕ ↦ ℝ) L (finiteFamily (fun i j ↦ K (q i) (q j))) ∧
      (∀ᵐ z ∂L, ∀ i,Y z (q i)=z i) ∧
      Tendsto (fun n ↦ blDistance ((P n).map (fun z ↦ (D).path n () (s.error n z))) ((L.map Y).map toBounded)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ blDistance ((Q n).map (fun z ↦ (D).path n () (d.error n z))) ((L.map Y).map toBounded)) atTop (𝓝 0) := by
  obtain ⟨L,Y,hL,mY,pr,ag,lim⟩ := one G ind u l P s (s.heterogeneous M four bound) K gram diff smooth cdf obs q hq
  obtain ⟨L',Y',_,_,pr',ag',lim'⟩ := one G ind u l Q d (d.common μ iid) K gram diff smooth cdf draw q hq
  rw [FibrePathLaw.unique hq _ pr' pr Y' Y ag' ag] at lim'
  exact ⟨L,Y,hL,mY,pr,ag,lim,lim'⟩
end P0.FixedMixedOracle
