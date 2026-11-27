import Paper0.OracleContrasts
import ResidualProcesses.NonGaussianOracleFdd
import ResidualProcesses.ConstructedFunctionalLimits

/-! Construction of the continuous Gaussian oracle law from the projected
Gram limit and the compact-index modulus. The two moment alternatives are
for independent observations and for fresh iid multipliers, respectively. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix WithLp
open scoped ENNReal MatrixOrder
namespace P0.OraclePath
open ResidualProcesses GeneralProjection ScoreEnvelope ProjectedScore OracleContrasts
  FiniteGaussianLaws BoundedProcesses ContinuousPaths

variable {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
  {Ω : Type*} [MeasurableSpace Ω]

def MomentCondition (P : ℕ → Measure Ω) (e : (n:ℕ) → Ω → Fin n → ℝ) : Prop :=
  let law n (i : Fin n) := (P n).map (fun ω ↦ e n ω i)
  (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (∀ n i, law n i=μ) ∧
    (∫ x, x ∂μ)=0 ∧ (∫ x, x^2 ∂μ)=1) ∨
  (∃ M : ℝ, ∀ n i, Integrable id (law n i) ∧ Integrable (fun x ↦ x^2) (law n i) ∧
    Integrable (fun x ↦ |x|^3) (law n i) ∧ (∫ x, x ∂law n i)=0 ∧
    (∫ x, x^2 ∂law n i)=1 ∧ (∫ x, |x|^3 ∂law n i)≤M)

theorem finite {J : Type*} [Fintype J] [DecidableEq J]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)] (e : (n:ℕ) → Ω → Fin n → ℝ)
    (hm : ∀ n i, Measurable (fun ω ↦ e n ω i)) (ind : ∀ n, iIndepFun (fun i ω ↦ e n ω i) (P n))
    (mom : MomentCondition P e) (G : (n:ℕ) → Matrix (Fin n) (κ n) ℝ)
    (w : (n:ℕ) → J → Fin n → ℝ) (K : Matrix J J ℝ)
    (ker : ∀ j k, Tendsto (fun (n:ℕ) ↦ (n:ℝ)⁻¹*(w n j ⬝ᵥ (residualMatrix (G n) *ᵥ w n k))) atTop (𝓝 (K j k)))
    (small : ∀ j (δ:ℝ), 0<δ → ∀ᶠ (n:ℕ) in atTop, ∀ i, |(Real.sqrt n)⁻¹*(residualMatrix (G n) *ᵥ w n j) i| ≤ δ) :
    K.PosSemidef ∧ TendstoInDistribution (fun n ω j ↦ score (marks (G n) (e n ω)) (w n j))
      atTop id P (centeredLaw K) := by
  let A (n : ℕ) : Matrix J (Fin n) ℝ := fun j i ↦ (Real.sqrt n)⁻¹*(residualMatrix (G n) *ᵥ w n j) i
  have hA : Tendsto (fun n ↦ A n*(A n)ᴴ) atTop (𝓝 K) := by
    apply tendsto_pi_nhds.mpr; intro i; apply tendsto_pi_nhds.mpr; intro j
    change Tendsto (fun n ↦ (A n*(A n)ᴴ) i j) atTop (𝓝 (K i j))
    apply (ker i j).congr; intro n
    exact (OracleContrasts.gram (G n) (w n i) (w n j)).symm
  have hK : K.PosSemidef := Matrix.posSemidef_is_closed.mem_of_tendsto hA
    (Eventually.of_forall fun n ↦ Matrix.posSemidef_self_mul_conjTranspose (A n))
  refine ⟨hK,?_⟩
  let V (c : J → ℝ) := (∑ j, ∑ k, c j*K j k*c k).toNNReal
  have en c : Tendsto (fun n ↦ ∑ i, (coeff (G n) (w n) c i)^2) atTop (𝓝 (V c:ℝ)) := by
    have h := energies G w K ker c
    have h0 := le_of_tendsto_of_tendsto' tendsto_const_nhds h (fun n ↦ sum_nonneg (fun _ _ ↦ sq_nonneg _))
    simpa [V,Real.toNNReal_of_nonneg h0] using h
  have hy (c : J → ℝ) : HasLaw (fun x : J → ℝ ↦ ∑ j, c j*x j) (gaussianReal 0 (V c)) (centeredLaw K) := by
    simpa [V, EuclideanSpace.inner_eq_star_dotProduct,dotProduct] using
      (NonGaussianOracle.centered_law_inner K hK (toLp 2 c))
  rcases mom with ⟨μ,hμ,hl,h0,h2⟩ | ⟨M,h⟩
  · exact fresh P _ G w e (fun n i ↦ (hm n i).aemeasurable) ind μ hl h0 h2 V id measurable_id hy en
      (diffuse_columns G w small)
  · exact heterogeneous P _ G w e (fun n i ↦ (hm n i).aemeasurable) ind _ (fun _ _ ↦ rfl)
      (fun n i ↦ (h n i).1) (fun n i ↦ (h n i).2.1) (fun n i ↦ (h n i).2.2.1) M
      (fun n i ↦ (h n i).2.2.2.1) (fun n i ↦ (h n i).2.2.2.2.1) (fun n i ↦ (h n i).2.2.2.2.2)
      V id measurable_id hy en (diffuse_columns G w small)

noncomputable def curve {T : Type*} {n : ℕ} (r : Fin n → ℝ) (w : T → Fin n → ℝ)
    (hw : ∀ t i, |w t i| ≤ 1) : BoundedPath T :=
  ⟨fun t ↦ score r (w t), memℓp_infty ⟨∑ i, |r i|, by
    rintro _ ⟨t,rfl⟩
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum; intro i _
    rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right (hw t i) (abs_nonneg (r i))⟩⟩

/-- The limiting Gaussian path is constructed, including for singular kernels.
The index can incorporate a finite list of columns as well as thresholds. -/
theorem construct {T : Type*} [MetricSpace T] [CompactSpace T] [SecondCountableTopology T]
    [MeasurableSpace (BoundedPath T)] [BorelSpace (BoundedPath T)]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)] (e : (n:ℕ) → Ω → Fin n → ℝ)
    (hm : ∀ n i, Measurable (fun ω ↦ e n ω i)) (ind : ∀ n, iIndepFun (fun i ω ↦ e n ω i) (P n))
    (mom : MomentCondition P e) (G : (n:ℕ) → Matrix (Fin n) (κ n) ℝ)
    (w : (n:ℕ) → T → Fin n → ℝ) (hw : ∀ n t i, |w n t i| ≤ 1)
    (K : T → T → ℝ) (ker : ∀ s t, Tendsto (fun (n:ℕ) ↦ (n:ℝ)⁻¹*
      (w n s ⬝ᵥ (residualMatrix (G n) *ᵥ w n t))) atTop (𝓝 (K s t)))
    (small : ∀ t (δ:ℝ), 0<δ → ∀ᶠ (n:ℕ) in atTop, ∀ i, |(Real.sqrt n)⁻¹*(residualMatrix (G n) *ᵥ w n t) i| ≤ δ)
    (osc : ∀ ε η : ℝ, 0<ε → 0<η → ∃ δ>0, ∀ᶠ n in atTop, P n {ω | ∃ s t, dist s t ≤ δ ∧
      ε < |score (marks (G n) (e n ω)) (w n s)-score (marks (G n) (e n ω)) (w n t)|} < ENNReal.ofReal η)
    (q : ℕ → T) (hq : DenseRange q) :
    ∃ (Q : Measure (ℕ → ℝ)) (Y : (ℕ → ℝ) → C(T,ℝ)), IsProbabilityMeasure Q ∧ Measurable Y ∧
      IsProjectiveLimit (α := fun _ : ℕ ↦ ℝ) Q (finiteFamily (fun i j ↦ K (q i) (q j))) ∧
      (∀ᵐ ω ∂Q, ∀ i, Y ω (q i)=ω i) ∧
      ∀ f : BoundedContinuousFunction (BoundedPath T) ℝ, Tendsto
        (fun n ↦ OuterWeakConvergence.boundedUpperMean (P n)
          (fun ω ↦ curve (marks (G n) (e n ω)) (w n) (hw n)) f)
        atTop (𝓝 (∫ ω, f (indexedPath id (Y ω)) ∂Q)) := by
  classical
  let H := fun i j ↦ K (q i) (q j)
  have fi (I : Finset ℕ) := finite P e hm ind mom G (fun n (j : I) ↦ w n (q j.val))
    (fun (i j : I) ↦ H i j) (fun i j ↦ ker (q i.val) (q j.val)) (fun i ↦ small (q i.val))
  have meas n t : Measurable (fun ω ↦ score (marks (G n) (e n ω)) (w n t)) := by
    simp_rw [ProjectedScore.swap]; unfold score
    exact (Finset.measurable_sum _ (fun i _ ↦ (hm n i).const_mul _)).const_mul _
  obtain ⟨Q,Y,hQ,hy,hproj,heq,_,_,lim⟩ := ConstructedFunctionalLimits.exists_tight_functional_limit
    P id q hq (fun n ω ↦ curve (marks (G n) (e n ω)) (w n) (hw n)) meas (finiteFamily H)
    (finite_family_projective H (fun I ↦ (fi I).1)) (fun I ↦ (fi I).2) osc
  exact ⟨Q,Y,hQ,hy,hproj,heq,lim⟩
end P0.OraclePath
