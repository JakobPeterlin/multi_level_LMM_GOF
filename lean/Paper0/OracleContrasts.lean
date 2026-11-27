import Paper0.IndependentArray
import Paper0.ProjectedScore
import ResidualProcesses.JointVectorCLT

/-! Joint oracle limits on each finite set of thresholds and scales. Independent
heterogeneous primitive errors and fresh iid multipliers have different moment
requirements. The fitted design enters through the actual residual projection. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix WithLp
open scoped NNReal
namespace P0.OracleContrasts
open ResidualProcesses GeneralProjection ScoreEnvelope ProjectedScore
variable {J Ω Ω' : Type*} [Fintype J] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {K : ℕ → Type*} [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]

noncomputable def coeff {n : ℕ} (G : Matrix (Fin n) (K n) ℝ) (w : J → Fin n → ℝ) (c : J → ℝ) (i : Fin n) :=
  ∑ j, c j*((Real.sqrt n)⁻¹*(residualMatrix G *ᵥ w j) i)

theorem contrast {n : ℕ} (G : Matrix (Fin n) (K n) ℝ) (w : J → Fin n → ℝ) (e : Fin n → ℝ) (c : J → ℝ) :
    (∑ j, c j*score (marks G e) (w j)) = ∑ i, coeff G w c i*e i := by
  simp_rw [ProjectedScore.swap]; simp only [score,coeff,mul_sum,sum_mul]
  rw [sum_comm]; apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring

/-- The coefficient covariance is the oracle kernel n⁻¹ wⱼᵀRwₖ. -/
theorem gram {n : ℕ} (G : Matrix (Fin n) (K n) ℝ) (u v : Fin n → ℝ) :
    (∑ i, ((Real.sqrt n)⁻¹*(residualMatrix G *ᵥ u) i)*((Real.sqrt n)⁻¹*(residualMatrix G *ᵥ v) i)) =
      (n:ℝ)⁻¹*(u ⬝ᵥ (residualMatrix G *ᵥ v)) := by
  let R := residualMatrix G
  have h : (R *ᵥ u) ⬝ᵥ (R *ᵥ v) = u ⬝ᵥ (R *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hsym : R.transpose=R := residual_matrix_symmetric _
    rw [hsym,Matrix.mulVec_mulVec,residual_matrix_idempotent]
    exact (by rw [Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,hsym])
  have sc : ((Real.sqrt n)⁻¹)^2=(n:ℝ)⁻¹ := by rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [← h,← sc]; unfold dotProduct; rw [mul_sum]
  apply sum_congr rfl; intro i _; ring

theorem energies (G : (n:ℕ) → Matrix (Fin n) (K n) ℝ) (w : (n:ℕ) → J → Fin n → ℝ)
    (K₀ : J → J → ℝ) (kernel : ∀ j k, Tendsto (fun (n:ℕ) ↦ (n:ℝ)⁻¹*(w n j ⬝ᵥ (residualMatrix (G n) *ᵥ w n k)))
       atTop (𝓝 (K₀ j k))) (c : J → ℝ) :
    Tendsto (fun n ↦ ∑ i, (coeff (G n) (w n) c i)^2) atTop (𝓝 (∑ j, ∑ k, c j*K₀ j k*c k)) := by
  have eq (n : ℕ) : (∑ i, (coeff (G n) (w n) c i)^2) =
      ∑ j, ∑ k, c j*((n:ℝ)⁻¹*(w n j ⬝ᵥ (residualMatrix (G n) *ᵥ w n k)))*c k := by
    simp only [coeff,sq,Finset.sum_mul_sum]
    rw [sum_comm]; apply sum_congr rfl; intro j _
    rw [sum_comm]; apply sum_congr rfl; intro k _
    rw [← gram,mul_sum,sum_mul]; apply sum_congr rfl; intro i _; ring
  simp_rw [eq]; exact tendsto_finsetSum _ (fun j _ ↦ tendsto_finsetSum _ (fun k _ ↦
    ((kernel j k).const_mul (c j)).mul_const (c k)))

theorem diffuse_columns (G : (n:ℕ) → Matrix (Fin n) (K n) ℝ) (w : (n:ℕ) → J → Fin n → ℝ)
    (diffuse : ∀ j (δ:ℝ), 0 < δ → ∀ᶠ (n:ℕ) in atTop, ∀ i, |(Real.sqrt n)⁻¹*(residualMatrix (G n) *ᵥ w n j) i| ≤ δ)
    (c : J → ℝ) (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, ∀ i, |coeff (G n) (w n) c i| ≤ δ := by
  let S := ∑ j, |c j|
  have hs : 0 ≤ S := sum_nonneg (fun _ _ ↦ abs_nonneg _)
  have hp : 0 < S+1 := by linarith
  have allj := Filter.eventually_all.mpr (fun j ↦ diffuse j (δ/(S+1)) (div_pos hδ hp))
  filter_upwards [allj] with n hn i
  apply (abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ j, |c j| * (δ/(S+1)) := sum_le_sum (fun j _ ↦ by rw [abs_mul]; gcongr; exact hn j i)
       _ = S*(δ/(S+1)) := (sum_mul _ _ _).symm
       _ ≤ δ := by rw [← mul_div_assoc,div_le_iff₀ hp]; nlinarith

theorem third_of_fourth (μ : Measure ℝ) [IsProbabilityMeasure μ] (fourth : Integrable (fun x : ℝ ↦ x^4) μ)
    (M : ℝ) (bound : (∫ x, x^4 ∂μ) ≤ M) :
    Integrable (fun x : ℝ ↦ |x|^3) μ ∧ (∫ x, |x|^3 ∂μ) ≤ 1+M := by
  have dom (x : ℝ) : |x|^3 ≤ 1+x^4 := by
    by_cases hx : |x| ≤ 1
    · have h := pow_le_pow_left₀ (abs_nonneg x) hx 3
      nlinarith [sq_nonneg (x^2)]
    · have h := mul_le_mul_of_nonneg_right (le_of_not_ge hx) (pow_nonneg (abs_nonneg x) 3)
      rw [one_mul,← pow_succ'] at h
      simpa only [Even.pow_abs (by decide : Even 4)] using (h.trans (by linarith : |x|^4 ≤ 1+|x|^4))
  have hi := (integrable_const (1:ℝ)).add fourth
  constructor
  · exact hi.mono' (by fun_prop) (ae_of_all _ (fun x ↦ by simpa [Real.norm_eq_abs] using dom x))
  · calc _ ≤ ∫ x, 1+x^4 ∂μ := integral_mono_of_nonneg
           (ae_of_all _ (fun x ↦ pow_nonneg (abs_nonneg x) 3)) hi (ae_of_all _ dom)
         _ ≤ _ := by rw [integral_add (integrable_const _) fourth,integral_const]; simpa using bound

theorem joint (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (G : (n:ℕ) → Matrix (Fin n) (K n) ℝ) (w : (n:ℕ) → J → Fin n → ℝ) (e : (n:ℕ) → Ω → Fin n → ℝ)
    (hm : ∀ n i, AEMeasurable (fun ω ↦ e n ω i) (P n)) (Y : Ω' → J → ℝ) (hY : Measurable Y)
    (scalar : ∀ c : J → ℝ, TendstoInDistribution
      (fun n ω ↦ ∑ i, coeff (G n) (w n) c i*e n ω i) atTop
      (fun ω ↦ ∑ j, c j*Y ω j) P Q) :
    TendstoInDistribution (fun n ω j ↦ score (marks (G n) (e n ω)) (w n j)) atTop Y P Q := by
  let X := fun n ω j ↦ score (marks (G n) (e n ω)) (w n j)
  have hx n j : AEMeasurable (fun ω ↦ X n ω j) (P n) := by
    simp only [X]; simp_rw [ProjectedScore.swap]; unfold score
    exact (Finset.aemeasurable_fun_sum univ (fun i _ ↦ (hm n i).const_mul _)).const_mul _
  have hv : TendstoInDistribution (fun n ω ↦ (toLp 2 (X n ω) : EuclideanSpace ℝ J)) atTop
      (fun ω ↦ (toLp 2 (Y ω) : EuclideanSpace ℝ J)) P Q := by
    have mx n : AEMeasurable (fun ω ↦ (toLp 2 (X n ω) : EuclideanSpace ℝ J)) (P n) :=
      (WithLp.measurable_toLp 2 _).comp_aemeasurable (AEMeasurable.of_eval (hx n))
    have my : AEMeasurable (fun ω ↦ (toLp 2 (Y ω) : EuclideanSpace ℝ J)) Q :=
      ((WithLp.measurable_toLp 2 _).comp hY).aemeasurable
    apply TendstoInDistribution.of_tendsto_charFun mx my; intro a
    have h := (scalar (fun j ↦ a j)).tendsto_charFun 1
    simp_rw [← contrast] at h
    rw [charFun_map_eq_charFun_map_inner_one my]
    have right (ω : Ω') : inner ℝ (toLp 2 (Y ω) : EuclideanSpace ℝ J) a = ∑ j, a j*Y ω j := by
      simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]
    simp_rw [right]; apply h.congr; intro n
    rw [charFun_map_eq_charFun_map_inner_one (mx n)]
    congr 2
  exact hv.continuous_comp (PiLp.continuous_ofLp 2 (fun _ : J ↦ ℝ))

theorem heterogeneous (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (G : (n:ℕ) → Matrix (Fin n) (K n) ℝ) (w : (n:ℕ) → J → Fin n → ℝ) (e : (n:ℕ) → Ω → Fin n → ℝ)
    (hm : ∀ n i, AEMeasurable (fun ω ↦ e n ω i) (P n)) (ind : ∀ n, iIndepFun (fun i ω ↦ e n ω i) (P n))
    (μ : (n:ℕ) → Fin n → Measure ℝ) (laws : ∀ n i, (P n).map (fun ω ↦ e n ω i)=μ n i)
    (h1 : ∀ n i, Integrable (fun x : ℝ ↦ x) (μ n i)) (h2 : ∀ n i, Integrable (fun x : ℝ ↦ x^2) (μ n i))
    (h3 : ∀ n i, Integrable (fun x : ℝ ↦ |x|^3) (μ n i)) (M : ℝ)
    (h0 : ∀ n i, (∫ x, x ∂(μ n i))=0) (hv : ∀ n i, (∫ x, x^2 ∂(μ n i))=1)
    (hM : ∀ n i, (∫ x, |x|^3 ∂(μ n i))≤M)
    (V : (J → ℝ) → ℝ≥0) (Y : Ω' → J → ℝ) (hY : Measurable Y)
    (lawY : ∀ c, HasLaw (fun ω ↦ ∑ j, c j*Y ω j) (gaussianReal 0 (V c)) Q)
    (energy : ∀ c, Tendsto (fun n ↦ ∑ i, (coeff (G n) (w n) c i)^2) atTop (𝓝 (V c:ℝ)))
    (diffuse : ∀ c (δ:ℝ), 0 < δ → ∀ᶠ n in atTop, ∀ i, |coeff (G n) (w n) c i| ≤ δ) :
    TendstoInDistribution (fun n ω j ↦ score (marks (G n) (e n ω)) (w n j)) atTop Y P Q := by
  apply joint P Q G w e hm Y hY; intro c
  exact PN.Lyapunov.weighted_clt_lyapunov P e _ hm ind (σ2:=1) (M:=M) (by norm_num)
    (by simpa only [laws] using h1) (by simpa only [laws] using h2) (by simpa only [laws] using h3)
    (by simpa only [laws] using h0) (by simpa only [laws] using hv) (by simpa only [laws] using hM)
    (V c) (energy c) (diffuse c) (V c) (by simp) (lawY c)

theorem fresh (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (G : (n:ℕ) → Matrix (Fin n) (K n) ℝ) (w : (n:ℕ) → J → Fin n → ℝ) (e : (n:ℕ) → Ω → Fin n → ℝ)
    (hm : ∀ n i, AEMeasurable (fun ω ↦ e n ω i) (P n)) (ind : ∀ n, iIndepFun (fun i ω ↦ e n ω i) (P n))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (laws : ∀ n i, (P n).map (fun ω ↦ e n ω i)=μ)
    (h0 : (∫ x, x ∂μ)=0) (h2 : (∫ x, x^2 ∂μ)=1)
    (V : (J → ℝ) → ℝ≥0) (Y : Ω' → J → ℝ) (hY : Measurable Y)
    (lawY : ∀ c, HasLaw (fun ω ↦ ∑ j, c j*Y ω j) (gaussianReal 0 (V c)) Q)
    (energy : ∀ c, Tendsto (fun n ↦ ∑ i, (coeff (G n) (w n) c i)^2) atTop (𝓝 (V c:ℝ)))
    (diffuse : ∀ c (δ:ℝ), 0 < δ → ∀ᶠ n in atTop, ∀ i, |coeff (G n) (w n) c i| ≤ δ) :
    TendstoInDistribution (fun n ω j ↦ score (marks (G n) (e n ω)) (w n j)) atTop Y P Q := by
  apply joint P Q G w e hm Y hY; intro c
  exact NonGaussianCLT.tendstoInDistribution_weighted_sum_gaussianReal P e μ _
    (V c) hm ind laws h0 h2 (energy c) (diffuse c) (lawY c)
end P0.OracleContrasts
