import ResidualProcesses.NonGaussianCLTFiniteLaws
import ResidualProcesses.FiniteGaussianLaws

/-! # Finite-dimensional limits of non-Gaussian linear processes

* `tendstoInDistribution_inner_finite_laws`, `tendstoInDistribution_euclidean_finite_laws`:
  multivariate (Cramér–Wold, via characteristic functions) weighted CLTs for independent
  errors whose laws are drawn from a finite family of centred unit-variance laws; the
  probability measures may change with `n`.
* `centered_law_inner`: scalar projections of `FiniteGaussianLaws.centeredLaw K` are
  `N(0, tᵀ K t)`.
* `posSemidef_of_tendsto_gram`: limits of Gram matrices are positive semidefinite.
* `linear_finite_limit`: for marks `Γ_n η_n` and arbitrary weights `w_n(s, i)`, the vector
  `(∑_i w_n(s,i) (Γ_n η_n)_i)_{s ∈ S}` converges to `N(0, K_S)` (law
  `FiniteGaussianLaws.finiteFamily K S`) when the coefficient Gram matrices converge to `K`
  and the coefficients `a_n(s, j) = ∑_i w_n(s,i) Γ_n(i,j)` are uniformly negligible.
* `negligible_of_column_l1`, `scaled_negligible_of_column_l1`, `negligible_of_scaled`: the
  clean sufficient condition `max_j ∑_i |Γ_n(i,j)| = o(√N_n)` for weights bounded by
  `N^{-1/2}` (indicator and smooth weights), and the general threshold form
  `max_j |∑_i g_n(s,i) Γ_n(i,j)| = o(√N_n)` for weights `N^{-1/2} g_n(s,i)`. Some such
  negligibility is necessary for a Gaussian limit with non-Gaussian errors (it fails, e.g.,
  for a random-effect level with finitely many groups). -/

open MeasureTheory ProbabilityTheory Complex Filter Finset Matrix
open scoped Real Topology BigOperators

namespace ResidualProcesses
namespace NonGaussianOracle

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}

/-- **Multivariate weighted CLT with finitely many error laws** (Cramér–Wold form): vector
weights `A n i`, `∑_i ⟪A n i, t⟫² → q t`, `max_i |⟪A n i, t⟫| → 0`, and a limit with
projections `N(0, q t)`. -/
theorem tendstoInDistribution_inner_finite_laws
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (e : (n : ℕ) → Ω → ι n → ℝ)
    {L : Type*} [Finite L] (μ : L → Measure ℝ) [∀ g, IsProbabilityMeasure (μ g)]
    (lab : (n : ℕ) → ι n → L) (A : (n : ℕ) → ι n → E) (q : E → ℝ)
    (hmeas : ∀ n i, AEMeasurable (fun ω ↦ e n ω i) (P n))
    (hind : ∀ n, iIndepFun (fun i ω ↦ e n ω i) (P n))
    (hlaw : ∀ n i, (P n).map (fun ω ↦ e n ω i) = μ (lab n i))
    (h0 : ∀ g, ∫ x, x ∂(μ g) = 0) (h1 : ∀ g, ∫ x, x ^ 2 ∂(μ g) = 1)
    (hcov : ∀ t : E, Tendsto (fun n ↦ ∑ i, (inner ℝ (A n i) t) ^ 2) atTop (𝓝 (q t)))
    (hmax : ∀ t : E, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, |inner ℝ (A n i) t| ≤ ε)
    {Y : Ω' → E} (hYm : AEMeasurable Y P')
    (hY : ∀ t : E, HasLaw (fun ω ↦ inner ℝ (Y ω) t) (gaussianReal 0 (q t).toNNReal) P') :
    TendstoInDistribution (fun n ω ↦ ∑ i, e n ω i • A n i) atTop Y P P' := by
  have hX : ∀ n, AEMeasurable (fun ω ↦ ∑ i, e n ω i • A n i) (P n) := fun n ↦
    Finset.aemeasurable_fun_sum _ (fun i _ ↦ (hmeas n i).smul_const _)
  refine TendstoInDistribution.of_tendsto_charFun hX hYm (fun t ↦ ?_)
  have hq : 0 ≤ q t :=
    ge_of_tendsto' (hcov t) (fun n ↦ Finset.sum_nonneg (fun i _ ↦ sq_nonneg _))
  have hcore := NonGaussianCLT.tendstoInDistribution_weighted_sum_finite_laws P e μ lab
    (fun n i ↦ inner ℝ (A n i) t) (q t).toNNReal hmeas hind hlaw h0 h1
    (by rw [Real.coe_toNNReal _ hq]; exact hcov t) (hmax t) (hY t)
  have hc := hcore.tendsto_charFun 1
  rw [charFun_map_eq_charFun_map_inner_one hYm]
  refine hc.congr (fun n ↦ ?_)
  rw [charFun_map_eq_charFun_map_inner_one (hX n)]
  congr 2
  funext ω
  rw [sum_inner]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [real_inner_smul_left, mul_comm]

/-- **Multivariate weighted CLT with finitely many error laws, in coordinates.** -/
theorem tendstoInDistribution_euclidean_finite_laws
    {K : Type*} [Fintype K]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] (e : (n : ℕ) → Ω → ι n → ℝ)
    {L : Type*} [Finite L] (μ : L → Measure ℝ) [∀ g, IsProbabilityMeasure (μ g)]
    (lab : (n : ℕ) → ι n → L)
    (a : (n : ℕ) → K → ι n → ℝ) (C : K → K → ℝ)
    (hmeas : ∀ n i, AEMeasurable (fun ω ↦ e n ω i) (P n))
    (hind : ∀ n, iIndepFun (fun i ω ↦ e n ω i) (P n))
    (hlaw : ∀ n i, (P n).map (fun ω ↦ e n ω i) = μ (lab n i))
    (h0 : ∀ g, ∫ x, x ∂(μ g) = 0) (h1 : ∀ g, ∫ x, x ^ 2 ∂(μ g) = 1)
    (hcov : ∀ k l, Tendsto (fun n ↦ ∑ i, a n k i * a n l i) atTop (𝓝 (C k l)))
    (hmax : ∀ k, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, |a n k i| ≤ ε)
    {Y : Ω' → EuclideanSpace ℝ K} (hYm : AEMeasurable Y P')
    (hY : ∀ t : EuclideanSpace ℝ K, HasLaw (fun ω ↦ inner ℝ (Y ω) t)
      (gaussianReal 0 (∑ k, ∑ l, t k * C k l * t l).toNNReal) P') :
    TendstoInDistribution
      (fun n ω ↦ (WithLp.toLp 2 (fun k ↦ ∑ i, a n k i * e n ω i) : EuclideanSpace ℝ K))
      atTop Y P P' := by
  set A : (n : ℕ) → ι n → EuclideanSpace ℝ K := fun n i ↦ WithLp.toLp 2 (fun k ↦ a n k i)
    with hA
  have hinner : ∀ n i (t : EuclideanSpace ℝ K), inner ℝ (A n i) t = ∑ k, a n k i * t k := by
    intro n i t
    simp [hA, PiLp.inner_apply, mul_comm]
  have hvec : (fun n ω ↦ (WithLp.toLp 2 (fun k ↦ ∑ i, a n k i * e n ω i) :
      EuclideanSpace ℝ K)) = fun n ω ↦ ∑ i, e n ω i • A n i := by
    funext n ω
    ext k
    simp [hA, mul_comm]
  rw [hvec]
  refine tendstoInDistribution_inner_finite_laws P e μ lab A
    (fun t ↦ ∑ k, ∑ l, t k * C k l * t l) hmeas hind hlaw h0 h1 (fun t ↦ ?_)
    (fun t ε hε ↦ ?_) hYm hY
  · have hexp : ∀ n, ∑ i, (inner ℝ (A n i) t) ^ 2
        = ∑ k, ∑ l, t k * (∑ i, a n k i * a n l i) * t l := by
      intro n
      simp_rw [hinner, sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ ↦ ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun l _ ↦ ?_)
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      ring
    simp_rw [hexp]
    exact tendsto_finsetSum _ (fun k _ ↦ tendsto_finsetSum _
      (fun l _ ↦ ((hcov k l).const_mul (t k)).mul_const (t l)))
  · set T : ℝ := ∑ k, |t k| with hT
    have hT0 : 0 ≤ T := Finset.sum_nonneg (fun k _ ↦ abs_nonneg _)
    have hall : ∀ᶠ n in atTop, ∀ k, ∀ i, |a n k i| ≤ ε / (T + 1) :=
      Filter.eventually_all.2 (fun k ↦ hmax k (ε / (T + 1)) (by positivity))
    filter_upwards [hall] with n hn i
    rw [hinner]
    calc |∑ k, a n k i * t k| ≤ ∑ k, |a n k i * t k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k, |a n k i| * |t k| := by simp_rw [abs_mul]
      _ ≤ ∑ k, ε / (T + 1) * |t k| := by
          gcongr with k
          exact hn k i
      _ = ε / (T + 1) * T := by rw [hT, Finset.mul_sum]
      _ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith

/-- Scalar projections of the centred Gaussian law with covariance `K` are `N(0, tᵀ K t)`. -/
theorem centered_law_inner {S : Type*} [Fintype S] [DecidableEq S]
    (Kmat : Matrix S S ℝ) (hK : Kmat.PosSemidef) (t : EuclideanSpace ℝ S) :
    HasLaw (fun z : S → ℝ ↦ inner ℝ (WithLp.toLp 2 z : EuclideanSpace ℝ S) t)
      (gaussianReal 0 (∑ k, ∑ l, t k * Kmat k l * t l).toNNReal)
      (FiniteGaussianLaws.centeredLaw Kmat) := by
  have hfun : (fun z : S → ℝ ↦ inner ℝ (WithLp.toLp 2 z : EuclideanSpace ℝ S) t) =
      fun z ↦ ∑ k, t k * z k := by
    funext z
    simp [PiLp.inner_apply, mul_comm]
  rw [hfun]
  have hG : HasGaussianLaw (fun z : S → ℝ ↦ z) (FiniteGaussianLaws.centeredLaw Kmat) :=
    ⟨measurable_id.aemeasurable, by rw [Measure.map_id']; infer_instance⟩
  have hGt : HasGaussianLaw (fun z : S → ℝ ↦ ∑ k, t k * z k)
      (FiniteGaussianLaws.centeredLaw Kmat) :=
    GaussianMatrixTransforms.scalar_projection_gaussian (fun z ↦ z) hG t
  have hLp (k : S) : MemLp (fun z : S → ℝ ↦ z k) 2 (FiniteGaussianLaws.centeredLaw Kmat) := by
    classical
    simpa using (GaussianMatrixTransforms.scalar_projection_gaussian (fun z ↦ z) hG
      (fun j ↦ if j = k then 1 else 0)).memLp_two
  have hmean : ∫ z, ∑ k, t k * z k ∂(FiniteGaussianLaws.centeredLaw Kmat) = 0 := by
    rw [integral_finsetSum _ (fun k _ ↦ ((hLp k).integrable (by norm_num)).const_mul (t k))]
    simp only [integral_const_mul, FiniteGaussianLaws.centered_mean Kmat, mul_zero,
      sum_const_zero]
  have hvar : Var[fun z : S → ℝ ↦ ∑ k, t k * z k; FiniteGaussianLaws.centeredLaw Kmat] =
      ∑ k, ∑ l, t k * Kmat k l * t l := by
    rw [variance_fun_sum (fun k ↦ (hLp k).const_mul (t k))]
    simp only [covariance_const_mul_left, covariance_const_mul_right,
      FiniteGaussianLaws.centered_covariance Kmat hK]
    refine sum_congr rfl (fun k _ ↦ sum_congr rfl (fun l _ ↦ ?_))
    ring
  exact ⟨hGt.aemeasurable, by rw [hGt.map_eq_gaussianReal, hmean, hvar]⟩

/-- Entrywise limits of Gram matrices are positive semidefinite. -/
theorem posSemidef_of_tendsto_gram {S : Type*} [Fintype S] {M : ℕ → Type*}
    [∀ n, Fintype (M n)] (a : (n : ℕ) → S → M n → ℝ) (Kmat : Matrix S S ℝ)
    (hcov : ∀ s v, Tendsto (fun n ↦ ∑ j, a n s j * a n v j) atTop (𝓝 (Kmat s v))) :
    Kmat.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x ↦ ?_)
  · ext s v
    simp only [conjTranspose_apply, star_trivial]
    refine tendsto_nhds_unique (hcov v s) ?_
    simpa only [mul_comm] using hcov s v
  · simp only [star_trivial, dotProduct, mulVec]
    have hlim : Tendsto (fun n ↦ ∑ s, x s * ∑ v, (∑ j, a n s j * a n v j) * x v) atTop
        (𝓝 (∑ s, x s * ∑ v, Kmat s v * x v)) :=
      tendsto_finsetSum _ (fun s _ ↦ (tendsto_finsetSum _
        (fun v _ ↦ (hcov s v).mul_const (x v))).const_mul (x s))
    refine ge_of_tendsto' hlim (fun n ↦ ?_)
    have h1 : ∀ s, x s * ∑ v, (∑ j, a n s j * a n v j) * x v =
        ∑ j, ∑ v, x s * a n s j * (x v * a n v j) := by
      intro s
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact sum_congr rfl (fun j _ ↦ sum_congr rfl (fun v _ ↦ by ring))
    have heq : ∑ s, x s * ∑ v, (∑ j, a n s j * a n v j) * x v =
        ∑ j, (∑ s, x s * a n s j) ^ 2 := by
      simp only [h1, sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
    rw [heq]
    exact sum_nonneg (fun j _ ↦ sq_nonneg _)

/-- **Finite-dimensional convergence** (target 4) for non-Gaussian linear processes
`X_n(s) = ∑_i w_n(s,i) (Γ_n η_n)_i`. Hypotheses: independent errors with laws from a finite
centred unit-variance family; the coefficient Gram matrices `∑_j a_n(s,j) a_n(v,j)` of
`a_n(s,j) = ∑_i w_n(s,i) Γ_n(i,j)` converge to `K(s,v)` (O2); uniform negligibility of the
coefficients. The limit law is `FiniteGaussianLaws.finiteFamily K S = N(0, K_S)`; positive
semidefiniteness of `K_S` is derived, not assumed. -/
theorem linear_finite_limit {I : Type*} (N : ℕ → ℕ) (ι : ℕ → Type*) [∀ n, Fintype (ι n)]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    {L : Type*} [Finite L] (ν : L → Measure ℝ) [∀ g, IsProbabilityMeasure (ν g)]
    (h0 : ∀ g, ∫ x, x ∂(ν g) = 0) (h1 : ∀ g, ∫ x, x ^ 2 ∂(ν g) = 1)
    (η : (n : ℕ) → Ω → ι n → ℝ) (lab : (n : ℕ) → ι n → L)
    (hmeas : ∀ n j, Measurable (fun ω ↦ η n ω j))
    (hind : ∀ n, iIndepFun (fun j ω ↦ η n ω j) (P n))
    (hlaw : ∀ n j, (P n).map (fun ω ↦ η n ω j) = ν (lab n j))
    (w : (n : ℕ) → I → Fin (N n) → ℝ) (Γ : (n : ℕ) → Matrix (Fin (N n)) (ι n) ℝ)
    (K : I → I → ℝ)
    (hcov : ∀ s v, Tendsto (fun n ↦ ∑ j, (∑ i, w n s i * Γ n i j) * (∑ i, w n v i * Γ n i j))
      atTop (𝓝 (K s v)))
    (hneg : ∀ s, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j, |∑ i, w n s i * Γ n i j| ≤ ε)
    (S : Finset I) :
    TendstoInDistribution (fun n ω (s : S) ↦ ∑ i, w n s.val i * (Γ n *ᵥ η n ω) i) atTop id P
      (FiniteGaussianLaws.finiteFamily K S) := by
  classical
  let a : (n : ℕ) → S → ι n → ℝ := fun n s j ↦ ∑ i, w n s.val i * Γ n i j
  let Kmat : Matrix S S ℝ := fun s v ↦ K s.val v.val
  have hKpsd : Kmat.PosSemidef :=
    posSemidef_of_tendsto_gram a Kmat (fun s v ↦ hcov s.val v.val)
  have hfam : FiniteGaussianLaws.finiteFamily K S = FiniteGaussianLaws.centeredLaw Kmat := rfl
  have hY : ∀ t : EuclideanSpace ℝ S, HasLaw
      (fun z : S → ℝ ↦ inner ℝ (WithLp.toLp 2 z : EuclideanSpace ℝ S) t)
      (gaussianReal 0 (∑ k, ∑ l, t k * Kmat k l * t l).toNNReal)
      (FiniteGaussianLaws.finiteFamily K S) := by
    intro t
    rw [hfam]
    exact centered_law_inner Kmat hKpsd t
  have hE := tendstoInDistribution_euclidean_finite_laws (K := S) P (P' :=
      FiniteGaussianLaws.finiteFamily K S) (fun n ω j ↦ η n ω j) ν lab a Kmat
    (fun n j ↦ (hmeas n j).aemeasurable) hind hlaw h0 h1
    (fun s v ↦ hcov s.val v.val) (fun s ε hε ↦ hneg s.val ε hε)
    (Y := fun z ↦ (WithLp.toLp 2 z : EuclideanSpace ℝ S))
    (WithLp.measurable_toLp 2 _).aemeasurable hY
  have hc := hE.continuous_comp (PiLp.continuous_ofLp 2 (fun _ : S ↦ ℝ))
  have hfun : (fun n ↦ WithLp.ofLp ∘ (fun ω ↦ (WithLp.toLp 2 (fun k ↦ ∑ j, a n k j * η n ω j) :
      EuclideanSpace ℝ S))) = fun n ω (s : S) ↦ ∑ i, w n s.val i * (Γ n *ᵥ η n ω) i := by
    funext n ω s
    simp only [Function.comp_apply, a, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl (fun i _ ↦ sum_congr rfl (fun j _ ↦ ?_))
    ring
  rw [hfun] at hc
  exact hc

/-- The ℓ¹ column condition `max_j ∑_i |Γ_n(i,j)| = o(√N_n)` gives uniform negligibility for
weights bounded by `N^{-1/2}` (as for indicator and smooth weights). -/
theorem negligible_of_column_l1 {I : Type*} (N : ℕ → ℕ) (ι : ℕ → Type*) [∀ n, Fintype (ι n)]
    (w : (n : ℕ) → I → Fin (N n) → ℝ) (Γ : (n : ℕ) → Matrix (Fin (N n)) (ι n) ℝ)
    (hw : ∀ n s i, |w n s i| ≤ (Real.sqrt (N n))⁻¹)
    (hcol : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j, ∑ i, |Γ n i j| ≤ ε * Real.sqrt (N n)) :
    ∀ s, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j, |∑ i, w n s i * Γ n i j| ≤ ε := by
  intro s ε hε
  filter_upwards [hcol ε hε] with n hn j
  calc |∑ i, w n s i * Γ n i j| ≤ ∑ i, |w n s i| * |Γ n i j| := by
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun i ↦ w n s i * Γ n i j) univ
    _ ≤ ∑ i, (Real.sqrt (N n))⁻¹ * |Γ n i j| :=
        sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (hw n s i) (abs_nonneg _))
    _ = (Real.sqrt (N n))⁻¹ * ∑ i, |Γ n i j| := by rw [Finset.mul_sum]
    _ ≤ ε := by
        rcases Nat.eq_zero_or_pos (N n) with hN | hN
        · have : ((N n : ℕ) : ℝ) = 0 := by exact_mod_cast hN
          rw [this, Real.sqrt_zero, _root_.inv_zero, zero_mul]; exact hε.le
        · have hs : 0 < Real.sqrt (N n) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
          rw [inv_mul_le_iff₀ hs, mul_comm]
          exact hn j

/-- Negligibility for weights of the form `N^{-1/2} g_n(s,i)`: it suffices that
`max_j |∑_i g_n(s,i) Γ_n(i,j)| = o(√N_n)` for every `s`. -/
theorem negligible_of_scaled {I : Type*} (N : ℕ → ℕ) (ι : ℕ → Type*) [∀ n, Fintype (ι n)]
    (g : (n : ℕ) → I → Fin (N n) → ℝ) (Γ : (n : ℕ) → Matrix (Fin (N n)) (ι n) ℝ)
    (hg : ∀ s, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j,
      |∑ i, g n s i * Γ n i j| ≤ ε * Real.sqrt (N n)) :
    ∀ s, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j,
      |∑ i, (Real.sqrt (N n))⁻¹ * g n s i * Γ n i j| ≤ ε := by
  intro s ε hε
  filter_upwards [hg s ε hε] with n hn j
  have heq : ∑ i, (Real.sqrt (N n))⁻¹ * g n s i * Γ n i j =
      (Real.sqrt (N n))⁻¹ * ∑ i, g n s i * Γ n i j := by
    rw [Finset.mul_sum]
    exact sum_congr rfl (fun i _ ↦ by ring)
  rw [heq, abs_mul, abs_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos (N n) with hN | hN
  · have : ((N n : ℕ) : ℝ) = 0 := by exact_mod_cast hN
    rw [this, Real.sqrt_zero, _root_.inv_zero, zero_mul]; exact hε.le
  · have hs : 0 < Real.sqrt (N n) := Real.sqrt_pos.mpr (by exact_mod_cast hN)
    rw [inv_mul_le_iff₀ hs, mul_comm]
    exact hn j

/-- The ℓ¹ column condition implies the scaled negligibility for weights bounded by one. -/
theorem scaled_negligible_of_column_l1 {I : Type*} (N : ℕ → ℕ) (ι : ℕ → Type*) [∀ n, Fintype (ι n)]
    (g : (n : ℕ) → I → Fin (N n) → ℝ) (Γ : (n : ℕ) → Matrix (Fin (N n)) (ι n) ℝ)
    (hg1 : ∀ n s i, |g n s i| ≤ 1)
    (hcol : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j, ∑ i, |Γ n i j| ≤ ε * Real.sqrt (N n)) :
    ∀ s, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j,
      |∑ i, g n s i * Γ n i j| ≤ ε * Real.sqrt (N n) := by
  intro s ε hε
  filter_upwards [hcol ε hε] with n hn j
  calc |∑ i, g n s i * Γ n i j| ≤ ∑ i, |g n s i| * |Γ n i j| := by
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs (fun i ↦ g n s i * Γ n i j) univ
    _ ≤ ∑ i, |Γ n i j| :=
        sum_le_sum (fun i _ ↦ mul_le_of_le_one_left (abs_nonneg _) (hg1 n s i))
    _ ≤ ε * Real.sqrt (N n) := hn j

end NonGaussianOracle
end ResidualProcesses
