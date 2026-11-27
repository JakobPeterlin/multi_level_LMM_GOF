import ResidualProcesses.RadialGeneralCalibration
import ResidualProcesses.MixedGaussianLimits
import ResidualProcesses.GaussianMatrixLaws
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Finite-dimensional limits of radial processes

For the abstract radial setting of `RadialGeneralConditioning`
(a deterministic orthogonal projection `R_n` of rank `r_n → ∞`, Gaussian
noise in `ran R_n` independent of `(1-R_n) y_n`), and finitely many weight
vectors (finitely many families and thresholds) that are arbitrary
functions of the summary, convergence in probability of the Gram matrix
`N⁻¹ s_aᵀ R s_b` to a deterministic positive semidefinite `K` implies:

* the conditional law of the secondary Gaussian process vector `N^{-1/2} sᵀ R ξ`
  converges to `N(0, K)` in bounded-Lipschitz distance, in probability;
* if moreover `d_n → 1` in probability, the same holds for the exact
  conditional law of the primary process vector (`processKernel`);
* the primary process vector converges in distribution to `N(0, K)`.

The Gaussian limit is the centred law with covariance `K` (singular `K`
allowed). Bounded-Lipschitz distances use the supremum norm.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator

set_option autoImplicit false

namespace ResidualProcesses
namespace RadialGeneral

open RandomLMMKernels FiniteGaussianLaws GaussianMatrixLaws LikelihoodPrediction

/-! ## Bounded-Lipschitz utilities -/

section BL

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]

/-- The unit bounded-Lipschitz class. -/
abbrev BLClass (E : Type*) [PseudoMetricSpace E] :=
  {f : E → ℝ // LipschitzWith 1 f ∧ ∀ x, |f x| ≤ 1}

theorem blClass_nonempty : Nonempty (BLClass E) :=
  ⟨⟨fun _ ↦ 0,(LipschitzWith.const 0).weaken zero_le_one,fun _ ↦ by simp⟩⟩

theorem bl_integrable (μ : Measure E) [IsFiniteMeasure μ] (f : BLClass E) : Integrable f.1 μ :=
  Integrable.of_bound f.2.1.continuous.measurable.aestronglyMeasurable 1
    (Eventually.of_forall (fun x ↦ by simpa only [Real.norm_eq_abs] using f.2.2 x))

theorem bl_integral_abs_le (μ : Measure E) [IsProbabilityMeasure μ] (f : BLClass E) :
    |∫ x, f.1 x ∂μ| ≤ 1 := by
  calc |∫ x, f.1 x ∂μ| ≤ ∫ x, |f.1 x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _x, (1 : ℝ) ∂μ := integral_mono (bl_integrable μ f).abs (integrable_const 1) (fun x ↦ f.2.2 x)
    _ = 1 := by simp

theorem bl_bddAbove (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    BddAbove (Set.range (fun f : BLClass E ↦ |∫ x, f.1 x ∂μ-∫ x, f.1 x ∂ν|)) := by
  refine ⟨2,?_⟩
  rintro _ ⟨f,rfl⟩
  have h1 := bl_integral_abs_le μ f
  have h2 := bl_integral_abs_le ν f
  calc _ ≤ |∫ x, f.1 x ∂μ|+|∫ x, f.1 x ∂ν| := abs_sub _ _
    _ ≤ 2 := by linarith

theorem le_blDistance (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : BLClass E) : |∫ x, f.1 x ∂μ-∫ x, f.1 x ∂ν| ≤ blDistance μ ν :=
  le_ciSup (bl_bddAbove μ ν) f

theorem blDistance_nonneg (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    0 ≤ blDistance μ ν :=
  (abs_nonneg _).trans (le_blDistance μ ν ⟨fun _ ↦ 0,(LipschitzWith.const 0).weaken zero_le_one,
    fun _ ↦ by simp⟩)

theorem blDistance_triangle (μ ν ρ : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] : blDistance μ ρ ≤ blDistance μ ν+blDistance ν ρ := by
  have := blClass_nonempty (E := E)
  apply ciSup_le
  intro f
  have h1 := le_blDistance μ ν f
  have h2 := le_blDistance ν ρ f
  calc |∫ x, f.1 x ∂μ-∫ x, f.1 x ∂ρ| ≤ |∫ x, f.1 x ∂μ-∫ x, f.1 x ∂ν|+|∫ x, f.1 x ∂ν-∫ x, f.1 x ∂ρ| :=
        abs_sub_le _ _ _
    _ ≤ _ := add_le_add h1 h2

theorem blDistance_map_le {F : Type*} [PseudoMetricSpace F] [MeasurableSpace F]
    [BorelSpace F] (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (φ : E → F) (hφ : LipschitzWith 1 φ) :
    blDistance (μ.map φ) (ν.map φ) ≤ blDistance μ ν := by
  have := blClass_nonempty (E := F)
  apply ciSup_le
  intro f
  have hm : Measurable φ := hφ.continuous.measurable
  have hfm : Measurable f.1 := f.2.1.continuous.measurable
  rw [integral_map hm.aemeasurable hfm.aestronglyMeasurable,
    integral_map hm.aemeasurable hfm.aestronglyMeasurable]
  have hl : LipschitzWith 1 (f.1 ∘ φ) := by simpa only [mul_one] using f.2.1.comp hφ
  exact le_blDistance μ ν ⟨f.1 ∘ φ,hl,fun x ↦ f.2.2 (φ x)⟩

end BL

/-! ## Gaussian laws of linear images -/

section Gaussian

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem gram_posSemidef (A : Matrix ι κ ℝ) : (A*A.transpose).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose A

/-- A linear image of a standard Gaussian vector is the centred Gaussian law
with the Gram covariance. -/
theorem linear_gaussian_law (A : Matrix ι κ ℝ) :
    (standardNormalLaw κ).map (fun ξ ↦ A *ᵥ ξ)=centeredLaw (A*A.transpose) := by
  have hid := gram_identDistrib A (CFC.sqrt (A*A.transpose)) (fun j (ξ : κ → ℝ) ↦ ξ j)
    (fun j (z : ι → ℝ) ↦ z j) (fun j ↦ measurable_pi_apply j) (fun j ↦ measurable_pi_apply j)
    (standard_normal_independent κ) (standard_normal_independent ι)
    standard_normal_coordinate_law standard_normal_coordinate_law
    (sqrt_gram _ (gram_posSemidef A)).symm
  exact hid.map_eq

/-- Standard Gaussian vectors are tight. -/
theorem normal_tight (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ (standardNormalLaw ι).real {z | M < ‖z‖} < ε := by
  let ν := standardNormalLaw ι
  let s : ℕ → Set (ι → ℝ) := fun k ↦ {z | (k : ℝ)+1 < ‖z‖}
  have hs : ∀ k, MeasurableSet (s k) := fun k ↦ measurableSet_lt measurable_const measurable_norm
  have hanti : Antitone s := by
    intro k l hkl z hz
    change (k : ℝ)+1 < ‖z‖
    change (l : ℝ)+1 < ‖z‖ at hz
    have : (k : ℝ) ≤ l := by exact_mod_cast hkl
    linarith
  have hempty : (⋂ k, s k)=∅ := by
    ext z
    simp only [Set.mem_iInter,Set.mem_empty_iff_false,iff_false,not_forall]
    obtain ⟨k,hk⟩ := exists_nat_ge ‖z‖
    refine ⟨k,?_⟩
    change ¬ ((k : ℝ)+1 < ‖z‖)
    linarith
  have ht := tendsto_measure_iInter_atTop (μ := ν) (fun k ↦ (hs k).nullMeasurableSet) hanti
    ⟨0,measure_ne_top _ _⟩
  rw [hempty,measure_empty] at ht
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  refine ⟨(k : ℝ)+1,by positivity,?_⟩
  change ν (s k) < ENNReal.ofReal ε at hk
  rw [measureReal_def]
  exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hk |>.trans_le
    (by rw [ENNReal.toReal_ofReal hε.le])

theorem mulVec_norm_le (D : Matrix ι ι ℝ) (η : ℝ) (hη : 0 ≤ η) (hD : ∀ i j, |D i j| ≤ η)
    (z : ι → ℝ) : ‖D *ᵥ z‖ ≤ (Fintype.card ι : ℝ)*η*‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Real.norm_eq_abs]
  calc |(D *ᵥ z) i| = |∑ j, D i j*z j| := rfl
    _ ≤ ∑ j, |D i j*z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : ι, η*‖z‖ := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul (hD i j) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z j)
          (abs_nonneg _) hη
    _ = (Fintype.card ι : ℝ)*η*‖z‖ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        ring

/-- **Bounded-Lipschitz continuity of centred Gaussian laws** in the
covariance, at a positive semidefinite matrix (the square-root coupling). -/
theorem centered_bl_continuity (K : Matrix ι ι ℝ) (hK : K.PosSemidef) (γ : ℝ) (hγ : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : Matrix ι ι ℝ, C.PosSemidef → (∀ i j, |C i j-K i j| < δ) →
      blDistance (centeredLaw C) (centeredLaw K) < γ := by
  let ν := standardNormalLaw ι
  obtain ⟨M,hM,hMt⟩ := normal_tight (ι := ι) (γ/8) (by positivity)
  let e : ℝ := γ/4
  let η : ℝ := e/((Fintype.card ι : ℝ)*M+1)
  have hη : 0 < η := by positivity
  -- the coupling bound for square roots close to `√K`
  have hbound : ∀ C : Matrix ι ι ℝ, C.PosSemidef →
      (∀ i j, |CFC.sqrt C i j-CFC.sqrt K i j| ≤ η) → blDistance (centeredLaw C) (centeredLaw K) < γ := by
    intro C _ hCs
    have hX : Measurable (fun z : ι → ℝ ↦ CFC.sqrt C *ᵥ z) :=
      (CFC.sqrt C).mulVecLin.toContinuousLinearMap.continuous.measurable
    have hY : Measurable (fun z : ι → ℝ ↦ CFC.sqrt K *ᵥ z) :=
      (CFC.sqrt K).mulVecLin.toContinuousLinearMap.continuous.measurable
    have hb := blDistance_le_of_coupling ν _ _ hX hY e (by positivity)
    have hsub : {z : ι → ℝ | e < dist (CFC.sqrt C *ᵥ z) (CFC.sqrt K *ᵥ z)} ⊆ {z | M < ‖z‖} := by
      intro z hz
      change e < dist _ _ at hz
      change M < ‖z‖
      by_contra hle
      push Not at hle
      rw [dist_eq_norm,← Matrix.sub_mulVec] at hz
      have hn := mulVec_norm_le (CFC.sqrt C-CFC.sqrt K) η hη.le
        (fun i j ↦ by simpa only [Matrix.sub_apply] using hCs i j) z
      have h1 : (Fintype.card ι : ℝ)*η*‖z‖ ≤ (Fintype.card ι : ℝ)*η*M :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      have h2 : (Fintype.card ι : ℝ)*η*M < e := by
        have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
        have : (Fintype.card ι : ℝ)*η*M=e*(((Fintype.card ι : ℝ)*M)/((Fintype.card ι : ℝ)*M+1)) := by
          dsimp [η]; field_simp
        rw [this]
        have hfrac : ((Fintype.card ι : ℝ)*M)/((Fintype.card ι : ℝ)*M+1) < 1 :=
          (div_lt_one (by positivity)).mpr (by linarith)
        have he : 0 < e := by positivity
        nlinarith
      linarith
    have hm := measureReal_mono (μ := ν) hsub (measure_ne_top _ _)
    have : blDistance (centeredLaw C) (centeredLaw K) ≤ e+2*(γ/8) := by
      refine hb.trans ?_
      have : ν.real {z | M < ‖z‖} < γ/8 := hMt
      linarith
    dsimp [e] at this
    linarith
  -- sequential continuity of the square root gives the `δ`
  by_contra hne
  push Not at hne
  choose C hCpsd hCclose hCfar using fun k : ℕ ↦ hne (1/((k : ℝ)+1)) (by positivity)
  have ht : Tendsto C atTop (𝓝 K) := by
    refine tendsto_pi_nhds.mpr (fun i ↦ tendsto_pi_nhds.mpr (fun j ↦ ?_))
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨k₀,hk₀⟩ := exists_nat_gt (1/r)
    refine ⟨k₀,fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    refine (hCclose k i j).trans ?_
    have hk' : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_lt_iff₀ hr] at hk₀
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hsq := MixedGaussianLimits.sqrt_tendsto hCpsd hK ht
  have hev : ∀ᶠ k in atTop, ∀ i j, |CFC.sqrt (C k) i j-CFC.sqrt K i j| ≤ η := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    have hc : Continuous (fun A : Matrix ι ι ℝ ↦ A i j) := (continuous_apply j).comp (continuous_apply i)
    have hij : Tendsto (fun k ↦ CFC.sqrt (C k) i j) atTop (𝓝 (CFC.sqrt K i j)) :=
      (hc.tendsto _).comp hsq
    filter_upwards [Metric.tendsto_nhds.mp hij η hη] with k hk
    rw [Real.dist_eq] at hk
    exact hk.le
  obtain ⟨k,hk⟩ := hev.exists
  exact absurd (hbound (C k) (hCpsd k) hk) (not_lt.mpr (hCfar k))

end Gaussian

/-! ## Convergence helpers -/

section Helpers

variable {Ω : Type*} [MeasurableSpace Ω]

theorem converges_const (P : ℕ → Measure Ω) (a : ℝ) : Converges P (fun _ _ ↦ a) a := by
  intro ε hε
  simp [not_lt_of_ge hε.le]

theorem converges_finset_sum (P : ℕ → Measure Ω) {ι : Type*} (s : Finset ι)
    (X : ι → ℕ → Ω → ℝ) (a : ι → ℝ) (h : ∀ i ∈ s, Converges P (X i) (a i)) :
    Converges P (fun n ω ↦ ∑ i ∈ s, X i n ω) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact converges_const P 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add_converges P _ _ _ _ (h i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

theorem converges_mul_const (P : ℕ → Measure Ω) (X : ℕ → Ω → ℝ) (a c : ℝ)
    (h : Converges P X a) : Converges P (fun n ω ↦ c*X n ω) (c*a) :=
  continuous_transfer P X a h (fun x ↦ c*x) (by fun_prop)

/-- Limits in outer probability are unique. -/
theorem converges_unique (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → ℝ) (a b : ℝ) (ha : Converges P X a) (hb : Converges P X b) : a=b := by
  by_contra hne
  have hd : 0 < |a-b| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have h := (ha (|a-b|/3) (by positivity)).add (hb (|a-b|/3) (by positivity))
  simp only [add_zero] at h
  have hone : ∀ n, (1 : ℝ≥0∞) ≤ P n {ω | |a-b|/3 < ‖X n ω-a‖}+P n {ω | |a-b|/3 < ‖X n ω-b‖} := by
    intro n
    calc (1 : ℝ≥0∞)=P n Set.univ := measure_univ.symm
      _ ≤ P n ({ω | |a-b|/3 < ‖X n ω-a‖} ∪ {ω | |a-b|/3 < ‖X n ω-b‖}) := by
          apply measure_mono
          intro ω _
          by_contra hh
          simp only [Set.mem_union,Set.mem_setOf_eq,not_or,not_lt,Real.norm_eq_abs] at hh
          have := abs_sub_le a (X n ω) b
          rw [abs_sub_comm a (X n ω)] at this
          linarith [hh.1,hh.2]
      _ ≤ _ := measure_union_le _ _
  have hlim := ge_of_tendsto h (Eventually.of_forall hone)
  exact absurd hlim (by simp)

/-- Limits in outer probability of nonnegative variables are nonnegative. -/
theorem converges_nonneg (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (X : ℕ → Ω → ℝ) (a : ℝ) (hX : ∀ n ω, 0 ≤ X n ω) (ha : Converges P X a) : 0 ≤ a := by
  by_contra hneg
  push Not at hneg
  have h := ha (-a/2) (by linarith)
  have hone : ∀ n, (1 : ℝ≥0∞) ≤ P n {ω | -a/2 < ‖X n ω-a‖} := by
    intro n
    calc (1 : ℝ≥0∞)=P n Set.univ := measure_univ.symm
      _ ≤ _ := by
          apply measure_mono
          intro ω _
          change -a/2 < ‖X n ω-a‖
          rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [hX n ω])]
          linarith [hX n ω]
  have hlim := ge_of_tendsto h (Eventually.of_forall hone)
  exact absurd hlim (by simp)

/-- A limit in probability of positive semidefinite matrices is positive semidefinite. -/
theorem posSemidef_of_converges (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    {ι : Type*} [Fintype ι] (C : ℕ → Ω → Matrix ι ι ℝ) (hC : ∀ n ω, (C n ω).PosSemidef)
    (K : Matrix ι ι ℝ) (hK : ∀ a b, Converges P (fun n ω ↦ C n ω a b) (K a b)) : K.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext a b
    simp only [Matrix.conjTranspose_apply,star_trivial]
    have hsym : ∀ n ω, C n ω a b=C n ω b a := by
      intro n ω
      have h := congrFun (congrFun (hC n ω).1 b) a
      simpa only [Matrix.conjTranspose_apply,star_trivial] using h
    apply converges_unique P (fun n ω ↦ C n ω a b) (K b a) (K a b)
    · simpa only [hsym] using hK b a
    · exact hK a b
  · intro x
    simp only [star_trivial]
    have hq : ∀ n ω, x ⬝ᵥ (C n ω *ᵥ x)=∑ a, ∑ b, x a*x b*C n ω a b := by
      intro n ω
      simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      ring
    have hqK : x ⬝ᵥ (K *ᵥ x)=∑ a, ∑ b, x a*x b*K a b := by
      simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      ring
    have hc : Converges P (fun n ω ↦ x ⬝ᵥ (C n ω *ᵥ x)) (x ⬝ᵥ (K *ᵥ x)) := by
      simp only [hq,hqK]
      apply converges_finset_sum P Finset.univ _ _
      intro a _
      apply converges_finset_sum P Finset.univ _ _
      intro b _
      exact converges_mul_const P _ _ _ (hK a b)
    apply converges_nonneg P _ _ _ hc
    intro n ω
    simpa only [star_trivial] using (hC n ω).dotProduct_mulVec_nonneg x

end Helpers

/-! ## Gaussian process vectors -/

section Process

variable {N : ℕ} {J T : Type*} [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq T]

/-- The Gram matrix `N⁻¹ s_aᵀ R s_b` of the weight vectors. -/
noncomputable def gramMatrix (R : Matrix (Fin N) (Fin N) ℝ) (s : J → T → Fin N → ℝ) :
    Matrix (J × T) (J × T) ℝ :=
  fun a b ↦ (N : ℝ)⁻¹*(s a.1 a.2 ⬝ᵥ (R *ᵥ s b.1 b.2))

/-- Coefficient matrix of the Gaussian process vector. -/
noncomputable def processMatrix (R : Matrix (Fin N) (Fin N) ℝ) (s : J → T → Fin N → ℝ) :
    Matrix (J × T) (Fin N) ℝ :=
  fun a i ↦ (Real.sqrt (N : ℝ))⁻¹*(R *ᵥ s a.1 a.2) i

omit [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq T] in
/-- Currying of a vector indexed by pairs. -/
def curryMap : (J × T → ℝ) → J → T → ℝ := fun z j t ↦ z (j,t)

omit [DecidableEq J] [DecidableEq T] in
theorem curryMap_lipschitz : LipschitzWith 1 (curryMap (J := J) (T := T)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one,one_mul]
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro j
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro t
  exact dist_le_pi_dist x y (j,t)

omit [DecidableEq J] [DecidableEq T] in
theorem curryMap_measurable : Measurable (curryMap (J := J) (T := T)) :=
  curryMap_lipschitz.continuous.measurable

/-- The limiting centred Gaussian law of the process vector. -/
noncomputable def limitLaw (K : Matrix (J × T) (J × T) ℝ) : Measure (J → T → ℝ) :=
  (centeredLaw K).map curryMap

instance limitLaw_probability (K : Matrix (J × T) (J × T) ℝ) : IsProbabilityMeasure (limitLaw K) := by
  unfold limitLaw; infer_instance

omit [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq T] in
theorem sym_dotProduct (R : Matrix (Fin N) (Fin N) ℝ) (hs : R.transpose=R) (v w : Fin N → ℝ) :
    (R *ᵥ v) ⬝ᵥ w=v ⬝ᵥ (R *ᵥ w) := by
  rw [dotProduct_comm,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,hs,dotProduct_comm]

omit [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq T] in
theorem gaussianProcess_eq (R : Matrix (Fin N) (Fin N) ℝ) (hs : R.transpose=R)
    (s : J → T → Fin N → ℝ) (ξ : Fin N → ℝ) :
    gaussianProcess R s ξ=curryMap (processMatrix R s *ᵥ ξ) := by
  funext j t
  simp only [gaussianProcess,curryMap]
  rw [← sym_dotProduct R hs]
  change _=∑ i, processMatrix R s (j,t) i*ξ i
  simp only [processMatrix,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [Fintype J] [Fintype T] in
theorem processMatrix_gram (R : Matrix (Fin N) (Fin N) ℝ) (hs : R.transpose=R) (hi : R*R=R)
    (s : J → T → Fin N → ℝ) :
    processMatrix R s*(processMatrix R s).transpose=gramMatrix R s := by
  ext a b
  simp only [Matrix.mul_apply,Matrix.transpose_apply,processMatrix,gramMatrix]
  have h1 : ∑ i, (Real.sqrt (N : ℝ))⁻¹*(R *ᵥ s a.1 a.2) i*((Real.sqrt (N : ℝ))⁻¹*(R *ᵥ s b.1 b.2) i)=
      ((Real.sqrt (N : ℝ))⁻¹)^2*((R *ᵥ s a.1 a.2) ⬝ᵥ (R *ᵥ s b.1 b.2)) := by
    rw [dotProduct,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h2 : (R *ᵥ s a.1 a.2) ⬝ᵥ (R *ᵥ s b.1 b.2)=s a.1 a.2 ⬝ᵥ (R *ᵥ s b.1 b.2) := by
    rw [sym_dotProduct R hs,Matrix.mulVec_mulVec,hi]
  have h3 : ((Real.sqrt (N : ℝ))⁻¹)^2=(N : ℝ)⁻¹ := by
    rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg N)]
  rw [h1,h2,h3]

theorem gramMatrix_posSemidef (R : Matrix (Fin N) (Fin N) ℝ) (hs : R.transpose=R) (hi : R*R=R)
    (s : J → T → Fin N → ℝ) : (gramMatrix R s).PosSemidef := by
  rw [← processMatrix_gram R hs hi s]
  exact gram_posSemidef _

/-- The secondary Gaussian process vector has the centred Gaussian law with
the Gram covariance. -/
theorem gaussianProcess_law (R : Matrix (Fin N) (Fin N) ℝ) (hs : R.transpose=R) (hi : R*R=R)
    (s : J → T → Fin N → ℝ) :
    (standardNormalLaw (Fin N)).map (gaussianProcess R s)=(centeredLaw (gramMatrix R s)).map curryMap := by
  have he : gaussianProcess R s=curryMap ∘ (fun ξ ↦ processMatrix R s *ᵥ ξ) :=
    funext (gaussianProcess_eq R hs s)
  have hm : Measurable (fun ξ : Fin N → ℝ ↦ processMatrix R s *ᵥ ξ) :=
    (processMatrix R s).mulVecLin.toContinuousLinearMap.continuous.measurable
  rw [he,← Measure.map_map curryMap_measurable hm,linear_gaussian_law,processMatrix_gram R hs hi]

end Process

/-! ## Mixtures and bounded-Lipschitz distance -/

theorem mean_close_of_bl {Ω E : Type*} [MeasurableSpace Ω] [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ] (κ : Ω → Measure E)
    [∀ ω, IsProbabilityMeasure (κ ω)] (ν : Measure E) [IsProbabilityMeasure ν]
    (g : BLClass E) (hm : Measurable (fun ω ↦ ∫ x, g.1 x ∂κ ω)) (γ : ℝ) (hγ : 0 ≤ γ) :
    |∫ ω, (∫ x, g.1 x ∂κ ω) ∂μ-∫ x, g.1 x ∂ν| ≤ γ+2*(μ {ω | γ < blDistance (κ ω) ν}).toReal := by
  let h : Ω → ℝ := fun ω ↦ (∫ x, g.1 x ∂κ ω)-∫ x, g.1 x ∂ν
  have hmh : Measurable h := hm.sub_const _
  have hb2 : ∀ ω, |h ω| ≤ 2 := by
    intro ω
    have h1 := bl_integral_abs_le (κ ω) g
    have h2 := bl_integral_abs_le ν g
    calc |h ω| ≤ |∫ x, g.1 x ∂κ ω|+|∫ x, g.1 x ∂ν| := abs_sub _ _
      _ ≤ 2 := by linarith
  have hbl : ∀ ω, |h ω| ≤ blDistance (κ ω) ν := fun ω ↦ le_blDistance (κ ω) ν g
  let A : Set Ω := {ω | γ < |h ω|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hmh.abs
  have hpt : ∀ ω, |h ω| ≤ γ+2*A.indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
      linarith [hb2 ω]
    · rw [Set.indicator_of_notMem hω]
      have : |h ω| ≤ γ := le_of_not_gt hω
      linarith
  have hih : Integrable h μ :=
    Integrable.of_bound hmh.aestronglyMeasurable 2 (Eventually.of_forall (fun ω ↦ by
      simpa only [Real.norm_eq_abs] using hb2 ω))
  have hiI : Integrable (fun ω ↦ γ+2*A.indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
    (integrable_const γ).add ((integrable_indicator_iff hA).mpr (integrable_const 1).integrableOn |>.const_mul 2)
  have hig : Integrable (fun ω ↦ ∫ x, g.1 x ∂κ ω) μ :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall (fun ω ↦ by
      simpa only [Real.norm_eq_abs] using bl_integral_abs_le (κ ω) g))
  have heq : (∫ ω, (∫ x, g.1 x ∂κ ω) ∂μ)-∫ x, g.1 x ∂ν=∫ ω, h ω ∂μ := by
    rw [integral_sub hig (integrable_const _),integral_const]
    simp
  rw [heq]
  have hAle : μ.real A ≤ (μ {ω | γ < blDistance (κ ω) ν}).toReal := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono
    intro ω hω
    exact lt_of_lt_of_le hω (hbl ω)
  calc |∫ ω, h ω ∂μ| ≤ ∫ ω, |h ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (γ+2*A.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ := integral_mono hih.abs hiI hpt
    _ = γ+2*μ.real A := by
        rw [integral_add (integrable_const γ) ((integrable_indicator_iff hA).mpr
          (integrable_const 1).integrableOn |>.const_mul 2),integral_const,integral_const_mul,
          integral_indicator_const _ hA]
        simp
    _ ≤ _ := by linarith

/-! ## Conditional and unconditional finite-dimensional limits -/

section Limits

variable {Ω J T : Type*} [MeasurableSpace Ω] [Fintype J] [Fintype T] [DecidableEq J] [DecidableEq T]

/-- **Secondary conditional finite-dimensional limit.** If the Gram matrix of
the (arbitrary, data-dependent) weights converges in probability to `K`, the
conditional law of the secondary Gaussian process vector `N^{-1/2} sᵀ R ξ`
converges to `N(0, K)` in bounded-Lipschitz distance, in probability. -/
theorem gaussian_fdd_conditional (P : ℕ → Measure Ω) (N : ℕ → ℕ)
    (R : (n : ℕ) → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (hs : ∀ n, (R n).transpose=R n) (hi : ∀ n, R n*R n=R n)
    (v : (n : ℕ) → Ω → J → T → Fin (N n) → ℝ)
    (K : Matrix (J × T) (J × T) ℝ) (hK : K.PosSemidef)
    (hKc : ∀ a b, Converges P (fun n ω ↦ gramMatrix (R n) (v n ω) a b) (K a b)) :
    ∀ γ : ℝ, 0 < γ → Tendsto (fun n ↦ P n {ω | γ < blDistance
      ((standardNormalLaw (Fin (N n))).map (gaussianProcess (R n) (v n ω))) (limitLaw K)}) atTop (𝓝 0) := by
  intro γ hγ
  obtain ⟨δ,hδ,hcont⟩ := centered_bl_continuity K hK γ hγ
  have hsmall : ∀ a b, Tendsto (fun n ↦ P n {ω | δ/2 < ‖gramMatrix (R n) (v n ω) a b-K a b‖})
      atTop (𝓝 0) := fun a b ↦ hKc a b (δ/2) (by positivity)
  have hsum : Tendsto (fun n ↦ ∑ a, ∑ b, P n {ω | δ/2 < ‖gramMatrix (R n) (v n ω) a b-K a b‖})
      atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (J × T)) (fun a _ ↦
      tendsto_finsetSum (Finset.univ : Finset (J × T)) (fun b _ ↦ hsmall a b))
    simpa only [Finset.sum_const_zero] using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
  intro n
  calc P n {ω | γ < blDistance ((standardNormalLaw (Fin (N n))).map (gaussianProcess (R n) (v n ω)))
        (limitLaw K)}
      ≤ P n (⋃ a, ⋃ b, {ω | δ/2 < ‖gramMatrix (R n) (v n ω) a b-K a b‖}) := by
        apply measure_mono
        intro ω hω
        by_contra hno
        simp only [Set.mem_iUnion,Set.mem_setOf_eq,not_exists,not_lt,Real.norm_eq_abs] at hno
        have hclose : ∀ a b, |gramMatrix (R n) (v n ω) a b-K a b| < δ := fun a b ↦ by
          linarith [hno a b]
        have h1 := hcont _ (gramMatrix_posSemidef (R n) (hs n) (hi n) (v n ω)) hclose
        have h2 := blDistance_map_le (centeredLaw (gramMatrix (R n) (v n ω))) (centeredLaw K)
          curryMap curryMap_lipschitz
        rw [← gaussianProcess_law (R n) (hs n) (hi n)] at h2
        change γ < blDistance _ ((centeredLaw K).map curryMap) at hω
        linarith
    _ ≤ ∑ a, P n (⋃ b, {ω | δ/2 < ‖gramMatrix (R n) (v n ω) a b-K a b‖}) :=
        measure_iUnion_fintype_le _ _
    _ ≤ _ := Finset.sum_le_sum (fun a _ ↦ measure_iUnion_fintype_le _ _)

/-- **Primary conditional finite-dimensional limit**: the exact conditional
law of the primary process vector given `𝒜_n` (the kernel of
Lemma `lem:radial-conditioning`) converges to `N(0, K)` in bounded-Lipschitz
distance, in probability. -/
theorem radial_fdd_conditional (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)] (N : ℕ → ℕ)
    (R : (n : ℕ) → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (hs : ∀ n, (R n).transpose=R n) (hi : ∀ n, R n*R n=R n)
    (hr : Tendsto (fun n ↦ (R n).rank) atTop atTop)
    (y : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (S : (n : ℕ) → ((Fin (N n) → ℝ) × ℝ) → ℝ) (hS : ∀ n, Measurable (S n))
    (w : (n : ℕ) → ((Fin (N n) → ℝ) × ℝ) → J → T → Fin (N n) → ℝ) (hw : ∀ n, Measurable (w n))
    (h01 : ∀ n q j t i, 0 ≤ w n q j t i ∧ w n q j t i ≤ 1)
    (hord : ∀ n q j t t', (∀ i, w n q j t i ≤ w n q j t' i) ∨ (∀ i, w n q j t' i ≤ w n q j t i))
    (K : Matrix (J × T) (J × T) ℝ) (hK : K.PosSemidef)
    (hKc : ∀ a b, Converges P (fun n ω ↦ gramMatrix (R n) (w n (summary (R n) (y n ω))) a b) (K a b))
    (hd : Converges P (fun n ω ↦ radialRatio (R n) (S n) (summary (R n) (y n ω))) 1) :
    ∀ γ : ℝ, 0 < γ → Tendsto (fun n ↦ P n {ω | γ < blDistance
      (processKernel (R n) (S n) (hS n) (w n) (hw n) (summary (R n) (y n ω))) (limitLaw K)})
      atTop (𝓝 0) := by
  intro γ hγ
  have h1 := radial_conditioning_bl P N R hs hi hr y (fun _ ↦ T) S hS w hw h01 hord hd (γ/2)
    (by positivity)
  have h2 := gaussian_fdd_conditional P N R hs hi (fun n ω ↦ w n (summary (R n) (y n ω))) K hK hKc
    (γ/2) (by positivity)
  have hsum := h1.add h2
  simp only [add_zero] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
  intro n
  apply (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  change γ < _ at hω
  by_contra hno
  simp only [Set.mem_union,Set.mem_setOf_eq,not_or,not_lt] at hno
  have ht := blDistance_triangle (processKernel (R n) (S n) (hS n) (w n) (hw n) (summary (R n) (y n ω)))
    ((standardNormalLaw (Fin (N n))).map (gaussianProcess (R n) (w n (summary (R n) (y n ω)))))
    (limitLaw K)
  linarith [hno.1,hno.2]

/-- Normalisation of a bounded Lipschitz test into the unit class. -/
theorem normalized_test {E : Type*} [PseudoMetricSpace E] (f : E → ℝ) (C : ℝ)
    (hC : ∀ x y, dist (f x) (f y) ≤ C) (L : NNReal) (hL : LipschitzWith L f) (x₀ : E) :
    let M : ℝ := max C (L : ℝ)+1
    0 < M ∧ LipschitzWith 1 (fun x ↦ (f x-f x₀)/M) ∧ ∀ x, |(f x-f x₀)/M| ≤ 1 := by
  intro M
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hM : 0 < M := by
    have : (L : ℝ) ≤ max C (L : ℝ) := le_max_right _ _
    dsimp [M]; linarith
  refine ⟨hM,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one,one_mul,Real.dist_eq]
    rw [← sub_div,abs_div,abs_of_pos hM,div_le_iff₀ hM]
    have h1 := hL.dist_le_mul x y
    rw [Real.dist_eq] at h1
    have h2 : (L : ℝ) ≤ M := by
      have : (L : ℝ) ≤ max C (L : ℝ) := le_max_right _ _
      dsimp [M]; linarith
    have h3 : |f x-f x₀-(f y-f x₀)|=|f x-f y| := by ring_nf
    rw [h3]
    nlinarith [dist_nonneg (x := x) (y := y)]
  · intro x
    rw [abs_div,abs_of_pos hM,div_le_one hM]
    have h1 := hC x x₀
    rw [Real.dist_eq] at h1
    have : C ≤ max C (L : ℝ) := le_max_left _ _
    dsimp [M]; linarith

/-- **Unconditional finite-dimensional limit of the primary process vector**
`Z_n = N^{-1/2} sᵀ R y/σ̂`: convergence in distribution to `N(0, K)`. -/
theorem radial_fdd_unconditional (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)] (N : ℕ → ℕ)
    (R : (n : ℕ) → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (hs : ∀ n, (R n).transpose=R n) (hi : ∀ n, R n*R n=R n)
    (hr : Tendsto (fun n ↦ (R n).rank) atTop atTop)
    (σ : ℝ) (hσ : 0 ≤ σ) (y ε : (n : ℕ) → Ω → Fin (N n) → ℝ)
    (hmy : ∀ n, Measurable (y n)) (hmε : ∀ n, Measurable (ε n))
    (hε : ∀ n, HasLaw (ε n) (standardNormalLaw (Fin (N n))) (P n))
    (hRy : ∀ n ω, R n *ᵥ y n ω=σ • (R n *ᵥ ε n ω))
    (hind : ∀ n, IndepFun (fun ω ↦ R n *ᵥ ε n ω) (fun ω ↦ (1-R n) *ᵥ y n ω) (P n))
    (S : (n : ℕ) → ((Fin (N n) → ℝ) × ℝ) → ℝ) (hS : ∀ n, Measurable (S n))
    (w : (n : ℕ) → ((Fin (N n) → ℝ) × ℝ) → J → T → Fin (N n) → ℝ) (hw : ∀ n, Measurable (w n))
    (h01 : ∀ n q j t i, 0 ≤ w n q j t i ∧ w n q j t i ≤ 1)
    (hord : ∀ n q j t t', (∀ i, w n q j t i ≤ w n q j t' i) ∨ (∀ i, w n q j t' i ≤ w n q j t i))
    (K : Matrix (J × T) (J × T) ℝ) (hK : K.PosSemidef)
    (hKc : ∀ a b, Converges P (fun n ω ↦ gramMatrix (R n) (w n (summary (R n) (y n ω))) a b) (K a b))
    (hd : Converges P (fun n ω ↦ radialRatio (R n) (S n) (summary (R n) (y n ω))) 1) :
    TendstoInDistribution (fun n ω (j : J) (t : T) ↦ (Real.sqrt (N n : ℝ))⁻¹*
        (w n (summary (R n) (y n ω)) j t ⬝ᵥ ((S n (summary (R n) (y n ω)))⁻¹ • (R n *ᵥ y n ω))))
      atTop id P (limitLaw K) := by
  let Q := fun n ω ↦ summary (R n) (y n ω)
  let X := fun n ω (j : J) (t : T) ↦ (Real.sqrt (N n : ℝ))⁻¹*
    (w n (Q n ω) j t ⬝ᵥ ((S n (Q n ω))⁻¹ • (R n *ᵥ y n ω)))
  have hmQ : ∀ n, Measurable (Q n) := fun n ↦ (summary_measurable (R n)).comp (hmy n)
  have hmRy : ∀ n, Measurable (fun ω ↦ R n *ᵥ y n ω) := fun n ↦
    (R n).mulVecLin.toContinuousLinearMap.continuous.measurable.comp (hmy n)
  have hmX : ∀ n, Measurable (X n) := fun n ↦
    (processMap_measurable (S n) (hS n) (w n) (hw n)).comp ((hmQ n).prodMk (hmRy n))
  let κ := fun n ↦ processKernel (R n) (S n) (hS n) (w n) (hw n)
  have hkm : ∀ n (g : (J → T → ℝ) → ℝ), Measurable g →
      Measurable (fun q ↦ ∫ x, g x ∂(κ n q)) := fun n g hg ↦
    (hg.stronglyMeasurable.integral_kernel (κ := κ n)).measurable
  -- disintegration of the integrals along the summary
  have hdis : ∀ n (g : (J → T → ℝ) → ℝ), Measurable g → (∀ x, |g x| ≤ 1) →
      ∫ ω, g (X n ω) ∂P n=∫ ω, (∫ x, g x ∂(κ n (Q n ω))) ∂P n := by
    intro n g hg hgb
    have hc := process_conditional_kernel (P n) (R n) (hs n) (hi n) σ hσ (y n) (ε n) (hmy n) (hmε n)
      (hε n) (hRy n) (hind n) (S n) (hS n) (w n) (hw n)
    have hpair : Measurable (fun ω ↦ (Q n ω,X n ω)) := (hmQ n).prodMk (hmX n)
    have hint : Integrable (fun p : ((Fin (N n) → ℝ) × ℝ) × (J → T → ℝ) ↦ g p.2)
        (((P n).map (fun ω ↦ (Q n ω,X n ω))).fst ⊗ₘ κ n) :=
      Integrable.of_bound (hg.comp measurable_snd).aestronglyMeasurable 1
        (Eventually.of_forall (fun p ↦ by simpa only [Real.norm_eq_abs] using hgb p.2))
    calc ∫ ω, g (X n ω) ∂P n=∫ p, g p.2 ∂((P n).map (fun ω ↦ (Q n ω,X n ω))) :=
          (integral_map hpair.aemeasurable (hg.comp measurable_snd).aestronglyMeasurable).symm
      _ = ∫ p, g p.2 ∂(((P n).map (fun ω ↦ (Q n ω,X n ω))).fst ⊗ₘ κ n) := by rw [hc.1]
      _ = ∫ a, ∫ b, g b ∂(κ n a) ∂(((P n).map (fun ω ↦ (Q n ω,X n ω))).fst) :=
          Measure.integral_compProd hint
      _ = ∫ a, ∫ b, g b ∂(κ n a) ∂((P n).map (Q n)) := by
          rw [Measure.fst_map_prodMk (hmQ n) (hmX n)]
      _ = ∫ ω, ∫ b, g b ∂(κ n (Q n ω)) ∂P n := by
          rw [integral_map (hmQ n).aemeasurable (hkm n g hg).aestronglyMeasurable]
  -- convergence for the unit bounded-Lipschitz class
  have hBL : ∀ g : BLClass (J → T → ℝ), Tendsto (fun n ↦ ∫ ω, g.1 (X n ω) ∂P n) atTop
      (𝓝 (∫ x, g.1 x ∂(limitLaw K))) := by
    intro g
    have hgm : Measurable g.1 := g.2.1.continuous.measurable
    rw [Metric.tendsto_atTop]
    intro e he
    have hconv := radial_fdd_conditional P N R hs hi hr y S hS w hw h01 hord K hK hKc hd (e/3)
      (by positivity)
    have hreal : Tendsto (fun n ↦ (P n {ω | e/3 < blDistance (κ n (Q n ω)) (limitLaw K)}).toReal)
        atTop (𝓝 0) := by
      have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
      simpa only [Function.comp_def,ENNReal.toReal_zero] using h
    obtain ⟨n₀,hn₀⟩ := Metric.tendsto_atTop.mp hreal (e/6) (by positivity)
    refine ⟨n₀,fun n hn ↦ ?_⟩
    rw [Real.dist_eq,hdis n g.1 hgm g.2.2]
    have hb := mean_close_of_bl (P n) (fun ω ↦ κ n (Q n ω)) (limitLaw K) g
      ((hkm n g.1 hgm).comp (hmQ n)) (e/3) (by positivity)
    have hsmall := hn₀ n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg] at hsmall
    linarith
  refine ⟨fun n ↦ (hmX n).aemeasurable,aemeasurable_id,?_⟩
  refine (MeasureTheory.tendsto_iff_forall_lipschitz_integral_tendsto).mpr ?_
  rintro f ⟨C,hC⟩ ⟨L,hL⟩
  obtain ⟨hM,hgl,hgb⟩ := normalized_test f C hC L hL 0
  set M : ℝ := max C (L : ℝ)+1 with hMdef
  let g : BLClass (J → T → ℝ) := ⟨fun x ↦ (f x-f 0)/M,hgl,hgb⟩
  have hfm : Measurable f := hL.continuous.measurable
  have hfint : ∀ (μ : Measure (J → T → ℝ)) [IsProbabilityMeasure μ], Integrable f μ := by
    intro μ _
    apply Integrable.of_bound hfm.aestronglyMeasurable (|f 0|+C)
    apply Eventually.of_forall
    intro x
    have h1 := hC x 0
    rw [Real.dist_eq] at h1
    rw [Real.norm_eq_abs]
    calc |f x|=|(f x-f 0)+f 0| := by ring_nf
      _ ≤ |f x-f 0|+|f 0| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hfg : ∀ (μ : Measure (J → T → ℝ)) [IsProbabilityMeasure μ],
      ∫ x, f x ∂μ=M*∫ x, g.1 x ∂μ+f 0 := by
    intro μ _
    change _=M*∫ x, (f x-f 0)/M ∂μ+f 0
    rw [integral_div,integral_sub (hfint μ) (integrable_const _),integral_const]
    simp only [probReal_univ,one_smul]
    field_simp
    ring
  have hlim := ((hBL g).const_mul M).add_const (f 0)
  simp only [ProbabilityMeasure.coe_mk,Measure.map_id]
  rw [hfg (limitLaw K)]
  refine hlim.congr (fun n ↦ ?_)
  rw [hfg ((P n).map (X n)),integral_map (hmX n).aemeasurable g.2.1.continuous.measurable.aestronglyMeasurable]

end Limits

end RadialGeneral
end ResidualProcesses
