import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic
import ResidualProcesses.Covering

/-! Gaussian chaining, following the finite-link argument of van der Vaart
and Wellner, Section 2.2. The proofs below use tail probabilities and union
bounds. In particular, no maximal inequality is introduced as an axiom. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped BigOperators NNReal ENNReal

namespace ResidualProcesses
namespace GaussianChaining

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A centered Gaussian increment has the sub-Gaussian MGF with its actual
variance parameter. This also covers zero variance. -/
theorem gaussian_subgaussian {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) P) : HasSubgaussianMGF X v P := by
  rw [← HasSubgaussianMGF.id_map_iff hX.aemeasurable, hX.map_eq]
  constructor
  · intro t
    exact integrable_exp_mul_gaussianReal t
  · intro t
    simp [mgf_id_gaussianReal]

/-- Enlarging a variance bound preserves the sub-Gaussian property. -/
theorem subgaussian_mono {X : Ω → ℝ} {v w : ℝ≥0}
    (hX : HasSubgaussianMGF X v P) (hvw : v ≤ w) :
    HasSubgaussianMGF X w P := by
  refine ⟨hX.integrable_exp_mul, fun t ↦ (hX.mgf_le t).trans ?_⟩
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show (v:ℝ) ≤ w from hvw) (sq_nonneg t))
    (by norm_num)

/-- The two-sided Gaussian tail bound in measure form, for use with finite
and countable unions. No independence of the variables in a maximum is needed. -/
theorem subgaussian_abs_tail [IsProbabilityMeasure P]
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasSubgaussianMGF X v P)
    {u : ℝ} (hu : 0 ≤ u) :
    P {ω | u ≤ |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (-u^2 / (2*v))) := by
  have heq : {ω | u ≤ |X ω|} =
      {ω | u ≤ X ω} ∪ {ω | u ≤ -X ω} := by
    ext ω
    simp only [Set.mem_union, Set.mem_ofPred_eq, le_abs]
  have hneg : P.real {ω | u ≤ -X ω} ≤ Real.exp (-u^2/(2*v)) := by
    simpa only [Pi.neg_apply] using hX.neg.measure_ge_le hu
  have hreal : P.real {ω | u ≤ |X ω|} ≤ 2 * Real.exp (-u^2/(2*v)) := by
    rw [heq]
    have h := (measureReal_union_le (μ := P) {ω | u ≤ X ω} {ω | u ≤ -X ω}).trans
      (add_le_add (hX.measure_ge_le hu) hneg)
    linarith
  calc
    P {ω | u ≤ |X ω|} = ENNReal.ofReal (P.real {ω | u ≤ |X ω|}) :=
      (ofReal_measureReal (by finiteness)).symm
    _ ≤ ENNReal.ofReal (2 * Real.exp (-u^2/(2*v))) := ENNReal.ofReal_le_ofReal hreal

/-- A finite maximum is controlled by the sum of its Gaussian tails. The
variables may be arbitrarily dependent, as are links in a Gaussian chain. -/
theorem finite_max_tail [IsProbabilityMeasure P]
    {ι : Type*} (T : Finset ι) (X : ι → Ω → ℝ) (v : ι → ℝ≥0) (b : ι → ℝ)
    (hX : ∀ i ∈ T, HasSubgaussianMGF (X i) (v i) P)
    (hb : ∀ i ∈ T, 0 ≤ b i) :
    P {ω | ∃ i ∈ T, b i ≤ |X i ω|} ≤
      ∑ i ∈ T, ENNReal.ofReal (2 * Real.exp (-(b i)^2/(2*v i))) := by
  have hsub : {ω | ∃ i ∈ T, b i ≤ |X i ω|} ⊆
      ⋃ i ∈ T, {ω | b i ≤ |X i ω|} := by
    intro ω hω
    obtain ⟨i, hi, hω⟩ := hω
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hω⟩⟩
  exact (measure_mono hsub).trans ((measure_biUnion_finset_le T _).trans
    (Finset.sum_le_sum fun i hi ↦ subgaussian_abs_tail (hX i hi) (hb i hi)))

/-- The deterministic telescoping estimate underlying chaining. -/
theorem finite_chain_bound (f b : ℕ → ℝ) (N : ℕ)
    (hlink : ∀ k < N, |f (k+1)-f k| ≤ b k) :
    |f N-f 0| ≤ ∑ k ∈ range N, b k := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hprev := ih (fun k hk ↦ hlink k (by omega))
    have hlast := hlink N (by omega)
    rw [sum_range_succ]
    calc
      |f (N+1)-f 0| = |(f (N+1)-f N)+(f N-f 0)| := by congr 1; ring
      _ ≤ |f (N+1)-f N| + |f N-f 0| := abs_add_le _ _
      _ ≤ (∑ k ∈ range N, b k) + b N := by linarith

/-- Summable link budgets control the limit of an approximating chain. -/
theorem infinite_chain_bound (f b : ℕ → ℝ) (z : ℝ)
    (hb : ∀ k, 0 ≤ b k) (hsum : Summable b)
    (hf : Tendsto f atTop (𝓝 z))
    (hlink : ∀ k, |f (k+1)-f k| ≤ b k) :
    |z-f 0| ≤ ∑' k, b k := by
  apply le_of_tendsto (hf.sub_const (f 0)).abs
  exact Eventually.of_forall fun N ↦
    (finite_chain_bound f b N (fun k _ ↦ hlink k)).trans
      (hsum.sum_le_tsum (range N) (fun k _ ↦ hb k))

/-- A probability form of the chaining inequality. At scale `k`, `links k`
contains every link taken by the approximating maps, and each link has a
sub-Gaussian variance bound `v k`. The conclusion bounds the supremum over
the entire index set, including uncountable sets. `P` is an outer measure
on arbitrary events, so no measurability of that supremum is required. -/
theorem chain_tail [IsProbabilityMeasure P]
    {T : Type*} (X : T → Ω → ℝ) (π : ℕ → T → T)
    (links : ℕ → Finset (T × T)) (v : ℕ → ℝ≥0) (b : ℕ → ℝ)
    (hb : ∀ k, 0 ≤ b k) (hsum : Summable b)
    (hlink : ∀ k t, (π (k+1) t, π k t) ∈ links k)
    (hX : ∀ k e, e ∈ links k →
      HasSubgaussianMGF (fun ω ↦ X e.1 ω-X e.2 ω) (v k) P)
    (happrox : ∀ᵐ ω ∂P, ∀ t,
      Tendsto (fun k ↦ X (π k t) ω) atTop (𝓝 (X t ω))) :
    P {ω | ∃ t, (∑' k, b k) < |X t ω-X (π 0 t) ω|} ≤
      ∑' k, ∑ _e ∈ links k,
        ENNReal.ofReal (2 * Real.exp (-(b k)^2/(2*v k))) := by
  classical
  let bad (k : ℕ) : Set Ω :=
    {ω | ∃ e ∈ links k, b k ≤ |X e.1 ω-X e.2 ω|}
  have hsub : ∀ᵐ ω ∂P,
      ω ∈ {ω | ∃ t, (∑' k, b k) < |X t ω-X (π 0 t) ω|} →
      ω ∈ ⋃ k, bad k := by
    filter_upwards [happrox] with ω hω
    intro hevent
    obtain ⟨t, ht⟩ := hevent
    by_contra hnot
    have hsmall (k : ℕ) :
        |X (π (k+1) t) ω-X (π k t) ω| ≤ b k := by
      have hk : ω ∉ bad k := fun h ↦ hnot (Set.mem_iUnion.mpr ⟨k, h⟩)
      have hn : ¬ b k ≤ |X (π (k+1) t) ω-X (π k t) ω| := by
        intro h
        exact hk ⟨(π (k+1) t, π k t), hlink k t, h⟩
      exact (lt_of_not_ge hn).le
    exact (not_lt_of_ge (infinite_chain_bound (fun k ↦ X (π k t) ω)
      b (X t ω) hb hsum (hω t) hsmall)) ht
  calc
    P {ω | ∃ t, (∑' k, b k) < |X t ω-X (π 0 t) ω|} ≤ P (⋃ k, bad k) :=
      measure_mono_ae hsub
    _ ≤ ∑' k, P (bad k) := measure_iUnion_le bad
    _ ≤ ∑' k, ∑ _e ∈ links k,
        ENNReal.ofReal (2 * Real.exp (-(b k)^2/(2*v k))) := by
      apply ENNReal.tsum_le_tsum
      intro k
      exact finite_max_tail (links k) (fun e ω ↦ X e.1 ω-X e.2 ω)
        (fun _ ↦ v k) (fun _ ↦ b k) (fun e he ↦ hX k e he) (fun _ _ ↦ hb k)

/-- A deliberately loose link budget suffices for stochastic equicontinuity;
optimizing the entropy integral is unnecessary for the convergence theorem. -/
noncomputable def dyadicBudget (k : ℕ) : ℝ := 16 * ((k:ℝ)+1) / (2:ℝ)^k

noncomputable def dyadicVariance (k : ℕ) : ℝ≥0 :=
  NNReal.mk (4 / (4:ℝ)^k) (by positivity)

theorem dyadic_budget_nonneg (k : ℕ) : 0 ≤ dyadicBudget k := by
  unfold dyadicBudget
  positivity

theorem dyadic_budget_summable : Summable dyadicBudget := by
  have hgeom : Summable (fun k : ℕ ↦ (1/2:ℝ)^k) :=
    summable_geometric_of_abs_lt_one (by norm_num)
  have hlin : Summable (fun k : ℕ ↦ (k:ℝ) * (1/2:ℝ)^k) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1)).summable
  have h := (hlin.add hgeom).mul_left 16
  convert h using 1
  ext k
  change 16*((k:ℝ)+1)/(2:ℝ)^k =
    16*((k:ℝ)*(1/2:ℝ)^k+(1/2:ℝ)^k)
  rw [div_pow, one_pow]
  ring

/-- Exponent identity for the concrete dyadic link budgets. -/
theorem dyadic_exponent (k : ℕ) :
    (dyadicBudget k)^2 / (2*(dyadicVariance k:ℝ)) = 32*((k:ℝ)+1)^2 := by
  have hpow : ((2:ℝ)^k)^2 = (4:ℝ)^k := by
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
    norm_num
  change (16*((k:ℝ)+1)/(2:ℝ)^k)^2 / (2*(4/(4:ℝ)^k)) = _
  rw [div_pow, hpow]
  field_simp
  ring

/-- Exponentially many links are still controlled by a summable geometric
tail. This bound is uniform in the total size of the finite index set. -/
theorem dyadic_level_bound (k : ℕ) :
    20*(16:ℝ)^k * Real.exp (-(dyadicBudget k)^2/(2*(dyadicVariance k:ℝ))) ≤
      20*(1/2:ℝ)^k := by
  have hbase : 16*Real.exp (-32) ≤ (1/2:ℝ) := by
    have h32 : (32:ℝ) ≤ Real.exp 32 := by
      linarith [Real.add_one_le_exp (32:ℝ)]
    have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 32) h32
    rw [Real.exp_neg]
    simp only [one_div] at hi
    norm_num at hi
    linarith
  have hk : (k:ℝ) ≤ ((k:ℝ)+1)^2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have he : Real.exp (-32*((k:ℝ)+1)^2) ≤ Real.exp (-32*(k:ℝ)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 16*Real.exp (-32)) hbase k
  rw [neg_div, dyadic_exponent]
  calc
    20*(16:ℝ)^k * Real.exp (-(32*((k:ℝ)+1)^2)) ≤
        20*(16:ℝ)^k * Real.exp (-32*(k:ℝ)) := by
          apply mul_le_mul_of_nonneg_left
          · simpa only [neg_mul] using he
          · positivity
    _ = 20*(16*Real.exp (-32))^k := by
      have hExp : Real.exp (-32*(k:ℝ)) = (Real.exp (-32))^k := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [hExp, mul_pow]
      ring
    _ ≤ 20*(1/2:ℝ)^k := mul_le_mul_of_nonneg_left hpow (by norm_num)

theorem dyadic_level_sum_bound {ι : Type*} (S : Finset ι) (k : ℕ)
    (hcard : (S.card:ℝ) ≤ 10*(16:ℝ)^k) :
    (∑ _e ∈ S, ENNReal.ofReal
      (2 * Real.exp (-(dyadicBudget k)^2/(2*(dyadicVariance k:ℝ))))) ≤
      ENNReal.ofReal (20*(1/2:ℝ)^k) := by
  have hreal : (S.card:ℝ) *
      (2 * Real.exp (-(dyadicBudget k)^2/(2*(dyadicVariance k:ℝ)))) ≤
      20*(1/2:ℝ)^k := by
    calc
      _ ≤ (10*(16:ℝ)^k) *
          (2 * Real.exp (-(dyadicBudget k)^2/(2*(dyadicVariance k:ℝ)))) := by
            gcongr
      _ = 20*(16:ℝ)^k *
          Real.exp (-(dyadicBudget k)^2/(2*(dyadicVariance k:ℝ))) := by ring
      _ ≤ _ := dyadic_level_bound k
  have heq : (∑ _e ∈ S, ENNReal.ofReal
      (2 * Real.exp (-(dyadicBudget k)^2/(2*(dyadicVariance k:ℝ))))) =
      ENNReal.ofReal ((S.card:ℝ) *
        (2 * Real.exp (-(dyadicBudget k)^2/(2*(dyadicVariance k:ℝ))))) := by
    rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg S.card)]
    simp only [ENNReal.ofReal_natCast]
  rw [heq]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The number of links between two successive cdf grids is bounded
uniformly over the size of the original finite index set. -/
theorem dyadic_link_card {T : Type*} [Fintype T] [DecidableEq T]
    (S : ℕ → Finset T) (π : ℕ → T → T)
    (hcard : ∀ k, (S k).card ≤ 4^k+1)
    (hmem : ∀ k t, π k t ∈ S k) (k : ℕ) :
    ((Finset.univ.image (fun t ↦ (π (k+1) t, π k t))).card:ℝ) ≤
      10*(16:ℝ)^k := by
  classical
  have hsub : Finset.univ.image (fun t ↦ (π (k+1) t, π k t)) ⊆
      (S (k+1)).product (S k) := by
    intro e he
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_product.mpr ⟨hmem (k+1) t, hmem k t⟩
  have hc0 : (Finset.univ.image (fun t ↦ (π (k+1) t, π k t))).card ≤
      (S (k+1)).card * (S k).card := by
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_product _ _)
  have hc := hc0.trans (Nat.mul_le_mul (hcard (k+1)) (hcard k))
  have hcr : ((Finset.univ.image (fun t ↦ (π (k+1) t, π k t))).card:ℝ) ≤
      ((4:ℝ)^(k+1)+1)*((4:ℝ)^k+1) := by exact_mod_cast hc
  have hp : 1 ≤ (4:ℝ)^k := one_le_pow₀ (by norm_num)
  have h16 : (16:ℝ)^k = ((4:ℝ)^k)^2 := by
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
    norm_num
  rw [h16]
  rw [pow_succ] at hcr
  nlinarith

/-- The cdf errors of consecutive grids control the variance of a link. -/
theorem dyadic_link_variance {T : Type*} (F : T → ℝ) (π : ℕ → T → T)
    (herr : ∀ k t, |F t-F (π k t)| ≤ 1/(4:ℝ)^k) (k : ℕ) (t : T) :
    |F (π (k+1) t)-F (π k t)| ≤ (dyadicVariance k:ℝ) := by
  have htri := abs_sub_le (F (π (k+1) t)) (F t) (F (π k t))
  rw [abs_sub_comm (F (π (k+1) t)) (F t)] at htri
  have hbound := htri.trans (add_le_add (herr (k+1) t) (herr k t))
  change _ ≤ 4/(4:ℝ)^k
  apply hbound.trans
  rw [pow_succ]
  have hp : 0 < (4:ℝ)^k := by positivity
  field_simp
  nlinarith

/-- Dimension-uniform finite approximation of every finite process whose
increment variances are dominated by cdf differences. The approximating
maps and their convergence are constructed, not assumed. -/
theorem finite_cdf_chaining_approximation [IsProbabilityMeasure P]
    {T : Type*} [Fintype T] [Nonempty T]
    (F : T → ℝ) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1)
    (X : T → Ω → ℝ)
    (hX : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω-X t ω)
      (Real.toNNReal |F s-F t|) P) :
    ∃ (S : ℕ → Finset T) (π : ℕ → T → T),
      (∀ k, (S k).card ≤ 4^k+1) ∧
      (∀ k t, π k t ∈ S k) ∧
      (∀ k t, |F t-F (π k t)| ≤ 1/(4:ℝ)^k) ∧
      ∀ K, P {ω | ∃ t, (∑' j, dyadicBudget (j+K)) <
        |X t ω-X (π K t) ω|} ≤
          ∑' j, ENNReal.ofReal (20*(1/2:ℝ)^(j+K)) := by
  classical
  obtain ⟨S,π,hcard,hmem,herr,hid⟩ :=
    Covering.finite_dyadic_cdf_maps F h0 h1
  refine ⟨S,π,hcard,hmem,herr,?_⟩
  intro K
  let links (k : ℕ) := Finset.univ.image (fun t ↦ (π (k+1) t,π k t))
  have hlinks (j : ℕ) (t : T) :
      (π (j+1+K) t,π (j+K) t) ∈ links (j+K) := by
    have heq : j+1+K = (j+K)+1 := by omega
    simp only [heq, links]
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
  have hinc (j : ℕ) (e : T × T) (he : e ∈ links (j+K)) :
      HasSubgaussianMGF (fun ω ↦ X e.1 ω-X e.2 ω) (dyadicVariance (j+K)) P := by
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp he
    exact subgaussian_mono (hX _ _) (Real.toNNReal_le_iff_le_coe.mpr
      (dyadic_link_variance F π herr (j+K) t))
  have happ : ∀ᵐ ω ∂P, ∀ t,
      Tendsto (fun j ↦ X (π (j+K) t) ω) atTop (𝓝 (X t ω)) := by
    apply Eventually.of_forall
    intro ω t
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (Fintype.card T)] with j hj
    rw [hid (j+K) (by omega)]
    rfl
  have h := chain_tail X (fun j ↦ π (j+K)) (fun j ↦ links (j+K))
    (fun j ↦ dyadicVariance (j+K)) (fun j ↦ dyadicBudget (j+K))
    (fun j ↦ dyadic_budget_nonneg (j+K))
    ((summable_nat_add_iff K).mpr dyadic_budget_summable) hlinks hinc happ
  simp only [zero_add] at h
  exact h.trans (ENNReal.tsum_le_tsum fun j ↦
    dyadic_level_sum_bound (links (j+K)) (j+K)
      (dyadic_link_card S π hcard hmem (j+K)))

/-- The deterministic error and probability budgets in the approximation. -/
noncomputable def chainBudget (K : ℕ) : ℝ := ∑' j, dyadicBudget (j+K)
noncomputable def chainFailure (K : ℕ) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (20*(1/2:ℝ)^(j+K))

theorem chain_budget_nonneg (K : ℕ) : 0 ≤ chainBudget K :=
  tsum_nonneg fun j ↦ dyadic_budget_nonneg (j+K)

theorem chain_budget_tendsto_zero : Tendsto chainBudget atTop (𝓝 0) := by
  exact _root_.tendsto_sum_nat_add dyadicBudget

theorem chain_failure_tendsto_zero : Tendsto chainFailure atTop (𝓝 0) := by
  have hs : Summable (fun j : ℕ ↦ 20*(1/2:ℝ)^j) :=
    (summable_geometric_of_abs_lt_one (by norm_num : |(1/2:ℝ)| < 1)).mul_left 20
  exact ENNReal.tendsto_sum_nat_add _ hs.tsum_ofReal_ne_top

/-- Closed forms make the nonasymptotic modulus bound easy to use. -/
theorem chain_budget_eq (K : ℕ) : chainBudget K = 32*((K:ℝ)+2)/(2:ℝ)^K := by
  have hg : HasSum (fun j : ℕ ↦ (1/2:ℝ)^j) 2 := by
    convert hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1) using 1
    norm_num
  have hj : HasSum (fun j : ℕ ↦ (j:ℝ)*(1/2:ℝ)^j) 2 := by
    convert hasSum_coe_mul_geometric_of_norm_lt_one
      (by norm_num : ‖(1/2:ℝ)‖ < 1) using 1
    norm_num
  have hs := (hj.add (hg.mul_left ((K:ℝ)+1))).mul_left (16/(2:ℝ)^K)
  have heq : (fun j : ℕ ↦ 16/(2:ℝ)^K *
      ((j:ℝ)*(1/2:ℝ)^j+((K:ℝ)+1)*(1/2:ℝ)^j)) =
      (fun j ↦ dyadicBudget (j+K)) := by
    ext j
    simp only [dyadicBudget,Nat.cast_add,pow_add,div_pow,one_pow]
    ring
  change HasSum (fun j : ℕ ↦ 16/(2:ℝ)^K *
    ((j:ℝ)*(1/2:ℝ)^j+((K:ℝ)+1)*(1/2:ℝ)^j)) _ at hs
  rw [heq] at hs
  change (∑' j, dyadicBudget (j+K)) = _
  rw [hs.tsum_eq]
  ring

theorem chain_failure_eq (K : ℕ) : chainFailure K = ENNReal.ofReal (40/(2:ℝ)^K) := by
  have hg : HasSum (fun j : ℕ ↦ (1/2:ℝ)^j) 2 := by
    convert hasSum_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖ < 1) using 1
    norm_num
  have hs : HasSum (fun j : ℕ ↦ 20*(1/2:ℝ)^(j+K)) (40/(2:ℝ)^K) := by
    convert! hg.mul_left (20*(1/2:ℝ)^K) using 1
    · ext j
      rw [pow_add]
      ring
    · rw [div_pow,one_pow]
      ring
  unfold chainFailure
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hs.summable,hs.tsum_eq]

theorem modulus_budget_eq (K : ℕ) :
    2*chainBudget K+2*dyadicBudget K = (96*(K:ℝ)+160)/(2:ℝ)^K := by
  rw [chain_budget_eq]
  unfold dyadicBudget
  ring

theorem modulus_failure_eq (K : ℕ) :
    chainFailure K+ENNReal.ofReal (20*(1/2:ℝ)^K) = ENNReal.ofReal (60/(2:ℝ)^K) := by
  rw [chain_failure_eq,← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  rw [div_pow,one_pow]
  ring

/-- The radius of the `k`th cdf net in the covariance semimetric. -/
noncomputable def dyadicRadius (k : ℕ) : ℝ := 1/(2:ℝ)^k

theorem dyadic_radius_pos (k : ℕ) : 0 < dyadicRadius k := by
  unfold dyadicRadius
  positivity

theorem dyadic_radius_sq (k : ℕ) : (dyadicRadius k)^2 = 1/(4:ℝ)^k := by
  unfold dyadicRadius
  rw [div_pow, one_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul]
  norm_num

/-- A cdf grid is also a grid in every dominated covariance semimetric. -/
theorem dyadic_metric_net {T : Type*} (F : T → ℝ) (ρ : T → T → ℝ)
    (hdom : ∀ s t, (ρ s t)^2 ≤ |F s-F t|)
    (π : ℕ → T → T) (herr : ∀ k t, |F t-F (π k t)| ≤ 1/(4:ℝ)^k)
    (k : ℕ) (t : T) : ρ t (π k t) ≤ dyadicRadius k := by
  have h := (hdom t (π k t)).trans (herr k t)
  rw [← dyadic_radius_sq] at h
  have hp := dyadic_radius_pos k
  nlinarith

/-- Enlarging both the link threshold and standard deviation by two
leaves the exponential tail unchanged. -/
theorem scaled_dyadic_exponent (k : ℕ) :
    -(2*dyadicBudget k)^2 / (2*((4*dyadicVariance k:ℝ≥0):ℝ)) =
      -(dyadicBudget k)^2 / (2*(dyadicVariance k:ℝ)) := by
  change -(2*dyadicBudget k)^2 / (2*(4*(dyadicVariance k:ℝ))) = _
  ring

/-- A uniform tail bound for the coarse links joining pairs of net points. -/
theorem coarse_grid_tail [IsProbabilityMeasure P]
    {T : Type*} [DecidableEq T]
    (S : Finset T) (X : T → Ω → ℝ) (ρ : T → T → ℝ) (K : ℕ)
    (hcard : S.card ≤ 4^K+1)
    (hX : ∀ s t, ρ s t ≤ 3*dyadicRadius K →
      HasSubgaussianMGF (fun ω ↦ X s ω-X t ω) (4*dyadicVariance K) P) :
    P {ω | ∃ s ∈ S, ∃ t ∈ S, ρ s t ≤ 3*dyadicRadius K ∧
      2*dyadicBudget K < |X s ω-X t ω|} ≤
        ENNReal.ofReal (20*(1/2:ℝ)^K) := by
  classical
  let L := (S.product S).filter (fun e ↦ ρ e.1 e.2 ≤ 3*dyadicRadius K)
  have hc : (L.card:ℝ) ≤ 10*(16:ℝ)^K := by
    have hc0 : L.card ≤ S.card*S.card :=
      (Finset.card_filter_le ..).trans_eq (Finset.card_product _ _)
    have hc1 := hc0.trans (Nat.mul_le_mul hcard hcard)
    have hcr : (L.card:ℝ) ≤ ((4:ℝ)^K+1)*((4:ℝ)^K+1) := by exact_mod_cast hc1
    have hp : 1 ≤ (4:ℝ)^K := one_le_pow₀ (by norm_num)
    have h16 : (16:ℝ)^K = ((4:ℝ)^K)^2 := by
      rw [← pow_mul, Nat.mul_comm K 2, pow_mul]
      norm_num
    rw [h16]
    nlinarith
  have hsub : {ω | ∃ s ∈ S, ∃ t ∈ S, ρ s t ≤ 3*dyadicRadius K ∧
      2*dyadicBudget K < |X s ω-X t ω|} ⊆
      {ω | ∃ e ∈ L, 2*dyadicBudget K ≤ |X e.1 ω-X e.2 ω|} := by
    rintro ω ⟨s,hs,t,ht,hρ,hval⟩
    exact ⟨(s,t), mem_filter.mpr ⟨mem_product.mpr ⟨hs,ht⟩,hρ⟩,hval.le⟩
  have htail := finite_max_tail L (fun e ω ↦ X e.1 ω-X e.2 ω)
    (fun _ ↦ 4*dyadicVariance K) (fun _ ↦ 2*dyadicBudget K)
    (fun e he ↦ hX e.1 e.2 (mem_filter.mp he).2)
    (fun _ _ ↦ mul_nonneg (by norm_num) (dyadic_budget_nonneg K))
  simp only [scaled_dyadic_exponent] at htail
  exact (measure_mono hsub).trans (htail.trans (dyadic_level_sum_bound L K hc))

/-- Gaussian chaining gives a deterministic, dimension-uniform modulus
bound. This is the probability version of the entropy-integral step in the
oracle proof. Its assumptions are increment MGFs, a semimetric, and cdf
domination, rather than tightness or equicontinuity. -/
theorem finite_gaussian_modulus [IsProbabilityMeasure P]
    {T : Type*} [Fintype T] [Nonempty T]
    (F : T → ℝ) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1)
    (ρ : T → T → ℝ)
    (hρ0 : ∀ s t, 0 ≤ ρ s t) (hρsym : ∀ s t, ρ s t = ρ t s)
    (hρtri : ∀ s t u, ρ s u ≤ ρ s t+ρ t u)
    (hdom : ∀ s t, (ρ s t)^2 ≤ |F s-F t|)
    (X : T → Ω → ℝ)
    (hX : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω-X t ω)
      (Real.toNNReal ((ρ s t)^2)) P) (K : ℕ) :
    P {ω | ∃ s t, ρ s t ≤ dyadicRadius K ∧
      2*chainBudget K+2*dyadicBudget K < |X s ω-X t ω|} ≤
        chainFailure K+ENNReal.ofReal (20*(1/2:ℝ)^K) := by
  classical
  have hXcdf (s t : T) : HasSubgaussianMGF (fun ω ↦ X s ω-X t ω)
      (Real.toNNReal |F s-F t|) P :=
    subgaussian_mono (hX s t) (Real.toNNReal_le_toNNReal (hdom s t))
  obtain ⟨S,π,hcard,hmem,herr,happrox⟩ :=
    finite_cdf_chaining_approximation F h0 h1 X hXcdf
  have hnet := dyadic_metric_net F ρ hdom π herr K
  have hcoarseinc (s t : T) (hst : ρ s t ≤ 3*dyadicRadius K) :
      HasSubgaussianMGF (fun ω ↦ X s ω-X t ω) (4*dyadicVariance K) P := by
    apply subgaussian_mono (hX s t)
    apply Real.toNNReal_le_iff_le_coe.mpr
    change (ρ s t)^2 ≤ 4*(4/(4:ℝ)^K)
    have hsq := dyadic_radius_sq K
    have hp := dyadic_radius_pos K
    have hn := hρ0 s t
    have hbound : (ρ s t)^2 ≤ (3*dyadicRadius K)^2 :=
      pow_le_pow_left₀ hn hst 2
    calc
      (ρ s t)^2 ≤ 16*(dyadicRadius K)^2 := by nlinarith [sq_nonneg (dyadicRadius K)]
      _ = 4*(4/(4:ℝ)^K) := by rw [hsq]; ring
  let A := {ω | ∃ t, chainBudget K < |X t ω-X (π K t) ω|}
  let B := {ω | ∃ s ∈ S K, ∃ t ∈ S K, ρ s t ≤ 3*dyadicRadius K ∧
    2*dyadicBudget K < |X s ω-X t ω|}
  have hsub : {ω | ∃ s t, ρ s t ≤ dyadicRadius K ∧
      2*chainBudget K+2*dyadicBudget K < |X s ω-X t ω|} ⊆ A ∪ B := by
    rintro ω ⟨s,t,hst,hlarge⟩
    by_cases ha : ω ∈ A
    · exact Or.inl ha
    · apply Or.inr
      have hsmall (u : T) : |X u ω-X (π K u) ω| ≤ chainBudget K := by
        exact le_of_not_gt (fun h ↦ ha ⟨u,h⟩)
      have hdist : ρ (π K s) (π K t) ≤ 3*dyadicRadius K := by
        have ha := hρtri (π K s) s (π K t)
        have hb := hρtri s t (π K t)
        rw [hρsym (π K s) s] at ha
        linarith [hnet s,hnet t]
      refine ⟨π K s,hmem K s,π K t,hmem K t,hdist,?_⟩
      have ha := abs_sub_le (X s ω) (X (π K s) ω) (X t ω)
      have hb := abs_sub_le (X (π K s) ω) (X (π K t) ω) (X t ω)
      rw [abs_sub_comm (X (π K t) ω) (X t ω)] at hb
      linarith [hsmall s,hsmall t]
  exact (measure_mono hsub).trans ((measure_union_le A B).trans
    (add_le_add (happrox K) (coarse_grid_tail (S K) X ρ K (hcard K) hcoarseinc)))

/-- Both deterministic budgets in the modulus inequality vanish. -/
theorem modulus_budgets_tendsto_zero :
    Tendsto (fun K ↦ 2*chainBudget K+2*dyadicBudget K) atTop (𝓝 0) ∧
    Tendsto (fun K ↦ chainFailure K+ENNReal.ofReal (20*(1/2:ℝ)^K))
      atTop (𝓝 0) := by
  constructor
  · have hb := dyadic_budget_summable.tendsto_atTop_zero
    simpa using (chain_budget_tendsto_zero.const_mul 2).add (hb.const_mul 2)
  · have hg : Tendsto (fun K : ℕ ↦ 20*(1/2:ℝ)^K) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
        (by norm_num : |(1/2:ℝ)| < 1)).const_mul 20
    have he : Tendsto (fun K : ℕ ↦ ENNReal.ofReal (20*(1/2:ℝ)^K)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hg
    simpa using chain_failure_tendsto_zero.add he

/-- Choose a radius using only the requested error and tail probability.
It is independent of the dimension, cdf, process and probability space. -/
theorem exists_modulus_scale {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ K : ℕ, 2*chainBudget K+2*dyadicBudget K < ε ∧
      chainFailure K+ENNReal.ofReal (20*(1/2:ℝ)^K) < ENNReal.ofReal η := by
  have hb := modulus_budgets_tendsto_zero.1.eventually (gt_mem_nhds hε)
  have hp := modulus_budgets_tendsto_zero.2.eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  exact (hb.and hp).exists

/-- Stochastic equicontinuity uniformly over all finite Gaussian processes
with the paper's cdf entropy bound. The same scale works for every process. -/
theorem uniform_finite_gaussian_equicontinuity {ε η : ℝ}
    (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      {T : Type*} [Fintype T] [Nonempty T]
      (F : T → ℝ), (∀ t, 0 ≤ F t) → (∀ t, F t ≤ 1) →
      ∀ (ρ : T → T → ℝ), (∀ s t, 0 ≤ ρ s t) →
      (∀ s t, ρ s t = ρ t s) → (∀ s t u, ρ s u ≤ ρ s t+ρ t u) →
      (∀ s t, (ρ s t)^2 ≤ |F s-F t|) →
      ∀ (X : T → Ω → ℝ),
      (∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω-X t ω)
        (Real.toNNReal ((ρ s t)^2)) P) →
      P {ω | ∃ s t, ρ s t ≤ δ ∧ ε < |X s ω-X t ω|} < ENNReal.ofReal η := by
  obtain ⟨K,hb,hp⟩ := exists_modulus_scale hε hη
  refine ⟨dyadicRadius K,dyadic_radius_pos K,?_⟩
  intro Ω _ P _ T _ _ F h0 h1 ρ hρ0 hρsym hρtri hdom X hX
  have hsub : {ω | ∃ s t, ρ s t ≤ dyadicRadius K ∧ ε < |X s ω-X t ω|} ⊆
      {ω | ∃ s t, ρ s t ≤ dyadicRadius K ∧
        2*chainBudget K+2*dyadicBudget K < |X s ω-X t ω|} := by
    rintro ω ⟨s,t,hst,hval⟩
    exact ⟨s,t,hst,hb.trans hval⟩
  exact lt_of_le_of_lt ((measure_mono hsub).trans
    (finite_gaussian_modulus F h0 h1 ρ hρ0 hρsym hρtri hdom X hX K)) hp

/-- The bound also holds on an arbitrary index set when the process and
semimetric have finitely many patterns, as do sample indicator processes.
The finite representative set is constructed in the proof. -/
theorem finite_pattern_gaussian_modulus [IsProbabilityMeasure P]
    {T L : Type*} [Nonempty T] [Finite L]
    (label : T → L) (F : T → ℝ)
    (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ 1)
    (ρ : T → T → ℝ)
    (hρ0 : ∀ s t, 0 ≤ ρ s t) (hρsym : ∀ s t, ρ s t = ρ t s)
    (hρtri : ∀ s t u, ρ s u ≤ ρ s t+ρ t u)
    (hdom : ∀ s t, (ρ s t)^2 ≤ |F s-F t|)
    (X : T → Ω → ℝ)
    (hlabel : ∀ s t, label s = label t → ρ s t = 0 ∧ ∀ ω, X s ω = X t ω)
    (hX : ∀ s t, HasSubgaussianMGF (fun ω ↦ X s ω-X t ω)
      (Real.toNNReal ((ρ s t)^2)) P) (K : ℕ) :
    P {ω | ∃ s t, ρ s t ≤ dyadicRadius K ∧
      2*chainBudget K+2*dyadicBudget K < |X s ω-X t ω|} ≤
        chainFailure K+ENNReal.ofReal (20*(1/2:ℝ)^K) := by
  classical
  let R := Set.range label
  let r (t : T) : R := ⟨label t,⟨t,rfl⟩⟩
  let : Nonempty R := ⟨r (Classical.choice ‹Nonempty T›)⟩
  let : Fintype R := Fintype.ofFinite R
  let rep (a : R) : T := Classical.choose a.property
  have hrep (a : R) : label (rep a) = a.val := Classical.choose_spec a.property
  have heq (t : T) : ρ (rep (r t)) t = 0 ∧ ∀ ω, X (rep (r t)) ω = X t ω :=
    hlabel _ _ (hrep (r t))
  have hsub : {ω | ∃ s t, ρ s t ≤ dyadicRadius K ∧
      2*chainBudget K+2*dyadicBudget K < |X s ω-X t ω|} ⊆
      {ω | ∃ a b : R, ρ (rep a) (rep b) ≤ dyadicRadius K ∧
        2*chainBudget K+2*dyadicBudget K < |X (rep a) ω-X (rep b) ω|} := by
    rintro ω ⟨s,t,hst,hval⟩
    refine ⟨r s,r t,?_,?_⟩
    · have ha := hρtri (rep (r s)) s (rep (r t))
      have hb := hρtri s t (rep (r t))
      rw [(heq s).1] at ha
      rw [hρsym t (rep (r t)),(heq t).1] at hb
      linarith
    · simpa only [(heq s).2 ω,(heq t).2 ω] using hval
  exact (measure_mono hsub).trans (finite_gaussian_modulus
    (fun a : R ↦ F (rep a)) (fun a ↦ h0 (rep a)) (fun a ↦ h1 (rep a))
    (fun a b : R ↦ ρ (rep a) (rep b))
    (fun a b ↦ hρ0 _ _) (fun a b ↦ hρsym _ _) (fun a b c ↦ hρtri _ _ _)
    (fun a b ↦ hdom _ _) (fun a ω ↦ X (rep a) ω) (fun a b ↦ hX _ _) K)

end GaussianChaining
end ResidualProcesses
