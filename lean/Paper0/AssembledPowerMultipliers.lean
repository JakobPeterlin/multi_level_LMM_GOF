import Paper0.ProjectedConsistency
import Paper0.IntegratedDraws

/-! **Theorem `thm:consistency-main`** (sections/detection.tex), second paragraph:
the consistency conclusions for fresh draws with any iid centred, variance-one
law and for unit multipliers (uncorrected and corrected), for KS and root CvM.

The pieces were separate theorems: the conditional tail bounds of the secondary
statistics `P0.MultiplierConsistency.ks_log_tail`, `P0.MultiplierConsistency.cvm_tail`
and `P0.IntegratedDraws.units`, the rate `P0.MultiplierConsistency.fresh_rate`,
the lower bound of the primary statistic
`ResidualProcesses.Consistency.primary_statistic_diverges` (KS) and
`P0.IntegratedSignal.primary` (root CvM), and the Monte Carlo step
`P0.MultiplierConsistency.rejection` / `P0.ProjectedConsistency.power`.
The theorems below combine them, in the way `P0.OrderedPower.ks` does for
Gaussian draws and rotations.

Setting at sample index `n`: `N n` observations numbered in fitted order (so
the weights `w n x t` are antitone in the position), the fitted design
`G n x` in that numbering, a partition into units `J n` with members `I n U`
recorded by the bijection `unit n x : (Σ U, I n U) ≃ Fin (N n)` (the fitted
position of each member), the observed contributions `g n x` (any vector:
`g_U = (Ry)_U/σ̃` for uncorrected and `g_U = A_U (Ry)_U/σ̃` for corrected unit
multipliers, see `contributions`, `units_ks_contributions` and
`units_cvm_contributions`), and iid
multipliers `ξ_U` with law `μ`, `∫ x dμ = 0`, `∫ x² dμ = 1`.  The secondary path
is `P0.MultiplierConsistency.secondary`, `t ↦ n^{-1/2} w(t)ᵀ R v` with
`v_i = g_i ξ_{U(i)}`.  Fresh draws are the units of one observation with
`g ≡ 1`. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset
open scoped ENNReal
namespace P0.AssembledPowerMultipliers
open ResidualProcesses BoundedProcesses GeneralProjection FittedDrawMoments MultiplierConsistency

/-! ### Moments of iid coordinates -/

/-- Coordinates of an iid product of a centred, variance-one law are in `L²`
and orthonormal in `L²`.  (`P0.UnitSmoothMoments.coordinate_inputs` for an
arbitrary finite index.) -/
theorem coordinates {J : Type*} [Fintype J] [DecidableEq J] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (mean : ∫ x, x ∂μ = 0) (second : ∫ x, x^2 ∂μ = 1) :
    (∀ j, MemLp (fun s : J → ℝ ↦ s j) 2 (Measure.pi fun _ : J ↦ μ)) ∧ ∀ i j,
      (∫ s : J → ℝ, s i*s j ∂(Measure.pi fun _ : J ↦ μ)) = if i=j then 1 else 0 := by
  have law (i : J) := (measurePreserving_eval (fun _ : J ↦ μ) i).hasLaw
  have sec i : (∫ s : J → ℝ, s i^2 ∂(Measure.pi fun _ : J ↦ μ)) = 1 :=
    ((law i).integral_comp (show AEStronglyMeasurable (fun z : ℝ ↦ z^2) μ by fun_prop)).trans second
  refine ⟨fun i ↦ (memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).mpr ?_,?_⟩
  · by_contra bad; simpa [integral_undef bad] using sec i
  · intro i j; by_cases eq : i=j
    · subst j; simpa [sq] using sec i
    · have ind : iIndepFun (fun u (s : J → ℝ) ↦ s u) (Measure.pi fun _ : J ↦ μ) :=
        iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
      rw [ite_eq_right eq,((ind.indepFun eq).integral_fun_mul_eq_mul_integral (measurable_pi_apply i).aestronglyMeasurable
        (measurable_pi_apply j).aestronglyMeasurable),(law i).integral_eq,(law j).integral_eq,mean,zero_mul]

/-! ### The largest unit energy `max_U ‖g_U‖²` -/

/-- `max_U ‖g_U‖²`, the largest squared norm of the observed contributions of a unit
(zero if there are no units). -/
noncomputable def unitEnergy {n : ℕ} {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)]
    (unit : (Σ j, I j) ≃ Fin n) (g : Fin n → ℝ) : ℝ :=
  ⨆ j, ∑ i, (g (unit ⟨j,i⟩))^2

theorem le_unitEnergy {n : ℕ} {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)]
    (unit : (Σ j, I j) ≃ Fin n) (g : Fin n → ℝ) (j : J) :
    ∑ i, (g (unit ⟨j,i⟩))^2 ≤ unitEnergy unit g :=
  le_ciSup (f := fun j ↦ ∑ i, (g (unit ⟨j,i⟩))^2) (Set.finite_range _).bddAbove j

theorem unitEnergy_nonneg {n : ℕ} {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)]
    (unit : (Σ j, I j) ≃ Fin n) (g : Fin n → ℝ) : 0 ≤ unitEnergy unit g :=
  Real.iSup_nonneg fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

variable {Ω T : Type*} [MeasurableSpace Ω]

/-! ### KS -/

/-- **Theorem `thm:consistency-main`, unit multipliers, KS.**

Printed hypotheses: (P1) `P{|m_n(t_n)| < c} → 0`, (P2) concentration of the oracle
path at `t_n`, (P3) `n^{-1/2} sup_t |Ŵ_n − W_n*| → 0` in probability, and the
printed sufficient condition `max_U ‖g_U‖² log²(2n) = o_p(n)` (`units`), for iid
centred, variance-one multipliers.  `large` is `n → ∞`; `mo`, `ms` are the
measurability inputs of `P0.ProjectedConsistency.power`.

Conclusion: the conditional probability that a secondary KS statistic reaches the
primary one tends to zero in probability, and the Monte Carlo `p`-value with fixed
`B`, `α(B+1) ≥ 1`, exceeds `α` with probability tending to zero, over data and draws.

Combines `ResidualProcesses.Consistency.primary_statistic_diverges`,
`P0.MultiplierConsistency.ks_log_tail`, `P0.MultiplierConsistency.scale_rate`,
`P0.ProjectedConsistency.power` (through `P0.MultiplierConsistency.rejection`)
and `coordinates`. -/
theorem units_ks (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ) (large : Tendsto N atTop atTop)
    {L J : ℕ → Type*} [∀ n, Fintype (L n)] [∀ n, DecidableEq (L n)]
    [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)] {I : ∀ n, J n → Type*} [∀ n j, Fintype (I n j)]
    (G : ∀ n, Ω → Matrix (Fin (N n)) (L n) ℝ) (unit : ∀ n, Ω → (Σ j, I n j) ≃ Fin (N n))
    (g : ∀ n, Ω → Fin (N n) → ℝ)
    (w : ℕ → Ω → T → ℕ → ℝ) (hw : ∀ n x t i, 0 ≤ w n x t i ∧ w n x t i ≤ 1)
    (sorted : ∀ n x t, Antitone (w n x t))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (mean0 : ∫ y, y ∂μ = 0) (var1 : ∫ y, y^2 ∂μ = 1)
    (obs oracle : ℕ → Ω → BoundedPath T) (mean : ℕ → Ω → T → ℝ) (tn : ℕ → Ω → T)
    (c : ℝ) (hc : 0<c)
    (P1 : Tendsto (fun n ↦ P {x | |mean n x (tn n x)| < c}) atTop (𝓝 0))
    (P2 : ∀ ε>0, Tendsto (fun n ↦ P {x | ε < |oracle n x (tn n x)/Real.sqrt (N n)-mean n x (tn n x)|}) atTop (𝓝 0))
    (P3 : ∀ ε>0, Tendsto (fun n ↦ P {x | ε < ‖obs n x-oracle n x‖/Real.sqrt (N n)}) atTop (𝓝 0))
    (units : ∀ ε>0, Tendsto (fun n ↦ P {x | ε <
      unitEnergy (unit n x) (g n x)*Real.log (2*(N n:ℝ))^2/(N n)}) atTop (𝓝 0))
    (mo : ∀ n, Measurable fun x ↦ ‖obs n x‖)
    (ms : ∀ n, Measurable fun z : Ω × (J n → ℝ) ↦
      ‖secondary (G n z.1) (unit n z.1) (g n z.1) (fun a ↦ a) (w n z.1) (hw n z.1) z.2‖)
    (B : ℕ) (α : ℝ) (hα : 1≤α*((B:ℝ)+1)) :
    let Q := fun n ↦ Measure.pi fun _ : J n ↦ μ
    let S := fun n x a ↦ ‖secondary (G n x) (unit n x) (g n x) (fun a ↦ a) (w n x) (hw n x) a‖
    (∀ ε>0, Tendsto (fun n ↦ P {x | ENNReal.ofReal ε < Q n {a | ‖obs n x‖≤S n x a}}) atTop (𝓝 0)) ∧
    Tendsto (fun n ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ Q n)))
      {z | α < Consistency.mcPValue B ‖obs n z.1‖ (S n z.1) z.2}) atTop (𝓝 0) := by
  intro Q S
  let K : ℝ := (2/Real.log 2)^2/((c/2)/2)^2
  have hK : 0 < K := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  apply ProjectedConsistency.power P Q obs
    (fun n x a ↦ secondary (G n x) (unit n x) (g n x) (fun a ↦ a) (w n x) (hw n x) a) mo ms
    (fun n ↦ (c/2)*Real.sqrt (N n))
    (fun n x ↦ K*(unitEnergy (unit n x) (g n x)*Real.log (2*(N n:ℝ))^2/(N n)))
    (Consistency.primary_statistic_diverges P N obs oracle mean tn c hc P1 P2 P3)
    (scale_rate P _ units hK) _ B α hα
  filter_upwards [large.eventually (eventually_gt_atTop 0)] with n hn
  intro x
  obtain ⟨lp,iso⟩ := coordinates (J:=J n) μ mean0 var1
  exact ks_log_tail (G n x) (unit n x) (g n x) (fun a ↦ a) (w n x) (hw n x) (sorted n x) lp iso
    (unitEnergy_nonneg _ _) (le_unitEnergy (unit n x) (g n x)) hn (half_pos hc)

/-! ### The printed contributions `g_U = A_U (Ry)_U/σ̃` -/

/-- The observed contributions of corrected unit multipliers, `g_U = A_U (Ry)_U/σ̃`, for
any matrices `A_U` on the units, with `r = Ry` in fitted numbering and `σ = σ̃`.
`A_U = 1` gives the uncorrected `g_U = (Ry)_U/σ̃` (`contributions_one`). -/
noncomputable def contributions {n : ℕ} {J : Type*} {I : J → Type*} [∀ j, Fintype (I j)]
    (unit : (Σ j, I j) ≃ Fin n) (A : ∀ j, Matrix (I j) (I j) ℝ) (r : Fin n → ℝ) (σ : ℝ) : Fin n → ℝ :=
  fun k ↦ σ⁻¹*∑ i', A (unit.symm k).1 (unit.symm k).2 i'*r (unit ⟨(unit.symm k).1,i'⟩)

theorem contributions_one {n : ℕ} {J : Type*} {I : J → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (unit : (Σ j, I j) ≃ Fin n) (r : Fin n → ℝ) (σ : ℝ) :
    contributions unit (fun _ ↦ 1) r σ = σ⁻¹ • r := by
  funext k
  simp only [contributions,Matrix.one_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,Pi.smul_apply,smul_eq_mul]
  rw [show (⟨(unit.symm k).1,(unit.symm k).2⟩ : Σ j, I j) = unit.symm k from rfl,Equiv.apply_symm_apply]

/-- **Theorem `thm:consistency-main`, unit multipliers with the printed contributions, KS.**
`units_ks` with `g_U = A_U (Ry)_U/σ̃` (`contributions`; uncorrected: `A_U = 1`), `y n x` the
response and `σ n x` the residual scale `σ̃`, both in fitted numbering.  The printed
condition `max_U ‖g_U‖² log²(2n) = o_p(n)` is `units`. -/
theorem units_ks_contributions (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ) (large : Tendsto N atTop atTop)
    {L J : ℕ → Type*} [∀ n, Fintype (L n)] [∀ n, DecidableEq (L n)]
    [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)] {I : ∀ n, J n → Type*} [∀ n j, Fintype (I n j)]
    (G : ∀ n, Ω → Matrix (Fin (N n)) (L n) ℝ) (unit : ∀ n, Ω → (Σ j, I n j) ≃ Fin (N n))
    (A : ∀ n, Ω → ∀ j, Matrix (I n j) (I n j) ℝ) (y : ∀ n, Ω → Fin (N n) → ℝ) (σ : ℕ → Ω → ℝ)
    (w : ℕ → Ω → T → ℕ → ℝ) (hw : ∀ n x t i, 0 ≤ w n x t i ∧ w n x t i ≤ 1)
    (sorted : ∀ n x t, Antitone (w n x t))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (mean0 : ∫ y, y ∂μ = 0) (var1 : ∫ y, y^2 ∂μ = 1)
    (obs oracle : ℕ → Ω → BoundedPath T) (mean : ℕ → Ω → T → ℝ) (tn : ℕ → Ω → T)
    (c : ℝ) (hc : 0<c)
    (P1 : Tendsto (fun n ↦ P {x | |mean n x (tn n x)| < c}) atTop (𝓝 0))
    (P2 : ∀ ε>0, Tendsto (fun n ↦ P {x | ε < |oracle n x (tn n x)/Real.sqrt (N n)-mean n x (tn n x)|}) atTop (𝓝 0))
    (P3 : ∀ ε>0, Tendsto (fun n ↦ P {x | ε < ‖obs n x-oracle n x‖/Real.sqrt (N n)}) atTop (𝓝 0))
    (units : ∀ ε>0, Tendsto (fun n ↦ P {x | ε <
      unitEnergy (unit n x) (contributions (unit n x) (A n x) (residualMatrix (G n x) *ᵥ y n x) (σ n x))*
        Real.log (2*(N n:ℝ))^2/(N n)}) atTop (𝓝 0))
    (mo : ∀ n, Measurable fun x ↦ ‖obs n x‖)
    (ms : ∀ n, Measurable fun z : Ω × (J n → ℝ) ↦
      ‖secondary (G n z.1) (unit n z.1) (contributions (unit n z.1) (A n z.1)
        (residualMatrix (G n z.1) *ᵥ y n z.1) (σ n z.1)) (fun a ↦ a) (w n z.1) (hw n z.1) z.2‖)
    (B : ℕ) (α : ℝ) (hα : 1≤α*((B:ℝ)+1)) :
    let Q := fun n ↦ Measure.pi fun _ : J n ↦ μ
    let S := fun n x a ↦ ‖secondary (G n x) (unit n x) (contributions (unit n x) (A n x)
      (residualMatrix (G n x) *ᵥ y n x) (σ n x)) (fun a ↦ a) (w n x) (hw n x) a‖
    (∀ ε>0, Tendsto (fun n ↦ P {x | ENNReal.ofReal ε < Q n {a | ‖obs n x‖≤S n x a}}) atTop (𝓝 0)) ∧
    Tendsto (fun n ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ Q n)))
      {z | α < Consistency.mcPValue B ‖obs n z.1‖ (S n z.1) z.2}) atTop (𝓝 0) :=
  units_ks P N large G unit (fun n x ↦ contributions (unit n x) (A n x) (residualMatrix (G n x) *ᵥ y n x) (σ n x))
    w hw sorted μ mean0 var1 obs oracle mean tn c hc P1 P2 P3 units mo ms B α hα

/-! ### Fresh draws as units of one observation -/

/-- Observation `i` (original numbering) is the unit `i`, whose one member sits at the
fitted position `order i`. -/
def freshUnits {n : ℕ} (order : Fin n ≃ Fin n) : (Σ _ : Fin n, PUnit.{1}) ≃ Fin n :=
  (Equiv.sigmaPUnit (Fin n)).trans order

/-- The fresh-draw secondary path `t ↦ n^{-1/2} w(t)ᵀ R ξ`, where the draw `ξ_i` of
observation `i` is placed at its fitted position (`fresh_apply`). -/
noncomputable def freshPath {n : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    (G : Matrix (Fin n) L ℝ) (order : Fin n ≃ Fin n) (w : T → ℕ → ℝ)
    (hw : ∀ t i, 0 ≤ w t i ∧ w t i ≤ 1) (ξ : Fin n → ℝ) : BoundedPath T :=
  secondary G (freshUnits order) (fun _ ↦ 1) (fun a ↦ a) w hw ξ

theorem secondary_apply {n : ℕ} {J L : Type*} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    {I : J → Type*} [∀ j, Fintype (I j)] {A : Type*}
    (G : Matrix (Fin n) L ℝ) (unit : (Σ j, I j) ≃ Fin n) (g : Fin n → ℝ) (draw : A → J → ℝ)
    (w : T → ℕ → ℝ) (hw : ∀ t i, 0 ≤ w t i ∧ w t i ≤ 1) (a : A) (t : T) :
    secondary G unit g draw w hw a t =
      (Real.sqrt n)⁻¹*((fun i : Fin n ↦ w t i) ⬝ᵥ projected G unit g draw a) := by
  change (∑ i : Fin n, w t i.val*((Real.sqrt n)⁻¹*(projected G unit g draw a i))) = _
  rw [dotProduct,mul_sum]; apply sum_congr rfl; intro i _; ring

theorem fresh_apply {n : ℕ} {L : Type*} [Fintype L] [DecidableEq L]
    (G : Matrix (Fin n) L ℝ) (order : Fin n ≃ Fin n) (w : T → ℕ → ℝ)
    (hw : ∀ t i, 0 ≤ w t i ∧ w t i ≤ 1) (ξ : Fin n → ℝ) (t : T) :
    freshPath G order w hw ξ t =
      (Real.sqrt n)⁻¹*∑ i : Fin n, w t i*(residualMatrix G *ᵥ fun k ↦ ξ (order.symm k)) i := by
  have v : (fun i ↦ (1:ℝ)*(fun a : Fin n → ℝ ↦ a) ξ ((freshUnits order).symm i).1) =
      fun k ↦ ξ (order.symm k) := by
    funext k; rw [one_mul]; rfl
  rw [freshPath,secondary_apply,projected,v]; rfl

theorem fresh_energy {n : ℕ} (order : Fin n ≃ Fin n) :
    unitEnergy (freshUnits order) (fun _ ↦ (1:ℝ)) ≤ 1 :=
  Real.iSup_le (fun _ ↦ by simp) zero_le_one

/-- **Theorem `thm:consistency-main`, fresh draws, KS.**  Fresh draws `ξ_i` iid with any
centred, variance-one law `μ`, one per observation; `order n x i` is the fitted position
of observation `i`.  Hypotheses (P1)–(P3) and `n → ∞` (`large`); `mo`, `ms` are the
measurability inputs of `P0.ProjectedConsistency.power`.  Conclusions as in `units_ks`.

Combines `units_ks` (with `D_n = max_U ‖g_U‖² ≤ 1`) and
`P0.MultiplierConsistency.fresh_rate`. -/
theorem fresh_ks (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ) (large : Tendsto N atTop atTop)
    {L : ℕ → Type*} [∀ n, Fintype (L n)] [∀ n, DecidableEq (L n)]
    (G : ∀ n, Ω → Matrix (Fin (N n)) (L n) ℝ) (order : ∀ n, Ω → Fin (N n) ≃ Fin (N n))
    (w : ℕ → Ω → T → ℕ → ℝ) (hw : ∀ n x t i, 0 ≤ w n x t i ∧ w n x t i ≤ 1)
    (sorted : ∀ n x t, Antitone (w n x t))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (mean0 : ∫ y, y ∂μ = 0) (var1 : ∫ y, y^2 ∂μ = 1)
    (obs oracle : ℕ → Ω → BoundedPath T) (mean : ℕ → Ω → T → ℝ) (tn : ℕ → Ω → T)
    (c : ℝ) (hc : 0<c)
    (P1 : Tendsto (fun n ↦ P {x | |mean n x (tn n x)| < c}) atTop (𝓝 0))
    (P2 : ∀ ε>0, Tendsto (fun n ↦ P {x | ε < |oracle n x (tn n x)/Real.sqrt (N n)-mean n x (tn n x)|}) atTop (𝓝 0))
    (P3 : ∀ ε>0, Tendsto (fun n ↦ P {x | ε < ‖obs n x-oracle n x‖/Real.sqrt (N n)}) atTop (𝓝 0))
    (mo : ∀ n, Measurable fun x ↦ ‖obs n x‖)
    (ms : ∀ n, Measurable fun z : Ω × (Fin (N n) → ℝ) ↦
      ‖freshPath (G n z.1) (order n z.1) (w n z.1) (hw n z.1) z.2‖)
    (B : ℕ) (α : ℝ) (hα : 1≤α*((B:ℝ)+1)) :
    let Q := fun n ↦ Measure.pi fun _ : Fin (N n) ↦ μ
    let S := fun n x a ↦ ‖freshPath (G n x) (order n x) (w n x) (hw n x) a‖
    (∀ ε>0, Tendsto (fun n ↦ P {x | ENNReal.ofReal ε < Q n {a | ‖obs n x‖≤S n x a}}) atTop (𝓝 0)) ∧
    Tendsto (fun n ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ Q n)))
      {z | α < Consistency.mcPValue B ‖obs n z.1‖ (S n z.1) z.2}) atTop (𝓝 0) := by
  have rate := fresh_rate.comp large
  have units : ∀ ε>0, Tendsto (fun n ↦ P {x | ε < unitEnergy (freshUnits (order n x)) (fun _ ↦ (1:ℝ))*
      Real.log (2*(N n:ℝ))^2/(N n)}) atTop (𝓝 0) := by
    intro ε he
    apply tendsto_congr' _ |>.mpr tendsto_const_nhds
    filter_upwards [rate.eventually (gt_mem_nhds he)] with n hn
    have empty : {x | ε < unitEnergy (freshUnits (order n x)) (fun _ ↦ (1:ℝ))*
        Real.log (2*(N n:ℝ))^2/(N n)} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false,not_lt]
      have r0 : 0 ≤ Real.log (2*(N n:ℝ))^2/(N n) := by positivity
      rw [mul_div_assoc]
      exact (mul_le_of_le_one_left r0 (fresh_energy _)).trans (hn.le.trans_eq' rfl)
    rw [empty,measure_empty]
  exact units_ks (I := fun _ _ ↦ PUnit.{1}) P N large G (fun n x ↦ freshUnits (order n x)) (fun _ _ _ ↦ 1)
    w hw sorted μ mean0 var1 obs oracle mean tn c hc P1 P2 P3 units mo ms B α hα

/-! ### Root CvM -/

/-- A real number as a path on one point, to use the Monte Carlo step for real statistics. -/
noncomputable def point (s : ℝ) : BoundedPath Unit :=
  ⟨fun _ ↦ s, memℓp_infty ⟨|s|, by rintro _ ⟨_,rfl⟩; simp⟩⟩

theorem norm_point (s : ℝ) : ‖point s‖ = |s| := by
  rw [lp.norm_eq_ciSup]; simp [point]

/-- `P0.ProjectedConsistency.power` for nonnegative real statistics. -/
theorem scalar_power {A : ℕ → Type*} [∀ n, MeasurableSpace (A n)]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : ∀ n, Measure (A n)) [∀ n, IsProbabilityMeasure (Q n)]
    (t : ℕ → Ω → ℝ) (s : (n : ℕ) → Ω → A n → ℝ) (ht : ∀ n x, 0 ≤ t n x) (hs0 : ∀ n x a, 0 ≤ s n x a)
    (mt : ∀ n, Measurable (t n)) (ms : ∀ n, Measurable fun z : Ω × A n ↦ s n z.1 z.2)
    (signal : ℕ → ℝ) (rate : ℕ → Ω → ℝ)
    (hs : Tendsto (fun n ↦ P {z | t n z < signal n}) atTop (𝓝 0))
    (hr : ∀ ε>0, Tendsto (fun n ↦ P {z | ε < rate n z}) atTop (𝓝 0))
    (bound : ∀ᶠ n in atTop, ∀ z, (Q n).real {a | signal n ≤ s n z a} ≤ rate n z)
    (B : ℕ) (α : ℝ) (hα : 1 ≤ α*((B:ℝ)+1)) :
    (∀ ε>0, Tendsto (fun n ↦ P {z | ENNReal.ofReal ε < Q n {a | t n z ≤ s n z a}}) atTop (𝓝 0)) ∧
    Tendsto (fun n ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ Q n)))
      {z | α < Consistency.mcPValue B (t n z.1) (s n z.1) z.2}) atTop (𝓝 0) := by
  have et n x : ‖point (t n x)‖ = t n x := by rw [norm_point,abs_of_nonneg (ht n x)]
  have es n x a : ‖point (s n x a)‖ = s n x a := by rw [norm_point,abs_of_nonneg (hs0 n x a)]
  have h := ProjectedConsistency.power P Q (fun n x ↦ point (t n x)) (fun n x a ↦ point (s n x a))
    (by simpa only [et] using mt) (by simpa only [es] using ms) signal rate
    (by simpa only [et] using hs) hr (by simpa only [es] using bound) B α hα
  simp only [et,es] at h
  exact h

/-- **Theorem `thm:consistency-main`, unit multipliers, root CvM.**

The root CvM statistic of a path `W` is `‖W‖_{L²(μ_n)}` (`P0.IntegratedSignal.root`) for
any data-dependent probability measure `μ_n = Qt n x` on the thresholds, in particular
the fitted-grid measure.  Printed hypotheses, the integrated signal condition of
sections/si-detection.tex: `P{∫ m_n² dμ_n < c} → 0` (`signal`), uniform concentration
`sup_t |n^{-1/2} W_n*(t) − m_n(t)| → 0` (`concentration`), (P3), and the printed sufficient
condition `max_U ‖g_U‖² = o_p(n)` (`units`), for iid centred, variance-one multipliers.
`large` is `n → ∞`.  Measurability inputs: `mw` (`P0.IntegratedDraws.units`), `hobs`
and `hmean` (the paths are in `L²(μ_n)`, `P0.IntegratedSignal.primary`), and `mo`, `ms`
(`P0.ProjectedConsistency.power`).

Conclusion: the conditional probability that a secondary root CvM statistic reaches the
primary one tends to zero in probability, and the Monte Carlo `p`-value with fixed `B`,
`α(B+1) ≥ 1`, exceeds `α` with probability tending to zero.

Combines `P0.IntegratedSignal.primary`, `P0.IntegratedDraws.units`,
`P0.MultiplierConsistency.scale_rate`, `P0.ProjectedConsistency.power` (through
`scalar_power`) and `coordinates`. -/
theorem units_cvm [MeasurableSpace T] (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ)
    (large : Tendsto N atTop atTop)
    {L J : ℕ → Type*} [∀ n, Fintype (L n)] [∀ n, DecidableEq (L n)]
    [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)] {I : ∀ n, J n → Type*} [∀ n j, Fintype (I n j)]
    (G : ∀ n, Ω → Matrix (Fin (N n)) (L n) ℝ) (unit : ∀ n, Ω → (Σ j, I n j) ≃ Fin (N n))
    (g : ∀ n, Ω → Fin (N n) → ℝ)
    (w : ℕ → Ω → T → ℕ → ℝ) (hw : ∀ n x t i, 0 ≤ w n x t i ∧ w n x t i ≤ 1)
    (mw : ∀ n x i, Measurable fun t ↦ w n x t i)
    (Qt : ℕ → Ω → Measure T) [∀ n x, IsProbabilityMeasure (Qt n x)]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (mean0 : ∫ y, y ∂μ = 0) (var1 : ∫ y, y^2 ∂μ = 1)
    (obs oracle : ℕ → Ω → BoundedPath T) (mean : ℕ → Ω → T → ℝ)
    (hobs : ∀ n x, AEStronglyMeasurable (fun t ↦ obs n x t) (Qt n x))
    (hmean : ∀ n x, MemLp (mean n x) 2 (Qt n x))
    (c : ℝ) (hc : 0<c)
    (signal : Tendsto (fun n ↦ P {x | (∫ t, (mean n x t)^2 ∂Qt n x) < c}) atTop (𝓝 0))
    (concentration : ∀ ε>0, Tendsto (fun n ↦ P {x | ∃ t,
      ε < |oracle n x t/Real.sqrt (N n)-mean n x t|}) atTop (𝓝 0))
    (P3 : ∀ ε>0, Tendsto (fun n ↦ P {x | ε < ‖obs n x-oracle n x‖/Real.sqrt (N n)}) atTop (𝓝 0))
    (units : ∀ ε>0, Tendsto (fun n ↦ P {x | ε < unitEnergy (unit n x) (g n x)/(N n)}) atTop (𝓝 0))
    (mo : ∀ n, Measurable fun x ↦ IntegratedSignal.root (Qt n x) (fun t ↦ obs n x t))
    (ms : ∀ n, Measurable fun z : Ω × (J n → ℝ) ↦ IntegratedSignal.root (Qt n z.1)
      (fun t ↦ secondary (G n z.1) (unit n z.1) (g n z.1) (fun a ↦ a) (w n z.1) (hw n z.1) z.2 t))
    (B : ℕ) (α : ℝ) (hα : 1≤α*((B:ℝ)+1)) :
    let Q := fun n ↦ Measure.pi fun _ : J n ↦ μ
    let C := fun n x ↦ IntegratedSignal.root (Qt n x) (fun t ↦ obs n x t)
    let S := fun n x a ↦ IntegratedSignal.root (Qt n x)
      (fun t ↦ secondary (G n x) (unit n x) (g n x) (fun a ↦ a) (w n x) (hw n x) a t)
    (∀ ε>0, Tendsto (fun n ↦ P {x | ENNReal.ofReal ε < Q n {a | C n x≤S n x a}}) atTop (𝓝 0)) ∧
    Tendsto (fun n ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ Q n)))
      {z | α < Consistency.mcPValue B (C n z.1) (S n z.1) z.2}) atTop (𝓝 0) := by
  intro Q C S
  let b := Real.sqrt c/2
  have hb : 0 < b := div_pos (Real.sqrt_pos.mpr hc) (by norm_num)
  have replacement : ∀ ε>0, Tendsto (fun n ↦ P {x | ∃ t,
      ε < |(Real.sqrt (N n))⁻¹*obs n x t-oracle n x t/Real.sqrt (N n)|}) atTop (𝓝 0) := by
    intro ε he
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (P3 ε he) (fun _ ↦ zero_le)
    intro n; apply measure_mono; rintro x ⟨t,ht⟩
    apply ht.trans_le
    rw [inv_mul_eq_div,← sub_div,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have h := lp.norm_apply_le_norm (by simp) (obs n x-oracle n x) t
    simpa [Real.norm_eq_abs] using h
  have hf n x : MemLp (fun t ↦ obs n x t) 2 (Qt n x) :=
    MemLp.of_bound (hobs n x) ‖obs n x‖ (ae_of_all _ fun t ↦ lp.norm_apply_le_norm (by simp) _ t)
  have prim := IntegratedSignal.primary P Qt (fun n x t ↦ obs n x t) (fun n x t ↦ oracle n x t/Real.sqrt (N n))
    mean (fun n ↦ (Real.sqrt (N n))⁻¹) (fun n ↦ by positivity) hf hmean hc signal concentration replacement
  have hs : Tendsto (fun n ↦ P {x | C n x < b*Real.sqrt (N n)}) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds prim (fun _ ↦ zero_le)
    intro n; apply measure_mono; intro x hx
    change C n x < b*Real.sqrt (N n) at hx
    change (Real.sqrt (N n))⁻¹*C n x < b
    have r0 : 0 ≤ C n x := Real.sqrt_nonneg _
    have sN : 0 < Real.sqrt (N n) := by
      rcases (Real.sqrt_nonneg (N n)).lt_or_eq with h | h
      · exact h
      · rw [← h,mul_zero] at hx; linarith
    rw [inv_mul_lt_iff₀ sN]; linarith
  have hK : 0 < (b^2)⁻¹ := by positivity
  apply scalar_power P Q C S (fun n x ↦ Real.sqrt_nonneg _) (fun n x a ↦ Real.sqrt_nonneg _) mo ms
    (fun n ↦ b*Real.sqrt (N n)) (fun n x ↦ (b^2)⁻¹*(unitEnergy (unit n x) (g n x)/(N n)))
    hs (scale_rate P _ units hK) _ B α hα
  filter_upwards [large.eventually (eventually_gt_atTop 0)] with n hn
  intro x
  obtain ⟨lp,iso⟩ := coordinates (J:=J n) μ mean0 var1
  have h := IntegratedDraws.units (Q n) (Qt n x) (G n x) (unit n x) (g n x) (fun a ↦ a) measurable_id
    (fun t (i : Fin (N n)) ↦ w n x t i) (measurable_pi_iff.mpr fun i ↦ mw n x i) (fun t i ↦ hw n x t i)
    lp iso (unitEnergy_nonneg _ _) (le_unitEnergy (unit n x) (g n x)) hn hb
  have e a : S n x a = IntegratedSignal.root (Qt n x)
      (fun t ↦ (Real.sqrt (N n))⁻¹*((fun i : Fin (N n) ↦ w n x t i) ⬝ᵥ projected (G n x) (unit n x) (g n x) (fun a ↦ a) a)) := by
    simp only [S,secondary_apply]
  simp only [e]
  apply h.trans_eq
  ring

/-- **Theorem `thm:consistency-main`, unit multipliers with the printed contributions,
root CvM.**  `units_cvm` with `g_U = A_U (Ry)_U/σ̃` (`contributions`; uncorrected:
`A_U = 1`).  The printed condition `max_U ‖g_U‖² = o_p(n)` is `units`. -/
theorem units_cvm_contributions [MeasurableSpace T] (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ)
    (large : Tendsto N atTop atTop)
    {L J : ℕ → Type*} [∀ n, Fintype (L n)] [∀ n, DecidableEq (L n)]
    [∀ n, Fintype (J n)] [∀ n, DecidableEq (J n)] {I : ∀ n, J n → Type*} [∀ n j, Fintype (I n j)]
    (G : ∀ n, Ω → Matrix (Fin (N n)) (L n) ℝ) (unit : ∀ n, Ω → (Σ j, I n j) ≃ Fin (N n))
    (A : ∀ n, Ω → ∀ j, Matrix (I n j) (I n j) ℝ) (y : ∀ n, Ω → Fin (N n) → ℝ) (σ : ℕ → Ω → ℝ)
    (w : ℕ → Ω → T → ℕ → ℝ) (hw : ∀ n x t i, 0 ≤ w n x t i ∧ w n x t i ≤ 1)
    (mw : ∀ n x i, Measurable fun t ↦ w n x t i)
    (Qt : ℕ → Ω → Measure T) [∀ n x, IsProbabilityMeasure (Qt n x)]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (mean0 : ∫ y, y ∂μ = 0) (var1 : ∫ y, y^2 ∂μ = 1)
    (obs oracle : ℕ → Ω → BoundedPath T) (mean : ℕ → Ω → T → ℝ)
    (hobs : ∀ n x, AEStronglyMeasurable (fun t ↦ obs n x t) (Qt n x))
    (hmean : ∀ n x, MemLp (mean n x) 2 (Qt n x))
    (c : ℝ) (hc : 0<c)
    (signal : Tendsto (fun n ↦ P {x | (∫ t, (mean n x t)^2 ∂Qt n x) < c}) atTop (𝓝 0))
    (concentration : ∀ ε>0, Tendsto (fun n ↦ P {x | ∃ t,
      ε < |oracle n x t/Real.sqrt (N n)-mean n x t|}) atTop (𝓝 0))
    (P3 : ∀ ε>0, Tendsto (fun n ↦ P {x | ε < ‖obs n x-oracle n x‖/Real.sqrt (N n)}) atTop (𝓝 0))
    (units : ∀ ε>0, Tendsto (fun n ↦ P {x | ε < unitEnergy (unit n x)
      (contributions (unit n x) (A n x) (residualMatrix (G n x) *ᵥ y n x) (σ n x))/(N n)}) atTop (𝓝 0))
    (mo : ∀ n, Measurable fun x ↦ IntegratedSignal.root (Qt n x) (fun t ↦ obs n x t))
    (ms : ∀ n, Measurable fun z : Ω × (J n → ℝ) ↦ IntegratedSignal.root (Qt n z.1)
      (fun t ↦ secondary (G n z.1) (unit n z.1) (contributions (unit n z.1) (A n z.1)
        (residualMatrix (G n z.1) *ᵥ y n z.1) (σ n z.1)) (fun a ↦ a) (w n z.1) (hw n z.1) z.2 t))
    (B : ℕ) (α : ℝ) (hα : 1≤α*((B:ℝ)+1)) :
    let Q := fun n ↦ Measure.pi fun _ : J n ↦ μ
    let C := fun n x ↦ IntegratedSignal.root (Qt n x) (fun t ↦ obs n x t)
    let S := fun n x a ↦ IntegratedSignal.root (Qt n x)
      (fun t ↦ secondary (G n x) (unit n x) (contributions (unit n x) (A n x)
        (residualMatrix (G n x) *ᵥ y n x) (σ n x)) (fun a ↦ a) (w n x) (hw n x) a t)
    (∀ ε>0, Tendsto (fun n ↦ P {x | ENNReal.ofReal ε < Q n {a | C n x≤S n x a}}) atTop (𝓝 0)) ∧
    Tendsto (fun n ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ Q n)))
      {z | α < Consistency.mcPValue B (C n z.1) (S n z.1) z.2}) atTop (𝓝 0) :=
  units_cvm P N large G unit (fun n x ↦ contributions (unit n x) (A n x) (residualMatrix (G n x) *ᵥ y n x) (σ n x))
    w hw mw Qt μ mean0 var1 obs oracle mean hobs hmean c hc signal concentration P3 units mo ms B α hα

/-- **Theorem `thm:consistency-main`, fresh draws, root CvM.**  As `units_cvm`, with one
iid centred, variance-one draw per observation; the condition on the units holds
automatically (`D_n ≤ 1`).  Combines `units_cvm` and `fresh_energy`. -/
theorem fresh_cvm [MeasurableSpace T] (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ → ℕ)
    (large : Tendsto N atTop atTop)
    {L : ℕ → Type*} [∀ n, Fintype (L n)] [∀ n, DecidableEq (L n)]
    (G : ∀ n, Ω → Matrix (Fin (N n)) (L n) ℝ) (order : ∀ n, Ω → Fin (N n) ≃ Fin (N n))
    (w : ℕ → Ω → T → ℕ → ℝ) (hw : ∀ n x t i, 0 ≤ w n x t i ∧ w n x t i ≤ 1)
    (mw : ∀ n x i, Measurable fun t ↦ w n x t i)
    (Qt : ℕ → Ω → Measure T) [∀ n x, IsProbabilityMeasure (Qt n x)]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (mean0 : ∫ y, y ∂μ = 0) (var1 : ∫ y, y^2 ∂μ = 1)
    (obs oracle : ℕ → Ω → BoundedPath T) (mean : ℕ → Ω → T → ℝ)
    (hobs : ∀ n x, AEStronglyMeasurable (fun t ↦ obs n x t) (Qt n x))
    (hmean : ∀ n x, MemLp (mean n x) 2 (Qt n x))
    (c : ℝ) (hc : 0<c)
    (signal : Tendsto (fun n ↦ P {x | (∫ t, (mean n x t)^2 ∂Qt n x) < c}) atTop (𝓝 0))
    (concentration : ∀ ε>0, Tendsto (fun n ↦ P {x | ∃ t,
      ε < |oracle n x t/Real.sqrt (N n)-mean n x t|}) atTop (𝓝 0))
    (P3 : ∀ ε>0, Tendsto (fun n ↦ P {x | ε < ‖obs n x-oracle n x‖/Real.sqrt (N n)}) atTop (𝓝 0))
    (mo : ∀ n, Measurable fun x ↦ IntegratedSignal.root (Qt n x) (fun t ↦ obs n x t))
    (ms : ∀ n, Measurable fun z : Ω × (Fin (N n) → ℝ) ↦ IntegratedSignal.root (Qt n z.1)
      (fun t ↦ freshPath (G n z.1) (order n z.1) (w n z.1) (hw n z.1) z.2 t))
    (B : ℕ) (α : ℝ) (hα : 1≤α*((B:ℝ)+1)) :
    let Q := fun n ↦ Measure.pi fun _ : Fin (N n) ↦ μ
    let C := fun n x ↦ IntegratedSignal.root (Qt n x) (fun t ↦ obs n x t)
    let S := fun n x a ↦ IntegratedSignal.root (Qt n x)
      (fun t ↦ freshPath (G n x) (order n x) (w n x) (hw n x) a t)
    (∀ ε>0, Tendsto (fun n ↦ P {x | ENNReal.ofReal ε < Q n {a | C n x≤S n x a}}) atTop (𝓝 0)) ∧
    Tendsto (fun n ↦ (P.prod (Measure.pi (fun _ : Fin B ↦ Q n)))
      {z | α < Consistency.mcPValue B (C n z.1) (S n z.1) z.2}) atTop (𝓝 0) := by
  have rate : Tendsto (fun n ↦ (1:ℝ)/(N n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp large)
  have units : ∀ ε>0, Tendsto (fun n ↦ P {x | ε <
      unitEnergy (freshUnits (order n x)) (fun _ ↦ (1:ℝ))/(N n)}) atTop (𝓝 0) := by
    intro ε he
    apply tendsto_congr' _ |>.mpr tendsto_const_nhds
    filter_upwards [rate.eventually (gt_mem_nhds he)] with n hn
    have empty : {x | ε < unitEnergy (freshUnits (order n x)) (fun _ ↦ (1:ℝ))/(N n)} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false,not_lt]
      exact (div_le_div_of_nonneg_right (fresh_energy _) (Nat.cast_nonneg _)).trans hn.le
    rw [empty,measure_empty]
  exact units_cvm (I := fun _ _ ↦ PUnit.{1}) P N large G (fun n x ↦ freshUnits (order n x)) (fun _ _ _ ↦ 1)
    w hw mw Qt μ mean0 var1 obs oracle mean hobs hmean c hc signal concentration P3 units mo ms B α hα

end P0.AssembledPowerMultipliers
