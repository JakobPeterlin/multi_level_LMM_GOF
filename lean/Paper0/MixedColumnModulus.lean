import Paper0.SmoothFamily
import Paper0.IndicatorOracle
import Paper0.FibrePathLaw

/-! The common modulus on a compact threshold interval for a finite
collection of smooth and indicator columns, including along subsequences. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped ENNReal
namespace P0.MixedColumnModulus
open ResidualProcesses SmoothFamily
variable {J : Type*} [Fintype J] [Nonempty J] [MetricSpace J]
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))

def ColumnTight (Y : ∀ n, Ω n → Time → ℝ) : Prop :=
  ∀ ε η : ℝ, 0<ε → 0<η → ∃ δ>0, ∀ᶠ n in atTop, P n {ω | ∃ s t : Time, dist s t ≤ δ ∧ ε < |Y n ω s-Y n ω t|} < ENNReal.ofReal η

theorem joint (Y : ∀ n, Ω n → J × Time → ℝ)
    (columns : ∀ j, ColumnTight P (fun n ω t ↦ Y n ω (j,t))) {ε η : ℝ} (he : 0<ε) (ha : 0<η) :
    ∃ δ>0, ∀ᶠ n in atTop, P n {ω | ∃ s t, dist s t ≤ δ ∧ ε < |Y n ω s-Y n ω t|} < ENNReal.ofReal η := by
  classical
  let m : ℝ := Fintype.card J
  have hm : 0 < m := by dsimp [m]; exact_mod_cast Fintype.card_pos
  obtain ⟨sep,hs,hsep⟩ := SmoothFamily.separate (J:=J)
  choose d hd good using fun j ↦ columns j ε (η/(2*m)) he (by positivity)
  let δ := min sep (univ.inf' univ_nonempty d)
  have hδ : 0<δ := lt_min hs ((lt_inf'_iff _).mpr (fun j _ ↦ hd j))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [Filter.eventually_all.mpr good] with n hn
  let A := fun j ↦ {ω : Ω n | ∃ s t : Time, dist s t ≤ d j ∧ ε < |Y n ω (j,s)-Y n ω (j,t)|}
  apply lt_of_le_of_lt ((measure_mono (t:=⋃ j, A j) ?_).trans (measure_iUnion_fintype_le _ _)) ?_
  · rintro ω ⟨⟨j,s⟩,⟨k,t⟩,h,large⟩
    rw [Prod.dist_eq] at h
    obtain rfl := hsep j k ((le_max_left _ _).trans (h.trans (min_le_left _ _)))
    exact Set.mem_iUnion.mpr ⟨j,s,t,(le_max_right _ _).trans (h.trans ((min_le_right _ _).trans (inf'_le _ (mem_univ j)))),large⟩
  · apply (sum_le_sum (fun j _ ↦ (hn j).le)).trans_lt
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ (by positivity : 0 ≤ η/(2*m)))]
    apply (ENNReal.ofReal_lt_ofReal_iff ha).mpr
    simp only [sum_const,card_univ,nsmul_eq_mul]
    change m*(η/(2*m)) < η
    field_simp; linarith

variable [∀ n, IsProbabilityMeasure (P n)] {N : ℕ → ℕ}
theorem smooth {H : ℕ → Type*} [∀ n, Fintype (H n)] [∀ n, DecidableEq (H n)]
    (G : ∀ n, Matrix (Fin (N n)) (H n) ℝ) (e : ∀ n, Ω n → Fin (N n) → ℝ)
    (lp : ∀ n i, MemLp (fun z ↦ e n z i) 2 (P n))
    (iso : ∀ n i j, (∫ z, e n z i*e n z j ∂P n)=if i=j then 1 else 0)
    (v : ∀ n, Fin (N n) → ℝ) (l : ℕ → ℝ) {L : ℝ} (hL : 0≤L) (hl : ∀ᶠ n in atTop, |l n|≤L) :
    ColumnTight P (fun n ω t ↦ SmoothOracleModulus.path (ProjectedScore.marks (G n) (e n ω)) (v n) (l n) t) := by
  intro ε η he ha
  let C := 30*L+2*(360*L*L)
  have nn : 0≤C := by dsimp [C]; positivity
  let δ := η*ε/(2*(C+1))
  have hd : 0<δ := by dsimp [δ]; positivity
  refine ⟨δ,hd,?_⟩
  filter_upwards [hl] with n hn
  apply lt_of_le_of_lt ((measure_mono ?_).trans (SmoothOracleModulus.modulus (G n) (e n) (lp n) (iso n) (v n) (l n) δ ε hd.le he)) ?_
  · rintro ω ⟨s,t,d,h⟩; exact ⟨s.val,s.property,t.val,t.property,d,h⟩
  · apply (ENNReal.ofReal_lt_ofReal_iff ha).mpr
    have h : 30 * |l n| + 2*(360 * |l n| * |l n|) ≤ C := by dsimp [C]; gcongr
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hd.le) he.le).trans_lt
    dsimp [δ]; field_simp; nlinarith [mul_nonneg ha.le nn,mul_pos ha he]

open GaussianLinear GeneralProjection

theorem indicator {H : ℕ → Type*} [∀ n, Fintype (H n)] [∀ n, DecidableEq (H n)]
    (G : ∀ n, Matrix (Fin (N n)) (H n) ℝ) (u : ∀ n, Fin (N n) → ℝ)
    (e : ∀ n, Fin (N n) → Ω n → ℝ) (ind : ∀ n, iIndepFun (e n) (P n))
    (M : ℝ) (hp : 0<M) (mg : ∀ n i, HasSubgaussianMGF (e n i) (Real.toNNReal (M^2)) (P n))
    (F : ℝ → ℝ) (hf : ContinuousOn F (Set.Icc 0 1))
    (cdf : TendstoUniformlyOn (fun n ↦ indicatorCdf (u n)) F atTop (Set.Icc 0 1)) :
    ColumnTight P (fun n ω t ↦ linearProcess (projectedCoefficient (u n) (residualProjection (G n))) (e n) t ω) := by
  intro ε η he ha
  have mg' (n i) : HasSubgaussianMGF (e n i) ⟨M^2,sq_nonneg _⟩ (P n) := by
    have h : Real.toNNReal (M^2) = ⟨M^2,sq_nonneg M⟩ := by ext; exact max_eq_left (sq_nonneg M)
    simpa only [← h] using mg n i
  obtain ⟨δ,hd,bound⟩ := IndicatorOracle.equicontinuity P u (fun n ↦ residualProjection (G n))
    (fun n ↦ residual_projection_idempotent _) (fun n ↦ residual_projection_symmetric _)
    e ind M hp mg' (Set.Icc 0 1) isCompact_Icc F hf cdf he ha
  refine ⟨δ/2,half_pos hd,?_⟩
  filter_upwards [bound] with n hn
  apply lt_of_le_of_lt (measure_mono ?_) hn
  rintro ω ⟨s,t,h,large⟩
  exact ⟨s.val,s.property,t.val,t.property,h.trans_lt (half_lt_self hd),large⟩

end P0.MixedColumnModulus
