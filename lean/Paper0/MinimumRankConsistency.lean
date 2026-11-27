import Paper0.MinimumRankPower
import Paper0.MultiplierConsistency

/-! S9, power of the minimum-p rule for shared draws. One detecting column
is sufficient, and ties in the remaining columns are allowed. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset Set
open scoped ENNReal
namespace P0.MinimumRankConsistency
open ResidualProcesses ScaleRankLaw
variable {Ω A J : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [Fintype J] [Nonempty J]

theorem conditional_bound (Q : Measure A) [IsProbabilityMeasure Q] (B : ℕ) (t : J → ℝ)
    (s : A → J → ℝ) (j : J) (α : ℝ) (level : (Fintype.card J:ℝ)/(B+1:ℕ) ≤ α) :
    Measure.pi (fun _ : Fin B ↦ Q) {v | α < pvalue B (t,fun b ↦ s (v b))} ≤
      (B:ℝ≥0∞)*Q {z | t j ≤ s z j} := by
  let E := {z | t j ≤ s z j}
  have sub : {v : Fin B → A | α<pvalue B (t,fun b ↦ s (v b))} ⊆ ⋃ b, (Function.eval b) ⁻¹' E := by
    intro v h
    by_contra hn
    have none b : s (v b) j < t j := lt_of_not_ge (fun hh ↦ hn (mem_iUnion.mpr ⟨b,hh⟩))
    exact ((MinimumRankPower.pvalue B t (fun b ↦ s (v b)) j none).trans level).not_gt h
  apply ((measure_mono sub).trans (measure_iUnion_fintype_le _ _)).trans
  calc _ ≤ ∑ _b : Fin B, Q E := by
         apply sum_le_sum; intro b _
         have M := measurePreserving_eval (fun _ : Fin B ↦ Q) b
         exact (Measure.le_map_apply M.measurable.aemeasurable E).trans_eq (by rw [M.map_eq])
       _ = _ := by simp [nsmul_eq_mul,E]

/-- A bounded conditional failure probability tending to zero in probability
has vanishing unconditional failure probability. Both sample spaces may
change with n. The conditional probabilities need only be known above zero. -/
theorem unconditional {A : ℕ → Type*} [∀ n, MeasurableSpace (A n)]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : ∀ n, Measure (A n)) [∀ n, IsProbabilityMeasure (Q n)]
    (E : (n : ℕ) → Set (Ω × A n)) (me : ∀ n, MeasurableSet (E n))
    (small : ∀ ε>0, Tendsto (fun n ↦ P {x | ENNReal.ofReal ε < Q n (Prod.mk x ⁻¹' E n)}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (P.prod (Q n)) (E n)) atTop (𝓝 0) := by
  let q n (x : Ω) := (Q n).real (Prod.mk x ⁻¹' E n)
  have cv : TendstoInMeasure P q atTop (fun _ ↦ 0) := by
    apply tendstoInMeasure_iff_dist.mpr; intro ε he
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (small (ε/2) (half_pos he)) (fun _ ↦ zero_le)
    intro n; apply measure_mono; intro x hx
    change ε≤dist (q n x) 0 at hx
    rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg] at hx
    exact (ENNReal.ofReal_lt_iff_lt_toReal (half_pos he).le (measure_ne_top _ _)).mpr ((half_lt_self he).trans_le hx)
  apply Filter.tendsto_of_subseq_tendsto
  intro k hk
  obtain ⟨l,_,lim⟩ := (cv.comp hk).exists_seq_tendsto_ae
  refine ⟨l,?_⟩
  have e n : (P.prod (Q n)) (E n) = ∫⁻ x, ENNReal.ofReal (q n x) ∂P := by
    rw [Measure.prod_apply (me n)]
    apply lintegral_congr; intro x; exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  change Tendsto (fun n ↦ (P.prod (Q (k (l n)))) (E (k (l n)))) atTop _
  simp_rw [e]
  have h := tendsto_lintegral_filter_of_dominated_convergence' (μ:=P) (bound:=fun _ ↦ (1:ℝ≥0∞))
    (F:=fun n x ↦ ENNReal.ofReal (q (k (l n)) x)) (f:=fun _ ↦ (0:ℝ≥0∞))
    (Eventually.of_forall fun n ↦ ((measurable_measure_prodMk_left (me (k (l n)))).ennreal_toReal.ennreal_ofReal).aemeasurable)
    (Eventually.of_forall fun n ↦ ae_of_all _ (fun x ↦ by
      rw [show ENNReal.ofReal (q (k (l n)) x) = Q (k (l n)) (Prod.mk x ⁻¹' E (k (l n))) from ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact prob_le_one)) (by simp) (lim.mono (fun x hx ↦ by simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx))
  simpa using h

theorem power {A : ℕ → Type*} [∀ n, MeasurableSpace (A n)]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : ∀ n, Measure (A n)) [∀ n, IsProbabilityMeasure (Q n)]
    (t : ℕ → Ω → J → ℝ) (s : (n : ℕ) → Ω → A n → J → ℝ)
    (mt : ∀ n, Measurable (t n)) (ms : ∀ n, Measurable (fun z : Ω × A n ↦ s n z.1 z.2))
    (j : J) (detects : ∀ ε>0, Tendsto (fun n ↦ P {x | ENNReal.ofReal ε < Q n {z | t n x j ≤ s n x z j}}) atTop (𝓝 0))
    (B : ℕ) (α : ℝ) (level : (Fintype.card J:ℝ)/(B+1:ℕ)≤α) :
    Tendsto (fun n ↦ (P.prod (Measure.pi fun _ : Fin B ↦ Q n)).real
      {z | pvalue B (t n z.1,fun b ↦ s n z.1 (z.2 b))≤α}) atTop (𝓝 1) := by
  classical
  let ν n := Measure.pi fun _ : Fin B ↦ Q n
  let rows (n : ℕ) (z : Ω × (Fin B → A n)) := pvalue B (t n z.1,fun b ↦ s n z.1 (z.2 b))
  have m n : Measurable (rows n) := (pvalue_measurable B).comp (((mt n).comp measurable_fst).prodMk
    (measurable_pi_iff.mpr (fun b ↦ (ms n).comp (measurable_fst.prodMk ((measurable_pi_apply b).comp measurable_snd)))))
  let E n := {z | α<rows n z}
  have me n : MeasurableSet (E n) := measurableSet_lt measurable_const (m n)
  have : ∀ n, IsProbabilityMeasure (ν n) := fun n ↦ by dsimp [ν]; infer_instance
  have bad := unconditional P ν E me (by
    intro ε he
    let M : ℝ := B+1
    have hm : 0<M := by dsimp [M]; positivity
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (detects (ε/M) (div_pos he hm)) (fun _ ↦ zero_le)
    intro n; apply measure_mono; intro x hx
    by_contra h
    have upper := conditional_bound (Q n) B (t n x) (s n x) j α level
    have e : (B:ℝ≥0∞) ≤ ENNReal.ofReal M := by simp [M,ENNReal.ofReal_add]
    have b := mul_le_mul' e (not_lt.mp h)
    rw [← ENNReal.ofReal_mul hm.le, show M*(ε/M)=ε from by field_simp] at b
    exact (upper.trans b).not_gt hx)
  have lim := (ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞)≠∞)).comp bad
  have cv : Tendsto (fun n ↦ 1-(P.prod (ν n)).real (E n)) atTop (𝓝 (1:ℝ)) := by
    simpa [Measure.real] using (tendsto_const_nhds (x:=(1:ℝ))).sub lim
  apply cv.congr; intro n
  have eq : {z | rows n z≤α}=(E n)ᶜ := by ext; simp [E]
  change _=(P.prod (ν n)).real {z | rows n z≤α}
  rw [eq,probReal_compl_eq_one_sub (me n)]

end P0.MinimumRankConsistency
