import Paper0.IndicatorBand
open MeasureTheory ProbabilityTheory Finset Matrix Filter Topology
open scoped ENNReal NNReal
namespace P0.IndicatorRate
open ScoreEnvelope ProjectedScore IndicatorBand
variable {E Ω : Type*} [MeasurableSpace Ω] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- Calibrate the finite union bound using log(n+1). This formulation avoids
an asymptotic O symbol and handles dimension zero. -/
theorem cutoff {n : ℕ} {K : Type*} [Fintype K] [DecidableEq K] (z : Fin n → E)
    (G : Matrix (Fin n) K ℝ) (e : Ω → Fin n → ℝ) (P : Measure Ω) [IsProbabilityMeasure P]
    (ind : iIndepFun (fun i ω ↦ e ω i) P) {C b : ℝ≥0} (hp : 0 < b*C)
    (mgf : ∀ i, HasSubgaussianMGF (fun ω ↦ e ω i) C P) (x : ℝ) (hx : 0 ≤ x) :
    let d := Module.finrank ℝ E
    let L := Real.log (2*((d:ℝ)+1)^2) + 2*d*Real.log ((n:ℝ)+1)+x
    P {ω | ∃ p ∈ patterns z b, Real.sqrt (2*(b*C:ℝ≥0)*L) ≤ |score (marks G (e ω)) (diff p)|} ≤
      ENNReal.ofReal (Real.exp (-x)) := by
  intro d L
  let A : ℝ := 2*((d:ℝ)+1)^2
  let N : ℝ := (n:ℝ)+1
  have ha : 1 ≤ A := by dsimp [A]; nlinarith [Nat.cast_nonneg (α:=ℝ) d,sq_nonneg (d:ℝ)]
  have hn : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hl : 0 ≤ L := add_nonneg (add_nonneg (Real.log_nonneg ha)
    (mul_nonneg (by positivity) (Real.log_nonneg hn))) hx
  have hh := tail z G e ind mgf (b:=b) (Real.sqrt_nonneg (2*(b*C:ℝ≥0)*L))
  apply hh.trans
  have hp' : 0 < ((b*C:ℝ≥0):ℝ) := by exact_mod_cast hp
  have hc : -(Real.sqrt (2*((b*C:ℝ≥0):ℝ)*L))^2/(2*((b*C:ℝ≥0):ℝ)) = -L := by
    rw [Real.sq_sqrt (mul_nonneg (by positivity) hl)]; field_simp
  rw [hc]
  let M := ((d+1)*(n+1)^d)^2
  change (M:ℝ≥0∞)*ENNReal.ofReal (2*Real.exp (-L)) ≤ _
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
  apply ENNReal.ofReal_le_ofReal
  have hl' : L=Real.log A+(2*d:ℕ)*Real.log N+x := by dsimp [L,A,N]; norm_num
  have he : Real.exp L = A*N^(2*d)*Real.exp x := by
    rw [hl',Real.exp_add,Real.exp_add,Real.exp_log (zero_lt_one.trans_le ha),
      ← Real.log_pow,Real.exp_log (by positivity)]
  have hm : 2*(M:ℝ) = A*N^(2*d) := by
    dsimp [A,N,M]; push_cast; rw [Nat.mul_comm 2 d,pow_mul]; ring
  rw [Real.exp_neg,Real.exp_neg,he]
  apply le_of_eq; field_simp [Real.exp_ne_zero]; linarith [hm]

/-- If bₙ log(n+1) vanishes, all pairs of weak cuts in the band have
vanishing projected increment in probability. A zero band permits no change. -/
theorem replacement {K : ℕ → Type*} [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)] (z : (n:ℕ) → Fin n → E)
    (G : (n:ℕ) → Matrix (Fin n) (K n) ℝ) (e : (n:ℕ) → Ω → Fin n → ℝ)
    (ind : ∀ n, iIndepFun (fun i ω ↦ e n ω i) (P n)) {C : ℝ≥0} (hC : 0 < C)
    (mgf : ∀ n i, HasSubgaussianMGF (fun ω ↦ e n ω i) C (P n))
    (b : ℕ → ℝ≥0)
    (thin : Tendsto (fun n ↦ (b n:ℝ)*Real.log ((n:ℝ)+1)) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n ↦ P n {ω | ∃ p ∈ patterns (z n) (b n),
      ε ≤ |score (marks (G n) (e n ω)) (diff p)|}) atTop (𝓝 0) := by
  let d := Module.finrank ℝ E
  let A := Real.log (2*((d:ℝ)+1)^2)
  let l := fun (n:ℕ) ↦ Real.log ((n:ℝ)+1)
  have grow : Tendsto l atTop atTop := Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have bn : Tendsto (fun n ↦ (b n:ℝ)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds thin
      (Eventually.of_forall (fun n ↦ (b n).coe_nonneg))
    filter_upwards [grow.eventually (eventually_ge_atTop 1)] with n hn
    exact le_mul_of_one_le_right (b n).coe_nonneg hn
  have hcut : Tendsto (fun n ↦ Real.sqrt (2*((b n*C:ℝ≥0):ℝ)*(A+2*d*l n+l n))) atTop (𝓝 0) := by
    have small := ((bn.mul_const A).add ((thin.const_mul (2*(d:ℝ))).add thin)).const_mul (2*(C:ℝ))
    simp only [zero_mul,mul_zero,add_zero] at small
    have eq n : 2*((b n*C:ℝ≥0):ℝ)*(A+2*d*l n+l n) =
        (2*(C:ℝ))*((b n:ℝ)*A + (2*(d:ℝ)*((b n:ℝ)*l n)+(b n:ℝ)*l n)) := by push_cast; ring
    simp_rw [eq]; simpa only [Real.sqrt_zero] using small.sqrt
  have prob : Tendsto (fun n ↦ ENNReal.ofReal (Real.exp (-l n))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr grow))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds prob (Eventually.of_forall (fun _ ↦ bot_le))
  filter_upwards [hcut.eventually (gt_mem_nhds he),grow.eventually (eventually_ge_atTop 0)] with n hn hl
  by_cases hb : b n=0
  · have empty : {ω | ∃ p ∈ patterns (z n) (b n), ε ≤ |score (marks (G n) (e n ω)) (diff p)|} = ∅ := by
      ext ω; constructor
      · rintro ⟨p,hp,h⟩
        have zero := (mem_filter.mp hp).2
        rw [hb] at zero
        have all0 (i : Fin n) : diff p i = 0 := by
          have H := single_le_sum (s:=univ) (fun j _ ↦ sq_nonneg (diff p j)) (mem_univ i)
          simp only [NNReal.coe_zero,mul_zero] at zero
          nlinarith [zero]
        simp [score,all0] at h; exact (he.not_ge h).elim
      · simp
    change P n {ω | ∃ p ∈ patterns (z n) (b n), ε ≤ |score (marks (G n) (e n ω)) (diff p)|} ≤ _
    rw [empty,measure_empty]; exact bot_le
  · apply (measure_mono (fun ω (h : ∃ _, _) ↦ ?_)).trans
      (cutoff (z n) (G n) (e n) (P n) (ind n) (mul_pos (pos_iff_ne_zero.mpr hb) hC) (mgf n) (l n) hl)
    obtain ⟨p,hp,hval⟩ := h
    exact ⟨p,hp,hn.le.trans hval⟩
end P0.IndicatorRate
