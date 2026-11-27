import Paper0.FittedOrderLimit

/-! A fresh reference draw uses the same multiplier vector in the fitted
and oracle paths. The conditional failure probability vanishes in probability
over the fit, even if the threshold events are interpreted as outer events. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped ENNReal
namespace P0.ConditionalFit
open ResidualProcesses QuinticSmoothing FittedQuintic ScoreEnvelope ProjectedScore
variable {D Ω J : Type*} [MeasurableSpace D] [MeasurableSpace Ω] [Fintype J]
  {K : ℕ → Type*} [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]

theorem smooth (P : ℕ → Measure D) (Q : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (Q n)]
    (G : (n:ℕ) → Matrix (Fin n) (K n) ℝ) (e : (n:ℕ) → Ω → Fin n → ℝ)
    (h2 : ∀ n i, MemLp (fun ω ↦ e n ω i) 2 (Q n))
    (iso : ∀ n i j, (∫ ω, e n ω i*e n ω j ∂Q n) = if i=j then 1 else 0)
    (u : (n:ℕ) → ℝ → Fin n → ℝ) (Z : (n:ℕ) → Fin n → J → ℝ)
    (a : ℕ → D → ℝ → J → ℝ) {S B : ℝ} (hS : 0≤S) (hB : 0≤B)
    (hu : ∀ n s t i, |u n s i-u n t i| ≤ S*|s-t|) (hZ : ∀ n i j, |Z n i j| ≤ B)
    (rate : ∀ d>0, Tendsto (fun n ↦ P n {x | ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ j,
      d/(n:ℝ)^(1/6:ℝ) < |a n x t j|}) atTop (𝓝 0))
    {ε η : ℝ} (hε : 0<ε) (hη : 0<η) :
    Tendsto (fun n ↦ P n {x | ENNReal.ofReal η < Q n {ω | ∃ t ∈ Set.Icc (0:ℝ) 1,
      ε < |score (marks (G n) (e n ω)) (fun i ↦ base (u n t i+shift (Z n) (a n x t) i)) -
        score (marks (G n) (e n ω)) (fun i ↦ base (u n t i))|}}) atTop (𝓝 0) := by
  let p : ℝ := Fintype.card J
  let A := 30*B+2*(360*S*B)
  let V := 360*(B^2/2)+2*(60*S*(B^2/2))
  let cost (d : ℝ) := (d*p*A+d^2*p^2*V+60*(p*B)^3*d^3)/ε
  have hc : ContinuousAt cost 0 := by dsimp [cost]; fun_prop
  have hz : cost 0=0 := by simp [cost]
  have near := hc.tendsto.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  rw [hz] at near
  obtain ⟨k,hk⟩ := (near.eventually (gt_mem_nhds hη)).exists
  let d : ℝ := 1/((k:ℝ)+1)
  have hd : 0<d := by dsimp [d]; positivity
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (rate d hd)
    (Eventually.of_forall fun _ ↦ zero_le)
  filter_upwards [eventually_ge_atTop 1] with n hn
  apply measure_mono; intro x hbad; by_contra good
  let v := (n:ℝ)^(1/6:ℝ)
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hv : 1≤v := Real.one_le_rpow hn' (by norm_num)
  have hvpos : 0<v := zero_lt_one.trans_le hv
  have hD : 0≤d/v := div_nonneg hd.le hvpos.le
  have hsmall := div_le_self hd.le hv
  have cube : v^3=Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]; norm_num
  have hrem : 60*(p*B*(d/v))^3*Real.sqrt n=60*(p*B)^3*d^3 := by rw [←cube]; field_simp
  have eq : {ω : Ω | ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ j, d/v < |a n x t j|} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr (fun _ ↦ good)
  have h := SmoothReplacement.uniform_tail (P:=Q n) (G n) (e n) (h2 n) (iso n)
    (u n) (Z n) (fun _ ↦ a n x) hS hB hD hε (hu n) (hZ n)
  rw [eq,measure_empty,zero_add] at h
  apply (not_lt_of_ge (h.trans ?_)) hbad
  apply ENNReal.ofReal_le_ofReal
  change ((d/v)*p*A+(d/v)^2*p^2*V+60*(p*B*(d/v))^3*Real.sqrt n)/ε ≤ η
  rw [hrem]
  apply le_trans _ (le_of_lt (show cost d<η from hk))
  have hp : 0≤p := by dsimp [p]; positivity
  have ha : 0≤A := by dsimp [A]; positivity
  have hV : 0≤V := by dsimp [V]; positivity
  dsimp only [cost]; gcongr
end P0.ConditionalFit
