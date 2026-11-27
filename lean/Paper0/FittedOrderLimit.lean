import Paper0.SmoothReplacement
open MeasureTheory ProbabilityTheory Finset Matrix Filter Topology
open scoped ENNReal BigOperators
namespace P0.FittedOrderLimit
open SmoothReplacement ScoreEnvelope FittedQuintic ProjectedScore ResidualProcesses.QuinticSmoothing
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]

/-- First localize at a fixed multiple of the rate, then let that multiple tend
to zero. The measures may be outer measures on the threshold events. -/
theorem localize (p : ℕ → ℝ≥0∞) (bad : ℝ → ℕ → ℝ≥0∞) (cost : ℝ → ℝ)
    (hc : ContinuousAt cost 0) (hz : cost 0=0)
    (hb : ∀ d>0, Tendsto (bad d) atTop (𝓝 0))
    (bound : ∀ d>0, ∀ᶠ n in atTop, p n ≤ bad d n+ENNReal.ofReal (cost d)) :
    Tendsto p atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  by_cases hi : η=∞
  · simp [hi]
  have hr := ENNReal.toReal_pos hη.ne' hi
  have scale := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  have near := hc.tendsto.comp scale
  rw [hz] at near
  obtain ⟨k,hk⟩ := (near.eventually (gt_mem_nhds (by positivity : 0 < η.toReal/2))).exists
  let d : ℝ := 1/((k:ℝ)+1)
  have hd : 0 < d := by dsimp [d]; positivity
  have hcost : cost d ≤ η.toReal/2 := hk.le
  filter_upwards [bound d hd,(hb d hd).eventually (gt_mem_nhds
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < η.toReal/2)))] with n hn hbad
  calc p n ≤ _ := hn
       _ ≤ ENNReal.ofReal (η.toReal/2)+ENNReal.ofReal (η.toReal/2) :=
         add_le_add hbad.le (ENNReal.ofReal_le_ofReal hcost)
       _ = η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves,
          ENNReal.ofReal_toReal hi]

/-- Uniform fitted-order replacement at the paper's little-o slope rate, for
any isotropic marks and fixed-dimensional affine changes of the quintic input.
The constant-column coefficient may depend on the threshold (relative scales). -/
theorem replacement (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    {K : ℕ → Type*} [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]
    (G : (n : ℕ) → Matrix (Fin n) (K n) ℝ) (e : (n : ℕ) → Ω → Fin n → ℝ)
    (h2 : ∀ n i, MemLp (fun ω ↦ e n ω i) 2 (P n))
    (iso : ∀ n i j, (∫ ω, e n ω i * e n ω j ∂P n) = if i=j then 1 else 0)
    (u : (n : ℕ) → ℝ → Fin n → ℝ) (Z : (n : ℕ) → Fin n → J → ℝ)
    (a : ℕ → Ω → ℝ → J → ℝ) {S B : ℝ} (hS : 0 ≤ S) (hB : 0 ≤ B)
    (hu : ∀ n s t i, |u n s i-u n t i| ≤ S*|s-t|) (hZ : ∀ n i j, |Z n i j| ≤ B)
    (rate : ∀ d>0, Tendsto (fun n ↦ P n {ω | ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ j,
      d/(n:ℝ)^(1/6:ℝ) < |a n ω t j|}) atTop (𝓝 0)) {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun n ↦ P n {ω | ∃ t ∈ Set.Icc (0:ℝ) 1,
      ε < |score (marks (G n) (e n ω)) (fun i ↦ base (u n t i+shift (Z n) (a n ω t) i)) -
           score (marks (G n) (e n ω)) (fun i ↦ base (u n t i))|}) atTop (𝓝 0) := by
  let p : ℝ := Fintype.card J
  let A := 30*B+2*(360*S*B)
  let V := 360*(B^2/2)+2*(60*S*(B^2/2))
  let cost := fun d : ℝ ↦ (d*p*A+d^2*p^2*V+60*(p*B)^3*d^3)/ε
  apply localize _ _ cost (by dsimp [cost]; fun_prop) (by simp [cost]) rate
  intro d hd
  filter_upwards [eventually_ge_atTop 1] with n hn
  let v := (n:ℝ)^(1/6:ℝ)
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hv : 1 ≤ v := Real.one_le_rpow hn' (by norm_num)
  have hp : 0<v := zero_lt_one.trans_le hv
  have cube : v^3=Real.sqrt n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  have hdv : 0 ≤ d/v := div_nonneg hd.le hp.le
  have hsmall : d/v ≤ d := div_le_self hd.le hv
  have hrem : 60*(p*B*(d/v))^3*Real.sqrt n=60*(p*B)^3*d^3 := by
    rw [← cube]; field_simp
  apply (uniform_tail (G n) (e n) (h2 n) (iso n) (u n) (Z n) (a n)
    hS hB hdv hε (hu n) (hZ n)).trans
  apply add_le_add le_rfl
  apply ENNReal.ofReal_le_ofReal
  change ((d/v)*p*A+(d/v)^2*p^2*V+60*(p*B*(d/v))^3*Real.sqrt n)/ε ≤ _
  rw [hrem]
  have ha : 0≤A := by dsimp [A]; positivity
  have hV : 0≤V := by dsimp [V]; positivity
  have hpn : 0≤p := by dsimp [p]; positivity
  dsimp only [cost]; gcongr
end P0.FittedOrderLimit
