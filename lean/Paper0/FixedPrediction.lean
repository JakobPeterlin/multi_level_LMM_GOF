import Paper0.FixedPathLimit
import Paper0.EmpiricalPercentile

/-! The affine fit used by Theorem 2 comes from the estimated slopes,
for fixed scales and inverse empirical percentile ranges. Thresholds are
written as start + width*t, t in [0,1]. No fitted intercept enters. -/
open MeasureTheory Filter Topology Finset Matrix
open scoped ENNReal
namespace P0.FixedPrediction
open SmoothFamily OracleExperiments FixedPathLimit SlopeArguments
variable {J H Ω : Type*} [MetricSpace J] [Fintype J] [Nonempty J] [Fintype H]
  [MeasurableSpace Ω] {P : ℕ → Measure Ω}
  {κ : ℕ → Type*} [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]

inductive Scale where
  | fixed (c : ℝ)
  | relative (c : ℝ)

noncomputable def Scale.atRange : Scale → ℝ → ℝ
  | .fixed c, _ => c
  | .relative c, r => c/r

def prediction {n : ℕ} (Z : Fin n → H → ℝ) (g : H → ℝ) (i : Fin n) := ∑ h, Z i h*g h

/-- On a neighbourhood of the oracle range all actual argument coefficients
are Lipschitz in the slope error. Both fitted and oracle bandwidths may vary. -/
private theorem coefficient_bound (scale : Scale) (g g' : H → ℝ) {r r' t u V T B d : ℝ}
    (hu : 0 < u) (hr : 2*u ≤ r) (hr' : |r'-r| ≤ B*d) (hd : 0≤d) (hB : 0≤B)
    (near : B*d ≤ u) (hg : ∀ h, |g h|≤V) (hg' : ∀ h, |g' h-g h| ≤ d)
    (ht : |t| ≤ T) (hV : 0 ≤ V) (hT : 0 ≤ T) :
    let c := match scale with | .fixed z | .relative z => |z|
    ∀ h, |coefficient g g' (scale.atRange r) (scale.atRange r') t h| ≤
      (c+c/u+B*c/u^2*(V+T))*d := by
  cases scale with
  | fixed c =>
    dsimp only; intro h
    have hpos : 0 ≤ |c|/u+B*|c|/u^2*(V+T) := by positivity
    cases h with
    | none => simp only [coefficient,Scale.atRange,sub_self,neg_zero,zero_mul,abs_zero]; positivity
    | some h =>
      change |c*g' h-c*g h|≤_
      rw [← mul_sub,abs_mul]
      nlinarith [mul_le_mul_of_nonneg_left (hg' h) (abs_nonneg c),mul_nonneg hpos hd]
  | relative c =>
    dsimp only; intro h
    have hrp : u ≤ r' := by linarith [(abs_le.mp hr').1]
    have nearScale := RelativeOrder.scale_error c hu hrp (by linarith : u≤r)
    have diff : |c/r'-c/r| ≤ (B*|c|/u^2)*d := by
      calc _ ≤ (|c|/u^2)*(B*d) := nearScale.trans (mul_le_mul_of_nonneg_left hr' (by positivity))
           _ = _ := by ring
    have mag : |c/r'| ≤ |c|/u := by
      rw [abs_div,abs_of_pos (hu.trans_le hrp)]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hu hrp
    cases h with
    | none =>
      change |-(c/r'-c/r)*t|≤_
      rw [abs_mul,abs_neg]
      have a := mul_le_mul diff ht (abs_nonneg t) (mul_nonneg (by positivity) hd)
      nlinarith [mul_nonneg (abs_nonneg c) hd,mul_nonneg (div_nonneg (abs_nonneg c) hu.le) hd,
        mul_nonneg (mul_nonneg (by positivity : 0≤B*|c|/u^2) hV) hd]
    | some j =>
      change |(c/r')*g' j-(c/r)*g j|≤_
      rw [show (c/r')*g' j-(c/r)*g j=(c/r')*(g' j-g j)+(c/r'-c/r)*g j by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      have a := mul_le_mul mag (hg' j) (abs_nonneg _) (div_nonneg (abs_nonneg _) hu.le)
      have b := mul_le_mul diff (hg j) (abs_nonneg _) (mul_nonneg (by positivity) hd)
      nlinarith [mul_nonneg (abs_nonneg c) hd,mul_nonneg (mul_nonneg (by positivity : 0≤B*|c|/u^2) hT) hd]

/-- Construct the complete fitted family directly from the slopes. The
range input is a finite-sample functional with the deterministic stability
of two empirical percentiles. It need only be positive eventually at the oracle. -/
noncomputable def fit (D : Design J κ) (Z : (n:ℕ) → Fin n → H → ℝ)
    (g : H → ℝ) (gh : ℕ → Ω → H → ℝ) (sc : J → Scale)
    (span : (n:ℕ) → (Fin n → ℝ) → ℝ) (start width : ℝ)
    (B V u : ℝ) (hB : 0 ≤ B) (hV : 0 ≤ V) (hu : 0 < u)
    (hz : ∀ n i h, |Z n i h|≤B) (hg : ∀ j, |g j|≤V)
    (stable : ∀ n (x y : Fin n → ℝ) (d : ℝ), 0≤d → (∀ i, |y i-x i|≤d) →
      |span n y-span n x|≤2*d)
    (positive : ∀ᶠ n in atTop, 2*u ≤ span n (prediction (Z n) g))
    (hoff : ∀ n j i, D.offset n j i = (sc j).atRange (span n (prediction (Z n) g)) *
      (prediction (Z n) g i-start))
    (hsl : ∀ n j, D.slope n j = -((sc j).atRange (span n (prediction (Z n) g)))*width)
    (rate : ∀ d>0, Tendsto (fun n ↦ P n {x | ∃ h, d/(n:ℝ)^(1/6:ℝ) < |gh n x h-g h|}) atTop (𝓝 0)) :
    Fit P D (Option H) := by
  let r n := span n (prediction (Z n) g)
  let rh n ω := span n (prediction (Z n) (gh n ω))
  let l n j := (sc j).atRange (r n)
  let lh n ω j := (sc j).atRange (rh n ω)
  let τ (t : ℝ) := start+width*t
  let U := 2*(Fintype.card H:ℝ)*B
  have hU : 0≤U := by dsimp [U]; positivity
  refine ⟨fun n ω j i ↦ lh n ω j*(prediction (Z n) (gh n ω) i-start),
    fun n ω j ↦ -(lh n ω j)*width, fun n ↦ row (Z n), ⟨max B 1,by positivity,?_⟩,
    fun n ω j t ↦ coefficient g (gh n ω) (l n j) (lh n ω j) (τ t),?_,?_⟩
  · intro n i h; cases h with
    | none => simpa only [SlopeArguments.row,abs_one] using (le_max_right B (1:ℝ))
    | some h => exact (hz n i h).trans (le_max_left _ _)
  · intro n ω j t i
    have ha := actual_shift (Z n) g (gh n ω) (l n j) (lh n ω j) (τ t) i
    rw [hoff,hsl]; dsimp only [prediction,τ] at *
    change lh n ω j*(_-start)+ -(lh n ω j)*width*t =
      l n j*(_-start)+ -(l n j)*width*t+_
    linarith only [ha]
  · intro j d hd
    let c := match sc j with | .fixed z | .relative z => |z|
    have hc : 0 ≤ c := by dsimp [c]; split <;> positivity
    let T := |start|+|width|
    have hT : 0≤T := by dsimp [T]; positivity
    let C := c+c/u+U*c/u^2*(V+T)
    have hC : 0≤C := by dsimp [C]; positivity
    let a := min (u/(U+1)) (d/(C+1))
    have ha : 0<a := lt_min (div_pos hu (by positivity)) (div_pos hd (by positivity))
    have h1 : U*a ≤ u := by
      have := (le_div_iff₀ (by positivity : 0<U+1)).mp (min_le_left (u/(U+1)) (d/(C+1)))
      nlinarith
    have h2 : C*a ≤ d := by
      have := (le_div_iff₀ (by positivity : 0<C+1)).mp (min_le_right (u/(U+1)) (d/(C+1)))
      nlinarith
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (rate a ha)
      (Eventually.of_forall fun _ ↦ zero_le)
    filter_upwards [positive,eventually_ge_atTop 1] with n hpos hn
    apply measure_mono; rintro ω ⟨t,ht,k,hk⟩; by_contra! hbad
    simp only [Set.mem_ofPred_eq,not_exists,not_lt] at hbad
    let v := (n:ℝ)^(1/6:ℝ)
    have hv : 1 ≤ v := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    have hav : 0 ≤ a/v := div_nonneg ha.le (by linarith)
    have near := stable n (prediction (Z n) g) (prediction (Z n) (gh n ω)) _ (by positivity : 0 ≤ (Fintype.card H:ℝ)*(B*(a/v)))
      (fun i ↦ predictor_error _ g _ (hz n i) hbad)
    have hr : |rh n ω-r n| ≤ U*(a/v) := by dsimp [U]; linarith only [near]
    have ht' : |τ t| ≤ T := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (by simpa [abs_of_nonneg ht.1] using ht.2)
    have bound := coefficient_bound (sc j) g (gh n ω) hu hpos hr hav hU
      ((mul_le_mul_of_nonneg_left (div_le_self ha.le hv) hU).trans h1) hg hbad ht' hV hT k
    change |coefficient _ _ _ _ _ _| ≤ C*(a/v) at bound
    apply (not_lt_of_ge (bound.trans ?_)) hk
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h2 (by positivity)

end P0.FixedPrediction
