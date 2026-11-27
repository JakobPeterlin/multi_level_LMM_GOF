import Paper0.ReferenceMoments
import ResidualProcesses.RandomInterceptVerification
import ResidualProcesses.OrderingReplacementSmooth

/-! Uniform moment bound for a one-parameter family of projected scores.
A mesh of n+1 intervals suffices. Expected absolute increments sum to a
constant, and pathwise interpolation also covers a threshold chosen from
the same observations. The parameter interval is rescaled to [0,1]. -/
open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped BigOperators ENNReal
namespace P0.ScoreEnvelope

def score {n : ℕ} (r w : Fin n → ℝ) : ℝ := ∑ i, w i * r i

theorem score_sub {n : ℕ} (r v w : Fin n → ℝ) :
    score r v - score r w = score r (fun i ↦ v i - w i) := by
  simp [score, sub_mul, sum_sub_distrib]

theorem abs_score_le {n : ℕ} (r w : Fin n → ℝ) {B : ℝ} (h : ∀ i, |w i| ≤ B) :
    |score r w| ≤ B * ∑ i, |r i| := by
  unfold score
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i _ ↦ by rw [abs_mul]; gcongr; exact h i

noncomputable def mesh (n k : ℕ) : ℝ := (k : ℝ) / (n+1)

theorem mesh_step (n k : ℕ) : |mesh n (k+1) - mesh n k| = 1/((n:ℝ)+1) := by
  rw [mesh, mesh, Nat.cast_add, Nat.cast_one, ← sub_div]
  simp [abs_of_pos (show (0:ℝ) < n+1 by positivity)]

noncomputable def envelope {n : ℕ} (r : Fin n → ℝ) (w : ℝ → Fin n → ℝ) (L : ℝ) : ℝ :=
  |score r (w 0)| +
  (∑ k ∈ range (n+1), |score r (w (mesh n (k+1))) - score r (w (mesh n k))|) +
  L / (n+1) * ∑ i, |r i|

theorem prefix_le (f : ℕ → ℝ) {k m : ℕ} (hk : k ≤ m) :
    |f k| ≤ |f 0| + ∑ j ∈ range m, |f (j+1)-f j| := by
  have h : |f k| ≤ |f 0| + ∑ j ∈ range k, |f (j+1)-f j| := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      linarith [ih (by omega), abs_sub_abs_le_abs_sub (f (k+1)) (f k)]
  exact h.trans (add_le_add_right (sum_le_sum_of_subset_of_nonneg
    (range_mono hk) (fun _ _ _ ↦ abs_nonneg _)) _)

theorem score_le_envelope {n : ℕ} (r : Fin n → ℝ) (w : ℝ → Fin n → ℝ)
    {L t : ℝ} (hL : 0 ≤ L) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (lip : ∀ s u i, |w s i - w u i| ≤ L * |s-u|) :
    |score r (w t)| ≤ envelope r w L := by
  let m : ℝ := n+1
  have hm : 0 < m := by dsimp [m]; positivity
  let k := ⌊t*m⌋₊
  have hk : k ≤ n+1 := by
    apply Nat.floor_le_of_le
    simpa [m] using mul_le_mul_of_nonneg_right ht.2 hm.le
  have hf : (k:ℝ) ≤ t*m := Nat.floor_le (mul_nonneg ht.1 hm.le)
  have hf' : t*m < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hnear : |t - mesh n k| ≤ 1/m := by
    change |t-(k:ℝ)/m| ≤ 1/m
    rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hm).mpr hf))]
    have := (lt_div_iff₀ hm).2 hf'
    rw [add_div] at this
    linarith
  have hnear' : ∀ i, |w t i - w (mesh n k) i| ≤ L/m := fun i ↦
    (lip _ _ i).trans (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hnear hL)
  have h1 := abs_score_le r _ hnear'
  rw [← score_sub] at h1
  have h2 := prefix_le (fun j ↦ score r (w (mesh n j))) hk
  simp only [mesh, Nat.cast_zero, zero_div] at h2
  unfold envelope
  dsimp [mesh, m] at *
  linarith [abs_sub_abs_le_abs_sub (score r (w t)) (score r (w ((k:ℝ)/(n+1))))]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Absolute first moments from second moments. -/
theorem abs_mean_of_energy {X : Ω → ℝ} (h : MemLp X 2 P) {C : ℝ} (hC : 0 ≤ C)
    (h2 : (∫ ω, X ω ^ 2 ∂P) ≤ C^2) : (∫ ω, |X ω| ∂P) ≤ C := by
  have v := variance_nonneg (fun ω ↦ |X ω|) P
  have ha : MemLp (fun ω ↦ |X ω|) 2 P := by simpa [Real.norm_eq_abs] using h.norm
  rw [variance_eq_sub ha] at v
  simp only [Pi.pow_apply, sq_abs] at v
  nlinarith

/-- A contraction of isotropic noise gives the normalized score bound used
for the entire curve, including its derivative scores. -/
theorem projected_energy {n : ℕ} {K : Type*} [Fintype K] [DecidableEq K]
    (G : Matrix (Fin n) K ℝ) (e : Ω → Fin n → ℝ)
    (h2 : ∀ i, MemLp (fun ω ↦ e ω i) 2 P)
    (iso : ∀ i j, (∫ ω, e ω i * e ω j ∂P) = if i=j then 1 else 0)
    (w : Fin n → ℝ) :
    (∫ ω, (score (e ω) (ResidualProcesses.GeneralProjection.residualMatrix G *ᵥ w))^2 ∂P)
      ≤ ∑ i, w i^2 := by
  rw [show (fun ω ↦ score (e ω) (ResidualProcesses.GeneralProjection.residualMatrix G *ᵥ w)^2)
    = (fun ω ↦ ProfileValidity.contrast (ResidualProcesses.GeneralProjection.residualMatrix G *ᵥ w) (e ω)^2) from rfl]
  rw [ReferenceMoments.isotropic_contrast e h2 iso]
  exact ResidualProcesses.RandomInterceptVerification.residual_sum_sq_le G w

/-- Mean of the mesh envelope from first-moment bounds for deterministic
contrasts. No independence between the selected threshold and marks is used. -/
theorem envelope_mean {n : ℕ} (r : Ω → Fin n → ℝ)
    (hr : ∀ i, Integrable (fun ω ↦ r ω i) P)
    (moment : ∀ (v : Fin n → ℝ) (b : ℝ), 0 ≤ b → (∀ i, |v i| ≤ b) →
      (∫ ω, |score (r ω) v| ∂P) ≤ b)
    (w : ℝ → Fin n → ℝ) {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    (atZero : ∀ i, |w 0 i| ≤ A)
    (lip : ∀ s u i, |w s i - w u i| ≤ L * |s-u|)
    (coord : ∀ i, (∫ ω, |r ω i| ∂P) ≤ 1) :
    Integrable (fun ω ↦ envelope (r ω) w L) P ∧
      (∫ ω, envelope (r ω) w L ∂P) ≤ A + 2*L := by
  have sint (v : Fin n → ℝ) : Integrable (fun ω ↦ score (r ω) v) P :=
    integrable_finsetSum _ fun i _ ↦ (hr i).const_mul _
  let inc (k : ℕ) (ω : Ω) := score (r ω) (w (mesh n (k+1))) - score (r ω) (w (mesh n k))
  have iint (k) : Integrable (fun ω ↦ |inc k ω|) P := ((sint _).sub (sint _)).abs
  have ibound (k) : (∫ ω, |inc k ω| ∂P) ≤ L / (n+1) := by
    simp only [inc, score_sub]
    apply moment _ _ (by positivity)
    intro i
    simpa [mesh_step, div_eq_mul_inv] using lip (mesh n (k+1)) (mesh n k) i
  have rint := integrable_finsetSum (univ : Finset (Fin n)) fun i _ ↦ (hr i).abs
  have esum : (∑ i, ∫ ω, |r ω i| ∂P) ≤ (n:ℝ) := by
    simpa using sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ ↦ coord i)
  have isum : (∑ k ∈ range (n+1), ∫ ω, |inc k ω| ∂P) ≤ L := by
    calc _ ≤ ∑ _k ∈ range (n+1), L/((n:ℝ)+1) := sum_le_sum fun k _ ↦ ibound k
         _ = L := by simp; field_simp
  have st := integrable_finsetSum (range (n+1)) (fun k _ ↦ iint k)
  have term := rint.const_mul (L / ((n:ℝ)+1))
  refine ⟨(((sint (w 0)).abs.add st).add term), ?_⟩
  change (∫ ω, |score (r ω) (w 0)| + (∑ k ∈ range (n+1), |inc k ω|) +
      L / (n+1) * ∑ i, |r ω i| ∂P) ≤ _
  rw [integral_add (f := fun ω ↦ |score (r ω) (w 0)| + ∑ k ∈ range (n+1), |inc k ω|) ((sint (w 0)).abs.add st) term, integral_add (sint (w 0)).abs st,
      integral_finsetSum _ (fun k _ ↦ iint k), integral_const_mul,
      integral_finsetSum _ (fun i _ ↦ (hr i).abs)]
  have hrest := mul_le_mul_of_nonneg_left esum (show 0 ≤ L / (n+1) by positivity)
  have hrem : L / ((n:ℝ)+1) * n ≤ L := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith [moment (w 0) A hA atZero]

end P0.ScoreEnvelope
