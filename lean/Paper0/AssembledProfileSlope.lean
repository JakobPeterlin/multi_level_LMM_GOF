import Paper0.AssembledProfileFitted

/-! **Theorem `thm:whole-profile`: the fitted slope has the true sign.**

The fixed effects are a GLS estimate at a random-intercept working covariance
`v I + Z D Zᵀ` with arbitrary (possibly data-dependent) `v ≠ 0` and `D`
(`IsGLS`: the two normal equations).  `slope_decomposition` derives the
per-profile decomposition `β̂₁ = β₁ + m⁻¹ Σ_g x_cᵀ u_g/‖x_c‖²` from
`P0.ProfileFit.gls_slope`, `P0.ProfileFit.inverse_eigen` and
`P0.RepeatedLayout.working_covariance`; `slope_positive` derives the input
`hs` of `P0.ProfileFittedRanks.transfer` from independence, centring and
bounded fourth moments of the profiles and `β₁ > 0`, through
`P0.ProfileFit.slope_sign` (Chebyshev's inequality). -/
open MeasureTheory ProbabilityTheory Filter Topology Finset Matrix
open scoped ENNReal
namespace P0.AssembledProfileSlope
open ResidualProcesses ProfileScores ProfileValidity WholeProfile AssembledProfile
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {d : ℕ} {n : ℕ} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- Fixed-effect columns (intercept, covariate) of the layout. -/
def fixedDesign (x : Fin d → ℝ) (n : ℕ) : Matrix (Fin n × Fin d) Bool ℝ :=
  fun p j ↦ RepeatedLayout.localDesign x p.2 j

/-- Group-intercept columns `Z`, constant within each profile. -/
def loadMatrix (load : Fin n → Λ → ℝ) : Matrix (Fin n × Fin d) Λ ℝ := fun p l ↦ load p.1 l

/-- Random-intercept working covariance `v I + Z D Zᵀ`. -/
def working (load : Fin n → Λ → ℝ) (v : ℝ) (D : Matrix Λ Λ ℝ) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  v • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) + loadMatrix (d := d) load * D *
    (loadMatrix (d := d) load).transpose

/-- `β` is the GLS estimate of the fixed effects at the working covariance
`v I + Z D Zᵀ`: `Xᵀ V⁻¹ (y - X β) = 0`. -/
def IsGLS (x : Fin d → ℝ) (load : Fin n → Λ → ℝ) (y : Fin n × Fin d → ℝ) (v : ℝ)
    (D : Matrix Λ Λ ℝ) (β : Bool → ℝ) : Prop :=
  v ≠ 0 ∧ IsUnit (working (d := d) load v D).det ∧
    (fixedDesign x n).transpose *ᵥ ((working (d := d) load v D)⁻¹ *ᵥ (y - fixedDesign x n *ᵥ β)) = 0

noncomputable def mean (x : Fin d → ℝ) : ℝ := (∑ h, x h)/d

/-- The within-profile slope contrast `x_c/‖x_c‖²`. -/
noncomputable def slopeContrast (x : Fin d → ℝ) (h : Fin d) : ℝ :=
  (x h - mean x)/∑ k, (x k - mean x)^2

/-- **Per-profile decomposition of the GLS slope.** -/
theorem slope_decomposition (x : Fin d → ℝ) {i j : Fin d} (hx : x i ≠ x j) (hn : 0 < n)
    (load : Fin n → Λ → ℝ) (β₀ β₁ : ℝ) (c : Λ → ℝ) (u : Fin n × Fin d → ℝ) (v : ℝ)
    (D : Matrix Λ Λ ℝ) (β : Bool → ℝ)
    (fit : IsGLS x load (RepeatedLayout.design x load *ᵥ coefficients β₀ β₁ c + u) v D β) :
    β true = β₁ + (n:ℝ)⁻¹ * ∑ g, contrast (slopeContrast x) (fun h ↦ u (g,h)) := by
  obtain ⟨hv, hdet, normal⟩ := fit
  set y := RepeatedLayout.design x load *ᵥ coefficients β₀ β₁ c + u
  set m := mean x
  set xd : Fin d → ℝ := fun h ↦ x h - m
  set S := ∑ k, (x k - m)^2
  have hdpos : (0:ℝ) < d := by exact_mod_cast i.pos
  have hxd : ∑ h, xd h = 0 := by
    simp only [xd, m, mean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  have hS : 0 < S := by
    apply lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    intro h0
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (x k - m))).mp h0.symm
    have hi' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (hz i (Finset.mem_univ _))
    have hj' := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (hz j (Finset.mem_univ _))
    exact hx (by linarith)
  let xc : Fin n × Fin d → ℝ := fun p ↦ xd p.2
  set r := y - fixedDesign x n *ᵥ β
  set W := (working (d := d) load v D)⁻¹
  set w := W *ᵥ r
  have n0 := congrFun normal false
  have n1 := congrFun normal true
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, fixedDesign,
    RepeatedLayout.localDesign, Pi.zero_apply] at n0 n1
  simp only [Bool.false_eq_true, if_false, if_true, one_mul] at n0 n1
  have normal' : xc ⬝ᵥ (W *ᵥ ((r - (β₁ - β true) • xc - u) + (β₁ - β true) • xc + u)) = 0 := by
    rw [show (r - (β₁ - β true) • xc - u) + (β₁ - β true) • xc + u = r by abel]
    change ∑ p, (x p.2 - m) * w p = 0
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (∑ p, x p.2 * w p) - m * ∑ p, w p = 0
    rw [n1, n0]; ring
  let κ : Fin n → ℝ := fun g ↦ β₀ - β false + (β₁ - β true) * m + ∑ l, load g l * c l
  have hbv : ∀ p, (r - (β₁ - β true) • xc - u) p = κ p.1 := by
    intro p
    simp only [r, y, xc, xd, κ, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, RepeatedLayout.design, fixedDesign, RepeatedLayout.localDesign,
      coefficients, Fintype.sum_sum_type, Fintype.sum_bool, Sum.elim_inl, Sum.elim_inr,
      Bool.false_eq_true, if_false, if_true]
    ring
  have hb : xc ⬝ᵥ (r - (β₁ - β true) • xc - u) = 0 := by
    simp only [dotProduct, hbv, xc]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.sum_mul, hxd, zero_mul, Finset.sum_const_zero]
  have htr : (working (d := d) load v D).transpose = working (d := d) load v D.transpose := by
    simp [working, Matrix.transpose_mul, Matrix.mul_assoc]
  have hdet' : IsUnit (working (d := d) load v D.transpose).det := by
    rw [← htr, Matrix.det_transpose]; exact hdet
  have eig : W.transpose *ᵥ xc = v⁻¹ • xc := by
    rw [Matrix.transpose_nonsing_inv, htr]
    apply ProfileFit.inverse_eigen _ _ xc v hv (Matrix.nonsing_inv_mul _ hdet')
    have h := RepeatedLayout.working_covariance xd hxd load D.transpose v
    exact h
  have hxx : xc ⬝ᵥ xc = n * S := by
    simp only [dotProduct, xc, xd]
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_const, sq, S]
  have hxu : xc ⬝ᵥ u = ∑ g, ∑ h, xd h * u (g,h) := by
    simp only [dotProduct, xc]; rw [Fintype.sum_prod_type]
  have hnS : (n:ℝ) * S ≠ 0 := by positivity
  have hg := ProfileFit.gls_slope W xc (r - (β₁ - β true) • xc - u) u β₁ (β true) v⁻¹
    (inv_ne_zero hv) (by rw [hxx]; exact hnS) hb eig normal'
  rw [hxx, hxu] at hg
  have hsum : ∑ g, contrast (slopeContrast x) (fun h ↦ u (g,h)) =
      (∑ g, ∑ h, xd h * u (g,h)) / S := by
    simp only [contrast, slopeContrast, Finset.sum_div]
    apply Finset.sum_congr rfl; intro g _; apply Finset.sum_congr rfl; intro h _
    simp only [xd, m, S]; ring
  rw [hsum]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hnS] at hg
  field_simp
  linarith

/-- **`hs` from the printed assumptions.** Independent centred profiles with
bounded fourth moments, a positive true slope and a GLS fit at any random-
intercept working covariance: the probability of a nonpositive fitted slope
tends to zero. -/
theorem slope_positive {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : ℕ → Type*} [∀ n, Fintype (L n)] [∀ n, DecidableEq (L n)]
    (U : Rows Ω (Fin d)) (hm : ∀ n g, Measurable (U n g))
    (hi : ∀ n, iIndepFun (U n) P) (hc : ∀ n g h, (∫ ω, U n g ω h ∂P) = 0)
    (moments : ∀ t : Fin d → ℝ, ∃ M : ℝ, ∀ n g,
      Integrable (fun ω ↦ |contrast t (U n g ω)|^4) P ∧ (∫ ω, |contrast t (U n g ω)|^4 ∂P) ≤ M)
    (x : Fin d → ℝ) {i j : Fin d} (hx : x i ≠ x j) (load : ∀ n, Fin n → L n → ℝ)
    (β₀ β₁ : ℝ) (hβ : 0 < β₁) (c : ∀ n, Ω → L n → ℝ)
    (v : ℕ → Ω → ℝ) (D : ∀ n, Ω → Matrix (L n) (L n) ℝ) (bhat : ℕ → Ω → Bool → ℝ)
    (fit : ∀ n ω, IsGLS x (load n) (response x load β₀ β₁ c U n ω) (v n ω) (D n ω) (bhat n ω)) :
    Tendsto (fun n ↦ P.real {ω | bhat n ω true ≤ 0}) atTop (𝓝 0) := by
  set t := slopeContrast x
  obtain ⟨M, hM⟩ := moments t
  let Z : (n : ℕ) → Fin n → Ω → ℝ := fun n g ω ↦ contrast t (U n g ω)
  have hZm n g : Measurable (Z n g) := Finset.measurable_sum _
    (fun h _ ↦ ((measurable_pi_apply h).comp (hm n g)).const_mul _)
  obtain ⟨-, -, -, h2U, -⟩ := ProfileDesign.projected_inputs (1 : Matrix (Fin d) (Fin d) ℝ) U hm hi
    hc moments
  have hlow n g := lower_moment (hZm n g) (hM n g).1 2 (by decide)
  have h2 n g : MemLp (Z n g) 2 P :=
    (memLp_two_iff_integrable_sq (hZm n g).aestronglyMeasurable).mpr
      (by simpa only [sq_abs] using (hlow n g).1)
  have hiZ n : iIndepFun (Z n) P :=
    (hi n).comp (fun _ z ↦ contrast t z) (fun _ ↦ Finset.measurable_sum _
      (fun h _ ↦ (measurable_pi_apply h).const_mul _))
  have hcZ n g : ∫ ω, Z n g ω ∂P = 0 := by
    simp only [Z, contrast]
    rw [integral_finsetSum _ (fun h _ ↦ ((h2U n g h).integrable (by norm_num)).const_mul _)]
    simp [integral_const_mul, hc]
  have hv n g : Var[Z n g;P] ≤ 1 + M := by
    refine (variance_le_expectation_sq (hZm n g).aestronglyMeasurable).trans ?_
    have e : (fun ω ↦ Z n g ω ^ 2) = fun ω ↦ |Z n g ω| ^ 2 := by funext ω; rw [sq_abs]
    simp only [Pi.pow_apply]
    rw [e]
    linarith [(hlow n g).2, (hM n g).2]
  have sign := ProfileFit.slope_sign P Z h2 hiZ hcZ (1+M) hv β₁ hβ
  have hreal : Tendsto (fun n : ℕ ↦ (P {ω | β₁ + (n:ℝ)⁻¹ * ∑ g, Z n g ω ≤ 0}).toReal) atTop
      (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp sign
    rw [ENNReal.toReal_zero] at h
    exact h
  refine hreal.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (P _).toReal = (P _).toReal
  congr 2
  ext ω
  simp only [Set.mem_setOf_eq]
  rw [slope_decomposition x hx hn (load n) β₀ β₁ (c n ω) (fun p ↦ U n p.1 ω p.2) (v n ω) (D n ω)
    (bhat n ω) (fit n ω)]

end P0.AssembledProfileSlope
