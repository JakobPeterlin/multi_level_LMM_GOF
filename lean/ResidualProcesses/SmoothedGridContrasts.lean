import ResidualProcesses.GridContrasts
import ResidualProcesses.QuinticSmoothing

/-! The actual one-sided quintic weight has a strictly positive contrast
on active three-profile cells, uniformly over all scales above a fixed
positive lower bound. -/

open Matrix Finset
open scoped BigOperators

namespace ResidualProcesses
namespace SmoothedGridContrasts

open ThreeProfileDesign PredictionMatrices GridContrasts QuinticSmoothing SmoothSplice

/-- Strictness at every positive argument, including beyond the compact
transition interval, is derived for the implemented quintic. -/
theorem base_lt_one (x : ℝ) (hx : 0 < x) : base x < 1 := by
  by_cases h1 : 1 ≤ x
  · rw [base_eq_zero h1]
    norm_num
  · have hx1 : x < 1 := lt_of_not_ge h1
    have he : base x=polynomial x := by simp [base,splice,not_le.mpr hx,hx1.le]
    rw [he]
    have hp : 0 < x^3*(1+3*(1-x)+6*(1-x)^2) := by positivity
    have hi : polynomial x=1-x^3*(1+3*(1-x)+6*(1-x)^2) := by unfold polynomial; ring
    rw [hi]
    linarith

theorem positive_gap (lam0 δ : ℝ) (hlam : 0 < lam0) (hδ : 0 < δ) :
    0 < 1-sigma lam0 (δ/2) ∧ 1-sigma lam0 (δ/2) ≤ 1 := by
  have h := base_lt_one (lam0*(δ/2)) (by positivity)
  have hb := (base_bounds (lam0*(δ/2))).1
  change 0 < 1-base (lam0*(δ/2)) ∧ 1-base (lam0*(δ/2)) ≤ 1
  constructor <;> linarith

theorem sigma_one_of_nonpos (lam x : ℝ) (hlam : 0 ≤ lam) (hx : x ≤ 0) : sigma lam x=1 :=
  base_eq_one (mul_nonpos_of_nonneg_of_nonpos hlam hx)

/-- The sign of the cell slope does not change this symmetric contrast. -/
theorem triple_contrast_identity (lam B h : ℝ) (hlam : 0 ≤ lam) (hh : 0 ≤ h) :
    sigma lam (-B-h)-2*sigma lam (-h)+sigma lam (B-h)=sigma lam (|B|-h)-1 := by
  rw [sigma_one_of_nonpos lam (-h) hlam (by linarith)]
  by_cases hB : 0 ≤ B
  · rw [abs_of_nonneg hB,sigma_one_of_nonpos lam (-B-h) hlam (by linarith)]
    ring
  · rw [abs_of_neg (lt_of_not_ge hB),sigma_one_of_nonpos lam (B-h) hlam (by linarith)]
    ring

theorem uniform_triple_gap (lam0 lam δ B h : ℝ)
    (hlam0 : 0 < lam0) (hlam : lam0 ≤ lam) (hδ : 0 < δ)
    (hB : δ ≤ |B|) (hh : 0 ≤ h) (hhδ : h ≤ δ/2) :
    sigma lam (-B-h)-2*sigma lam (-h)+sigma lam (B-h) ≤ -(1-sigma lam0 (δ/2)) := by
  rw [triple_contrast_identity lam B h (hlam0.le.trans hlam) hh]
  have harg : lam0*(δ/2) ≤ lam*(|B|-h) := by
    calc
      _ ≤ lam*(δ/2) := mul_le_mul_of_nonneg_right hlam (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (hlam0.le.trans hlam)
  have hc := base_antitone harg
  change sigma lam (|B|-h) ≤ sigma lam0 (δ/2) at hc
  linarith

variable {C : Type*} [Fintype C] [DecidableEq C]

noncomputable def smoothedWeights (s : C → ℕ) (A B : C → ℝ) (lam t : ℝ) (i : Obs s) : ℝ :=
  sigma lam (cellSignal s A B i-t)

theorem smoothed_score_formula (s : C → ℕ) (A B : C → ℝ) (lam t : ℝ) (c : C) :
    contrastScore s (smoothedWeights s A B lam t) c=
      (s c : ℝ)*(sigma lam (-B c-(t-A c))-2*sigma lam (-(t-A c))+
        sigma lam (B c-(t-A c))) := by
  have he : contrastScore s (smoothedWeights s A B lam t) c=
      (s c : ℝ)*(sigma lam (A c-B c-t)-2*sigma lam (A c-t)+sigma lam (A c+B c-t)) := by
    simp [contrastScore,smoothedWeights,cellSignal,contrastProfile,profile,Fin.sum_univ_succ]
    ring
  rw [he]
  have h1 : A c-B c-t = -B c-(t-A c) := by ring
  have h2 : A c-t = -(t-A c) := by ring
  have h3 : A c+B c-t = B c-(t-A c) := by ring
  rw [h1,h2,h3]

/-- The manuscript's within-cell gap holds for the actual repeated
observation vector and every scale at least lambda_0. -/
theorem smoothed_cell_gap (s : C → ℕ) (A B : C → ℝ) (lam0 lam δ t : ℝ) (c : C)
    (hlam0 : 0 < lam0) (hlam : lam0 ≤ lam) (hδ : 0 < δ)
    (hB : δ ≤ |B c|) (ht : A c ≤ t) (htt : t ≤ A c+δ/2) :
    contrastScore s (smoothedWeights s A B lam t) c ≤
      -(s c : ℝ)*(1-sigma lam0 (δ/2)) := by
  rw [smoothed_score_formula]
  have h := mul_le_mul_of_nonneg_left
    (uniform_triple_gap lam0 lam δ (B c) (t-A c) hlam0 hlam hδ hB (by linarith) (by linarith))
    (Nat.cast_nonneg (s c) : (0 : ℝ) ≤ (s c : ℝ))
  nlinarith


noncomputable def indicator (x : ℝ) : ℝ := if x ≤ 0 then 1 else 0

noncomputable def indicatorWeights (s : C → ℕ) (A B : C → ℝ) (t : ℝ) (i : Obs s) : ℝ :=
  indicator (cellSignal s A B i-t)

theorem indicator_triple_contrast (B h : ℝ) (hh : 0 ≤ h) (hB : h < |B|) :
    indicator (-B-h)-2*indicator (-h)+indicator (B-h) = -1 := by
  have hm : -h ≤ 0 := by linarith
  by_cases hsign : 0 ≤ B
  · rw [abs_of_nonneg hsign] at hB
    norm_num [indicator,hm,show -B-h ≤ 0 by linarith,show ¬B-h ≤ 0 by linarith]
  · rw [abs_of_neg (lt_of_not_ge hsign)] at hB
    norm_num [indicator,hm,show ¬-B-h ≤ 0 by linarith,show B-h ≤ 0 by linarith]

/-- Indicator weights use the complete closed jump, including the centre
threshold. Ties therefore retain the required negative contrast. -/
theorem indicator_cell_gap (s : C → ℕ) (A B : C → ℝ) (δ t : ℝ) (c : C)
    (hδ : 0 < δ) (hB : δ ≤ |B c|) (ht : A c ≤ t) (htt : t ≤ A c+δ/2) :
    contrastScore s (indicatorWeights s A B t) c=-(s c : ℝ) := by
  have he : contrastScore s (indicatorWeights s A B t) c=
      (s c : ℝ)*(indicator (A c-B c-t)-2*indicator (A c-t)+indicator (A c+B c-t)) := by
    simp [contrastScore,indicatorWeights,cellSignal,contrastProfile,profile,Fin.sum_univ_succ]
    ring
  have h1 : A c-B c-t = -B c-(t-A c) := by ring
  have h2 : A c-t = -(t-A c) := by ring
  have h3 : A c+B c-t = B c-(t-A c) := by ring
  rw [he,h1,h2,h3,indicator_triple_contrast (B c) (t-A c) (by linarith) (by linarith)]
  ring

variable {τ : Type*} [Fintype τ] [DecidableEq τ]

/-- The exact variance lower bound for the smoothed projected grid, from
actual affine design columns and actual ordering coefficients. -/
theorem smoothed_selected_variance (s : C → ℕ) (hs : ∀ c, 0 < s c) (hn : 0 < size s)
    (D : Matrix (Obs s) τ ℝ) (DA DB : τ → C → ℝ)
    (hD : ∀ i j, D i j=cellSignal s (DA j) (DB j) i)
    (A B : C → ℝ) (lam0 lam δ t : ℝ) (cells : Finset C)
    (hlam0 : 0 < lam0) (hlam : lam0 ≤ lam) (hδ : 0 < δ)
    (hcell : ∀ c ∈ cells, δ ≤ |B c| ∧ A c ≤ t ∧ t ≤ A c+δ/2) :
    (1-sigma lam0 (δ/2))^2/18*(∑ c ∈ cells, weight s c) ≤
      (smoothedWeights s A B lam t ⬝ᵥ
        (GeneralProjection.residualMatrix D *ᵥ smoothedWeights s A B lam t))/size s := by
  apply selected_cell_variance_bound s hs hn D DA DB hD _ cells _
    (positive_gap lam0 δ hlam0 hδ).1.le
  intro c hc
  obtain ⟨hb,ht,htt⟩ := hcell c hc
  exact smoothed_cell_gap s A B lam0 lam δ t c hlam0 hlam hδ hb ht htt

/-- The same geometric inequality for indicators, with their stronger unit
gap; no limiting ordering distribution is involved. -/
theorem indicator_selected_variance (s : C → ℕ) (hs : ∀ c, 0 < s c) (hn : 0 < size s)
    (D : Matrix (Obs s) τ ℝ) (DA DB : τ → C → ℝ)
    (hD : ∀ i j, D i j=cellSignal s (DA j) (DB j) i)
    (A B : C → ℝ) (δ t : ℝ) (cells : Finset C) (hδ : 0 < δ)
    (hcell : ∀ c ∈ cells, δ ≤ |B c| ∧ A c ≤ t ∧ t ≤ A c+δ/2) :
    (1 : ℝ)/18*(∑ c ∈ cells, weight s c) ≤
      (indicatorWeights s A B t ⬝ᵥ
        (GeneralProjection.residualMatrix D *ᵥ indicatorWeights s A B t))/size s := by
  have h := selected_cell_variance_bound s hs hn D DA DB hD
    (indicatorWeights s A B t) cells 1 (by norm_num) (by
      intro c hc
      obtain ⟨hb,ht,htt⟩ := hcell c hc
      rw [indicator_cell_gap s A B δ t c hδ hb ht htt]
      simp)
  simpa using h

end SmoothedGridContrasts
end ResidualProcesses
