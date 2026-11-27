import ResidualProcesses.ObservedQuantileRange
import ResidualProcesses.SlopeActivity

/-! Nondegeneracy in probability derived from slope activity, prediction
error and bounded fitted energy, on the actual observation grid. -/

open Matrix Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal

namespace ResidualProcesses
namespace GridLocalisation

open ThreeProfileDesign ObservedGridNondegeneracy SmoothedGridContrasts
  FiniteIntervalBins SlopeActivity ComponentPrediction

variable {C τ : Type*} [Fintype C] [DecidableEq C] [Fintype τ] [DecidableEq τ]

def Nondegenerate (s : C → ℕ) (D : Matrix (Obs s) τ ℝ) (A B : C → ℝ)
    (lam e : ℝ) : Prop :=
  (∃ i : Obs s, e ≤ variance s D (smoothedWeights s A B lam) (cellSignal s A B i)) ∧
    e ≤ (∑ i : Obs s, variance s D (smoothedWeights s A B lam) (cellSignal s A B i))/size s

noncomputable def threshold (M δ lam0 : ℝ) : ℝ :=
  min ((1/4)*(1-QuinticSmoothing.sigma lam0 (δ/2))^2/(36*(gridBins M δ : ℝ)))
    ((1/4 : ℝ)^2*(1-QuinticSmoothing.sigma lam0 (δ/2))^2/(108*(gridBins M δ : ℝ)^2))

theorem threshold_pos (M δ lam0 : ℝ) (hδ : 0 < δ) (hlam0 : 0 < lam0) :
    0 < threshold M δ lam0 := by
  have hd := (positive_gap lam0 δ hlam0 hδ).1
  have hH : (0 : ℝ) < gridBins M δ := by exact_mod_cast grid_bins_pos M δ
  unfold threshold
  positivity

/-- A single deterministic constant works over every scale at least lam0. -/
theorem nondegenerate_on_good_cells (s : C → ℕ) (hs : ∀ c, 0 < s c) (hn : 0 < size s)
    (D : Matrix (Obs s) τ ℝ) (DA DB : τ → C → ℝ)
    (hD : ∀ i j, D i j=cellSignal s (DA j) (DB j) i)
    (A B : C → ℝ) (M δ lam0 lam : ℝ) (hδ : 0 < δ) (hlam0 : 0 < lam0)
    (hlam : lam0 ≤ lam)
    (hmass : 1/4 ≤ mass (weight s) (fun c ↦ |A c| ≤ M ∧ δ < |B c|)) :
    Nondegenerate s D A B lam (threshold M δ lam0) := by
  classical
  let good := univ.filter (fun c ↦ |A c| ≤ M ∧ δ < |B c|)
  have hg : ∀ c ∈ good, |A c| ≤ M ∧ δ ≤ |B c| := by
    intro c hc
    have h := (Finset.mem_filter.mp hc).2
    exact ⟨h.1,h.2.le⟩
  have hw : 1/4 ≤ ∑ c ∈ good, weight s c := by
    rw [mass_eq_sum] at hmass
    simpa only [good,Finset.sum_filter] using hmass
  obtain ⟨⟨i,hi⟩,ha⟩ := smoothed_grid_nondegeneracy s hs hn D DA DB hD A B M δ (1/4)
    lam0 lam hδ (by norm_num) hlam0 hlam good hg hw
  exact ⟨⟨i,(min_le_left _ _).trans hi⟩,(min_le_right _ _).trans ha⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Stochastic grid nondegeneracy for arbitrary fitted scales above a
fixed positive lower bound. Activity and prediction hypotheses are stated
explicitly; no covariance-estimator consistency is assumed. -/
theorem fixed_scale_grid_in_probability (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (c : ℕ → ℕ) (ι : ℕ → Type*) [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (s : (n : ℕ) → Fin (c n) → ℕ)
    (hs : ∀ n j, 0 < s n j) (hn : ∀ n, 0 < size (s n))
    (D : (n : ℕ) → Matrix (Obs (s n)) (ι n) ℝ)
    (DA DB : (n : ℕ) → ι n → Fin (c n) → ℝ)
    (hD : ∀ n i j, D n i j=cellSignal (s n) (DA n j) (DB n j) i)
    (A fitB B : (n : ℕ) → Ω → Fin (c n) → ℝ)
    (hi : ∀ n δ, Integrable (fun ω ↦ mass (weight (s n)) (fun j ↦ |B n ω j| ≤ δ)) (P n))
    (hact : Activity P c (fun n ↦ weight (s n)) B)
    (herr : StochasticBounds.Small P
      (fun n ω ↦ energy (weight (s n)) (fun j ↦ fitB n ω j-B n ω j)))
    (hcenter : StochasticBounds.Bounded P (fun n ω ↦ energy (weight (s n)) (A n ω)))
    (lam0 : ℝ) (hlam0 : 0 < lam0) (lam : ℕ → Ω → ℝ) (hlam : ∀ n ω, lam0 ≤ lam n ω) :
    ∀ η : ℝ, 0 < η → ∃ e : ℝ, 0 < e ∧ ∀ᶠ n in atTop,
      P n {ω | ¬Nondegenerate (s n) (D n) (A n ω) (fitB n ω) (lam n ω) e}<ENNReal.ofReal η := by
  intro η hη
  obtain ⟨δ,M,hδ,hM,hgood⟩ := good_cells_in_probability P c (fun n ↦ weight (s n))
    (fun n j ↦ weight_nonneg _ _) (fun n ↦ weight_sum _ (hn n)) A fitB B hi hact herr hcenter η hη
  refine ⟨threshold M δ lam0,threshold_pos M δ lam0 hδ hlam0,?_⟩
  filter_upwards [hgood] with n hng
  apply lt_of_le_of_lt (measure_mono ?_) hng
  intro ω hω
  change mass (weight (s n)) (fun j ↦ |A n ω j| ≤ M ∧ δ < |fitB n ω j|)<1/4
  by_contra hbad
  exact hω (nondegenerate_on_good_cells (s n) (hs n) (hn n) (D n) (DA n) (DB n)
    (hD n) (A n ω) (fitB n ω) M δ lam0 (lam n ω) hδ hlam0 (hlam n ω) (le_of_not_gt hbad))

/-- The actual implemented relative scale is nondegenerate in probability
from the same activity/prediction inputs and bounded fitted observation
energy. The zero-range fallback is inactive on the localized event. -/
theorem relative_scale_grid_in_probability (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (c : ℕ → ℕ) (ι : ℕ → Type*) [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (s : (n : ℕ) → Fin (c n) → ℕ)
    (hs : ∀ n j, 0 < s n j) (hn : ∀ n, 0 < size (s n))
    (D : (n : ℕ) → Matrix (Obs (s n)) (ι n) ℝ)
    (DA DB : (n : ℕ) → ι n → Fin (c n) → ℝ)
    (hD : ∀ n i j, D n i j=cellSignal (s n) (DA n j) (DB n j) i)
    (A fitB B : (n : ℕ) → Ω → Fin (c n) → ℝ)
    (hi : ∀ n δ, Integrable (fun ω ↦ mass (weight (s n)) (fun j ↦ |B n ω j| ≤ δ)) (P n))
    (hact : Activity P c (fun n ↦ weight (s n)) B)
    (herr : StochasticBounds.Small P
      (fun n ω ↦ energy (weight (s n)) (fun j ↦ fitB n ω j-B n ω j)))
    (hcenter : StochasticBounds.Bounded P (fun n ω ↦ energy (weight (s n)) (A n ω)))
    (henergy : StochasticBounds.Bounded P
      (fun n ω ↦ PredictionMatrices.sqNorm (cellSignal (s n) (A n ω) (fitB n ω))/size (s n)))
    (multiplier : ℝ) (hmult : 0 < multiplier) :
    ∀ η : ℝ, 0 < η → ∃ e : ℝ, 0 < e ∧ ∀ᶠ n in atTop,
      P n {ω | ¬(0 < ObservedQuantileRange.observedInterval (s n) (hn n) (A n ω) (fitB n ω) ∧
        Nondegenerate (s n) (D n) (A n ω) (fitB n ω)
          (multiplier/ObservedQuantileRange.observedInterval (s n) (hn n) (A n ω) (fitB n ω)) e)}
        <ENNReal.ofReal η := by
  classical
  intro η hη
  obtain ⟨δ,M,hδ,hM,hgood⟩ := good_cells_in_probability P c (fun n ↦ weight (s n))
    (fun n j ↦ weight_nonneg _ _) (fun n ↦ weight_sum _ (hn n)) A fitB B hi hact herr hcenter
    (η/2) (by positivity)
  obtain ⟨K,hK,hE⟩ := henergy (η/2) (by positivity)
  let lam0 := multiplier/(80*K+1)
  have hlam0 : 0 < lam0 := by dsimp [lam0]; positivity
  refine ⟨threshold M δ lam0,threshold_pos M δ lam0 hδ hlam0,?_⟩
  filter_upwards [hgood,hE] with n hng hnE
  let Bad := {ω | mass (weight (s n)) (fun j ↦ |A n ω j| ≤ M ∧ δ < |fitB n ω j|)<1/4}
  let Large := {ω | K < ‖PredictionMatrices.sqNorm (cellSignal (s n) (A n ω) (fitB n ω))/size (s n)‖}
  have hsub : {ω | ¬(0 < ObservedQuantileRange.observedInterval (s n) (hn n) (A n ω) (fitB n ω) ∧
        Nondegenerate (s n) (D n) (A n ω) (fitB n ω)
          (multiplier/ObservedQuantileRange.observedInterval (s n) (hn n) (A n ω) (fitB n ω))
          (threshold M δ lam0))} ⊆ Bad ∪ Large := by
    intro ω hω
    by_contra hh
    have hmass : 1/4 ≤ mass (weight (s n)) (fun j ↦ |A n ω j| ≤ M ∧ δ < |fitB n ω j|) := by
      by_contra hb
      exact hh (Or.inl (lt_of_not_ge hb))
    have hbound : PredictionMatrices.sqNorm (cellSignal (s n) (A n ω) (fitB n ω))/size (s n) ≤ K := by
      have hb : ‖PredictionMatrices.sqNorm (cellSignal (s n) (A n ω) (fitB n ω))/size (s n)‖ ≤ K := by
        by_contra hb
        exact hh (Or.inr (lt_of_not_ge hb))
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hb)
    let cells := univ.filter (fun j ↦ |A n ω j| ≤ M ∧ δ < |fitB n ω j|)
    have hslopes : ∀ j ∈ cells, δ ≤ |fitB n ω j| := fun j hj ↦ (Finset.mem_filter.mp hj).2.2.le
    have hw : 1/4 ≤ ∑ j ∈ cells, weight (s n) j := by
      rw [mass_eq_sum] at hmass
      simpa only [cells,Finset.sum_filter] using hmass
    have hr := ObservedQuantileRange.relative_scale_lower (s n) (hn n) (A n ω) (fitB n ω)
      δ hδ cells hslopes hw K multiplier hK.le hmult hbound
    exact hω ⟨hr.1,nondegenerate_on_good_cells (s n) (hs n) (hn n) (D n) (DA n) (DB n)
      (hD n) (A n ω) (fitB n ω) M δ lam0 _ hδ hlam0 hr.2 hmass⟩
  calc
    _ ≤ P n (Bad ∪ Large) := measure_mono hsub
    _ ≤ P n Bad+P n Large := measure_union_le _ _
    _ < ENNReal.ofReal (η/2)+ENNReal.ofReal (η/2) := ENNReal.add_lt_add hng hnE
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- Indicator-scale version, counting every complete closed ordering jump. -/
theorem indicator_grid_in_probability (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (c : ℕ → ℕ) (ι : ℕ → Type*) [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (s : (n : ℕ) → Fin (c n) → ℕ)
    (hs : ∀ n j, 0 < s n j) (hn : ∀ n, 0 < size (s n))
    (D : (n : ℕ) → Matrix (Obs (s n)) (ι n) ℝ)
    (DA DB : (n : ℕ) → ι n → Fin (c n) → ℝ)
    (hD : ∀ n i j, D n i j=cellSignal (s n) (DA n j) (DB n j) i)
    (A fitB B : (n : ℕ) → Ω → Fin (c n) → ℝ)
    (hi : ∀ n δ, Integrable (fun ω ↦ mass (weight (s n)) (fun j ↦ |B n ω j| ≤ δ)) (P n))
    (hact : Activity P c (fun n ↦ weight (s n)) B)
    (herr : StochasticBounds.Small P
      (fun n ω ↦ energy (weight (s n)) (fun j ↦ fitB n ω j-B n ω j)))
    (hcenter : StochasticBounds.Bounded P (fun n ω ↦ energy (weight (s n)) (A n ω)))
    : ∀ η : ℝ, 0 < η → ∃ e : ℝ, 0 < e ∧ ∀ᶠ n in atTop,
      P n {ω | ¬((∃ i : Obs (s n), e ≤ variance (s n) (D n) (indicatorWeights (s n) (A n ω) (fitB n ω))
          (cellSignal (s n) (A n ω) (fitB n ω) i)) ∧
        e ≤ (∑ i : Obs (s n), variance (s n) (D n) (indicatorWeights (s n) (A n ω) (fitB n ω))
          (cellSignal (s n) (A n ω) (fitB n ω) i))/size (s n))}<ENNReal.ofReal η := by
  classical
  intro η hη
  obtain ⟨δ,M,hδ,hM,hgood⟩ := good_cells_in_probability P c (fun n ↦ weight (s n))
    (fun n j ↦ weight_nonneg _ _) (fun n ↦ weight_sum _ (hn n)) A fitB B hi hact herr hcenter η hη
  let H : ℝ := gridBins M δ
  have hH : 0 < H := by dsimp [H]; exact_mod_cast grid_bins_pos M δ
  let e := min ((1/4)/(36*H)) ((1/4 : ℝ)^2/(108*H^2))
  have he : 0 < e := by dsimp [e]; positivity
  refine ⟨e,he,?_⟩
  filter_upwards [hgood] with n hng
  apply lt_of_le_of_lt (measure_mono ?_) hng
  intro ω hω
  change mass (weight (s n)) (fun j ↦ |A n ω j| ≤ M ∧ δ < |fitB n ω j|)<1/4
  by_contra hbad
  have hmass := le_of_not_gt hbad
  let good := univ.filter (fun j ↦ |A n ω j| ≤ M ∧ δ < |fitB n ω j|)
  have hg : ∀ j ∈ good, |A n ω j| ≤ M ∧ δ ≤ |fitB n ω j| := by
    intro j hj
    have h := (Finset.mem_filter.mp hj).2
    exact ⟨h.1,h.2.le⟩
  have hw : 1/4 ≤ ∑ j ∈ good, weight (s n) j := by
    rw [mass_eq_sum] at hmass
    simpa only [good,Finset.sum_filter] using hmass
  obtain ⟨⟨i,hi⟩,ha⟩ := indicator_grid_nondegeneracy (s n) (hs n) (hn n) (D n) (DA n) (DB n)
    (hD n) (A n ω) (fitB n ω) M δ (1/4) hδ (by norm_num) good hg hw
  exact hω ⟨⟨i,(min_le_left _ _).trans hi⟩,(min_le_right _ _).trans ha⟩

end GridLocalisation
end ResidualProcesses
