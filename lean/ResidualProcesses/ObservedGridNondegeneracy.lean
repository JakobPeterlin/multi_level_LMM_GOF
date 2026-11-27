import ResidualProcesses.FiniteIntervalBins

/-! End-to-end deterministic nondegeneracy on the observed three-profile
grid. Arbitrary cell weights, repeated values and indicator ties are retained. -/

open Matrix Finset
open scoped BigOperators

namespace ResidualProcesses
namespace ObservedGridNondegeneracy

open ThreeProfileDesign WeightedGridMass FiniteIntervalBins
  SmoothedGridContrasts GeneralProjection

variable {C τ : Type*} [Fintype C] [DecidableEq C] [Fintype τ] [DecidableEq τ]

/-- The full observation average contains each cell centre with one third
of its cell weight. All other contributions are nonnegative. -/
theorem midpoint_average_lower (s : C → ℕ) (hn : 0 < size s) (A B : C → ℝ)
    (V : ℝ → ℝ) (hV : ∀ t, 0 ≤ V t) (cells : Finset C) :
    (∑ c ∈ cells, weight s c*V (A c))/3 ≤
      (∑ i : Obs s, V (cellSignal s A B i))/size s := by
  have he : (∑ i : Obs s, V (cellSignal s A B i))=
      ∑ c, (s c : ℝ)*(V (A c-B c)+V (A c)+V (A c+B c)) := by
    simp only [Fintype.sum_sigma,Fintype.sum_prod_type,cellSignal]
    apply Finset.sum_congr rfl
    intro c hc
    simp [profile,Fin.sum_univ_succ,sub_eq_add_neg]
    ring
  have hlo : (∑ c ∈ cells, (s c : ℝ)*V (A c)) ≤
      ∑ c, (s c : ℝ)*(V (A c-B c)+V (A c)+V (A c+B c)) := by
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ cells)
      (fun c _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hV _)))
    apply Finset.sum_le_sum
    intro c hc
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith [hV (A c-B c),hV (A c+B c)]
  have hid : (∑ c ∈ cells, weight s c*V (A c))/3=
      (∑ c ∈ cells, (s c : ℝ)*V (A c))/size s := by
    simp only [Finset.sum_div,weight]
    apply Finset.sum_congr rfl
    intro c hc
    ring
  rw [hid,he]
  exact div_le_div_of_nonneg_right hlo hn.le

/-- The finite binning and observed-grid counting assembly. Its local
variance premise is discharged below for the actual smoothing weights. -/
theorem grid_bounds_from_contrasts (s : C → ℕ) (hs : ∀ c, 0 < s c)
    (hn : 0 < size s) (A B : C → ℝ) (M δ ρ a : ℝ)
    (hδ : 0 < δ) (hρ : 0 < ρ) (ha : 0 ≤ a)
    (good : Finset C) (hgood : ∀ c ∈ good, |A c| ≤ M ∧ δ ≤ |B c|)
    (hmass : ρ ≤ ∑ c ∈ good, weight s c)
    (V : ℝ → ℝ) (hV : ∀ t, 0 ≤ V t)
    (hlocal : ∀ (t : ℝ) (cells : Finset C), cells ⊆ good →
      (∀ c ∈ cells, A c ≤ t ∧ t ≤ A c+δ/2) →
      a*(∑ c ∈ cells, weight s c) ≤ V t) :
    (∃ i : Obs s, a*ρ/(2*(gridBins M δ : ℝ)) ≤ V (cellSignal s A B i)) ∧
    a*ρ^2/(6*(gridBins M δ : ℝ)^2) ≤
      (∑ i : Obs s, V (cellSignal s A B i))/size s := by
  classical
  let H := gridBins M δ
  have hH : 0 < H := grid_bins_pos M δ
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  let b (c : C) := bin (-M) (δ/4) H hH (A c)
  obtain ⟨j,hj⟩ := exists_heavy_bin good (weight s) H hH b
  let cells := good.filter (fun c ↦ b c=j)
  let w := ∑ c ∈ cells, weight s c
  have hw : ρ/(H : ℝ) ≤ w :=
    (div_le_div_of_nonneg_right hmass hHr.le).trans hj
  have hwpos : 0 < w := (div_pos hρ hHr).trans_le hw
  have hsub : cells ⊆ good := Finset.filter_subset _ _
  have hprefix (d : C) (hd : d ∈ cells) :
      a*prefixMass cells (weight s) A d ≤ V (A d) := by
    have hsel := hlocal (A d) (cells.filter (fun c ↦ A c ≤ A d))
      ((Finset.filter_subset _ _).trans hsub) (by
        intro c hc
        obtain ⟨hcc,hcd⟩ := Finset.mem_filter.mp hc
        refine ⟨hcd,?_⟩
        have hbc : b c=b d := (Finset.mem_filter.mp hcc).2.trans
          (Finset.mem_filter.mp hd).2.symm
        have hdist := bounded_same_bin M δ (A c) (A d) hδ
          (hgood c (hsub hcc)).1 (hgood d (hsub hd)).1 hbc
        have hh := (abs_le.mp hdist).1
        linarith)
    simpa only [prefixMass,Finset.sum_filter] using hsel
  have hp : ∀ c ∈ cells, 0 ≤ weight s c := fun c _ ↦ weight_nonneg s c
  obtain ⟨d,hd,hmax⟩ := exists_variance_lower cells (weight s) A (fun c ↦ V (A c)) a
    hp ha hwpos hprefix
  have havg := weighted_variance_lower cells (weight s) A (fun c ↦ V (A c)) a hp ha hprefix
  constructor
  · refine ⟨⟨d,⟨0,hs d⟩,1⟩,?_⟩
    have he : cellSignal s A B ⟨d,⟨0,hs d⟩,1⟩=A d := by simp [cellSignal,profile]
    rw [he]
    calc
      _ = a*(ρ/(H : ℝ))/2 := by dsimp [H]; ring
      _ ≤ a*w/2 := by gcongr
      _ ≤ _ := hmax
  · have hlo : a*w^2/6 ≤ (∑ i : Obs s, V (cellSignal s A B i))/size s := by
      have h := div_le_div_of_nonneg_right havg (by norm_num : (0 : ℝ) ≤ 3)
      have hh := h.trans (midpoint_average_lower s hn A B V hV cells)
      convert hh using 1 <;> dsimp [w] <;> ring
    calc
      _ = a*(ρ/(H : ℝ))^2/6 := by dsimp [H]; ring
      _ ≤ a*w^2/6 := by gcongr
      _ ≤ _ := hlo

noncomputable def variance (s : C → ℕ) (D : Matrix (Obs s) τ ℝ)
    (weights : ℝ → Obs s → ℝ) (t : ℝ) : ℝ :=
  (weights t ⬝ᵥ (residualMatrix D *ᵥ weights t))/size s

theorem variance_nonneg (s : C → ℕ) (D : Matrix (Obs s) τ ℝ)
    (weights : ℝ → Obs s → ℝ) (t : ℝ) : 0 ≤ variance s D weights t := by
  have hR := DiagnosticCovariance.orthogonal_projection_nonneg (residualMatrix D)
    (residual_matrix_symmetric D) (residual_matrix_idempotent D)
  have hq := hR.dotProduct_mulVec_nonneg (weights t)
  exact div_nonneg hq (by unfold size; positivity)

/-- Complete within-cell nondegeneracy for the actual smoothed ordering,
actual affine design and actual observation grid. The integrated bound is
slightly stronger than the stated manuscript constant 216. -/
theorem smoothed_grid_nondegeneracy (s : C → ℕ) (hs : ∀ c, 0 < s c)
    (hn : 0 < size s) (D : Matrix (Obs s) τ ℝ) (DA DB : τ → C → ℝ)
    (hD : ∀ i j, D i j=cellSignal s (DA j) (DB j) i)
    (A B : C → ℝ) (M δ ρ lam0 lam : ℝ)
    (hδ : 0 < δ) (hρ : 0 < ρ) (hlam0 : 0 < lam0) (hlam : lam0 ≤ lam)
    (good : Finset C) (hgood : ∀ c ∈ good, |A c| ≤ M ∧ δ ≤ |B c|)
    (hmass : ρ ≤ ∑ c ∈ good, weight s c) :
    (∃ i : Obs s, ρ*(1-QuinticSmoothing.sigma lam0 (δ/2))^2/(36*(gridBins M δ : ℝ)) ≤
      variance s D (smoothedWeights s A B lam) (cellSignal s A B i)) ∧
    ρ^2*(1-QuinticSmoothing.sigma lam0 (δ/2))^2/(108*(gridBins M δ : ℝ)^2) ≤
      (∑ i : Obs s, variance s D (smoothedWeights s A B lam) (cellSignal s A B i))/size s := by
  have h := grid_bounds_from_contrasts s hs hn A B M δ ρ
    ((1-QuinticSmoothing.sigma lam0 (δ/2))^2/18) hδ hρ (by positivity)
    good hgood hmass (variance s D (smoothedWeights s A B lam))
    (variance_nonneg s D _) (by
      intro t cells hsub hcell
      exact smoothed_selected_variance s hs hn D DA DB hD A B lam0 lam δ t cells
        hlam0 hlam hδ (fun c hc ↦ ⟨(hgood c (hsub hc)).2,hcell c hc⟩))
  convert h using 2 <;> ring

/-- Complete indicator version, with the closed jump used by the numerical
implementation. The unit contrast gives a stronger bound than any finite
minimum smoothing-scale gap. -/
theorem indicator_grid_nondegeneracy (s : C → ℕ) (hs : ∀ c, 0 < s c)
    (hn : 0 < size s) (D : Matrix (Obs s) τ ℝ) (DA DB : τ → C → ℝ)
    (hD : ∀ i j, D i j=cellSignal s (DA j) (DB j) i)
    (A B : C → ℝ) (M δ ρ : ℝ) (hδ : 0 < δ) (hρ : 0 < ρ)
    (good : Finset C) (hgood : ∀ c ∈ good, |A c| ≤ M ∧ δ ≤ |B c|)
    (hmass : ρ ≤ ∑ c ∈ good, weight s c) :
    (∃ i : Obs s, ρ/(36*(gridBins M δ : ℝ)) ≤
      variance s D (indicatorWeights s A B) (cellSignal s A B i)) ∧
    ρ^2/(108*(gridBins M δ : ℝ)^2) ≤
      (∑ i : Obs s, variance s D (indicatorWeights s A B) (cellSignal s A B i))/size s := by
  have h := grid_bounds_from_contrasts s hs hn A B M δ ρ (1/18) hδ hρ (by norm_num)
    good hgood hmass (variance s D (indicatorWeights s A B))
    (variance_nonneg s D _) (by
      intro t cells hsub hcell
      exact indicator_selected_variance s hs hn D DA DB hD A B δ t cells hδ
        (fun c hc ↦ ⟨(hgood c (hsub hc)).2,hcell c hc⟩))
  convert h using 2 <;> ring

end ObservedGridNondegeneracy
end ResidualProcesses
