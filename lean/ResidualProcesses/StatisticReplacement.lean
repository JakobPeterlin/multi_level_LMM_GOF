import ResidualProcesses.GaussianQuadraticConditioning
import ResidualProcesses.LikelihoodPrediction

/-! Quantitative statistic replacement bounds. These separate coupling
errors from reference anti-concentration, without assuming that the
resulting cdf or rank comparisons are already close. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace StatisticReplacement

/-- A coupling error and one reference concentration interval control the
cdf error, even for outer probabilities of nonmeasurable statistics. -/
theorem cdf_coupling_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → ℝ) (t r : ℝ) :
    |P.real {ω | X ω ≤ t}-P.real {ω | Y ω ≤ t}| ≤
      P.real {ω | r < |X ω-Y ω|}+P.real {ω | |Y ω-t| ≤ r} := by
  let A := {ω | X ω ≤ t}
  let B := {ω | Y ω ≤ t}
  let E := {ω | r < |X ω-Y ω|}
  let D := {ω | |Y ω-t| ≤ r}
  have hAB : A ⊆ B ∪ (E ∪ D) := by
    intro ω hω
    by_contra hh
    have hB : t < Y ω := lt_of_not_ge (fun h ↦ hh (Or.inl h))
    have hE : |X ω-Y ω| ≤ r := le_of_not_gt (fun h ↦ hh (Or.inr (Or.inl h)))
    have hD : r < |Y ω-t| := lt_of_not_ge (fun h ↦ hh (Or.inr (Or.inr h)))
    have h0 : X ω ≤ t := hω
    rw [abs_of_pos (sub_pos.mpr hB)] at hD
    have hx := (abs_le.mp hE).1
    linarith
  have hBA : B ⊆ A ∪ (E ∪ D) := by
    intro ω hω
    by_contra hh
    have hA : t < X ω := lt_of_not_ge (fun h ↦ hh (Or.inl h))
    have hE : |X ω-Y ω| ≤ r := le_of_not_gt (fun h ↦ hh (Or.inr (Or.inl h)))
    have hD : r < |Y ω-t| := lt_of_not_ge (fun h ↦ hh (Or.inr (Or.inr h)))
    have h0 : Y ω ≤ t := hω
    rw [abs_of_nonpos (sub_nonpos.mpr h0)] at hD
    have hx := (abs_le.mp hE).2
    linarith
  have hb := measureReal_union_le (μ := P) E D
  have h1 := (measureReal_mono (μ := P) hAB (measure_ne_top P _)).trans (measureReal_union_le _ _)
  have h2 := (measureReal_mono (μ := P) hBA (measure_ne_top P _)).trans (measureReal_union_le _ _)
  change |P.real A-P.real B| ≤ P.real E+P.real D
  apply abs_le.mpr
  constructor <;> linarith

/-- The comparison with a reference row can change only near a tie or
on the event where the primary coupling error is large. -/
theorem changed_comparison_subset {Ω : Type*} (X Y V : Ω → ℝ) (r : ℝ) :
    {ω | (X ω ≤ V ω) ≠ (Y ω ≤ V ω)} ⊆
      {ω | r < |X ω-Y ω|} ∪ {ω | |Y ω-V ω| ≤ r} := by
  intro ω hω
  by_contra hh
  have he : |X ω-Y ω| ≤ r := le_of_not_gt (fun h ↦ hh (Or.inl h))
  have hd : r < |Y ω-V ω| := lt_of_not_ge (fun h ↦ hh (Or.inr h))
  apply hω
  apply propext
  constructor
  · intro hx
    by_contra hy
    have hy' : V ω < Y ω := lt_of_not_ge hy
    rw [abs_of_pos (sub_pos.mpr hy')] at hd
    have hb := (abs_le.mp he).1
    linarith
  · intro hy
    by_contra hx
    have hx' : V ω < X ω := lt_of_not_ge hx
    rw [abs_of_nonpos (sub_nonpos.mpr hy)] at hd
    have hb := (abs_le.mp he).2
    linarith

/-- Independent reference integration permits a completely random
coupled-primary value; no boundedness of its realised centre is needed. -/
theorem independent_band_bound {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) (P : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (Y : E → ℝ) (V : Ω → ℝ) (hY : Measurable Y) (hV : Measurable V)
    (r η : ℝ) (hbound : ∀ x : ℝ, P.real {ω | |V ω-x| ≤ r} ≤ η) :
    (ν.prod P).real {z | |Y z.1-V z.2| ≤ r} ≤ η := by
  let S := {z : E × Ω | |Y z.1-V z.2| ≤ r}
  have hS : MeasurableSet S := by dsimp [S]; measurability
  let f := S.indicator (fun _ ↦ (1 : ℝ))
  have hf : Integrable f (ν.prod P) := (integrable_const 1).indicator hS
  have hi y : (∫ z, f (y,z) ∂P) ≤ η := by
    have he : (∫ z, f (y,z) ∂P)=P.real {z | |Y y-V z| ≤ r} := by
      change (∫ z, ({z | |Y y-V z| ≤ r}).indicator 1 z ∂P)=_
      exact integral_indicator_one (by measurability)
    rw [he]
    simpa only [abs_sub_comm] using hbound (Y y)
  change (ν.prod P).real S ≤ _
  rw [← integral_indicator_one hS]
  change (∫ z, f z ∂ν.prod P) ≤ _
  rw [integral_prod f hf]
  have hh := integral_mono hf.integral_prod_left (integrable_const η) hi
  simpa only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using hh

/-- One coupled-primary replacement changes one comparison with
probability bounded by its error tail plus the uniform reference band. -/
theorem independent_comparison_bound {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    (ν : Measure E) (P : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (X Y : E → ℝ) (V : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y) (hV : Measurable V)
    (r η : ℝ) (hbound : ∀ x : ℝ, P.real {ω | |V ω-x| ≤ r} ≤ η) :
    (ν.prod P).real {z | (X z.1 ≤ V z.2) ≠ (Y z.1 ≤ V z.2)} ≤
      ν.real {e | r < |X e-Y e|}+η := by
  have hsub := changed_comparison_subset (fun z : E × Ω ↦ X z.1)
    (fun z ↦ Y z.1) (fun z ↦ V z.2) r
  have hh := (measureReal_mono (μ := ν.prod P) hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have hb := independent_band_bound ν P Y V hY hV r η hbound
  have he : (ν.prod P).real {z | r < |X z.1-Y z.1|}=ν.real {e | r < |X e-Y e|} := by
    have hL : HasLaw (Prod.fst : E × Ω → E) ν (ν.prod P) := measurePreserving_fst.hasLaw
    exact hL.measureReal_eq (p := fun e ↦ r < |X e-Y e|) (by measurability)
  rw [he] at hh
  exact hh.trans (add_le_add (le_refl _) hb)

end StatisticReplacement
end ResidualProcesses
