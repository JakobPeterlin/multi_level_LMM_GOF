import Paper0.MovingGaussian
import Paper0.MinimumRankConsistency
import Paper0.CorrectedScoreBounds

/-! Finite-sample probability of a bad conditional law, uniformly over the
current fitted covariance. This compares the actual multiplier law for any
centred unit-variance multiplier with the corresponding Gaussian draw. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset Set
open scoped ENNReal
namespace P0.UnitGaussianComparison
set_option maxHeartbeats 800000
open ResidualProcesses FiniteGaussianLaws RadialGeneral ProfileMultiplier
variable {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (mean : ∫ x, x ∂μ=0) (second : ∫ x, x^2 ∂μ=1)

theorem maximum {m : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (v : Ω → Fin m → ℝ)
    (h4 : ∀ g, Integrable (fun x ↦ (v x g)^4) P) {δ : ℝ} (hp : 0<δ) :
    P.real {x | ∃ g, δ ≤ |v x g|} ≤ (∑ g, ∫ x, (v x g)^4 ∂P)/δ^4 := by
  let S x := ∑ g, (v x g)^4
  have h := mul_meas_ge_le_integral_of_nonneg (μ:=P)
    (ae_of_all _ (fun x ↦ sum_nonneg (s:=Finset.univ) (f:=fun g ↦ (v x g)^4) (fun _ _ ↦ by positivity)))
    (integrable_finsetSum _ (fun g _ ↦ h4 g)) (δ^4)
  have sub : {x | ∃ g, δ ≤ |v x g|} ⊆ {x | δ^4≤S x} := by
    rintro x ⟨g,hg⟩
    have le : δ^4≤(v x g)^4 := by simpa only [Even.pow_abs (by decide : Even 4)] using pow_le_pow_left₀ hp.le hg 4
    exact le.trans (single_le_sum (s:=univ) (f:=fun k ↦ (v x k)^4) (fun _ _ ↦ by positivity) (mem_univ g))
  apply (measureReal_mono sub).trans
  rw [le_div_iff₀ (by positivity)]; rw [integral_finsetSum _ (fun g _ ↦ h4 g)] at h
  linarith

theorem at_radius {C : ℝ} (ε δ : ℝ) (hδ : 0<δ)
    (near : ∀ m (a : Fin m → J → ℝ) (K : Matrix J J ℝ), K.PosSemidef →
      (∀ i j, |K i j|≤C) → (∀ i j, |(∑ g, a g i*a g j)-K i j|<δ) →
      (∀ g j, |a g j|<δ) → blDistance (multiplierLaw μ a) (centeredLaw K)<ε) {m : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (v : Ω → Fin m → J → ℝ)
    (K : Matrix J J ℝ) (rate : ℝ) : K.PosSemidef → (∀ i j, |K i j|≤C) → 0≤rate →
    (∀ j g, Integrable (fun x ↦ (v x g j)^4) P) →
    (∀ j, (∑ g, ∫ x, (v x g j)^4 ∂P)≤3*rate) →
    (∀ i j, MemLp (fun x ↦ ∑ g, v x g i*v x g j) 2 P) →
    (∀ i j, (∫ x, ∑ g, v x g i*v x g j ∂P)=K i j) →
    (∀ i j, Var[fun x ↦ ∑ g, v x g i*v x g j;P]≤2*rate) →
    let d : ℝ := Fintype.card J
    P.real {x | ε≤blDistance (multiplierLaw μ (v x)) (centeredLaw K)} ≤
      (d*d*(2/δ^2)+d*(3/δ^4)+1)*rate := by
  classical
  intro hK bounded pos iv hv ig mg vg
  let F (i j : J) := {x | δ≤|(∑ g, v x g i*v x g j)-K i j|}
  let M (j : J) := {x | ∃ g, δ≤|v x g j|}
  have fbound i j : P.real (F i j) ≤ 2*rate/δ^2 := by
    have h := meas_ge_le_variance_div_sq (ig i j) hδ
    rw [mg] at h
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans
      (by rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))]; gcongr; exact vg i j)
  have mbound j : P.real (M j) ≤ 3*rate/δ^4 :=
    (maximum P (fun x g ↦ v x g j) (iv j) hδ).trans (div_le_div_of_nonneg_right (hv j) (by positivity))
  have sub : {x | ε≤blDistance (multiplierLaw μ (v x)) (centeredLaw K)} ⊆ (⋃ i, ⋃ j, F i j) ∪ ⋃ j, M j := by
    intro x hx
    by_contra bad
    simp only [Set.mem_union,mem_iUnion,not_or,not_exists] at bad
    exact (near m (v x) K hK bounded (fun i j ↦ lt_of_not_ge (bad.1 i j))
      (fun g j ↦ lt_of_not_ge (fun h ↦ bad.2 j ⟨g,h⟩))).not_ge hx
  have q := (measureReal_mono (μ:=P) sub).trans (measureReal_union_le (μ:=P) _ _)
  have f := (measureReal_iUnion_fintype_le (μ:=P) fun i ↦ ⋃ j,F i j).trans
    (sum_le_sum (fun i _ ↦ (measureReal_iUnion_fintype_le (μ:=P) (F i)).trans (sum_le_sum (fun j _ ↦ fbound i j))))
  have g := (measureReal_iUnion_fintype_le (μ:=P) M).trans (sum_le_sum (fun j _ ↦ mbound j))
  apply (q.trans (add_le_add f g)).trans
  simp [nsmul_eq_mul]; ring_nf; linarith only [pos]

end P0.UnitGaussianComparison
