import ResidualProcesses.GaussianProjectedAntiConcentration
import ResidualProcesses.RandomLMMKernels

/-! Measurable actual projected-Gaussian KS/root-CvM statistic kernels and
uniform anti-concentration on nondegenerate random grids. -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped BigOperators ENNReal

namespace ResidualProcesses
namespace ProjectedStatisticKernel

open RandomLMMKernels ConditionalParameterMaps

noncomputable def statistic {n : ℕ} (useCvM : Bool) (w : Fin n → Fin n → ℝ)
    (z : Fin n → ℝ) : ℝ :=
  let f := fun t ↦ (Real.sqrt (n : ℝ))⁻¹*(w t ⬝ᵥ z)
  if useCvM then Real.sqrt ((∑ t, (f t)^2)/(n : ℝ)) else ‖f‖

/-- The statistic transformation is jointly measurable in the fitted
weights and the Gaussian mark vector, with no continuity assumption on
the fitted ordering itself. -/
theorem statistic_measurable {E : Type*} [MeasurableSpace E] {n : ℕ}
    (useCvM : Bool) (w : E → Fin n → Fin n → ℝ) (hw : Measurable w) :
    Measurable (fun p : E × (Fin n → ℝ) ↦ statistic useCvM (w p.1) p.2) := by
  have hf : Measurable (fun p : E × (Fin n → ℝ) ↦
      (fun t ↦ (Real.sqrt (n : ℝ))⁻¹*(w p.1 t ⬝ᵥ p.2))) := by
    apply Measurable.of_eval
    intro t
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro i hi
    exact (((measurable_pi_apply i).comp ((measurable_pi_apply t).comp (hw.comp measurable_fst))).mul
      ((measurable_pi_apply i).comp measurable_snd))
  cases useCvM
  · exact hf.norm
  · exact (Real.continuous_sqrt.measurable.comp
      ((Finset.measurable_sum _ (fun t _ ↦ ((measurable_pi_apply t).comp hf).pow_const 2)).div_const _))

theorem fixed_statistic_measurable {n : ℕ} (useCvM : Bool) (w : Fin n → Fin n → ℝ) :
    Measurable (statistic useCvM w) := by
  unfold statistic
  cases useCvM <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop

noncomputable def statisticKernel {E κ : Type*} [MeasurableSpace E]
    [Fintype κ] [DecidableEq κ] {n : ℕ} (useCvM : Bool)
    (G : E → Matrix (Fin n) κ ℝ) (hG : Measurable G)
    (w : E → Fin n → Fin n → ℝ) (hw : Measurable w) : Kernel E ℝ :=
  parameterMap (normalMarkKernel G hG)
    (fun p ↦ statistic useCvM (w p.1) p.2) (statistic_measurable useCvM w hw)

instance statisticKernel_markov {E κ : Type*} [MeasurableSpace E]
    [Fintype κ] [DecidableEq κ] {n : ℕ} (useCvM : Bool)
    (G : E → Matrix (Fin n) κ ℝ) (hG : Measurable G)
    (w : E → Fin n → Fin n → ℝ) (hw : Measurable w) :
    IsMarkovKernel (statisticKernel useCvM G hG w hw) := by
  unfold statisticKernel
  infer_instance

/-- The kernel is exactly the observable Gaussian simulation formula. -/
theorem statistic_kernel_apply {E κ : Type*} [MeasurableSpace E]
    [Fintype κ] [DecidableEq κ] {n : ℕ} (useCvM : Bool)
    (G : E → Matrix (Fin n) κ ℝ) (hG : Measurable G)
    (w : E → Fin n → Fin n → ℝ) (hw : Measurable w) (e : E) :
    statisticKernel useCvM G hG w hw e=(standardNormalLaw (Fin n)).map
      (fun z ↦ statistic useCvM (w e) (GeneralProjection.residualMatrix (G e) *ᵥ z)) := by
  rw [statisticKernel,parameter_map_apply,normal_mark_kernel_apply,Measure.map_map]
  · rfl
  · exact (statistic_measurable useCvM w hw).comp (measurable_const.prodMk measurable_id)
  · exact (Matrix.mulVecLin (GeneralProjection.residualMatrix (G e))).toContinuousLinearMap.continuous.measurable

/-- Matching nondegeneracy, separately for the two statistics. -/
def Nondegenerate {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (useCvM : Bool) (G : Matrix (Fin n) κ ℝ) (w : Fin n → Fin n → ℝ) (δ : ℝ) : Prop :=
  if useCvM then δ ≤ (∑ t, (w t ⬝ᵥ (GeneralProjection.residualMatrix G *ᵥ w t))/(n : ℝ))/(n : ℝ)
  else ∃ t, δ ≤ (w t ⬝ᵥ (GeneralProjection.residualMatrix G *ᵥ w t))/(n : ℝ)

set_option maxHeartbeats 300000 in
/-- A single interval width works for all measurable random designs and
fitted weight arrays on the event where their matching variance exceeds δ.
This is a bound for the actual statistic kernel, not an assumed conditional
anti-concentration property. -/
theorem uniform_kernel_bound (useCvM : Bool) (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ {E κ : Type*} [MeasurableSpace E]
      [Fintype κ] [DecidableEq κ] (n : ℕ), 0 < n →
      ∀ (G : E → Matrix (Fin n) κ ℝ) (hG : Measurable G)
        (w : E → Fin n → Fin n → ℝ) (hw : Measurable w),
      (∀ e t i, 0 ≤ w e t i ∧ w e t i ≤ 1) →
      (∀ e s t, (∀ i, w e s i ≤ w e t i) ∨ (∀ i, w e t i ≤ w e s i)) →
      ∀ e, Nondegenerate useCvM (G e) (w e) δ → ∀ x : ℝ,
        (statisticKernel useCvM G hG w hw e).real {y | |y-x| ≤ r}<η := by
  have hv : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hs : (Real.sqrt δ)^2=δ := Real.sq_sqrt hδ.le
  cases useCvM
  · obtain ⟨r,hr,hb⟩ := MonotoneWeightGeometry.uniform_projected_ks (Real.sqrt δ) η hv hη
    refine ⟨r,hr,?_⟩
    intro E κ _ _ _ n hn G hG w hw hw01 ho e he x
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    have hnondeg : ∃ t, (Real.sqrt δ)^2 ≤ (w e t ⬝ᵥ (GeneralProjection.residualMatrix (G e) *ᵥ w e t))/(n : ℝ) := by
      simpa only [Nondegenerate,Bool.false_eq_true,↓reduceIte,hs] using he
    have hh := hb n hn (standardNormalLaw (Fin n)) (fun i z ↦ z i)
      (fun i ↦ measurable_pi_apply i) (standard_normal_independent _) standard_normal_coordinate_law
      (G e) (w e) (hw01 e) (ho e) hnondeg x
    have hmR : Measurable (fun z : Fin n → ℝ ↦ GeneralProjection.residualMatrix (G e) *ᵥ z) :=
      MatrixMeasurability.measurable_mulVec (fun _ ↦ GeneralProjection.residualMatrix (G e)) id measurable_const measurable_id
    have hmS : Measurable (statistic false (w e)) := fixed_statistic_measurable false (w e)
    have hm : Measurable (fun z ↦ statistic false (w e) (GeneralProjection.residualMatrix (G e) *ᵥ z)) := hmS.comp hmR
    have hLaw : HasLaw (fun z ↦ statistic false (w e) (GeneralProjection.residualMatrix (G e) *ᵥ z))
        (statisticKernel false G hG w hw e) (standardNormalLaw (Fin n)) :=
      ⟨hm.aemeasurable,(statistic_kernel_apply false G hG w hw e).symm⟩
    have heq := hLaw.measureReal_eq (p := fun y : ℝ ↦ |y-x| ≤ r) (by measurability)
    exact heq.symm.trans_lt hh
  · obtain ⟨r,hr,hb⟩ := GaussianProjectedAntiConcentration.uniform_observed_cvm (Real.sqrt δ) η hv hη
    refine ⟨r,hr,?_⟩
    intro E κ _ _ _ n hn G hG w hw hw01 ho e he x
    have hnondeg : (Real.sqrt δ)^2 ≤ (∑ t, (w e t ⬝ᵥ (GeneralProjection.residualMatrix (G e) *ᵥ w e t))/(n : ℝ))/(n : ℝ) := by
      simpa only [Nondegenerate,↓reduceIte,hs] using he
    have hh := hb n hn (standardNormalLaw (Fin n)) (fun i z ↦ z i)
      (fun i ↦ measurable_pi_apply i) (standard_normal_independent _) standard_normal_coordinate_law
      (G e) (w e) (hw01 e) (ho e) hnondeg x
    have hmR : Measurable (fun z : Fin n → ℝ ↦ GeneralProjection.residualMatrix (G e) *ᵥ z) :=
      MatrixMeasurability.measurable_mulVec (fun _ ↦ GeneralProjection.residualMatrix (G e)) id measurable_const measurable_id
    have hmS : Measurable (statistic true (w e)) := fixed_statistic_measurable true (w e)
    have hm : Measurable (fun z ↦ statistic true (w e) (GeneralProjection.residualMatrix (G e) *ᵥ z)) := hmS.comp hmR
    have hLaw : HasLaw (fun z ↦ statistic true (w e) (GeneralProjection.residualMatrix (G e) *ᵥ z))
        (statisticKernel true G hG w hw e) (standardNormalLaw (Fin n)) :=
      ⟨hm.aemeasurable,(statistic_kernel_apply true G hG w hw e).symm⟩
    have heq := hLaw.measureReal_eq (p := fun y : ℝ ↦ |y-x| ≤ r) (by measurability)
    exact heq.symm.trans_lt hh

/-- Observable variance nondegeneracy in probability supplies conditional
uniform anti-concentration even with changing grids, dimensions and kernels.
The supremum event is controlled in outer probability. -/
theorem random_grid_localisation {E : Type*} [MeasurableSpace E]
    (useCvM : Bool) (P : ℕ → Measure E) [∀ k, IsProbabilityMeasure (P k)]
    (N : ℕ → ℕ) (hN : ∀ k, 0 < N k)
    (κ : ℕ → Type*) [∀ k, Fintype (κ k)] [∀ k, DecidableEq (κ k)]
    (G : (k : ℕ) → E → Matrix (Fin (N k)) (κ k) ℝ) (hG : ∀ k, Measurable (G k))
    (w : (k : ℕ) → E → Fin (N k) → Fin (N k) → ℝ) (hw : ∀ k, Measurable (w k))
    (hw01 : ∀ k e t i, 0 ≤ w k e t i ∧ w k e t i ≤ 1)
    (ho : ∀ k e s t, (∀ i, w k e s i ≤ w k e t i) ∨ (∀ i, w k e t i ≤ w k e s i))
    (hPN : ∀ γ : ℝ, 0 < γ → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop,
      P k {e | ¬Nondegenerate useCvM (G k e) (w k e) δ}<ENNReal.ofReal γ) :
    ∀ η γ : ℝ, 0 < η → 0 < γ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ k in atTop,
      P k {e | ∃ x : ℝ, η ≤ (statisticKernel useCvM (G k) (hG k) (w k) (hw k) e).real
        {y | |y-x| ≤ r}}<ENNReal.ofReal γ := by
  intro η γ hη hγ
  obtain ⟨δ,hδ,hgood⟩ := hPN γ hγ
  obtain ⟨r,hr,hbound⟩ := uniform_kernel_bound useCvM δ η hδ hη
  refine ⟨r,hr,?_⟩
  filter_upwards [hgood] with k hk
  apply lt_of_le_of_lt (measure_mono ?_) hk
  rintro e ⟨x,hx⟩ hnondeg
  exact (not_le_of_gt (hbound (N k) (hN k) (G k) (hG k) (w k) (hw k)
    (hw01 k) (ho k) e hnondeg x)) hx

end ProjectedStatisticKernel
end ResidualProcesses
