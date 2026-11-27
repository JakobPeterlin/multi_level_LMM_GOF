import ResidualProcesses.GaussianContractionRemainder
import ResidualProcesses.GaussianProjectedAntiConcentration
import ResidualProcesses.ProjectedKernelAtoms

/-! Uniform anti-concentration for the actual secondary covariance
contraction. Nondegeneracy is inherited from the pure-error core. -/

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped BigOperators ENNReal MatrixOrder

namespace ResidualProcesses
namespace GaussianContractionContinuity

open MonotoneWeightGeometry GaussianEnergyIntervals GaussianContractionRemainder
  ProjectedStatisticKernel RandomLMMKernels

theorem uniform_contraction_ks (v η : ℝ) (hv : 0 < v) (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ ∀ {Ω T : Type*} [MeasurableSpace Ω] [Fintype T] [Nonempty T]
      (n : ℕ), 0 < n →
      ∀ (P : Measure Ω) [IsProbabilityMeasure P] (Z : Fin n → Ω → ℝ),
      (∀ i, Measurable (Z i)) → iIndepFun Z P →
      (∀ i, HasLaw (Z i) (gaussianReal 0 1) P) →
      ∀ (D : Matrix (Fin n) (Fin n) ℝ), D*D.transpose ≤ 1 →
      ∀ (w : T → Fin n → ℝ),
      (∀ t i, 0 ≤ w t i ∧ w t i ≤ 1) →
      (∀ s t, (∀ i, w s i ≤ w t i) ∨ (∀ i, w t i ≤ w s i)) →
      (∃ t, v^2 ≤ (w t ⬝ᵥ ((D*D.transpose) *ᵥ w t))/(n : ℝ)) →
      ∀ x : ℝ, P.real {ω | |‖(fun t ↦ (Real.sqrt (n : ℝ))⁻¹*
        (w t ⬝ᵥ (D *ᵥ (fun i ↦ Z i ω))))‖-x| ≤ e}<η := by
  obtain ⟨e,he,hbound⟩ := GaussianUniformKS.uniform_ks_anticoncentration v η hv hη
  refine ⟨e,he,?_⟩
  intro Ω T _ _ _ n hn P _ Z hmZ hi hZ D hD w hw horder hvar x
  let Q := transposeMap D
  let a := fun t ↦ coefficient Q (w t)
  have hQ : ∀ y, ‖Q y‖ ≤ ‖y‖ := transpose_map_contraction D hD
  have ha : ∀ t, ‖a t‖ ≤ 1 := fun t ↦ coefficient_norm_bound hn Q hQ (w t) (hw t)
  have hnondeg : ∃ t, v ≤ ‖a t‖ := by
    obtain ⟨t,ht⟩ := hvar
    rw [← coefficient_variance D (w t)] at ht
    refine ⟨t,?_⟩
    change v ≤ ‖coefficient Q (w t)‖
    nlinarith [norm_nonneg (coefficient Q (w t))]
  have hh := hbound P Z hmZ hi hZ a (fun t ↦ mean (w t))
    (fun t ↦ (mean_bounds hn (w t) (hw t)).1) (fun t ↦ (mean_bounds hn (w t) (hw t)).2)
    (fun s t ↦ metric_domination Q hQ (w s) (w t) (hw s) (hw t) (horder s t)) ha hnondeg x
  simpa only [a,Q,coefficient_process] using hh


theorem uniform_contraction_cvm (v η : ℝ) (hv : 0 < v) (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ ∀ {Ω T : Type*} [MeasurableSpace Ω] [Fintype T] [Nonempty T]
      (n : ℕ), 0 < n →
      ∀ (P : Measure Ω) [IsProbabilityMeasure P] (Z : Fin n → Ω → ℝ),
      (∀ i, Measurable (Z i)) → iIndepFun Z P →
      (∀ i, HasLaw (Z i) (gaussianReal 0 1) P) →
      ∀ (D : Matrix (Fin n) (Fin n) ℝ), D*D.transpose ≤ 1 →
      ∀ (w : T → Fin n → ℝ) (p : T → ℝ),
      (∀ t, 0 ≤ p t) → (∑ t, p t=1) →
      (∀ t i, 0 ≤ w t i ∧ w t i ≤ 1) →
      (∀ s t, (∀ i, w s i ≤ w t i) ∨ (∀ i, w t i ≤ w s i)) →
      (v^2 ≤ ∑ t, p t*((w t ⬝ᵥ ((D*D.transpose) *ᵥ w t))/(n : ℝ))) →
      ∀ x : ℝ, P.real {ω | |Real.sqrt (∑ t, p t*((Real.sqrt (n : ℝ))⁻¹*
        (w t ⬝ᵥ (D *ᵥ (fun i ↦ Z i ω))))^2)-x| ≤ e}<η := by
  obtain ⟨e,he,hbound⟩ := GaussianUniformCvM.uniform_cvm_anticoncentration v η hv hη
  refine ⟨e,he,?_⟩
  intro Ω T _ _ _ n hn P _ Z hmZ hi hZ D hD w p hp hsum hw horder hvar x
  let Q := transposeMap D
  let a := fun t ↦ coefficient Q (w t)
  have hQ : ∀ y, ‖Q y‖ ≤ ‖y‖ := transpose_map_contraction D hD
  have ha : ∀ t, ‖a t‖ ≤ 1 := fun t ↦ coefficient_norm_bound hn Q hQ (w t) (hw t)
  have hnondeg : v^2 ≤ ∑ t, p t*‖a t‖^2 := by
    simpa only [a,Q,coefficient_variance] using hvar
  have hh := hbound P Z hmZ hi hZ p hp hsum a (fun t ↦ mean (w t))
    (fun t ↦ (mean_bounds hn (w t) (hw t)).1) (fun t ↦ (mean_bounds hn (w t) (hw t)).2)
    (fun s t ↦ metric_domination Q hQ (w s) (w t) (hw s) (hw t) (horder s t)) ha hnondeg x
  have heq ω : energy p a (fun i ↦ Z i ω)=∑ t, p t*((Real.sqrt (n : ℝ))⁻¹*
        (w t ⬝ᵥ (D *ᵥ (fun i ↦ Z i ω))))^2 := by
    apply sum_congr rfl
    intro t ht
    change p t*(GaussianLinear.linearProcess a Z t ω)^2=_
    rw [show GaussianLinear.linearProcess a Z t ω=_ from coefficient_process D w Z t ω]
  simpa only [heq] using hh

/-- Equal weights give the exact implemented root-CvM grid statistic,
including repeated grid values. -/
theorem uniform_contraction_observed_cvm (v η : ℝ) (hv : 0 < v) (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (n : ℕ), 0 < n →
      ∀ (P : Measure Ω) [IsProbabilityMeasure P] (Z : Fin n → Ω → ℝ),
      (∀ i, Measurable (Z i)) → iIndepFun Z P →
      (∀ i, HasLaw (Z i) (gaussianReal 0 1) P) →
      ∀ (D : Matrix (Fin n) (Fin n) ℝ), D*D.transpose ≤ 1 →
      ∀ (w : Fin n → Fin n → ℝ),
      (∀ t i, 0 ≤ w t i ∧ w t i ≤ 1) →
      (∀ s t, (∀ i, w s i ≤ w t i) ∨ (∀ i, w t i ≤ w s i)) →
      (v^2 ≤ (∑ t, (w t ⬝ᵥ ((D*D.transpose) *ᵥ w t))/(n : ℝ))/(n : ℝ)) →
      ∀ x : ℝ, P.real {ω | |Real.sqrt ((∑ t, ((Real.sqrt (n : ℝ))⁻¹*
        (w t ⬝ᵥ (D *ᵥ (fun i ↦ Z i ω))))^2)/(n : ℝ))-x| ≤ e}<η := by
  obtain ⟨e,he,hbound⟩ := uniform_contraction_cvm v η hv hη
  refine ⟨e,he,?_⟩
  intro Ω _ n hn P _ Z hmZ hi hZ D hD w hw horder hvar x
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : (∑ _ : Fin n, (n : ℝ)⁻¹)=1 := by simp [hn.ne']
  have hv' : v^2 ≤ ∑ t, (n : ℝ)⁻¹*((w t ⬝ᵥ ((D*D.transpose) *ᵥ w t))/(n : ℝ)) := by
    simpa only [← Finset.mul_sum,div_eq_mul_inv,mul_comm] using hvar
  have hh := hbound n hn P Z hmZ hi hZ D hD w (fun _ ↦ (n : ℝ)⁻¹)
    (fun _ ↦ inv_nonneg.mpr hnR.le) hsum hw horder hv' x
  simpa only [← Finset.mul_sum,div_eq_mul_inv,mul_comm] using hh

/-- A positive extra covariance preserves every core grid variance. -/
theorem core_variance_le {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (G : Matrix (Fin n) κ ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (hcore : (D*D.transpose-GeneralProjection.residualMatrix G).PosSemidef)
    (w : Fin n → ℝ) :
    (w ⬝ᵥ (GeneralProjection.residualMatrix G *ᵥ w))/(n : ℝ) ≤
      (w ⬝ᵥ ((D*D.transpose) *ᵥ w))/(n : ℝ) := by
  have hh := hcore.dotProduct_mulVec_nonneg w
  simp only [star_trivial,Matrix.sub_mulVec,dotProduct_sub] at hh
  exact div_le_div_of_nonneg_right (sub_nonneg.mp hh) (Nat.cast_nonneg n)

/-- Actual secondary statistic anti-concentration follows directly from
its contraction covariance and positive core variance. -/
theorem uniform_secondary_bound (useCvM : Bool) (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ {κ : Type*} [Fintype κ] [DecidableEq κ]
      (n : ℕ), 0 < n → ∀ (G : Matrix (Fin n) κ ℝ) (D : Matrix (Fin n) (Fin n) ℝ),
      D*D.transpose ≤ 1 → (D*D.transpose-GeneralProjection.residualMatrix G).PosSemidef →
      ∀ (w : Fin n → Fin n → ℝ),
      (∀ t i, 0 ≤ w t i ∧ w t i ≤ 1) →
      (∀ s t, (∀ i, w s i ≤ w t i) ∨ (∀ i, w t i ≤ w s i)) →
      Nondegenerate useCvM G w δ → ∀ x : ℝ,
      (standardNormalLaw (Fin n)).real {z | |statistic useCvM w (D *ᵥ z)-x| ≤ r}<η := by
  have hv : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hs : (Real.sqrt δ)^2=δ := Real.sq_sqrt hδ.le
  cases useCvM
  · obtain ⟨r,hr,hb⟩ := uniform_contraction_ks (Real.sqrt δ) η hv hη
    refine ⟨r,hr,?_⟩
    intro κ _ _ n hn G D hD hcore w hw ho hPN x
    letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    obtain ⟨t,ht⟩ := hPN
    have hvv : ∃ t, (Real.sqrt δ)^2 ≤ (w t ⬝ᵥ ((D*D.transpose) *ᵥ w t))/(n : ℝ) :=
      ⟨t,hs.trans_le (ht.trans (core_variance_le G D hcore (w t)))⟩
    exact hb n hn (standardNormalLaw (Fin n)) (fun i z ↦ z i)
      (fun i ↦ measurable_pi_apply i) (standard_normal_independent _) standard_normal_coordinate_law
      D hD w hw ho hvv x
  · obtain ⟨r,hr,hb⟩ := uniform_contraction_observed_cvm (Real.sqrt δ) η hv hη
    refine ⟨r,hr,?_⟩
    intro κ _ _ n hn G D hD hcore w hw ho hPN x
    have hvv : (Real.sqrt δ)^2 ≤ (∑ t, (w t ⬝ᵥ ((D*D.transpose) *ᵥ w t))/(n : ℝ))/(n : ℝ) := by
      rw [hs]
      exact hPN.trans (div_le_div_of_nonneg_right
        (sum_le_sum (fun t _ ↦ core_variance_le G D hcore (w t))) (Nat.cast_nonneg n))
    exact hb n hn (standardNormalLaw (Fin n)) (fun i z ↦ z i)
      (fun i ↦ measurable_pi_apply i) (standard_normal_independent _) standard_normal_coordinate_law
      D hD w hw ho hvv x

/-- The actual secondary KS/root-CvM law is atomless whenever the core
has the corresponding positive grid variance. -/
theorem secondary_atomless {κ : Type*} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (hn : 0 < n) (useCvM : Bool)
    (G : Matrix (Fin n) κ ℝ) (D : Matrix (Fin n) (Fin n) ℝ)
    (hD : D*D.transpose ≤ 1) (hcore : (D*D.transpose-GeneralProjection.residualMatrix G).PosSemidef)
    (w : Fin n → Fin n → ℝ) (hw : ∀ t i, 0 ≤ w t i ∧ w t i ≤ 1)
    (ho : ∀ s t, (∀ i, w s i ≤ w t i) ∨ (∀ i, w t i ≤ w s i))
    (δ : ℝ) (hδ : 0 < δ) (hPN : Nondegenerate useCvM G w δ) :
    NullSingletonClass ((standardNormalLaw (Fin n)).map (fun z ↦ statistic useCvM w (D *ᵥ z))) := by
  have hm : Measurable (fun z ↦ statistic useCvM w (D *ᵥ z)) :=
    (fixed_statistic_measurable useCvM w).comp (by fun_prop)
  have hl : HasLaw (fun z ↦ statistic useCvM w (D *ᵥ z))
      ((standardNormalLaw (Fin n)).map (fun z ↦ statistic useCvM w (D *ᵥ z)))
      (standardNormalLaw (Fin n)) := hasLaw_map hm.aemeasurable
  haveI : IsProbabilityMeasure ((standardNormalLaw (Fin n)).map (fun z ↦ statistic useCvM w (D *ᵥ z))) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ]; simp⟩
  constructor
  intro x
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  apply le_antisymm _ measureReal_nonneg
  apply le_of_forall_pos_le_add
  intro η hη
  obtain ⟨r,hr,hb⟩ := uniform_secondary_bound useCvM δ η hδ hη
  have hs : ({x} : Set ℝ) ⊆ {v | |v-x| ≤ r} := by
    intro v hv
    rw [Set.mem_singleton_iff] at hv
    subst v
    simpa using hr.le
  have hh := measureReal_mono (μ := (standardNormalLaw (Fin n)).map (fun z ↦ statistic useCvM w (D *ᵥ z)))
    hs (measure_ne_top _ _)
  rw [← hl.measureReal_eq (p := fun v ↦ |v-x| ≤ r) (by measurability)] at hh
  simpa only [zero_add] using hh.trans (hb n hn G D hD hcore w hw ho hPN x).le

/-- Random core nondegeneracy supplies uniform actual-secondary interval
bounds and a vanishing exceptional probability of non-atomless kernels. -/
theorem random_secondary_continuity {E : Type*} [MeasurableSpace E]
    (P : ℕ → Measure E) [∀ n, IsProbabilityMeasure (P n)]
    (N : ℕ → ℕ) (hN : ∀ n, 0 < N n) (useCvM : Bool)
    (κ : ℕ → Type*) [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
    (G : (n : ℕ) → E → Matrix (Fin (N n)) (κ n) ℝ)
    (D : (n : ℕ) → E → Matrix (Fin (N n)) (Fin (N n)) ℝ)
    (hD : ∀ n e, D n e*(D n e).transpose ≤ 1)
    (hcore : ∀ n e, (D n e*(D n e).transpose-GeneralProjection.residualMatrix (G n e)).PosSemidef)
    (w : (n : ℕ) → E → Fin (N n) → Fin (N n) → ℝ)
    (hw : ∀ n e t i, 0 ≤ w n e t i ∧ w n e t i ≤ 1)
    (ho : ∀ n e s t, (∀ i, w n e s i ≤ w n e t i) ∨ (∀ i, w n e t i ≤ w n e s i))
    (hPN : ∀ γ : ℝ, 0 < γ → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      P n {e | ¬Nondegenerate useCvM (G n e) (w n e) δ}<ENNReal.ofReal γ) :
    (∀ η γ : ℝ, 0 < η → 0 < γ → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
      P n {e | ∃ x : ℝ, η ≤ (standardNormalLaw (Fin (N n))).real
        {z | |statistic useCvM (w n e) (D n e *ᵥ z)-x| ≤ r}}<ENNReal.ofReal γ) ∧
    Tendsto (fun n ↦ P n {e | ¬NullSingletonClass ((standardNormalLaw (Fin (N n))).map
      (fun z ↦ statistic useCvM (w n e) (D n e *ᵥ z)))}) atTop (𝓝 0) := by
  constructor
  · intro η γ hη hγ
    obtain ⟨δ,hδ,hgood⟩ := hPN γ hγ
    obtain ⟨r,hr,hbound⟩ := uniform_secondary_bound useCvM δ η hδ hη
    refine ⟨r,hr,?_⟩
    filter_upwards [hgood] with n hn
    apply lt_of_le_of_lt (measure_mono ?_) hn
    rintro e ⟨x,hx⟩ hg
    exact (not_le_of_gt (hbound (N n) (hN n) (G n e) (D n e) (hD n e) (hcore n e)
      (w n e) (hw n e) (ho n e) hg x)) hx
  · apply ENNReal.tendsto_nhds_zero.mpr
    intro b hb
    by_cases htop : b=∞
    · simp [htop]
    have hreal : 0 < b.toReal := ENNReal.toReal_pos hb.ne' htop
    obtain ⟨δ,hδ,hgood⟩ := hPN b.toReal hreal
    filter_upwards [hgood] with n hn
    have hs : {e | ¬NullSingletonClass ((standardNormalLaw (Fin (N n))).map
        (fun z ↦ statistic useCvM (w n e) (D n e *ᵥ z)))} ⊆
        {e | ¬Nondegenerate useCvM (G n e) (w n e) δ} := by
      intro e he hg
      exact he (secondary_atomless (N n) (hN n) useCvM (G n e) (D n e) (hD n e) (hcore n e)
        (w n e) (hw n e) (ho n e) δ hδ hg)
    have hle := (measure_mono (μ := P n) hs).trans hn.le
    simpa only [ENNReal.ofReal_toReal htop] using hle

end GaussianContractionContinuity
end ResidualProcesses
