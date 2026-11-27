import Paper0.HomogeneousOrdering
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! **Conditional moments and their scope** (supplement, Section "Interpreting
and calculating the mean function", first paragraph).

For an integrable real `U` and a real random variable `T`, mean independence
`E(U | T) = 0` is equivalent to `E{U 1{T ≤ t}} = 0` for every real `t`
(`mean_independence_iff`).  The forward implication is the defining property
of the conditional expectation on the sets `{T ≤ t}`.  For the converse, the
two finite measures `B ↦ E{U⁺ 1{T ∈ B}}` and `B ↦ E{U⁻ 1{T ∈ B}}` agree on all
lower half-lines, hence everywhere (`Measure.ext_of_Iic`), so
`E{U 1{T ∈ B}} = 0` for every Borel set `B` (`setIntegral_preimage_zero`),
which characterises the zero conditional expectation given `σ(T)`.

"The same argument applies conditionally on the design"
(`mean_independence_cond_iff`): for a sub-σ-algebra `𝒟` (the design),
`E(U | T, 𝒟) = 0` if and only if `E{U 1{T ≤ t} | 𝒟} = 0` for every `t`; the
measures `s ↦ E{U^± 1_s}` agree on the π-system of sets `A ∩ {T ∈ B}`,
`A ∈ 𝒟`, which generates `σ(T) ∨ 𝒟`. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace P0.MeanIndependence

section Uncond

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **The measure argument**: for a finite measure `μ` and an integrable `U`,
if `∫_{T ≤ t} U dμ = 0` for every `t`, then `∫_{T ∈ B} U dμ = 0` for every
Borel set `B`. -/
theorem setIntegral_preimage_zero (μ : Measure Ω) [IsFiniteMeasure μ] (U T : Ω → ℝ)
    (hU : Integrable U μ) (hT : Measurable T)
    (h : ∀ t : ℝ, ∫ ω in {ω | T ω ≤ t}, U ω ∂μ = 0) (B : Set ℝ) (hB : MeasurableSet B) :
    ∫ ω in T ⁻¹' B, U ω ∂μ = 0 := by
  set νp := (μ.withDensity (fun ω ↦ ENNReal.ofReal (U ω))).map T
  set νn := (μ.withDensity (fun ω ↦ ENNReal.ofReal (-U ω))).map T
  have : IsFiniteMeasure (μ.withDensity (fun ω ↦ ENNReal.ofReal (U ω))) :=
    isFiniteMeasure_withDensity_ofReal hU.2
  have : IsFiniteMeasure (μ.withDensity (fun ω ↦ ENNReal.ofReal (-U ω))) :=
    isFiniteMeasure_withDensity_ofReal hU.neg.2
  have happ : ∀ B, MeasurableSet B → νp B = ∫⁻ ω in T ⁻¹' B, ENNReal.ofReal (U ω) ∂μ :=
    fun B hB ↦ by rw [Measure.map_apply hT hB, withDensity_apply _ (hT hB)]
  have happn : ∀ B, MeasurableSet B → νn B = ∫⁻ ω in T ⁻¹' B, ENNReal.ofReal (-U ω) ∂μ :=
    fun B hB ↦ by rw [Measure.map_apply hT hB, withDensity_apply _ (hT hB)]
  have hsplit : ∀ B, MeasurableSet B →
      ∫ ω in T ⁻¹' B, U ω ∂μ = (νp B).toReal - (νn B).toReal := fun B hB ↦ by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hU.integrableOn, happ B hB,
      happn B hB]
  have hIic : ∀ t, νp (Iic t) = νn (Iic t) := by
    intro t
    have h1 := hsplit (Iic t) measurableSet_Iic
    have h2 : ∫ ω in T ⁻¹' Iic t, U ω ∂μ = 0 := h t
    rw [h2] at h1
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      (by linarith)
  have heq : νp = νn := Measure.ext_of_Iic νp νn hIic
  rw [hsplit B hB, heq, sub_self]

/-- **Mean independence through lower half-lines**: for an integrable `U` and a
measurable real `T`, `E(U | T) = 0` almost surely if and only if
`E{U 1{T ≤ t}} = 0` for every `t`. -/
theorem mean_independence_iff (P : Measure Ω) [IsProbabilityMeasure P] (U T : Ω → ℝ)
    (hU : Integrable U P) (hT : Measurable T) :
    P[U | MeasurableSpace.comap T inferInstance] =ᵐ[P] 0 ↔
      ∀ t : ℝ, ∫ ω in {ω | T ω ≤ t}, U ω ∂P = 0 := by
  have hm : MeasurableSpace.comap T (inferInstance : MeasurableSpace ℝ) ≤ mΩ := hT.comap_le
  constructor
  · intro h t
    have hs : MeasurableSet[MeasurableSpace.comap T (inferInstance : MeasurableSpace ℝ)]
        {ω | T ω ≤ t} := ⟨Iic t, measurableSet_Iic, rfl⟩
    calc ∫ ω in {ω | T ω ≤ t}, U ω ∂P
          = ∫ ω in {ω | T ω ≤ t}, (P[U | MeasurableSpace.comap T inferInstance]) ω ∂P :=
          (setIntegral_condExp hm hU hs).symm
      _ = ∫ ω in {ω | T ω ≤ t}, (0 : Ω → ℝ) ω ∂P :=
          setIntegral_congr_ae (hm _ hs) (h.mono (fun ω hω _ ↦ hω))
      _ = 0 := by simp
  · intro h
    have hz := ae_eq_condExp_of_forall_setIntegral_eq hm hU (g := 0)
      (fun s _ _ ↦ integrableOn_zero)
      (fun s hs _ ↦ by
        obtain ⟨B, hB, rfl⟩ := hs
        rw [setIntegral_preimage_zero P U T hU hT h B hB]
        simp)
      stronglyMeasurable_zero.aestronglyMeasurable
    exact hz.symm

end Uncond

section Rect

variable {Ω : Type*}

/-- The sets `A ∩ {T ∈ B}`, `A ∈ 𝒟`, `B` Borel. -/
def rectangles (mD : MeasurableSpace Ω) (T : Ω → ℝ) : Set (Set Ω) :=
  {s | ∃ A, MeasurableSet[mD] A ∧ ∃ B : Set ℝ, MeasurableSet B ∧ s = A ∩ T ⁻¹' B}

theorem rectangles_isPiSystem (mD : MeasurableSpace Ω) (T : Ω → ℝ) :
    IsPiSystem (rectangles mD T) := by
  rintro _ ⟨A, hA, B, hB, rfl⟩ _ ⟨A', hA', B', hB', rfl⟩ _
  refine ⟨A ∩ A', hA.inter hA', B ∩ B', hB.inter hB', ?_⟩
  ext ω
  simp only [mem_inter_iff, mem_preimage]
  tauto

theorem rectangles_generate (mD : MeasurableSpace Ω) (T : Ω → ℝ) :
    mD ⊔ MeasurableSpace.comap T inferInstance = MeasurableSpace.generateFrom (rectangles mD T) := by
  apply le_antisymm
  · refine sup_le (fun A hA ↦ ?_) (fun s hs ↦ ?_)
    · exact MeasurableSpace.measurableSet_generateFrom ⟨A, hA, univ, MeasurableSet.univ, by simp⟩
    · obtain ⟨B, hB, rfl⟩ := hs
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨univ, MeasurableSet.univ, B, hB, by simp⟩
  · refine MeasurableSpace.generateFrom_le (fun s hs ↦ ?_)
    obtain ⟨A, hA, B, hB, rfl⟩ := hs
    exact (le_sup_left (a := mD) (b := MeasurableSpace.comap T inferInstance) A hA).inter
      (le_sup_right (a := mD) (b := MeasurableSpace.comap T inferInstance) _ ⟨B, hB, rfl⟩)

end Rect

section Cond

variable {Ω : Type*} {mD mΩ : MeasurableSpace Ω}

/-- **Mean independence conditionally on the design**: for a sub-σ-algebra
`𝒟` (`mD ≤ mΩ`), an integrable `U` and a measurable real `T`,
`E(U | T, 𝒟) = 0` almost surely if and only if `E{U 1{T ≤ t} | 𝒟} = 0` almost
surely for every `t`. -/
theorem mean_independence_cond_iff (P : Measure Ω) [IsProbabilityMeasure P]
    (hD : mD ≤ mΩ) (U T : Ω → ℝ) (hU : Integrable U P)
    (hT : Measurable T) :
    P[U | mD ⊔ MeasurableSpace.comap T inferInstance] =ᵐ[P] 0 ↔
      ∀ t : ℝ, P[{ω | T ω ≤ t}.indicator U | mD] =ᵐ[P] 0 := by
  have hm : mD ⊔ MeasurableSpace.comap T (inferInstance : MeasurableSpace ℝ) ≤ mΩ :=
    sup_le hD hT.comap_le
  have hIicm : ∀ t, MeasurableSet {ω | T ω ≤ t} := fun t ↦ hT measurableSet_Iic
  constructor
  · intro h t
    have hz := ae_eq_condExp_of_forall_setIntegral_eq hD (hU.indicator (hIicm t)) (g := 0)
      (fun s _ _ ↦ integrableOn_zero)
      (fun A hA _ ↦ by
        have hs : MeasurableSet[mD ⊔ MeasurableSpace.comap T inferInstance]
            (A ∩ {ω | T ω ≤ t}) :=
          (le_sup_left (a := mD) (b := MeasurableSpace.comap T inferInstance) A hA).inter
            (le_sup_right (a := mD) (b := MeasurableSpace.comap T inferInstance) _
              ⟨Iic t, measurableSet_Iic, rfl⟩)
        rw [setIntegral_indicator (hIicm t), ← setIntegral_condExp hm hU hs,
          setIntegral_congr_ae (hm _ hs) (h.mono (fun ω hω _ ↦ hω))]
        simp)
      stronglyMeasurable_zero.aestronglyMeasurable
    exact hz.symm
  · intro h
    -- rectangle integrals vanish
    have hrect : ∀ A, MeasurableSet[mD] A → ∀ B : Set ℝ, MeasurableSet B →
        ∫ ω in A ∩ T ⁻¹' B, U ω ∂P = 0 := by
      intro A hA B hB
      have hAm : MeasurableSet A := hD A hA
      have hlow : ∀ t : ℝ, ∫ ω in {ω | T ω ≤ t}, U ω ∂(P.restrict A) = 0 := by
        intro t
        rw [Measure.restrict_restrict (hIicm t), Set.inter_comm, ← setIntegral_indicator (hIicm t),
          ← setIntegral_condExp hD (hU.indicator (hIicm t)) hA,
          setIntegral_congr_ae hAm ((h t).mono (fun ω hω _ ↦ hω))]
        simp
      have h0 := setIntegral_preimage_zero (P.restrict A) U T hU.restrict hT hlow B hB
      rwa [Measure.restrict_restrict (hT hB), Set.inter_comm] at h0
    -- the positive and negative parts agree on `σ(T) ∨ 𝒟`
    set μp := P.withDensity (fun ω ↦ ENNReal.ofReal (U ω))
    set μn := P.withDensity (fun ω ↦ ENNReal.ofReal (-U ω))
    have : IsFiniteMeasure μp := isFiniteMeasure_withDensity_ofReal hU.2
    have : IsFiniteMeasure μn := isFiniteMeasure_withDensity_ofReal hU.neg.2
    have hsplit : ∀ s, MeasurableSet s →
        ∫ ω in s, U ω ∂P = (μp s).toReal - (μn s).toReal := fun s hs ↦ by
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hU.integrableOn,
        withDensity_apply _ hs, withDensity_apply _ hs]
    have hrect' : ∀ s ∈ rectangles mD T, μp s = μn s := by
      rintro _ ⟨A, hA, B, hB, rfl⟩
      have hs : MeasurableSet (A ∩ T ⁻¹' B) := (hD A hA).inter (hT hB)
      have h1 := hsplit _ hs
      rw [hrect A hA B hB] at h1
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
        (by linarith)
    have htrim : μp.trim hm = μn.trim hm := by
      refine ext_of_generate_finite (rectangles mD T) (rectangles_generate mD T)
        (rectangles_isPiSystem mD T) (fun s hs ↦ ?_) ?_
      · have hsm : MeasurableSet[mD ⊔ MeasurableSpace.comap T inferInstance] s := by
          rw [rectangles_generate mD T]
          exact MeasurableSpace.measurableSet_generateFrom hs
        rw [trim_measurableSet_eq hm hsm, trim_measurableSet_eq hm hsm]
        exact hrect' s hs
      · rw [trim_measurableSet_eq hm MeasurableSet.univ, trim_measurableSet_eq hm MeasurableSet.univ]
        exact hrect' univ ⟨univ, MeasurableSet.univ, univ, MeasurableSet.univ, by simp⟩
    have hz := ae_eq_condExp_of_forall_setIntegral_eq hm hU (g := 0)
      (fun s _ _ ↦ integrableOn_zero)
      (fun s hs _ ↦ by
        have h1 := hsplit s (hm s hs)
        have h2 : μp s = μn s := by
          rw [← trim_measurableSet_eq hm hs, ← trim_measurableSet_eq hm hs (μ := μn), htrim]
        rw [h1, h2, sub_self]
        simp)
      stronglyMeasurable_zero.aestronglyMeasurable
    exact hz.symm

end Cond

end P0.MeanIndependence
