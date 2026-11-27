import ResidualProcesses.CountableExtension

/-! Reindexing consistent real finite-dimensional laws. Repeated indices
are allowed: a finite vector may evaluate the same original coordinate
more than once. This is useful for countable dense enumerations. -/

open MeasureTheory ProbabilityTheory Finset

namespace ResidualProcesses
namespace ReindexedLaws

/-- Pull a finite coordinate vector back along an arbitrary index map. -/
noncomputable def coordinates {T S : Type*} [DecidableEq S] (q : T → S) (I : Finset T)
    (x : (I.image q) → ℝ) (i : I) : ℝ := by
  classical
  exact x ⟨q i.val,mem_image_of_mem q i.property⟩

theorem coordinates_measurable {T S : Type*} [DecidableEq S] (q : T → S) (I : Finset T) :
    Measurable (coordinates q I) := by
  classical
  exact Measurable.of_eval (fun i ↦ measurable_pi_apply _)

noncomputable def family {T S : Type*} (q : T → S)
    (μ : (I : Finset S) → Measure (I → ℝ)) (I : Finset T) : Measure (I → ℝ) := by
  classical
  exact (μ (I.image q)).map (coordinates q I)

instance family_probability {T S : Type*} (q : T → S)
    (μ : (I : Finset S) → Measure (I → ℝ)) [∀ I, IsProbabilityMeasure (μ I)] (I : Finset T) :
    IsProbabilityMeasure (family q μ I) := by
  classical
  unfold family
  infer_instance

/-- Consistency is preserved by reindexing, including noninjective maps. -/
theorem family_projective {T S : Type*} (q : T → S)
    (μ : (I : Finset S) → Measure (I → ℝ))
    (hμ : IsProjectiveMeasureFamily (α := fun _ : S ↦ ℝ) μ) :
    IsProjectiveMeasureFamily (α := fun _ : T ↦ ℝ) (family q μ) := by
  classical
  intro I J hJI
  unfold family
  rw [hμ (I.image q) (J.image q) (image_subset_image hJI)]
  rw [Measure.map_map (coordinates_measurable q J) (Finset.measurable_restrict₂ _),
    Measure.map_map (g := Finset.restrict₂ (π := fun _ : T ↦ ℝ) hJI)
      (Finset.measurable_restrict₂ _) (coordinates_measurable q I)]
  congr 1

/-- Any countable list of coordinates from a projective family has a
realization on a probability space, with all finite vector laws proved. -/
theorem exists_sequence_law {T : Type*} (q : ℕ → T)
    (μ : (I : Finset T) → Measure (I → ℝ)) [∀ I, IsProbabilityMeasure (μ I)]
    (hμ : IsProjectiveMeasureFamily (α := fun _ : T ↦ ℝ) μ) :
    ∃ P : Measure (ℕ → ℝ), IsProbabilityMeasure P ∧
      IsProjectiveLimit (α := fun _ : ℕ ↦ ℝ) P (family q μ) :=
  CountableExtension.exists_projective_extension (family q μ) (family_projective q μ hμ)

end ReindexedLaws
end ResidualProcesses
