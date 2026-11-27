import ResidualProcesses.ScaleRankLaw
import ResidualProcesses.IndependentReferenceKernel

/-! Measurable independent vector-reference experiments, preserving all
within-row dependence of smoothing statistics. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace VectorReferenceKernel

variable {E A : Type*} [MeasurableSpace E] [MeasurableSpace A] [Inhabited A]

noncomputable def rows (K : Kernel E A) : (B : ℕ) → Kernel E (Fin B → A)
  | 0 => Kernel.const E (Measure.dirac (fun _ ↦ (default : A)))
  | B+1 => (K ×ₖ rows K B).map
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (B+1) ↦ A) 0).symm

instance rows_markov (K : Kernel E A) [IsMarkovKernel K] (B : ℕ) : IsMarkovKernel (rows K B) := by
  induction B with
  | zero => unfold rows; infer_instance
  | succ B ih =>
      unfold rows
      letI := ih
      exact Kernel.IsMarkovKernel.map _ (MeasurableEquiv.measurable _)

/-- The recursively constructed kernel is exactly the conditional iid
product, not merely a kernel with matching one-dimensional marginals. -/
theorem rows_apply (K : Kernel E A) [IsMarkovKernel K] (B : ℕ) (e : E) :
    rows K B e=Measure.pi (fun _ : Fin B ↦ K e) := by
  induction B with
  | zero =>
      rw [rows,Kernel.const_apply,Measure.pi_of_empty _ (fun _ : Fin 0 ↦ (default : A))]
  | succ B ih =>
      rw [rows,Kernel.map_apply _ (MeasurableEquiv.measurable _),Kernel.prod_apply,ih]
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (B+1) ↦ K e) 0).symm.map_eq

/-- Appending independent reference rows to the original conditional
primary law gives exactly the product experiment. This uses the established
original joint law, rather than replacing that sample by a new draw. -/
theorem original_joint_with_references (M : Measure (E × A)) [IsProbabilityMeasure M]
    (K L : Kernel E A) [IsMarkovKernel K] [IsMarkovKernel L]
    (hM : M.IsCondKernel K) (B : ℕ) :
    (M ⊗ₘ (rows L B).prodMkRight A).map
      (MeasurableEquiv.prodAssoc : (E × A) × (Fin B → A) ≃ᵐ E × (A × (Fin B → A)))=
      M.fst ⊗ₘ (K ×ₖ rows L B) := by
  let e := (MeasurableEquiv.prodAssoc : (E × A) × (Fin B → A) ≃ᵐ E × (A × (Fin B → A)))
  have hh : (M.fst ⊗ₘ (K ×ₖ rows L B)).map e.symm=M ⊗ₘ (rows L B).prodMkRight A := by
    rw [ConditionalParameterMaps.kernel_product_as_compProd,Measure.compProd_assoc,hM.disintegrate]
  rw [← hh,Measure.map_map e.measurable e.symm.measurable]
  have he : e ∘ e.symm=id := by funext v; exact e.apply_symm_apply v
  rw [he,Measure.map_id]

noncomputable def experiment (K L : Kernel E A) (B : ℕ) := K ×ₖ rows L B

instance experiment_markov (K L : Kernel E A) [IsMarkovKernel K] [IsMarkovKernel L] (B : ℕ) :
    IsMarkovKernel (experiment K L B) := by unfold experiment; infer_instance

theorem experiment_apply (K L : Kernel E A) [IsMarkovKernel K] [IsMarkovKernel L] (B : ℕ) (e : E) :
    experiment K L B e=(K e).prod (Measure.pi (fun _ : Fin B ↦ L e)) := by
  rw [experiment,Kernel.prod_apply,rows_apply]

/-- Any measurable vector-rank event has a measurable conditional probability. -/
theorem event_probability_measurable (K L : Kernel E A) [IsMarkovKernel K] [IsMarkovKernel L]
    (B : ℕ) (S : Set (A × (Fin B → A))) (hS : MeasurableSet S) :
    Measurable (fun e ↦ ((K e).prod (Measure.pi (fun _ : Fin B ↦ L e))).real S) := by
  have hm := ENNReal.measurable_toReal.comp ((experiment K L B).measurable_coe hS)
  simpa only [Function.comp_def,experiment_apply,Measure.real] using hm

/-- The actual unconditional experiment averages its conditional vector
probabilities, with no assumption of independence across coordinates. -/
theorem unconditional_event (P : Measure E) [IsProbabilityMeasure P]
    (K L : Kernel E A) [IsMarkovKernel K] [IsMarkovKernel L]
    (B : ℕ) (S : Set (A × (Fin B → A))) (hS : MeasurableSet S) :
    (P ⊗ₘ experiment K L B).real {z | z.2 ∈ S}=
      ∫ e, ((K e).prod (Measure.pi (fun _ : Fin B ↦ L e))).real S ∂P := by
  have hjoint : MeasurableSet {z : E × (A × (Fin B → A)) | z.2 ∈ S} := measurable_snd hS
  let f := ({z : E × (A × (Fin B → A)) | z.2 ∈ S}).indicator (fun _ ↦ (1 : ℝ))
  have hf : Integrable f (P ⊗ₘ experiment K L B) := (integrable_const 1).indicator hjoint
  rw [← integral_indicator_one hjoint]
  change (∫ z, f z ∂P ⊗ₘ experiment K L B)=_
  rw [Measure.integral_compProd hf]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro e
  change (∫ z, S.indicator 1 z ∂experiment K L B e)=_
  rw [integral_indicator_one hS,experiment_apply]

/-- Changing-summary unconditional probabilities follow from conditional
calibration in outer probability. -/
theorem conditional_to_unconditional {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (H : ℕ → Type*) [∀ n, MeasurableSpace (H n)]
    (Q : (n : ℕ) → Ω → H n) (hQ : ∀ n, Measurable (Q n))
    (K L : (n : ℕ) → Kernel (H n) A) [∀ n, IsMarkovKernel (K n)] [∀ n, IsMarkovKernel (L n)]
    (B : ℕ → ℕ) (S : (n : ℕ) → Set (A × (Fin (B n) → A))) (hS : ∀ n, MeasurableSet (S n))
    (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n ∧ q n ≤ 1)
    (hc : ∀ a : ℝ, 0 < a → Tendsto (fun n ↦ P n {ω |
      a < |((K n (Q n ω)).prod (Measure.pi (fun _ : Fin (B n) ↦ L n (Q n ω)))).real (S n)-q n|}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ((P n).map (Q n) ⊗ₘ experiment (K n) (L n) (B n)).real
      {z | z.2 ∈ S n}-q n) atTop (𝓝 0) := by
  haveI (n : ℕ) : IsProbabilityMeasure ((P n).map (Q n)) :=
    ⟨by rw [Measure.map_apply (hQ n) MeasurableSet.univ]; simp⟩
  let f := fun n e ↦ ((K n e).prod (Measure.pi (fun _ : Fin (B n) ↦ L n e))).real (S n)
  have hf n : Measurable (f n) := event_probability_measurable (K n) (L n) (B n) (S n) (hS n)
  have hlim := BoundedConditionalProbability.conditional_to_unconditional P (fun n ω ↦ f n (Q n ω))
    (fun n ↦ (hf n).comp (hQ n)) (fun _ _ ↦ ⟨measureReal_nonneg,measureReal_le_one⟩) q hq hc
  have he n : ((P n).map (Q n) ⊗ₘ experiment (K n) (L n) (B n)).real
      {z | z.2 ∈ S n}=∫ ω, f n (Q n ω) ∂P n := by
    rw [unconditional_event _ _ _ _ _ (hS n)]
    exact integral_map (hQ n).aemeasurable (hf n).aestronglyMeasurable
  simpa only [he] using hlim

end VectorReferenceKernel
end ResidualProcesses
