import ResidualProcesses.ProjectedCalibration
import ResidualProcesses.BoundedConditionalProbability

/-! A measurable iid reference-row kernel and its actual joint experiment.
This links conditional rank probabilities to unconditional rejection measures. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ResidualProcesses
namespace IndependentReferenceKernel

variable {E : Type*} [MeasurableSpace E]

noncomputable def rows (K : Kernel E ℝ) : (B : ℕ) → Kernel E (Fin B → ℝ)
  | 0 => Kernel.const E (Measure.dirac 0)
  | B+1 => (K ×ₖ rows K B).map
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (B+1) ↦ ℝ) 0).symm

instance rows_markov (K : Kernel E ℝ) [IsMarkovKernel K] (B : ℕ) : IsMarkovKernel (rows K B) := by
  induction B with
  | zero => unfold rows; infer_instance
  | succ B ih =>
      unfold rows
      letI := ih
      exact Kernel.IsMarkovKernel.map _ (MeasurableEquiv.measurable _)

/-- The recursively constructed kernel is exactly the conditional iid
product, not merely a kernel with matching one-dimensional marginals. -/
theorem rows_apply (K : Kernel E ℝ) [IsMarkovKernel K] (B : ℕ) (e : E) :
    rows K B e=Measure.pi (fun _ : Fin B ↦ K e) := by
  induction B with
  | zero =>
      rw [rows,Kernel.const_apply,Measure.pi_of_empty _ (0 : Fin 0 → ℝ)]
  | succ B ih =>
      rw [rows,Kernel.map_apply _ (MeasurableEquiv.measurable _),Kernel.prod_apply,ih]
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (B+1) ↦ K e) 0).symm.map_eq

/-- Appending independent reference rows to the original conditional
primary law gives exactly the product experiment. This uses the established
original joint law, rather than replacing that sample by a new draw. -/
theorem original_joint_with_references (M : Measure (E × ℝ)) [IsProbabilityMeasure M]
    (K L : Kernel E ℝ) [IsMarkovKernel K] [IsMarkovKernel L]
    (hM : M.IsCondKernel K) (B : ℕ) :
    (M ⊗ₘ (rows L B).prodMkRight ℝ).map
      (MeasurableEquiv.prodAssoc : (E × ℝ) × (Fin B → ℝ) ≃ᵐ E × (ℝ × (Fin B → ℝ)))=
      M.fst ⊗ₘ (K ×ₖ rows L B) := by
  let e := (MeasurableEquiv.prodAssoc : (E × ℝ) × (Fin B → ℝ) ≃ᵐ E × (ℝ × (Fin B → ℝ)))
  have hh : (M.fst ⊗ₘ (K ×ₖ rows L B)).map e.symm=M ⊗ₘ (rows L B).prodMkRight ℝ := by
    rw [ConditionalParameterMaps.kernel_product_as_compProd,Measure.compProd_assoc,hM.disintegrate]
  rw [← hh,Measure.map_map e.measurable e.symm.measurable]
  have he : e ∘ e.symm=id := by funext v; exact e.apply_symm_apply v
  rw [he,Measure.map_id]

noncomputable def experiment (K L : Kernel E ℝ) (B : ℕ) := K ×ₖ rows L B

instance experiment_markov (K L : Kernel E ℝ) [IsMarkovKernel K] [IsMarkovKernel L] (B : ℕ) :
    IsMarkovKernel (experiment K L B) := by unfold experiment; infer_instance

theorem experiment_apply (K L : Kernel E ℝ) [IsMarkovKernel K] [IsMarkovKernel L] (B : ℕ) (e : E) :
    experiment K L B e=(K e).prod (Measure.pi (fun _ : Fin B ↦ L e)) := by
  rw [experiment,Kernel.prod_apply,rows_apply]

/-- Measurability also includes the zero and all-reject integer cutoffs. -/
theorem rejection_event_measurable (B k : ℕ) : MeasurableSet (SingleRankReplacement.rejection B k) := by
  by_cases hk : k=0
  · rw [hk,RankRounding.zero_rejection]
    exact MeasurableSet.empty
  by_cases hB : k ≤ B
  · exact SingleRankReplacement.rejection_measurable B k (Nat.pos_of_ne_zero hk) hB
  have he : SingleRankReplacement.rejection B k=Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    change 1+(Finset.univ.filter (fun i : Fin B ↦ z.1 ≤ z.2 i)).card ≤ k
    have hh := Finset.card_filter_le (s := (Finset.univ : Finset (Fin B))) (p := fun i ↦ z.1 ≤ z.2 i)
    simp only [Finset.card_univ,Fintype.card_fin] at hh
    omega
  rw [he]
  exact MeasurableSet.univ

/-- Measurability of the actual conditional rejection probability. -/
theorem rejection_probability_measurable (K L : Kernel E ℝ)
    [IsMarkovKernel K] [IsMarkovKernel L] (B k : ℕ) :
    Measurable (fun e ↦ ((K e).prod (Measure.pi (fun _ : Fin B ↦ L e))).real
      (SingleRankReplacement.rejection B k)) := by
  have hm := ENNReal.measurable_toReal.comp ((experiment K L B).measurable_coe
    (rejection_event_measurable B k))
  simpa only [Function.comp_def,experiment_apply,Measure.real] using hm

/-- The unconditional rejection measure is the average of the proved
conditional rejection probabilities in the generated experiment. -/
theorem unconditional_rejection (P : Measure E) [IsProbabilityMeasure P]
    (K L : Kernel E ℝ) [IsMarkovKernel K] [IsMarkovKernel L]
    (B k : ℕ) :
    (P ⊗ₘ experiment K L B).real {z | z.2 ∈ SingleRankReplacement.rejection B k}=
      ∫ e, ((K e).prod (Measure.pi (fun _ : Fin B ↦ L e))).real
        (SingleRankReplacement.rejection B k) ∂P := by
  let S := SingleRankReplacement.rejection B k
  have hS : MeasurableSet S := rejection_event_measurable B k
  have hjoint : MeasurableSet {z : E × (ℝ × (Fin B → ℝ)) | z.2 ∈ S} := measurable_snd hS
  let f := ({z : E × (ℝ × (Fin B → ℝ)) | z.2 ∈ S}).indicator (fun _ ↦ (1 : ℝ))
  have hf : Integrable f (P ⊗ₘ experiment K L B) := (integrable_const 1).indicator hjoint
  rw [← integral_indicator_one hjoint]
  change (∫ z, f z ∂P ⊗ₘ experiment K L B)=_
  rw [Measure.integral_compProd hf]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro e
  change (∫ z, S.indicator 1 z ∂experiment K L B e)=_
  rw [integral_indicator_one hS,experiment_apply]

/-- Conditional rank error bounds integrate to the actual generated
experiment, with changing summary spaces and sampling measures. -/
theorem conditional_rank_to_unconditional {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (H : ℕ → Type*) [∀ n, MeasurableSpace (H n)]
    (Q : (n : ℕ) → Ω → H n) (hQ : ∀ n, Measurable (Q n))
    (K L : (n : ℕ) → Kernel (H n) ℝ) [∀ n, IsMarkovKernel (K n)] [∀ n, IsMarkovKernel (L n)]
    (B k : ℕ → ℕ) (q : ℕ → ℝ) (hq : ∀ n, 0 ≤ q n ∧ q n ≤ 1)
    (hc : ∀ a : ℝ, 0 < a → Tendsto (fun n ↦ P n {ω |
      a < |((K n (Q n ω)).prod (Measure.pi (fun _ : Fin (B n) ↦ L n (Q n ω)))).real
        (SingleRankReplacement.rejection (B n) (k n))-q n|}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ((P n).map (Q n) ⊗ₘ experiment (K n) (L n) (B n)).real
      {z | z.2 ∈ SingleRankReplacement.rejection (B n) (k n)}-q n) atTop (𝓝 0) := by
  haveI (n : ℕ) : IsProbabilityMeasure ((P n).map (Q n)) :=
    ⟨by rw [Measure.map_apply (hQ n) MeasurableSet.univ]; simp⟩
  let f := fun n e ↦ ((K n e).prod (Measure.pi (fun _ : Fin (B n) ↦ L n e))).real
    (SingleRankReplacement.rejection (B n) (k n))
  have hf n : Measurable (f n) := rejection_probability_measurable (K n) (L n) (B n) (k n)
  have hlim := BoundedConditionalProbability.conditional_to_unconditional P (fun n ω ↦ f n (Q n ω))
    (fun n ↦ (hf n).comp (hQ n)) (fun _ _ ↦ ⟨measureReal_nonneg,measureReal_le_one⟩) q hq hc
  have he n : ((P n).map (Q n) ⊗ₘ experiment (K n) (L n) (B n)).real
      {z | z.2 ∈ SingleRankReplacement.rejection (B n) (k n)}=∫ ω, f n (Q n ω) ∂P n := by
    rw [unconditional_rejection]
    exact integral_map (hQ n).aemeasurable (hf n).aestronglyMeasurable
  simpa only [he] using hlim

/-- Rejection limits in the actual generated joint experiment. -/
def UnconditionalRankValid {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) (H : ℕ → Type*) [∀ n, MeasurableSpace (H n)]
    (Q : (n : ℕ) → Ω → H n) (K L : (n : ℕ) → Kernel (H n) ℝ) : Prop :=
    (∀ (B : ℕ) (α : ℝ), 0 ≤ α → α < 1 →
      Tendsto (fun n ↦ ((P n).map (Q n) ⊗ₘ experiment (K n) (L n) B).real
        {z | z.2 ∈ SingleRankReplacement.rejection B ⌊α*(B+1 : ℕ)⌋₊}) atTop
          (𝓝 ((⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ)))) ∧
    (∀ B : ℕ → ℕ, Tendsto B atTop atTop → ∀ α : ℝ, 0 < α → α < 1 →
      Tendsto (fun n ↦ ((P n).map (Q n) ⊗ₘ experiment (K n) (L n) (B n)).real
        {z | z.2 ∈ SingleRankReplacement.rejection (B n) ⌊α*(B n+1 : ℕ)⌋₊}) atTop (𝓝 α))

/-- Fixed and arbitrarily growing B unconditional calibration follows
from the proved conditional result, for the actual independent reference
experiment. The zero-cutoff case is included automatically. -/
theorem rank_valid_unconditional {Ω : Type*} [MeasurableSpace Ω]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (H : ℕ → Type*) [∀ n, MeasurableSpace (H n)]
    (Q : (n : ℕ) → Ω → H n) (hQ : ∀ n, Measurable (Q n))
    (K L : (n : ℕ) → Kernel (H n) ℝ) [∀ n, IsMarkovKernel (K n)] [∀ n, IsMarkovKernel (L n)]
    (hc : ProjectedCalibration.RankValid P (fun n ω ↦ K n (Q n ω)) (fun n ω ↦ L n (Q n ω))) :
    UnconditionalRankValid P H Q K L := by
  constructor
  · intro B α hα hα1
    let q : ℝ := (⌊α*(B+1 : ℕ)⌋₊ : ℝ)/(B+1 : ℕ)
    have hq : 0 ≤ q ∧ q ≤ 1 := by
      constructor
      · positivity
      · apply (div_le_iff₀ (by positivity : (0 : ℝ)<(B+1 : ℕ))).mpr
        have hf := Nat.floor_le (mul_nonneg hα (by positivity : (0 : ℝ)≤(B+1 : ℕ)))
        have hn : (0 : ℝ)<(B+1 : ℕ) := by positivity
        change (⌊α*(B+1 : ℕ)⌋₊ : ℝ) ≤ 1*(B+1 : ℕ)
        nlinarith
    have hh := conditional_rank_to_unconditional P H Q hQ K L (fun _ ↦ B)
      (fun _ ↦ ⌊α*(B+1 : ℕ)⌋₊) (fun _ ↦ q) (fun _ ↦ hq) (hc.1 B α hα hα1)
    simpa only [sub_add_cancel,zero_add] using hh.add_const q
  · intro B hB α hα hα1
    have hh := conditional_rank_to_unconditional P H Q hQ K L B
      (fun n ↦ ⌊α*(B n+1 : ℕ)⌋₊) (fun _ ↦ α) (fun _ ↦ ⟨hα.le,hα1.le⟩) (hc.2 B hB α hα hα1)
    simpa only [sub_add_cancel,zero_add] using hh.add_const α

end IndependentReferenceKernel
end ResidualProcesses
