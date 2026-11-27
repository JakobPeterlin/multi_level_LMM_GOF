import ResidualProcesses.MarkedCLT
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Process.Basic

/-! Transport of sampling laws through probability-preserving maps.
In particular this justifies viewing the two independent samples as
coordinate projections of their product space. -/

open MeasureTheory ProbabilityTheory

namespace ResidualProcesses
namespace ProductSampling

/-- Regrouping mutually independent coordinates into disjoint rows
preserves independence of the complete rows, even for infinite arrays. -/
theorem independent_rows
    {ι κ Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ι × κ → Ω → A) (hX : ∀ p, Measurable (X p)) (hi : iIndepFun X P) :
    iIndepFun (fun i ω j ↦ X (i,j) ω) P := by
  have hm : Measurable (fun ω p ↦ X p ω) := .of_eval hX
  have hrow (i : ι) : iIndepFun (fun j ↦ X (i,j)) P :=
    hi.precomp (fun _ _ h ↦ (Prod.mk.inj h).2)
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun _ ↦ .of_eval fun _ ↦ hX _)]
  have heq : (fun ω i j ↦ X (i,j) ω) =
      (MeasurableEquiv.curry ι κ A) ∘ (fun ω p ↦ X p ω) := rfl
  rw [heq,← Measure.map_map (MeasurableEquiv.curry ι κ A).measurable hm,
    hi.map_fun_eq_infinitePi_map hX,
    Measure.infinitePi_map_curry (fun i j ↦ P.map (X (i,j)))]
  congr 1
  funext i
  exact ((hrow i).map_fun_eq_infinitePi_map (fun j ↦ hX (i,j))).symm

theorem pullback_identDistrib
    {Ω E A : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace A]
    {P : Measure Ω} {ν : Measure E} (φ : Ω → E) (hφ : HasLaw φ ν P)
    (X : E → A) (hX : Measurable X) : IdentDistrib (X ∘ φ) X P ν :=
  ((hasLaw_map hX.aemeasurable).comp hφ).identDistrib (hasLaw_map hX.aemeasurable)

theorem pullback_independence
    {Ω E A B : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure Ω} {ν : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (φ : Ω → E) (hφ : HasLaw φ ν P)
    (X : E → A) (Y : E → B) (hX : Measurable X) (hY : Measurable Y)
    (hi : IndepFun X Y ν) : IndepFun (X ∘ φ) (Y ∘ φ) P :=
  indepFun_of_identDistrib_pair hi
    (pullback_identDistrib φ hφ (fun e ↦ (X e,Y e)) (hX.prodMk hY)).symm

theorem pullback_gaussian
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {ν : Measure E} (φ : Ω → E) (hφ : HasLaw φ ν P)
    (X : E → ℝ) (hX : HasGaussianLaw X ν) : HasGaussianLaw (X ∘ φ) P := by
  have := hX.isGaussian_map
  exact ((hasLaw_map hX.aemeasurable).comp hφ).hasGaussianLaw

/-- Independent coordinate samples give independent pairs on their
product sampling space. This derives independence of the pairs from
the two sample laws, rather than imposing another data assumption. -/
theorem independent_pairs
    {ι E Ω A B : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace B]
    (ν : Measure E) (P : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (C : ι → E → A) (η : ι → Ω → B)
    (hC : ∀ i, Measurable (C i)) (hη : ∀ i, Measurable (η i))
    (hiC : iIndepFun C ν) (hiη : iIndepFun η P) :
    iIndepFun (fun i (p : E × Ω) ↦ (C i p.1,η i p.2)) (ν.prod P) := by
  classical
  rw [iIndepFun_iff_finset]
  intro S
  let μ : S → Measure A := fun i ↦ ν.map (C i)
  let ρ : S → Measure B := fun i ↦ P.map (η i)
  have (i : S) : IsProbabilityMeasure (μ i) :=
    (Measure.isProbabilityMeasure_map_iff (hC i).aemeasurable).mpr inferInstance
  have (i : S) : IsProbabilityMeasure (ρ i) :=
    (Measure.isProbabilityMeasure_map_iff (hη i).aemeasurable).mpr inferInstance
  have hCL : HasLaw (fun e (i : S) ↦ C i e) (Measure.pi μ) ν :=
    (hiC.restrict S).hasLaw_pi (fun i ↦ hasLaw_map (hC i).aemeasurable)
  have hηL : HasLaw (fun ω (i : S) ↦ η i ω) (Measure.pi ρ) P :=
    (hiη.restrict S).hasLaw_pi (fun i ↦ hasLaw_map (hη i).aemeasurable)
  have hf := (measurePreserving_fst (μ := ν) (ν := P)).hasLaw
  have hs := (measurePreserving_snd (μ := ν) (ν := P)).hasLaw
  have hvec : HasLaw (fun p : E × Ω ↦
      ((fun i : S ↦ C i p.1),(fun i : S ↦ η i p.2)))
      ((Measure.pi μ).prod (Measure.pi ρ)) (ν.prod P) :=
    (indepFun_prod (Measurable.of_eval fun i : S ↦ hC i)
      (Measurable.of_eval fun i : S ↦ hη i)).hasLaw_prod
        (hCL.comp hf) (hηL.comp hs)
  have hpair (i : S) : HasLaw (fun p : E × Ω ↦ (C i p.1,η i p.2))
      ((μ i).prod (ρ i)) (ν.prod P) :=
    (indepFun_prod (hC i) (hη i)).hasLaw_prod
      ((hasLaw_map (hC i).aemeasurable).comp hf)
      ((hasLaw_map (hη i).aemeasurable).comp hs)
  apply (iIndepFun_iff_hasLaw_pi_pi hpair).mpr
  exact ((measurePreserving_arrowProdEquivProdArrow A B S μ ρ).symm.hasLaw).comp hvec

/-- Equal coordinate laws on the two factors imply equal pair laws. -/
theorem identDistrib_pairs
    {E Ω A B : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace B]
    (ν : Measure E) (P : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure P]
    (C C' : E → A) (η η' : Ω → B)
    (hC : Measurable C) (hC' : Measurable C')
    (hη : Measurable η) (hη' : Measurable η')
    (hdC : IdentDistrib C C' ν ν) (hdη : IdentDistrib η η' P P) :
    IdentDistrib (fun p : E × Ω ↦ (C p.1,η p.2))
      (fun p : E × Ω ↦ (C' p.1,η' p.2)) (ν.prod P) (ν.prod P) := by
  have hf := (measurePreserving_fst (μ := ν) (ν := P)).hasLaw
  have hs := (measurePreserving_snd (μ := ν) (ν := P)).hasLaw
  have hL := (indepFun_prod hC hη).hasLaw_prod
    ((hasLaw_map hC.aemeasurable).comp hf) ((hasLaw_map hη.aemeasurable).comp hs)
  have hR := (indepFun_prod hC' hη').hasLaw_prod
    ((hasLaw_map hC'.aemeasurable).comp hf) ((hasLaw_map hη'.aemeasurable).comp hs)
  rw [hdC.map_eq,hdη.map_eq] at hL
  exact hL.identDistrib hR

/-- Independence of disjoint pairs and independence within every pair
give independence of the two whole coordinate processes. Pairwise
uncorrelatedness alone is not used as a substitute for this conclusion. -/
theorem independent_processes_of_pairs
    {ι Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ι → Ω → A) (Y : ι → Ω → B)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hi : iIndepFun (fun i ω ↦ (X i ω,Y i ω)) P)
    (hwithin : ∀ i, IndepFun (X i) (Y i) P) :
    IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P := by
  classical
  have hsame (S : Finset ι) :
      IndepFun (fun ω (i : S) ↦ X i ω) (fun ω (i : S) ↦ Y i ω) P := by
    let μ : S → Measure A := fun i ↦ P.map (X i)
    let ν : S → Measure B := fun i ↦ P.map (Y i)
    have hL : HasLaw (fun ω (i : S) ↦ (X i ω,Y i ω))
        (Measure.pi fun i ↦ (μ i).prod (ν i)) P :=
      (hi.restrict S).hasLaw_pi (fun i ↦ (hwithin i).hasLaw_prod
        (hasLaw_map (hX i).aemeasurable) (hasLaw_map (hY i).aemeasurable))
    have hXL : HasLaw (fun ω (i : S) ↦ X i ω) (Measure.pi μ) P :=
      ((hi.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)).restrict S).hasLaw_pi
      (fun i ↦ hasLaw_map (hX i).aemeasurable)
    have hYL : HasLaw (fun ω (i : S) ↦ Y i ω) (Measure.pi ν) P :=
      ((hi.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)).restrict S).hasLaw_pi
      (fun i ↦ hasLaw_map (hY i).aemeasurable)
    apply (indepFun_iff_hasLaw_prodMk_prod hXL hYL).mpr
    exact (measurePreserving_arrowProdEquivProdArrow A B S μ ν).hasLaw.comp hL
  apply IndepFun.process_indepFun_process hX hY
  intro I J
  let f : (↥(I ∪ J) → A) → I → A := fun x i ↦ x ⟨i,Finset.mem_union_left J i.property⟩
  let g : (↥(I ∪ J) → B) → J → B := fun x i ↦ x ⟨i,Finset.mem_union_right I i.property⟩
  exact (hsame (I ∪ J)).comp
    (show Measurable f from .of_eval fun i ↦ measurable_pi_apply _)
    (show Measurable g from .of_eval fun i ↦ measurable_pi_apply _)

end ProductSampling
end ResidualProcesses
