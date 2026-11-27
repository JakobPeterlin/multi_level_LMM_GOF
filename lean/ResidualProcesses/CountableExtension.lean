import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Tactic

/-! Countable extension of consistent real finite-dimensional laws.
The next-coordinate kernels are obtained by disintegration and then
iterated using mathlib's Ionescu--Tulcea theorem. Existence of the
infinite-dimensional process is proved rather than postulated. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset Preorder
open scoped ENNReal

namespace ResidualProcesses
namespace CountableExtension

abbrev Prefix (n : ℕ) := (i : Finset.Iic n) → ℝ

/-- Separate the last coordinate of a finite real trajectory. -/
def splitPrefix (n : ℕ) : Prefix (n+1) ≃ᵐ Prefix n × ℝ where
  toFun x := (frestrictLe₂ (π := fun _ : ℕ ↦ ℝ) (Nat.le_succ n) x,x ⟨n+1,mem_Iic.mpr le_rfl⟩)
  invFun p i := if h : i.val ≤ n then p.1 ⟨i.val,mem_Iic.mpr h⟩ else p.2
  left_inv x := by
    funext i
    by_cases h : i.val ≤ n
    · simp only [h,↓reduceDIte]
      rfl
    · have hi : i.val = n+1 := by have := mem_Iic.mp i.property; omega
      have he : i = ⟨n+1,mem_Iic.mpr le_rfl⟩ := Subtype.ext hi
      simp [he]
  right_inv p := by
    apply Prod.ext
    · funext i
      simp only [frestrictLe₂,Finset.restrict₂,mem_Iic.mp i.property,↓reduceDIte]
    · simp
  measurable_toFun := (measurable_frestrictLe₂ (X := fun _ : ℕ ↦ ℝ) _).prodMk (measurable_pi_apply _)
  measurable_invFun := by
    apply Measurable.of_eval
    intro i
    change Measurable (fun p : Prefix n × ℝ ↦
      if h : i.val ≤ n then p.1 ⟨i.val,mem_Iic.mpr h⟩ else p.2)
    by_cases h : i.val ≤ n
    · simp only [h,↓reduceDIte]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [h,↓reduceDIte]
      exact measurable_snd

theorem split_prefix_restrict (n : ℕ) (x : ℕ → ℝ) :
    splitPrefix n (frestrictLe (π := fun _ : ℕ ↦ ℝ) (n+1) x) = (frestrictLe (π := fun _ : ℕ ↦ ℝ) n x,x (n+1)) := rfl

/-- The joint law of a prefix and the next coordinate has the prescribed
prefix marginal, by consistency of the finite laws. -/
theorem split_prefix_fst (μ : (n : ℕ) → Measure (Prefix n))
    (hμ : ∀ n, (μ (n+1)).map (frestrictLe₂ (π := fun _ : ℕ ↦ ℝ) (Nat.le_succ n)) = μ n) (n : ℕ) :
    ((μ (n+1)).map (splitPrefix n)).fst = μ n := by
  rw [Measure.fst,Measure.map_map measurable_fst (splitPrefix n).measurable]
  exact hμ n

/-- Initial prefix of an Ionescu--Tulcea trajectory, expressed in terms
of an arbitrary probability law on the one-coordinate prefix. -/
theorem trajectory_initial_prefix
    (μ₀ : Measure (Prefix 0)) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel (Prefix n) ℝ) [∀ n, IsMarkovKernel (κ n)] :
    (Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) (μ₀.map (fun x ↦ x ⟨0,by simp⟩)) κ).map (frestrictLe (π := fun _ : ℕ ↦ ℝ) 0) = μ₀ := by
  rw [Kernel.trajMeasure,Measure.map_comp _ _ (measurable_frestrictLe (X := fun _ : ℕ ↦ ℝ) 0),
    Kernel.traj_map_frestrictLe,Kernel.partialTraj_self,Measure.id_comp]
  rw [Measure.map_map (f := fun x : Prefix 0 ↦ x ⟨0,by simp⟩)
    (g := (MeasurableEquiv.piUnique (fun _ : Iic 0 ↦ ℝ)).symm) (by fun_prop) (by fun_prop)]
  convert (Measure.map_id (μ := μ₀)) using 1
  congr 1
  funext x i
  have hi : i = ⟨0,by simp⟩ := Subsingleton.elim _ _
  subst i
  rfl

/-- Every consistent sequence of real prefix distributions is realized
by a probability measure on the infinite sequence space. -/
theorem exists_prefix_extension
    (μ : (n : ℕ) → Measure (Prefix n)) [∀ n, IsProbabilityMeasure (μ n)]
    (hμ : ∀ n, (μ (n+1)).map (frestrictLe₂ (π := fun _ : ℕ ↦ ℝ) (Nat.le_succ n)) = μ n) :
    ∃ P : Measure (ℕ → ℝ), IsProbabilityMeasure P ∧
      ∀ n, P.map (frestrictLe (π := fun _ : ℕ ↦ ℝ) n) = μ n := by
  let ρ (n : ℕ) := (μ (n+1)).map (splitPrefix n)
  let κ (n : ℕ) : Kernel (Prefix n) ℝ := (ρ n).condKernel
  have hρ (n : ℕ) : (ρ n).fst = μ n := split_prefix_fst μ hμ n
  have hk (n : ℕ) : μ n ⊗ₘ κ n = ρ n := by
    rw [← hρ n]
    exact (ρ n).disintegrate (κ n)
  let μ₀ := (μ 0).map (fun x ↦ x ⟨0,by simp⟩)
  let P := Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ
  have hP : IsProbabilityMeasure P := by dsimp [P,μ₀]; infer_instance
  refine ⟨P,hP,?_⟩
  intro n
  induction n with
  | zero => exact trajectory_initial_prefix (μ 0) κ
  | succ n ih =>
    have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : ℕ ↦ ℝ) (μ₀ := μ₀) (κ := κ) (a := n)
    change P.map (frestrictLe (π := fun _ : ℕ ↦ ℝ) n) ⊗ₘ κ n =
      P.map (fun x ↦ (frestrictLe (π := fun _ : ℕ ↦ ℝ) n x,x (n+1))) at h
    rw [ih,hk n] at h
    have heq : (fun x : ℕ → ℝ ↦ (frestrictLe (π := fun _ : ℕ ↦ ℝ) n x,x (n+1))) =
        (splitPrefix n) ∘ frestrictLe (π := fun _ : ℕ ↦ ℝ) (n+1) := rfl
    rw [heq,← Measure.map_map (splitPrefix n).measurable (measurable_frestrictLe (X := fun _ : ℕ ↦ ℝ) _)] at h
    exact MeasurableEquiv.map_measurableEquiv_injective (splitPrefix n) h.symm

/-- The countable Kolmogorov extension theorem for real-valued
coordinates, derived here from disintegration and Ionescu--Tulcea. -/
theorem exists_projective_extension
    (μ : (I : Finset ℕ) → Measure (I → ℝ)) [∀ I, IsProbabilityMeasure (μ I)]
    (hμ : IsProjectiveMeasureFamily (α := fun _ : ℕ ↦ ℝ) μ) :
    ∃ P : Measure (ℕ → ℝ), IsProbabilityMeasure P ∧ IsProjectiveLimit (α := fun _ : ℕ ↦ ℝ) P μ := by
  obtain ⟨P,hP,hprefix⟩ := exists_prefix_extension (fun n ↦ μ (Iic n)) (fun n ↦ by
    exact (hμ (Iic (n+1)) (Iic n) (Iic_subset_Iic.mpr (Nat.le_succ n))).symm)
  exact ⟨P,hP,(isProjectiveLimit_nat_iff hμ P).mpr hprefix⟩

end CountableExtension
end ResidualProcesses
