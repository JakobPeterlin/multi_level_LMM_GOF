import Paper0.RightContinuousPaths
import Paper0.ProfileMultiplier

/-! All orderings and draw laws use a single random Gaussian kernel.
A conditional draw is a map from the draw vector to its entire path.
The law distance is measurable even when the primary or secondary path
has jumps whose locations depend on the fit. -/
open MeasureTheory ProbabilityTheory Filter Topology Set Finset Matrix
open scoped ENNReal
namespace P0.ConditionalPaths
open ResidualProcesses FiniteGaussianLaws BoundedProcesses ContinuousPaths RandomLMMKernels
open SmoothFamily FibrePathLaw RightContinuousPaths
variable {Ω J : Type*} [MeasurableSpace Ω] [MetricSpace J] [Fintype J] [Nonempty J]
  [MeasurableSpace (BoundedPath (J × Time))] [BorelSpace (BoundedPath (J × Time))]

structure Target (Ω J : Type*) [MeasurableSpace Ω] [MetricSpace J] where
  q : ℕ → J × Time
  dense : DenseRange q
  cov : Ω → (J × Time) → (J × Time) → ℝ
  measurable : ∀ i j, Measurable (fun x ↦ cov x (q i) (q j))
  psd : ∀ x (I : Finset ℕ), Matrix.PosSemidef (fun i j : I ↦ cov x (q i) (q j))

variable (K : Target Ω J)
noncomputable def limit : Kernel Ω C(J × Time,ℝ) := Classical.choose
  (RandomPathKernel.path_kernel K.q K.dense (fun x i j ↦ K.cov x (K.q i) (K.q j)) K.measurable K.psd)
instance : IsMarkovKernel (limit K) := (Classical.choose_spec (RandomPathKernel.path_kernel K.q K.dense
    (fun x i j ↦ K.cov x (K.q i) (K.q j)) K.measurable K.psd)).1

structure Experiment (Ω J : Type*) [MeasurableSpace Ω] [MetricSpace J] where
  N : ℕ → ℕ
  path : (n : ℕ) → Ω → (Fin (N n) → ℝ) → BoundedPath (J × Time)
  continuous : ∀ n x, Continuous (path n x)
  regular : ∀ n x z, Regular (path n x z)
  measurable : ∀ n j q, Measurable (fun z : Ω × (Fin (N n) → ℝ) ↦ path n z.1 z.2 (j,time q))
  row : (n : ℕ) → Ω → J × Time → Fin (N n) → ℝ
  coordinate : ∀ n x z t, path n x z t= ∑ g, row n x t g*z g

variable (D : Experiment Ω J) (P : Measure Ω) [IsProbabilityMeasure P]
variable (F : ∀ n, Measure (Fin (D.N n) → ℝ)) [∀ n, IsProbabilityMeasure (F n)]
noncomputable abbrev gap (n : ℕ) (x : Ω) := RadialGeneral.blDistance ((F n).map (D.path n x)) (((limit K) x).map toBounded)

def DenseLaw (x : Ω) := ∀ I : Finset ℕ, ((limit K) x).map (fun f : C(J × Time,ℝ) ↦ fun i : I ↦ f (K.q i)) =
  finiteFamily (fun i j ↦ K.cov x (K.q i) (K.q j)) I

theorem converges (v : ℕ → ℕ → Ω → ℝ) (v₀ : ℕ → Ω → ℝ)
    (hv : ∀ i, TendstoInMeasure P (v i) atTop (v₀ i))
    (gram : ∀ i j, TendstoInMeasure P (fun n x ↦ D.row n x (K.q i) ⬝ᵥ D.row n x (K.q j)) atTop
      (fun x ↦ K.cov x (K.q i) (K.q j)))
    (finite : ∀ᵐ x ∂P, ∀ s : ℕ → ℕ, StrictMono s →
      (∀ i, Tendsto (fun n ↦ v i (s n) x) atTop (𝓝 (v₀ i x))) →
      (∀ i j, Tendsto (fun n ↦ D.row (s n) x (K.q i) ⬝ᵥ D.row (s n) x (K.q j)) atTop
        (𝓝 (K.cov x (K.q i) (K.q j)))) →
      ∀ I : Finset ℕ, TendstoInDistribution (fun n z (i : I) ↦ D.path (s n) x z (K.q i))
        atTop id (fun n ↦ F (s n)) (finiteFamily (fun i j ↦ K.cov x (K.q i) (K.q j)) I))
    (modulus : ∀ᵐ x ∂P, ∀ s : ℕ → ℕ, StrictMono s →
      (∀ i, Tendsto (fun n ↦ v i (s n) x) atTop (𝓝 (v₀ i x))) →
      ∀ ε η : ℝ, 0<ε → 0<η → ∃ δ>0, ∀ᶠ n in atTop,
        F (s n) ((D.path (s n) x) ⁻¹' oscillates δ ε) < ENNReal.ofReal η) :
    (∀ᵐ x ∂P, DenseLaw K x) ∧ TendstoInMeasure P (gap K D F) atTop (fun _ ↦ 0) := by
  classical
  have mg n : Measurable (gap K D F n) := measurable_comparison
    (Kernel.const Ω (F n)) (limit K) (D.path n) (D.continuous n) (D.regular n) (D.measurable n)
  have sub (ns : ℕ → ℕ) (hn : StrictMono ns) : ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂P,
      DenseLaw K x ∧ Tendsto (fun n ↦ gap K D F (ns (k n)) x) atTop (𝓝 0) := by
    let pair := Nat.pairEquiv
    obtain ⟨k,hk,entries⟩ := EnvironmentPaths.extract
      (fun i n x ↦ D.row n x (K.q (pair.symm i).1) ⬝ᵥ D.row n x (K.q (pair.symm i).2))
      (fun i x ↦ K.cov x (K.q (pair.symm i).1) (K.q (pair.symm i).2)) (fun i ↦ gram _ _) ns hn
    obtain ⟨l,hl,controls⟩ := EnvironmentPaths.extract v v₀ hv (ns ∘ k) (hn.comp hk)
    let s := (ns ∘ k) ∘ l
    have mono := (hn.comp hk).comp hl
    refine ⟨k ∘ l,hk.comp hl,?_⟩
    filter_upwards [entries,controls,finite,modulus] with x entry good fin mod'
    have e i j : Tendsto (fun n ↦ D.row (s n) x (K.q i) ⬝ᵥ D.row (s n) x (K.q j)) atTop
        (𝓝 (K.cov x (K.q i) (K.q j))) := by
      simpa only [s,Function.comp_def,Equiv.symm_apply_apply] using (entry (pair (i,j))).comp hl.tendsto_atTop
    obtain ⟨Q,Y,_,mY,proj,agree,h⟩ := construct (fun n ↦ F (s n)) (fun n ↦ D.path (s n) x)
      (fun n ↦ D.continuous _ _) (K.cov x) K.q K.dense (K.psd x) (fin s mono good e) (mod' s mono good)
    have eq : limit K x=Q.map Y := (Classical.choose_spec (RandomPathKernel.path_kernel K.q K.dense
      (fun x i j ↦ K.cov x (K.q i) (K.q j)) K.measurable K.psd)).2 x Q Y proj agree
    refine ⟨?_,by simpa only [gap,s,Function.comp_def,eq] using h⟩
    intro I
    rw [eq, Measure.map_map (measurable_pi_iff.mpr (fun i ↦ (continuous_eval_const _).measurable)) mY,← proj I]
    exact Measure.map_congr (agree.mono (fun z hz ↦ funext (fun i ↦ hz i)))
  obtain ⟨_,_,first⟩ := sub id strictMono_id
  refine ⟨first.mono (fun _ h ↦ h.1),(exists_seq_tendstoInMeasure_atTop_iff (fun n ↦ (mg n).aestronglyMeasurable)).mpr ?_⟩
  intro ns hn
  obtain ⟨k,hk,h⟩ := sub ns hn
  exact ⟨k,hk,h.mono (fun _ h ↦ h.2)⟩

omit [Fintype J] [Nonempty J] [MeasurableSpace (BoundedPath (J × Time))] [BorelSpace (BoundedPath (J × Time))] in
/-- Gaussian draws use their exact normal law on each finite list. -/
theorem gaussian_fidi (x : Ω) (s : ℕ → ℕ)
    (gram : ∀ i j, Tendsto (fun n ↦ D.row (s n) x (K.q i) ⬝ᵥ D.row (s n) x (K.q j)) atTop
        (𝓝 (K.cov x (K.q i) (K.q j)))) (I : Finset ℕ) :
    TendstoInDistribution (fun n z (i : I) ↦ D.path (s n) x z (K.q i))
      atTop id (fun n ↦ standardNormalLaw (Fin (D.N (s n)))) (finiteFamily (fun i j ↦ K.cov x (K.q i) (K.q j)) I) := by
  let A (n : ℕ) : Matrix I (Fin (D.N (s n))) ℝ := fun i ↦ D.row (s n) x (K.q i)
  have eq : (fun n z (i : I) ↦ D.path (s n) x z (K.q i)) = (fun n z ↦ A n *ᵥ z) := by
    funext n z i; exact D.coordinate _ _ _ _
  rw [eq]; exact (gaussian_finite A _ (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ gram i j)).2

omit [Fintype J] [Nonempty J] [MeasurableSpace (BoundedPath (J × Time))] [BorelSpace (BoundedPath (J × Time))] in
/-- For other fresh draws a finite second moment and diffuse fitted rows
give the same Gaussian finite-dimensional law. -/
theorem fresh_fidi (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ∫ z, z ∂μ=0) (v : ∫ z, z^2 ∂μ=1)
    (x : Ω) (s : ℕ → ℕ)
    (gram : ∀ i j, Tendsto (fun n ↦ D.row (s n) x (K.q i) ⬝ᵥ D.row (s n) x (K.q j)) atTop
        (𝓝 (K.cov x (K.q i) (K.q j))))
    (small : ∀ i ε, 0<ε → ∀ᶠ n in atTop, ∀ g, |D.row (s n) x (K.q i) g|≤ε) (I : Finset ℕ) :
    TendstoInDistribution (fun n z (i : I) ↦ D.path (s n) x z (K.q i))
      atTop id (fun n ↦ Measure.pi fun _ : Fin (D.N (s n)) ↦ μ) (finiteFamily (fun i j ↦ K.cov x (K.q i) (K.q j)) I) := by
  let A (n : ℕ) (g : Fin (D.N (s n))) (i : I) := D.row (s n) x (K.q i) g
  have eq : (fun n z (i : I) ↦ D.path (s n) x z (K.q i)) = (fun n ↦ ProfileMultiplier.multiplierSum (A n)) := by
    funext n z i; exact D.coordinate _ _ _ _
  rw [eq]; exact ProfileMultiplier.fresh_finite μ m v _ (K.psd x I) _ A
    (fun i j ↦ gram i j) (fun i ↦ small i)

end P0.ConditionalPaths
