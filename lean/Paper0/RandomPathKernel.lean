import Paper0.EnvironmentPaths
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! A measurable random Gaussian law from its dense covariance coordinates.
The reconstruction of a continuous path is the same map in all environments. -/
open MeasureTheory ProbabilityTheory Filter Topology Set Finset
open scoped ENNReal
namespace P0.RandomPathKernel
open ResidualProcesses BoundedProcesses ContinuousPaths FiniteGaussianLaws CountableExtension
variable {Ω T : Type*} [MeasurableSpace Ω]

theorem sequence_kernel (K : Ω → ℕ → ℕ → ℝ) (mK : ∀ i j, Measurable (fun x ↦ K x i j))
    (ps : ∀ x (I : Finset ℕ), Matrix.PosSemidef (fun i j : I ↦ K x i j)) :
    ∃ Q : Kernel Ω (ℕ → ℝ), IsMarkovKernel Q ∧
      ∀ x, IsProjectiveLimit (α:=fun _ : ℕ ↦ ℝ) (Q x) (finiteFamily (K x)) := by
  classical
  choose law prob proj using fun x ↦ exists_projective_extension (finiteFamily (K x))
    (finite_family_projective _ (ps x))
  have m : Measurable law := by
    apply Measure.measurable_of_measurable_coe
    refine MeasurableSpace.induction_on_inter (C:=fun t ht ↦ Measurable (fun x ↦ law x t))
      (s:=measurableCylinders (fun _ : ℕ ↦ ℝ)) generateFrom_measurableCylinders.symm
      isPiSystem_measurableCylinders (by simp) (fun t ht ↦ ?_) (fun t mt h ↦ ?_) (fun f dis mf h ↦ ?_)
    · obtain ⟨I,S,mS,rfl⟩ := (mem_measurableCylinders _).mp ht
      let C : Ω → Matrix I I ℝ := fun x i j ↦ K x i j
      have mC : Measurable C :=
        measurable_pi_iff.mpr (fun i ↦ measurable_pi_iff.mpr (fun j ↦ mK i j))
      have eq x : law x (cylinder I S)=centeredKernel C mC x S := by
        change law x (I.restrict ⁻¹' S) = _
        rw [centered_kernel_apply C mC x,← Measure.map_apply (Finset.measurable_restrict I) mS,proj x I]; rfl
      simp_rw [eq]; exact Kernel.measurable_coe _ mS
    · simpa [measure_compl mt (measure_ne_top _ _)] using Measurable.const_sub h 1
    · simpa [measure_iUnion dis mf] using Measurable.tsum h
  exact ⟨⟨law,m⟩,⟨prob⟩,proj⟩

variable [MetricSpace T] [CompactSpace T] [SecondCountableTopology T]

/-- A common measurable extension on the dense thresholds. Its value off
the sequences admitting a continuous path is immaterial. -/
theorem decoder (q : ℕ → T) (hq : DenseRange q) :
    ∃ d : (ℕ → ℝ) → C(T,ℝ), Measurable d ∧ ∀ f : C(T,ℝ), d (fun i ↦ f (q i))=f := by
  let e : C(T,ℝ) → (ℕ → ℝ) := fun f i ↦ f (q i)
  have h : Continuous e := continuous_pi fun i ↦ continuous_eval_const _
  have hi : Function.Injective e := fun f g eq ↦ DFunLike.ext' (hq.equalizer f.continuous g.continuous eq)
  obtain ⟨d,md,hleft⟩ := (h.measurableEmbedding hi).exists_measurable_extend measurable_id (fun _ ↦ inferInstance)
  exact ⟨d,md,fun f ↦ congrFun hleft f⟩

/-- The reconstructed path law is a Markov kernel. On every environment
where a continuous version exists it equals the law constructed by tightness. -/
theorem path_kernel (q : ℕ → T) (hq : DenseRange q) (K : Ω → ℕ → ℕ → ℝ)
    (hm : ∀ i j, Measurable (fun x ↦ K x i j))
    (ps : ∀ x (I : Finset ℕ), Matrix.PosSemidef (fun i j : I ↦ K x i j)) :
    ∃ L : Kernel Ω C(T,ℝ), IsMarkovKernel L ∧ ∀ x (Q : Measure (ℕ → ℝ))
      (Y : (ℕ → ℝ) → C(T,ℝ)), IsProjectiveLimit (α:=fun _ : ℕ ↦ ℝ) Q (finiteFamily (K x)) →
      (∀ᵐ z ∂Q, ∀ i, Y z (q i)=z i) → L x=Q.map Y := by
  obtain ⟨Q,prob,hQ⟩ := sequence_kernel K hm ps
  obtain ⟨d,md,dec⟩ := decoder q hq
  refine ⟨Q.map d,⟨fun x ↦ by rw [Kernel.map_apply _ md]; exact (Measure.isProbabilityMeasure_map_iff md.aemeasurable).mpr (prob.isProbabilityMeasure x)⟩,?_⟩
  intro x M Y pr match_on
  have eq := (hQ x).unique pr
  rw [Kernel.map_apply _ md,eq]
  apply Measure.map_congr
  filter_upwards [match_on] with z hz
  exact (congrArg d (funext hz)).symm.trans (dec (Y z))


section Conditional
variable [MeasurableSpace (BoundedPath T)] [BorelSpace (BoundedPath T)]

/-- Conditional Gaussian paths for a random ordering. The dense Gram entries
and any extra controls of the increments converge in probability. The
Gaussian law is constructed measurably, including for singular kernels. -/
theorem gaussian_limit (P : Measure Ω) [IsProbabilityMeasure P]
    (q : ℕ → T) (hq : DenseRange q) (K : Ω → T → T → ℝ)
    (hm : ∀ i j, Measurable (fun x ↦ K x (q i) (q j)))
    (ps : ∀ x (S : Finset ℕ), Matrix.PosSemidef (fun i j : S ↦ K x (q i) (q j)))
    (N : ℕ → ℕ) (X : (n : ℕ) → Ω → (Fin (N n) → ℝ) → BoundedPath T)
    (hx : ∀ n x, Continuous (X n x))
    (a : (n : ℕ) → Ω → ℕ → Fin (N n) → ℝ)
    (coord : ∀ n x z i, X n x z (q i) = ∑ g, a n x i g*z g)
    (hgram : ∀ i j, TendstoInMeasure P (fun n x ↦ ∑ g, a n x i g*a n x j g) atTop (fun x ↦ K x (q i) (q j)))
    (v : ℕ → ℕ → Ω → ℝ) (v₀ : ℕ → Ω → ℝ)
    (hv : ∀ j, TendstoInMeasure P (v j) atTop (v₀ j))
    (osc : ∀ᵐ x ∂P, ∀ k : ℕ → ℕ, StrictMono k →
      (∀ i, Tendsto (fun m ↦ v i (k m) x) atTop (𝓝 (v₀ i x))) →
      ∀ ε η : ℝ, 0<ε → 0<η → ∃ δ>0, ∀ᶠ m in atTop,
        RandomLMMKernels.standardNormalLaw (Fin (N (k m))) ((X (k m) x) ⁻¹' FibrePathLaw.oscillates δ ε) < ENNReal.ofReal η)
    (mg : ∀ (L : Kernel Ω C(T,ℝ)) (n : ℕ), AEStronglyMeasurable (fun x ↦ RadialGeneral.blDistance
      ((RandomLMMKernels.standardNormalLaw (Fin (N n))).map (X n x)) ((L x).map toBounded)) P) :
    ∃ L : Kernel Ω C(T,ℝ), IsMarkovKernel L ∧
      (∀ x (Q : Measure (ℕ → ℝ)) (Y : (ℕ → ℝ) → C(T,ℝ)),
        IsProjectiveLimit (α:=fun _ : ℕ ↦ ℝ) Q (finiteFamily (fun i j ↦ K x (q i) (q j))) →
        (∀ᵐ z ∂Q, ∀ i, Y z (q i)=z i) → L x=Q.map Y) ∧
      TendstoInMeasure P (fun n x ↦ RadialGeneral.blDistance
        ((RandomLMMKernels.standardNormalLaw (Fin (N n))).map (X n x)) ((L x).map toBounded)) atTop (fun _ ↦ 0) := by
  classical
  obtain ⟨L,prob,unique⟩ := path_kernel q hq (fun x i j ↦ K x (q i) (q j)) hm ps
  refine ⟨L,prob,unique,(exists_seq_tendstoInMeasure_atTop_iff (mg L)).mpr ?_⟩
  intro ns hn
  let pair := Nat.pairEquiv
  obtain ⟨k,hk,gram⟩ := EnvironmentPaths.extract
    (fun i n x ↦ ∑ g, a n x (pair.symm i).1 g*a n x (pair.symm i).2 g)
    (fun i x ↦ K x (q (pair.symm i).1) (q (pair.symm i).2)) (fun i ↦ hgram _ _) ns hn
  obtain ⟨l,hl,controls⟩ := EnvironmentPaths.extract v v₀ hv (ns ∘ k) (hn.comp hk)
  let s := (ns ∘ k) ∘ l
  refine ⟨k ∘ l,hk.comp hl,?_⟩
  filter_upwards [gram,controls,osc] with x converges good mod'
  have entry i j : Tendsto (fun n ↦ ∑ g, a (s n) x i g*a (s n) x j g) atTop (𝓝 (K x (q i) (q j))) := by
    simpa only [s,Function.comp_def,Equiv.symm_apply_apply] using (converges (pair (i,j))).comp hl.tendsto_atTop
  have fidi (S : Finset ℕ) := FibrePathLaw.gaussian_finite (fun n (i : S) ↦ a (s n) x i)
    (fun (i j : S) ↦ K x (q i) (q j)) (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ entry i j)
  obtain ⟨Q,Y,hQ,mY,pr,aeq,limit⟩ := FibrePathLaw.construct
    (fun n ↦ RandomLMMKernels.standardNormalLaw (Fin (N (s n)))) (fun n ↦ X (s n) x)
    (fun n ↦ hx _ _) (K x) q hq (ps x) (fun S ↦ by
      let B : (n : ℕ) → Matrix S (Fin (N (s n))) ℝ := fun n i ↦ a (s n) x i
      have eqF : (fun n z (i : S) ↦ X (s n) x z (q i)) =
          (fun n z ↦ Matrix.mulVec (B n) z) := by
        funext n z i; exact coord _ _ _ _
      rw [eqF]; exact (fidi S).2) (mod' s ((hn.comp hk).comp hl) good)
  have eq : L x=Q.map Y := unique x Q Y pr aeq
  simpa only [s,Function.comp_def,eq] using limit

end Conditional

end P0.RandomPathKernel
