import Paper0.PrimaryOrderingLimit
import Paper0.GaussianPathCoordinates

/-! The common limit of the conditional oracle, primary and secondary
processes in Theorem 6. A null-set choice of the dense Gram matrix suffices
to construct the kernel. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset Set
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace P0.RandomOrderingTheorem
open ResidualProcesses BoundedProcesses ContinuousPaths RandomLMMKernels FiniteGaussianLaws
open ConditionalPaths MixedOrderings SmoothFamily RandomOrderingLimit PrimaryOrderingLimit
variable {Ω J : Type*} [MeasurableSpace Ω] [MetricSpace J] [Fintype J] [Nonempty J]
  [MeasurableSpace (BoundedPath (J × Time))] [BorelSpace (BoundedPath (J × Time))]
variable (P : Measure Ω) [IsProbabilityMeasure P]

theorem target (D : Family Ω J) (q : ℕ → J × Time) (hq : DenseRange q)
    (C : Ω → (J × Time) → (J × Time) → ℝ) (mc : ∀ i j, Measurable (fun x ↦ C x (q i) (q j)))
    (gram : ∀ i j, TendstoInMeasure P (fun n x ↦ D.row n x (q i) ⬝ᵥ D.row n x (q j)) atTop (fun x ↦ C x (q i) (q j))) :
    ∃ K : Target Ω J, K.q=q ∧ ∀ᵐ x ∂P, K.cov x=C x := by
  classical
  let good := {x | ∀ I : Finset ℕ, Matrix.PosSemidef (fun i j : I ↦ C x (q i) (q j))}
  have mg : MeasurableSet good := by
    change MeasurableSet {x | ∀ I : Finset ℕ, _}
    simp only [Set.ofPred_forall]; apply MeasurableSet.iInter; intro I
    have closed : IsClosed {A : I → I → ℝ | Matrix.PosSemidef A} := Matrix.posSemidef_is_closed
    exact closed.measurableSet.preimage (measurable_pi_iff.mpr
      (fun i : I ↦ measurable_pi_iff.mpr (fun j : I ↦ mc i j)))
  have ag : ∀ᵐ x ∂P, x∈good := by
    let e := Nat.pairEquiv
    obtain ⟨k,_,entries⟩ := EnvironmentPaths.extract
      (fun i n x ↦ D.row n x (q (e.symm i).1) ⬝ᵥ D.row n x (q (e.symm i).2))
      (fun i x ↦ C x (q (e.symm i).1) (q (e.symm i).2)) (fun i ↦ gram _ _) id strictMono_id
    filter_upwards [entries] with x hx I
    let A (n : ℕ) : Matrix I (Fin (D.N (k n))) ℝ := fun i ↦ D.row (k n) x (q i)
    have cv : Tendsto (fun n ↦ A n*(A n).transpose) atTop (𝓝 (fun i j : I ↦ C x (q i) (q j))) := by
      apply tendsto_pi_nhds.mpr; intro i; apply tendsto_pi_nhds.mpr; intro j
      change Tendsto (fun n ↦ D.row (k n) x (q i) ⬝ᵥ D.row (k n) x (q j)) atTop _
      simpa only [id_eq,Equiv.symm_apply_apply] using hx (e (i.val,j.val))
    exact Matrix.posSemidef_is_closed.mem_of_tendsto cv (Eventually.of_forall (fun n ↦ RadialGeneral.gram_posSemidef (A n)))
  let K : Target Ω J := ⟨q,hq,fun x ↦ if x∈good then C x else fun _ _ ↦ 0,
    fun i j ↦ by simp only [ite_apply]; exact (mc i j).ite mg measurable_const,
    fun x I ↦ by by_cases h : x∈good
                 · simpa only [h,ite_true] using h I
                 · simp only [h,ite_false]; exact Matrix.PosSemidef.zero⟩
  exact ⟨K,rfl,ag.mono (fun x hx ↦ ite_eq_left hx)⟩

/-- One law for every conditional process. Its finite-dimensional
distributions on arbitrary lists of thresholds agree simultaneously with
the specified continuous version of K. The residual rank can be random. -/
theorem common (oracle fit : Family Ω J) (K : Target Ω J)
    (continuous : ∀ᵐ x ∂P, Continuous (fun z : (J × Time) × (J × Time) ↦ K.cov x z.1 z.2))
    (ho : Conditions oracle P K) (hf : Conditions fit P K)
    (hr : ∀ M : ℕ, Tendsto (fun n ↦ P {x | residualRank fit n x≤M}) atTop (𝓝 0)) :
    (∀ᵐ x ∂P, ∀ (m : ℕ) (t : Fin m → J × Time), HasLaw (fun f : C(J × Time,ℝ) ↦ fun i ↦ f (t i))
      (centeredLaw (fun i j ↦ K.cov x (t i) (t j))) ((limit K) x)) ∧
    TendstoInMeasure P (gap K oracle.experiment (fun n ↦ standardNormalLaw (Fin (oracle.N n)))) atTop (fun _ ↦ 0) ∧
    TendstoInMeasure P (fun n x ↦ RadialGeneral.blDistance ((standardNormalLaw (Fin (fit.N n))).map (primary fit n x))
      (((limit K) x).map toBounded)) atTop (fun _ ↦ 0) ∧
    TendstoInMeasure P (gap K fit.experiment (fun n ↦ standardNormalLaw (Fin (fit.N n)))) atTop (fun _ ↦ 0) := by
  obtain ⟨dense,oracle'⟩ := gaussian oracle P K ho
  refine ⟨?_,oracle',primary_limit fit P K hf hr,(gaussian fit P K hf).2⟩
  filter_upwards [dense,continuous] with x hx hc m t
  exact GaussianPathCoordinates.all_finite K x hx hc t

end P0.RandomOrderingTheorem
