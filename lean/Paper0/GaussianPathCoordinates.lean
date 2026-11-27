import Paper0.ConditionalPaths

/-! Identification of the random limiting process at every threshold,
simultaneously on a common event when the continuous kernel version is used. -/
open MeasureTheory ProbabilityTheory Filter Topology Set Finset Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace P0.GaussianPathCoordinates
open ResidualProcesses BoundedProcesses FiniteGaussianLaws RandomLMMKernels
open ConditionalPaths SmoothFamily
variable {Ω J : Type*} [MeasurableSpace Ω] [MetricSpace J] [Fintype J] [Nonempty J]
variable (K : Target Ω J) (x : Ω) (dense : DenseLaw K x)

include dense in
theorem selection {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℕ) :
    ((limit K) x).map (fun f ↦ fun i ↦ f (K.q (p i))) = centeredLaw (fun i j ↦ K.cov x (K.q (p i)) (K.q (p j))) := by
  classical
  let S := Finset.univ.image p
  let l (i : I) : S := ⟨p i,mem_image_of_mem _ (mem_univ _)⟩
  let select := fun z : S → ℝ ↦ fun i ↦ z (l i)
  let ev := fun f : C(J × Time,ℝ) ↦ fun i : S ↦ f (K.q i)
  have ml : Measurable select := measurable_pi_iff.mpr (fun i ↦ measurable_pi_apply _)
  have me : Measurable ev := measurable_pi_iff.mpr (fun i ↦ (continuous_eval_const _).measurable)
  change ((limit K) x).map (select ∘ ev)=_
  rw [← Measure.map_map ml me]
  have de := dense S
  change ((limit K) x).map ev=centeredLaw (fun i j : S ↦ K.cov x (K.q i) (K.q j)) at de
  rw [de]; exact centered_reindex _ (K.psd x S) l

include dense in
theorem all_finite (hk : Continuous (fun z : (J × Time) × (J × Time) ↦ K.cov x z.1 z.2))
    {I : Type*} [Fintype I] [DecidableEq I] (t : I → J × Time) :
    HasLaw (fun f : C(J × Time,ℝ) ↦ fun i ↦ f (t i)) (centeredLaw (fun i j ↦ K.cov x (t i) (t j))) ((limit K) x) := by
  classical
  let d (n : ℕ) := 1/((n:ℝ)+1)
  choose p near using fun n i ↦ K.dense.exists_dist_lt (t i) (show 0<d n by dsimp [d]; positivity)
  have cv i : Tendsto (fun n ↦ K.q (p n i)) atTop (𝓝 (t i)) := by
    apply Metric.tendsto_nhds.mpr; intro ε he
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually (gt_mem_nhds he)] with n hn
    rw [dist_comm]; exact (near n i).trans hn
  let S (n : ℕ) : Matrix I I ℝ := fun i j ↦ K.cov x (K.q (p n i)) (K.q (p n j))
  let C : Matrix I I ℝ := fun i j ↦ K.cov x (t i) (t j)
  have ps n : (S n).PosSemidef :=
    (K.psd x (univ.image (p n))).submatrix (fun i ↦ ⟨p n i,mem_image_of_mem _ (mem_univ _)⟩)
  have gram : Tendsto S atTop (𝓝 C) := tendsto_pi_nhds.mpr (fun i ↦ tendsto_pi_nhds.mpr
    (fun j ↦ (hk.tendsto (t i,t j)).comp ((cv i).prodMk_nhds (cv j))))
  have pc := Matrix.posSemidef_is_closed.mem_of_tendsto gram (Eventually.of_forall ps)
  let A (n : ℕ) (f : C(J × Time,ℝ)) (i : I) := f (K.q (p n i))
  let B (f : C(J × Time,ℝ)) (i : I) := f (t i)
  let M := (limit K) x
  have ma n : Measurable (A n) := measurable_pi_iff.mpr fun i ↦ (continuous_eval_const _).measurable
  have mb : Measurable B := measurable_pi_iff.mpr fun i ↦ (continuous_eval_const _).measurable
  have obs := tendstoInDistribution_of_ae_tendsto (μ':=M) (fun n ↦ (ma n).aemeasurable) mb.aemeasurable
    (ae_of_all M (fun f ↦ tendsto_pi_nhds.mpr (fun i ↦ (f.continuous.tendsto _).comp (cv i))))
  let G := standardNormalLaw I
  have gaussian := tendstoInDistribution_of_ae_tendsto (μ':=G)
    (fun n ↦ (factor_hasLaw (S n)).aemeasurable) (factor_hasLaw C).aemeasurable
    (ae_of_all G (MixedGaussianLimits.factor_tendsto ps pc gram))
  have same : TendstoInDistribution A atTop (fun z ↦ CFC.sqrt C *ᵥ z) (fun _ ↦ M) G := by
    refine ⟨fun n ↦ (ma n).aemeasurable,(factor_hasLaw C).aemeasurable,gaussian.tendsto.congr ?_⟩
    intro n; apply Subtype.ext
    exact (factor_hasLaw (S n)).map_eq.trans (selection K x dense (p n)).symm
  exact ⟨mb.aemeasurable,(tendstoInDistribution_unique A obs same).trans (factor_hasLaw C).map_eq⟩

end P0.GaussianPathCoordinates
