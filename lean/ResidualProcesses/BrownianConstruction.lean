import ResidualProcesses.ReindexedLaws
import ResidualProcesses.ContinuousVersion
import ResidualProcesses.GaussianLimits
import Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily
import Mathlib.Topology.UnitInterval

/-! Construction of a continuous Gaussian process from Brownian finite
laws. Neither a pre-existing Brownian motion nor sample-path regularity
is an assumption: the countable law and its continuous version are built
from consistency and the checked Gaussian chaining bound. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal
open scoped BigOperators

namespace ResidualProcesses
namespace BrownianConstruction

/-- Every increment of the countable realization has its prescribed
Gaussian law, including repeated times and zero variance. -/
theorem sequence_increment_law (q : ℕ → ℝ≥0) (P : Measure (ℕ → ℝ))
    (hP : IsProjectiveLimit (α := fun _ : ℕ ↦ ℝ) P
      (ReindexedLaws.family q BrownianReal.projectiveFamily)) (s t : ℕ) :
    HasLaw (fun x ↦ x s-x t) (gaussianReal 0 (nndist (q s) (q t))) P := by
  classical
  let : DecidableEq ℝ≥0 := Classical.decEq _
  let I : Finset ℕ := {s,t}
  let a : I := ⟨s,by simp [I]⟩
  let b : I := ⟨t,by simp [I]⟩
  let g : (I → ℝ) → ℝ := fun x ↦ x a-x b
  have hg : Measurable g := by fun_prop
  have hf : HasLaw I.restrict (ReindexedLaws.family q BrownianReal.projectiveFamily I) P :=
    ⟨(Finset.measurable_restrict I).aemeasurable,hP I⟩
  have hl : HasLaw g (gaussianReal 0 (nndist (q s) (q t)))
      (ReindexedLaws.family q BrownianReal.projectiveFamily I) := by
    refine ⟨hg.aemeasurable,?_⟩
    rw [ReindexedLaws.family,Measure.map_map]
    · exact (BrownianReal.measurePreserving_eval_sub_eval_projectiveFamily (I.image q)
        ⟨q s,mem_image_of_mem q a.property⟩ ⟨q t,mem_image_of_mem q b.property⟩).map_eq
    · exact hg
    · exact ReindexedLaws.coordinates_measurable q I
  exact hl.fun_comp hf

/-- The square-root time semimetric obeys the triangle inequality. -/
theorem sqrt_time_triangle (s t u : ℝ) :
    Real.sqrt |s-u| ≤ Real.sqrt |s-t|+Real.sqrt |t-u| := by
  calc
    Real.sqrt |s-u| ≤ Real.sqrt (|s-t|+|t-u|) :=
      Real.sqrt_le_sqrt (abs_sub_le s t u)
    _ ≤ _ := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      nlinarith [Real.sq_sqrt (abs_nonneg (s-t)),Real.sq_sqrt (abs_nonneg (t-u)),
        mul_nonneg (Real.sqrt_nonneg |s-t|) (Real.sqrt_nonneg |t-u|)]

/-- Countable Brownian coordinates on the unit interval have uniformly
continuous paths almost surely. The topology on the enumeration is the
pullback of ordinary time, so repetitions cause no difficulty. -/
theorem sequence_ae_uniformContinuous (q : ℕ → Set.Icc (0:ℝ) 1)
    (P : Measure (ℕ → ℝ)) [IsProbabilityMeasure P]
    (hP : IsProjectiveLimit (α := fun _ : ℕ ↦ ℝ) P
      (ReindexedLaws.family (fun n ↦ (NNReal.mk (q n).val (q n).property.1))
        BrownianReal.projectiveFamily)) :
    letI : PseudoMetricSpace ℕ := PseudoMetricSpace.induced q inferInstance
    letI : UniformSpace ℕ := (PseudoMetricSpace.induced q inferInstance).toUniformSpace
    ∀ᵐ x ∂P, UniformContinuous x := by
  let : PseudoMetricSpace ℕ := PseudoMetricSpace.induced q inferInstance
  let : UniformSpace ℕ := (PseudoMetricSpace.induced q inferInstance).toUniformSpace
  let F : ℕ → ℝ := fun n ↦ (q n).val
  let ρ : ℕ → ℕ → ℝ := fun s t ↦ Real.sqrt |F s-F t|
  refine ContinuousVersion.gaussian_ae_uniformContinuous (P := P) F
    (fun n ↦ (q n).property.1) (fun n ↦ (q n).property.2) ρ
    (fun _ _ ↦ Real.sqrt_nonneg _) (fun s t ↦ by dsimp [ρ]; rw [abs_sub_comm])
    (fun s t u ↦ sqrt_time_triangle (F s) (F t) (F u))
    (fun s t ↦ (Real.sq_sqrt (abs_nonneg (F s-F t))).le) ?_ (fun n x ↦ x n) ?_
  · intro ε hε
    refine ⟨ε^2,sq_pos_of_pos hε,?_⟩
    intro s t hst
    apply (Real.sqrt_le_iff).mpr
    refine ⟨hε.le,?_⟩
    exact hst.le
  · intro s t
    have hl := sequence_increment_law
      (fun n ↦ (NNReal.mk (q n).val (q n).property.1)) P hP s t
    have hv : nndist (NNReal.mk (q s).val (q s).property.1)
        (NNReal.mk (q t).val (q t).property.1) = Real.toNNReal ((ρ s t)^2) := by
      apply NNReal.eq
      rw [Real.coe_toNNReal _ (sq_nonneg _),Real.sq_sqrt (abs_nonneg _)]
      rfl
    rw [hv] at hl
    exact GaussianChaining.gaussian_subgaussian hl

set_option maxHeartbeats 800000 in
/-- A probability space and a measurable continuous path process with
the Brownian finite laws on a dense enumeration of the unit interval.
The law and the path regularity are conclusions of this theorem. -/
theorem exists_continuous_dense_brownian :
    ∃ (q : ℕ → Set.Icc (0:ℝ) 1) (P : Measure (ℕ → ℝ))
      (Y : (ℕ → ℝ) → C(Set.Icc (0:ℝ) 1,ℝ)),
      DenseRange q ∧ IsProbabilityMeasure P ∧ Measurable Y ∧
      IsProjectiveLimit (α := fun _ : ℕ ↦ ℝ) P
        (ReindexedLaws.family (fun n ↦ (NNReal.mk (q n).val (q n).property.1))
          BrownianReal.projectiveFamily) ∧
      (∀ᵐ x ∂P, ∀ n, Y x (q n) = x n) := by
  obtain ⟨q,hq⟩ := TopologicalSpace.exists_dense_seq (Set.Icc (0:ℝ) 1)
  have : ∀ I : Finset ℝ≥0, IsProbabilityMeasure (BrownianReal.projectiveFamily I) :=
    fun I ↦ inferInstance
  obtain ⟨P,hP,hfinite⟩ := ReindexedLaws.exists_sequence_law
    (fun n ↦ (NNReal.mk (q n).val (q n).property.1))
    BrownianReal.projectiveFamily BrownianReal.isProjectiveMeasureFamily_projectiveFamily
  let := hP
  let : PseudoMetricSpace ℕ := PseudoMetricSpace.induced q inferInstance
  let : UniformSpace ℕ := (PseudoMetricSpace.induced q inferInstance).toUniformSpace
  have hind : IsUniformInducing q := ⟨rfl⟩
  obtain ⟨Y,hY,heq⟩ := ContinuousVersion.exists_continuous_version_of_denseRange (P := P)
    q hind hq (fun n x ↦ x n) (fun n ↦ measurable_pi_apply n)
    (sequence_ae_uniformContinuous q P hfinite)
  exact ⟨q,P,Y,hq,hP,hY,hfinite,heq⟩

/-- Every finite weighted sum has the centered Gaussian law with the
Brownian covariance quadratic form. Repeated coordinates are allowed. -/
theorem finite_sum_law {ι : Type*} [Fintype ι] (I : Finset ℝ≥0)
    (r : ι → I) (a : ι → ℝ) :
    HasLaw (fun x ↦ ∑ i, a i*x (r i))
      (gaussianReal 0 (Real.toNNReal (∑ i, ∑ j, a i*a j*min (r i).val (r j).val)))
      (BrownianReal.projectiveFamily I) := by
  let L : (I → ℝ) →L[ℝ] ℝ := ∑ i, a i • ContinuousLinearMap.proj (r i)
  have hg : HasGaussianLaw (fun x ↦ ∑ i, a i*x (r i))
      (BrownianReal.projectiveFamily I) := by
    convert (IsGaussian.hasGaussianLaw_id (μ := BrownianReal.projectiveFamily I)).map L using 1
    ext x
    simp [L]
  have hlp (i : ι) : MemLp (fun x : I → ℝ ↦ a i*x (r i)) 2
      (BrownianReal.projectiveFamily I) :=
    ((IsGaussian.hasGaussianLaw_id (μ := BrownianReal.projectiveFamily I)).eval (r i)).memLp_two.const_mul (a i)
  have hm : (∫ x, ∑ i, a i*x (r i) ∂BrownianReal.projectiveFamily I) = 0 := by
    rw [integral_finsetSum _ (fun i _ ↦ (hlp i).integrable (by norm_num))]
    simp only [integral_const_mul,BrownianReal.integral_eval_projectiveFamily,mul_zero,sum_const_zero]
  have hv : Var[fun x ↦ ∑ i, a i*x (r i); BrownianReal.projectiveFamily I] =
      ∑ i, ∑ j, a i*a j*min (r i).val (r j).val := by
    rw [variance_fun_sum hlp]
    simp only [covariance_const_mul_left,covariance_const_mul_right,
      BrownianReal.covariance_eval_projectiveFamily,mul_assoc,mul_left_comm]
  exact ⟨hg.aemeasurable,by rw [hg.map_eq_gaussianReal,hm,hv]⟩

/-- The countable construction has all Brownian finite scalar-projection
laws, not just the one- and two-coordinate laws. -/
theorem sequence_sum_law {ι : Type*} [Fintype ι]
    (q : ℕ → ℝ≥0) (P : Measure (ℕ → ℝ))
    (hP : IsProjectiveLimit (α := fun _ : ℕ ↦ ℝ) P
      (ReindexedLaws.family q BrownianReal.projectiveFamily)) (r : ι → ℕ) (a : ι → ℝ) :
    HasLaw (fun x ↦ ∑ i, a i*x (r i))
      (gaussianReal 0 (Real.toNNReal (∑ i, ∑ j, a i*a j*min (q (r i)) (q (r j))))) P := by
  classical
  let : DecidableEq ℝ≥0 := Classical.decEq _
  let I : Finset ℕ := univ.image r
  let ri (i : ι) : I := ⟨r i,mem_image_of_mem r (mem_univ i)⟩
  let g : (I → ℝ) → ℝ := fun x ↦ ∑ i, a i*x (ri i)
  have hg : Measurable g := by fun_prop
  have hf : HasLaw I.restrict (ReindexedLaws.family q BrownianReal.projectiveFamily I) P :=
    ⟨(Finset.measurable_restrict I).aemeasurable,hP I⟩
  have hl : HasLaw g
      (gaussianReal 0 (Real.toNNReal (∑ i, ∑ j, a i*a j*min (q (r i)) (q (r j)))))
      (ReindexedLaws.family q BrownianReal.projectiveFamily I) := by
    refine ⟨hg.aemeasurable,?_⟩
    rw [ReindexedLaws.family,Measure.map_map]
    · exact (finite_sum_law (I.image q)
        (fun i ↦ ⟨q (r i),mem_image_of_mem q (ri i).property⟩) a).map_eq
    · exact hg
    · exact ReindexedLaws.coordinates_measurable q I
  exact hl.fun_comp hf

/-- Density and path continuity identify every finite Gaussian
projection at arbitrary times. No convergence of second moments is
assumed: Gaussian parameter limits identify the law directly. -/
theorem continuous_sum_law {ι : Type*} [Fintype ι]
    (q : ℕ → Set.Icc (0:ℝ) 1) (hq : DenseRange q)
    (P : Measure (ℕ → ℝ)) [IsProbabilityMeasure P]
    (hP : IsProjectiveLimit (α := fun _ : ℕ ↦ ℝ) P
      (ReindexedLaws.family (fun n ↦ NNReal.mk (q n).val (q n).property.1)
        BrownianReal.projectiveFamily))
    (Y : (ℕ → ℝ) → C(Set.Icc (0:ℝ) 1,ℝ)) (hY : Measurable Y)
    (heq : ∀ᵐ x ∂P, ∀ n, Y x (q n) = x n)
    (t : ι → Set.Icc (0:ℝ) 1) (a : ι → ℝ) :
    HasLaw (fun x ↦ ∑ i, a i*Y x (t i))
      (gaussianReal 0 (Real.toNNReal (∑ i, ∑ j, a i*a j*min (t i).val (t j).val))) P := by
  classical
  have happ (u : Set.Icc (0:ℝ) 1) :
      ∃ r : ℕ → ℕ, Tendsto (fun n ↦ q (r n)) atTop (𝓝 u) := by
    obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp (hq u)
    choose r hr using hv
    exact ⟨r,by simpa only [hr] using ht⟩
  choose r hr using fun i ↦ happ (t i)
  have hval (i : ι) : Tendsto (fun n ↦ (q (r i n)).val) atTop (𝓝 (t i).val) :=
    continuous_subtype_val.continuousAt.tendsto.comp (hr i)
  apply GaussianLimits.hasLaw_of_ae_tendsto
    (fun n ↦ sequence_sum_law
      (fun k ↦ NNReal.mk (q k).val (q k).property.1) P hP (fun i ↦ r i n) a)
  · exact (Finset.measurable_sum _ (fun i _ ↦
      ((ContinuousMap.measurable_eval (t i)).comp hY).const_mul (a i))).aemeasurable
  · filter_upwards [heq] with x hx
    apply tendsto_finsetSum
    intro i hi
    simp_rw [← hx]
    exact tendsto_const_nhds.mul ((Y x).continuous.continuousAt.tendsto.comp (hr i))
  · exact tendsto_const_nhds
  · apply (show Continuous Real.toNNReal by fun_prop).continuousAt.tendsto.comp
    apply tendsto_finsetSum
    intro i hi
    apply tendsto_finsetSum
    intro j hj
    convert! (tendsto_const_nhds (x := a i*a j)).mul ((hval i).min (hval j)) using 1

/-- A continuous Brownian path law on the unit interval, specified by
all finite scalar projections. Existence, measurability, and the exact
Gaussian covariance are proved together. -/
theorem exists_continuous_brownian :
    ∃ (P : Measure (ℕ → ℝ)) (Y : (ℕ → ℝ) → C(Set.Icc (0:ℝ) 1,ℝ)),
      IsProbabilityMeasure P ∧ Measurable Y ∧
      ∀ (d : ℕ) (t : Fin d → Set.Icc (0:ℝ) 1) (a : Fin d → ℝ),
        HasLaw (fun x ↦ ∑ i, a i*Y x (t i))
          (gaussianReal 0 (Real.toNNReal (∑ i, ∑ j, a i*a j*min (t i).val (t j).val))) P := by
  obtain ⟨q,P,Y,hq,hP,hY,hfinite,heq⟩ := exists_continuous_dense_brownian
  let := hP
  exact ⟨P,Y,hP,hY,fun d t a ↦ continuous_sum_law q hq P hfinite Y hY heq t a⟩

end BrownianConstruction
end ResidualProcesses
