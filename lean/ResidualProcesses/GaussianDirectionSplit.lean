import ResidualProcesses.GaussianEnergyDirection
import ResidualProcesses.GaussianSquareIntervals

/-! An actual standard Gaussian vector splits into one unit-direction
coordinate and an independent residual vector. This supplies conditional
quadratic control without a supplied independence conclusion. -/

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped BigOperators ENNReal NNReal

namespace ResidualProcesses
namespace GaussianDirectionSplit

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]

noncomputable def coordinate (u : EuclideanSpace ℝ ι) (Z : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, u i*Z i ω

noncomputable def residual (u : EuclideanSpace ℝ ι) (Z : ι → Ω → ℝ) (ω : Ω) (i : ι) : ℝ :=
  Z i ω-u i*coordinate u Z ω

theorem coordinate_measurable (u : EuclideanSpace ℝ ι) (Z : ι → Ω → ℝ)
    (hZ : ∀ i, Measurable (Z i)) : Measurable (coordinate u Z) :=
  Finset.measurable_sum _ (fun i _ ↦ (hZ i).const_mul _)

theorem residual_measurable (u : EuclideanSpace ℝ ι) (Z : ι → Ω → ℝ)
    (hZ : ∀ i, Measurable (Z i)) : Measurable (residual u Z) :=
  Measurable.of_eval (fun i ↦ (hZ i).sub ((coordinate_measurable u Z hZ).const_mul _))

/-- A unit direction has the actual standard normal marginal law. -/
theorem coordinate_law (P : Measure Ω) [IsProbabilityMeasure P]
    (u : EuclideanSpace ℝ ι) (hu : ‖u‖=1) (Z : ι → Ω → ℝ)
    (hi : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) :
    HasLaw (coordinate u Z) (gaussianReal 0 1) P := by
  have hG := EmpiricalBridge.weighted_normal_gaussian Z hi hZ u
  obtain ⟨hlp,hm,hv⟩ := GaussianLowVariance.linear_moments P Z hi hZ (fun _ : Unit ↦ u) ()
  change (∫ ω, coordinate u Z ω ∂P)=0 at hm
  change Var[coordinate u Z;P]=‖u‖^2 at hv
  rw [hu,one_pow] at hv
  refine ⟨hG.aemeasurable,?_⟩
  have he := hG.map_eq_gaussianReal
  change P.map (coordinate u Z)=gaussianReal (∫ ω, coordinate u Z ω ∂P) (Var[coordinate u Z;P]).toNNReal at he
  simpa only [hm,hv,Real.toNNReal_one] using he

/-- The covariance with an original noise coordinate is the corresponding
unit-direction coefficient. -/
theorem coordinate_covariance (P : Measure Ω) [IsProbabilityMeasure P]
    (u : EuclideanSpace ℝ ι) (Z : ι → Ω → ℝ)
    (hi : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) (i : ι) :
    cov[coordinate u Z,Z i;P]=u i := by
  have he : (fun ω ↦ ∑ j, (Pi.single i (1 : ℝ) : ι → ℝ) j*Z j ω)=Z i := by
    funext ω
    simp [Pi.single_apply]
  change cov[(fun ω ↦ ∑ j, u j*Z j ω),Z i;P]=u i
  rw [← he]
  have hh := EmpiricalBridge.weighted_normal_covariance Z hi hZ u (Pi.single i (1 : ℝ) : ι → ℝ)
  simpa only [coordinate,Pi.single_apply,ite_mul,mul_ite,one_mul,mul_one,mul_zero,zero_mul,
    sum_ite_eq',mem_univ,↓reduceIte] using hh

set_option maxHeartbeats 1000000 in
/-- Independence follows from the actual iid Gaussian law, joint linear
Gaussianity and the computed zero cross-covariances. -/
theorem direction_independent (P : Measure Ω) [IsProbabilityMeasure P]
    (u : EuclideanSpace ℝ ι) (hu : ‖u‖=1) (Z : ι → Ω → ℝ)
    (hi : iIndepFun Z P) (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) :
    IndepFun (coordinate u Z) (residual u Z) P := by
  let A : (ι → ℝ) →L[ℝ] ℝ := ∑ i, (u i) • ContinuousLinearMap.proj i
  let L : (ι → ℝ) →L[ℝ] (Unit → ℝ) := ContinuousLinearMap.pi (fun _ ↦ A)
  let R : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi (fun i ↦ ContinuousLinearMap.proj i-(u i) • A)
  have hG := iIndepFun.hasGaussianLaw (fun i ↦ (hZ i).hasGaussianLaw) hi
  have hpair : HasGaussianLaw (fun ω ↦ ((fun _ : Unit ↦ coordinate u Z ω),residual u Z ω)) P := by
    convert hG.map (L.prod R) using 1
    funext ω
    apply Prod.ext
    · funext i
      simp [L,A,coordinate]
    · funext i
      simp [R,A,residual,coordinate]
  have hLaw := coordinate_law P u hu Z hi hZ
  have hG₀ := hLaw.hasGaussianLaw
  have hvar : Var[coordinate u Z;P]=1 := by rw [hLaw.variance_eq]; simp
  have hind := hpair.indepFun_of_covariance_eval
  have hh : IndepFun (fun ω (_ : Unit) ↦ coordinate u Z ω) (residual u Z) P := by
    apply hind
    intro j i
    change cov[coordinate u Z,fun ω ↦ Z i ω-u i*coordinate u Z ω;P]=0
    rw [covariance_fun_sub_right hG₀.memLp_two (hZ i).hasGaussianLaw.memLp_two
      (hG₀.memLp_two.const_mul _),covariance_const_mul_right,
      covariance_self hG₀.aemeasurable,hvar,coordinate_covariance P u Z hi hZ i]
    ring
  exact hh.comp (measurable_pi_apply ()) measurable_id

/-- Joint law suitable for conditioning the quadratic statistic. -/
theorem direction_joint_law (P : Measure Ω) [IsProbabilityMeasure P]
    (u : EuclideanSpace ℝ ι) (hu : ‖u‖=1) (Z : ι → Ω → ℝ)
    (hmZ : ∀ i, Measurable (Z i)) (hi : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ (coordinate u Z ω,residual u Z ω))
      ((gaussianReal 0 1).prod (P.map (residual u Z))) P :=
  (direction_independent P u hu Z hi hZ).hasLaw_prod (coordinate_law P u hu Z hi hZ)
    ⟨(residual_measurable u Z hmZ).aemeasurable,rfl⟩

/-- Exact observation-process decomposition into its direction coefficient
and the independent residual process. -/
theorem process_decomposition {T : Type*} (u : EuclideanSpace ℝ ι)
    (a : T → EuclideanSpace ℝ ι) (Z : ι → Ω → ℝ) (t : T) (ω : Ω) :
    GaussianLinear.linearProcess a Z t ω=
      (inner ℝ (a t) u)*coordinate u Z ω+
        ∑ i, a t i*residual u Z ω i := by
  have hswap : (∑ i, u i*a t i)=∑ i, a t i*u i := by
    apply sum_congr rfl
    intro i hi
    ring
  simp only [residual,GaussianLinear.linearProcess,mul_sub,sum_sub_distrib,
    ← Finset.sum_mul,← mul_assoc,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct,hswap]
  ring

end GaussianDirectionSplit
end ResidualProcesses
