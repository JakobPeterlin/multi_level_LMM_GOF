import ResidualProcesses.GaussianSmallBalls
import ResidualProcesses.GaussianSeminorm

/-! Gaussian maximum sections, with lexicographic tie resolution. The
conditioning argument behind CCK (2015), Lemmas 5--6, is expressed without
assuming nonsingular covariance or a pre-existing maximum density. -/

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace ResidualProcesses
namespace GaussianMaxSections

variable {m : ℕ}

/-- Choose the first coordinate attaining the maximum. -/
def Winner (x : Fin m → ℝ) (i : Fin m) : Prop :=
  (∀ j, x j ≤ x i) ∧ ∀ j, j < i → x j<x i

theorem winner_exists (hm : 0 < m) (x : Fin m → ℝ) : ∃ i, Winner x i := by
  classical
  letI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨k,hk,hmax⟩ := univ.exists_max_image x univ_nonempty
  let S := univ.filter (fun j ↦ x j=x k)
  have hS : S.Nonempty := ⟨k,by simp [S]⟩
  refine ⟨S.min' hS,?_,?_⟩
  · intro j
    have he := (mem_filter.mp (S.min'_mem hS)).2
    rw [he]
    exact hmax j (mem_univ _)
  · intro j hj
    have hle := hmax j (mem_univ _)
    have he := (mem_filter.mp (S.min'_mem hS)).2
    rw [he]
    apply lt_of_le_of_ne hle
    intro h
    have hjS : j ∈ S := by simp [S,h]
    exact (not_le_of_gt hj) (S.min'_le j hjS)

theorem winner_unique (x : Fin m → ℝ) (i j : Fin m) (hi : Winner x i) (hj : Winner x j) : i=j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((not_lt_of_ge (hi.1 j)) (hj.2 i h))
  · exact h
  · exact False.elim ((not_lt_of_ge (hj.1 i)) (hi.2 j h))

/-- Residual inequalities on a conditional coordinate slice. -/
def sectionSet (i : Fin m) (ρ μ : Fin m → ℝ) (t : ℝ) : Set (Fin m → ℝ) :=
  {z | (∀ j, z j ≤ (1-ρ j)*t+ρ j*μ i-μ j) ∧
    ∀ j, j < i → z j<(1-ρ j)*t+ρ j*μ i-μ j}

theorem section_measurable (i : Fin m) (ρ μ : Fin m → ℝ) (t : ℝ) :
    MeasurableSet (sectionSet i ρ μ t) := by
  simp only [sectionSet,Set.setOf_and,Set.setOf_forall]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter (fun j ↦ measurableSet_le (measurable_pi_apply j) measurable_const)
  · exact MeasurableSet.iInter (fun j ↦ MeasurableSet.iInter (fun _ : j < i ↦
      measurableSet_lt (measurable_pi_apply j) measurable_const))

theorem section_monotone (i : Fin m) (ρ μ : Fin m → ℝ) (hρ : ∀ j, ρ j ≤ 1) :
    Monotone (sectionSet i ρ μ) := by
  intro s t hst z hz
  have h j : (1-ρ j)*s+ρ j*μ i-μ j ≤ (1-ρ j)*t+ρ j*μ i-μ j := by
    nlinarith [hρ j]
  exact ⟨fun j ↦ (hz.1 j).trans (h j),fun j hj ↦ (hz.2 j hj).trans_le (h j)⟩

theorem winner_section (x μ : Fin m → ℝ) (i : Fin m) (ρ : Fin m → ℝ) :
    Winner (fun j ↦ x j+μ j) i ↔
      (fun j ↦ x j-ρ j*x i) ∈ sectionSet i ρ μ (x i+μ i) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor
    · intro j
      nlinarith [h₁ j]
    · intro j hj
      nlinarith [h₂ j hj]
  · rintro ⟨h₁,h₂⟩
    constructor
    · intro j
      nlinarith [h₁ j]
    · intro j hj
      nlinarith [h₂ j hj]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Unit marginal variances force every correlation at most one. -/
theorem correlation_le_one (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Fin m → ℝ) (hG : HasGaussianLaw X P)
    (hv : ∀ j, Var[fun ω ↦ X ω j; P]=1) (i j : Fin m) :
    cov[fun ω ↦ X ω i,fun ω ↦ X ω j;P] ≤ 1 := by
  have h := variance_nonneg (fun ω ↦ X ω i-X ω j) P
  rw [variance_fun_sub (hG.eval i).memLp_two (hG.eval j).memLp_two,hv,hv] at h
  linarith

/-- The complete residual vector is independent of the conditioned
coordinate, derived from the joint Gaussian law and unit variance. -/
theorem regression_independent (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Fin m → ℝ) (hG : HasGaussianLaw X P)
    (hv : ∀ j, Var[fun ω ↦ X ω j; P]=1) (i : Fin m) :
    IndepFun (fun ω ↦ X ω i)
      (fun ω j ↦ X ω j-cov[fun ω ↦ X ω i,fun ω ↦ X ω j;P]*X ω i) P := by
  let ρ := fun j ↦ cov[fun ω ↦ X ω i,fun ω ↦ X ω j;P]
  let L : (Fin m → ℝ) →L[ℝ] (Unit → ℝ) :=
    ContinuousLinearMap.pi (fun _ ↦ ContinuousLinearMap.proj i)
  let R : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi (fun j ↦ ContinuousLinearMap.proj j-ρ j • ContinuousLinearMap.proj i)
  have hpair := hG.map (L.prod R)
  have hind := hpair.indepFun_of_covariance_eval
  have hh : IndepFun (fun ω (_ : Unit) ↦ X ω i) (fun ω j ↦ X ω j-ρ j*X ω i) P := by
    apply hind
    intro j k
    change cov[fun ω ↦ X ω i,fun ω ↦ X ω k-ρ k*X ω i;P]=0
    rw [covariance_fun_sub_right (hG.eval i).memLp_two (hG.eval k).memLp_two
      ((hG.eval i).memLp_two.const_mul _),covariance_const_mul_right,
      covariance_self (hG.eval i).aemeasurable,hv]
    simp [ρ]
  exact hh.comp (measurable_pi_apply ()) measurable_id


def bandSet (i : Fin m) (ρ μ : Fin m → ℝ) (S : Set ℝ) : Set (ℝ × (Fin m → ℝ)) :=
  {z | z.1 ∈ S ∧ z.2 ∈ sectionSet i ρ μ z.1}

theorem band_measurable (i : Fin m) (ρ μ : Fin m → ℝ) (S : Set ℝ) (hS : MeasurableSet S) :
    MeasurableSet (bandSet i ρ μ S) := by
  apply (hS.preimage measurable_fst).inter
  change MeasurableSet {z : ℝ × (Fin m → ℝ) |
    (∀ j, z.2 j ≤ (1-ρ j)*z.1+ρ j*μ i-μ j) ∧
      ∀ j, j < i → z.2 j < (1-ρ j)*z.1+ρ j*μ i-μ j}
  simp only [Set.setOf_and,Set.setOf_forall]
  apply MeasurableSet.inter
  · apply MeasurableSet.iInter
    intro j
    apply measurableSet_le <;> fun_prop
  · apply MeasurableSet.iInter
    intro j
    apply MeasurableSet.iInter
    intro hj
    apply measurableSet_lt <;> fun_prop

/-- Direct Fubini formula for a Gaussian-coordinate section, valid with
arbitrary (possibly singular) residual law. -/
theorem band_integral (i : Fin m) (ρ μ : Fin m → ℝ)
    (ν : Measure (Fin m → ℝ)) [IsProbabilityMeasure ν]
    (S : Set ℝ) (hS : MeasurableSet S) :
    ((gaussianReal (μ i) 1).prod ν).real (bandSet i ρ μ S)=
      ∫ t in S, gaussianPDFReal (μ i) 1 t*ν.real (sectionSet i ρ μ t) := by
  classical
  let E := bandSet i ρ μ S
  have hE : MeasurableSet E := band_measurable i ρ μ S hS
  have hinner t : (∫ z, E.indicator (fun _ ↦ (1 : ℝ)) (t,z) ∂ν)=
      S.indicator (fun t ↦ ν.real (sectionSet i ρ μ t)) t := by
    by_cases ht : t ∈ S
    · simp only [Set.indicator_of_mem ht]
      have he : (fun z ↦ E.indicator (fun _ ↦ (1 : ℝ)) (t,z))=
          (sectionSet i ρ μ t).indicator (fun _ ↦ (1 : ℝ)) := by
        funext z
        simp [E,bandSet,Set.indicator,ht]
      rw [he]
      exact integral_indicator_one (section_measurable i ρ μ t)
    · have he : (fun z ↦ E.indicator (fun _ ↦ (1 : ℝ)) (t,z))=0 := by
        funext z
        simp [E,bandSet,Set.indicator,ht]
      simp [he,ht]
  rw [← integral_indicator_one hE]
  change (∫ z, E.indicator (fun _ ↦ (1 : ℝ)) z ∂(gaussianReal (μ i) 1).prod ν)=_
  rw [integral_prod _ ((integrable_const (1 : ℝ)).indicator hE)]
  simp_rw [hinner]
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  rw [← integral_indicator hS]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  by_cases ht : t ∈ S <;> simp [ht]

noncomputable def residual (P : Measure Ω) (X : Ω → Fin m → ℝ) (i : Fin m) : Ω → Fin m → ℝ :=
  fun ω j ↦ X ω j-cov[fun ω ↦ X ω i,fun ω ↦ X ω j;P]*X ω i

/-- Actual winner-band probabilities have the Gaussian section integral;
no density-of-the-maximum assumption appears in this statement. -/
theorem winner_band_integral (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → Fin m → ℝ) (hX : Measurable X) (hG : HasGaussianLaw X P)
    (hm : ∀ j, (∫ ω, X ω j ∂P)=0) (hv : ∀ j, Var[fun ω ↦ X ω j;P]=1)
    (μ : Fin m → ℝ) (i : Fin m) (S : Set ℝ) (hS : MeasurableSet S) :
    P.real {ω | X ω i+μ i ∈ S ∧ Winner (fun j ↦ X ω j+μ j) i}=
      ∫ t in S, gaussianPDFReal (μ i) 1 t*
        (P.map (residual P X i)).real
          (sectionSet i (fun j ↦ cov[fun ω ↦ X ω i,fun ω ↦ X ω j;P]) μ t) := by
  let ρ := fun j ↦ cov[fun ω ↦ X ω i,fun ω ↦ X ω j;P]
  let R := residual P X i
  have hR : Measurable R := by
    change Measurable (fun ω j ↦ X ω j-ρ j*X ω i)
    exact Measurable.of_eval (fun j ↦ ((measurable_pi_apply j).comp hX).sub
      (((measurable_pi_apply i).comp hX).const_mul (ρ j)))
  let ν := P.map R
  letI : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  have hXi : HasLaw (fun ω ↦ X ω i) (gaussianReal 0 1) P := by
    refine ⟨(hG.eval i).aemeasurable,?_⟩
    have h := (hG.eval i).map_eq_gaussianReal
    simpa only [hm,hv,Real.toNNReal_one] using h
  have hY : HasLaw (fun ω ↦ X ω i+μ i) (gaussianReal (μ i) 1) P := by
    simpa only [zero_add] using gaussianReal_add_const hXi (μ i)
  have hind : IndepFun (fun ω ↦ X ω i+μ i) R P := by
    exact (regression_independent P X hG hv i).comp (measurable_id.add_const _) measurable_id
  have hpair := hind.hasLaw_prod hY (show HasLaw R ν P from ⟨hR.aemeasurable,rfl⟩)
  have hprob := hpair.measureReal_eq (band_measurable i ρ μ S hS)
  have he : {ω | X ω i+μ i ∈ S ∧ Winner (fun j ↦ X ω j+μ j) i}=
      {ω | (X ω i+μ i,R ω) ∈ bandSet i ρ μ S} := by
    ext ω
    simp only [bandSet,Set.mem_setOf_eq,winner_section (X ω) μ i ρ]
    rfl
  rw [he]
  exact hprob.trans (band_integral i ρ μ ν S hS)


noncomputable def maximum (hm : 0 < m) (x : Fin m → ℝ) : ℝ :=
  univ.sup' ⟨⟨0,hm⟩,mem_univ _⟩ x

theorem maximum_of_winner (hm : 0 < m) (x : Fin m → ℝ) (i : Fin m) (hi : Winner x i) :
    maximum hm x=x i := by
  apply le_antisymm
  · exact sup'_le _ _ (fun j _ ↦ hi.1 j)
  · exact le_sup' x (mem_univ i)

theorem winner_event_measurable (X : Ω → Fin m → ℝ) (hX : Measurable X)
    (μ : Fin m → ℝ) (i : Fin m) (S : Set ℝ) (hS : MeasurableSet S) :
    MeasurableSet {ω | X ω i+μ i ∈ S ∧ Winner (fun j ↦ X ω j+μ j) i} := by
  apply (hS.preimage (((measurable_pi_apply i).comp hX).add_const _)).inter
  change MeasurableSet {ω | (∀ j, X ω j+μ j ≤ X ω i+μ i) ∧
    ∀ j, j < i → X ω j+μ j < X ω i+μ i}
  simp only [Set.setOf_and,Set.setOf_forall]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter (fun j ↦ measurableSet_le
      (((measurable_pi_apply j).comp hX).add_const _) (((measurable_pi_apply i).comp hX).add_const _))
  · exact MeasurableSet.iInter (fun j ↦ MeasurableSet.iInter (fun _ : j < i ↦ measurableSet_lt
      (((measurable_pi_apply j).comp hX).add_const _) (((measurable_pi_apply i).comp hX).add_const _)))

/-- The lexicographic partition is exact even when coordinate ties have
positive probability. -/
theorem maximum_band_sum (P : Measure Ω) [IsProbabilityMeasure P] (hn : 0 < m)
    (X : Ω → Fin m → ℝ) (hX : Measurable X) (μ : Fin m → ℝ)
    (S : Set ℝ) (hS : MeasurableSet S) :
    P.real {ω | maximum hn (fun j ↦ X ω j+μ j) ∈ S}=
      ∑ i, P.real {ω | X ω i+μ i ∈ S ∧ Winner (fun j ↦ X ω j+μ j) i} := by
  let E := fun i ↦ {ω | X ω i+μ i ∈ S ∧ Winner (fun j ↦ X ω j+μ j) i}
  have he : {ω | maximum hn (fun j ↦ X ω j+μ j) ∈ S}=⋃ i, E i := by
    ext ω
    constructor
    · intro h
      change maximum hn (fun j ↦ X ω j+μ j) ∈ S at h
      obtain ⟨i,hi⟩ := winner_exists hn (fun j ↦ X ω j+μ j)
      exact Set.mem_iUnion.mpr ⟨i,by rwa [maximum_of_winner hn _ i hi] at h,hi⟩
    · intro h
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      change maximum hn (fun j ↦ X ω j+μ j) ∈ S
      rw [maximum_of_winner hn _ i hi.2]
      exact hi.1
  have hd : Pairwise (fun i j ↦ Disjoint (E i) (E j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro ω hi hj
    exact hij (winner_unique _ i j hi.2 hj.2)
  rw [he,measureReal_iUnion_fintype hd (fun i ↦ winner_event_measurable X hX μ i S hS)]

/-- The actual maximum law is the sum of the derived section densities. -/
theorem maximum_band_integral (P : Measure Ω) [IsProbabilityMeasure P] (hn : 0 < m)
    (X : Ω → Fin m → ℝ) (hX : Measurable X) (hG : HasGaussianLaw X P)
    (hm : ∀ j, (∫ ω, X ω j ∂P)=0) (hv : ∀ j, Var[fun ω ↦ X ω j;P]=1)
    (μ : Fin m → ℝ) (S : Set ℝ) (hS : MeasurableSet S) :
    P.real {ω | maximum hn (fun j ↦ X ω j+μ j) ∈ S}=
      ∑ i, ∫ t in S, gaussianPDFReal (μ i) 1 t*
        (P.map (residual P X i)).real
          (sectionSet i (fun j ↦ cov[fun ω ↦ X ω i,fun ω ↦ X ω j;P]) μ t) := by
  rw [maximum_band_sum P hn X hX μ S hS]
  apply sum_congr rfl
  intro i hi
  exact winner_band_integral P X hX hG hm hv μ i S hS

noncomputable def upperDensity : ℝ := (Real.sqrt (2*Real.pi))⁻¹
noncomputable def lowerDensity (M : ℝ) : ℝ := upperDensity*Real.exp (-(M+2)^2/2)

theorem upper_density_pos : 0 < upperDensity := by unfold upperDensity; positivity

theorem lower_density_pos (M : ℝ) : 0 < lowerDensity M :=
  mul_pos upper_density_pos (Real.exp_pos _)

theorem density_upper (μ t : ℝ) : gaussianPDFReal μ 1 t ≤ upperDensity := by
  simpa [upperDensity] using GaussianSmallBalls.density_bound μ 1 t

theorem density_lower (μ M t : ℝ) (hμ : |μ| ≤ M) (ht0 : 0 ≤ t) (ht2 : t ≤ 2) :
    lowerDensity M ≤ gaussianPDFReal μ 1 t := by
  have hM : 0 ≤ M := (abs_nonneg μ).trans hμ
  have habs : |t-μ| ≤ M+2 := by
    apply abs_le.mpr
    have hm := abs_le.mp hμ
    constructor <;> linarith
  have hsq : (t-μ)^2 ≤ (M+2)^2 := by
    have h := (sq_le_sq₀ (abs_nonneg (t-μ)) (by positivity : 0 ≤ M+2)).mpr habs
    simpa only [sq_abs] using h
  unfold lowerDensity upperDensity gaussianPDFReal
  simp only [NNReal.coe_one,mul_one]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
  positivity


theorem section_mass_monotone (i : Fin m) (ρ μ : Fin m → ℝ)
    (hρ : ∀ j, ρ j ≤ 1) (ν : Measure (Fin m → ℝ)) [IsFiniteMeasure ν] :
    Monotone (fun t ↦ ν.real (sectionSet i ρ μ t)) := by
  intro s t hst
  exact measureReal_mono (section_monotone i ρ μ hρ hst)

theorem section_density_integrable (i : Fin m) (ρ μ : Fin m → ℝ)
    (hρ : ∀ j, ρ j ≤ 1) (ν : Measure (Fin m → ℝ)) [IsProbabilityMeasure ν] :
    Integrable (fun t ↦ gaussianPDFReal (μ i) 1 t*ν.real (sectionSet i ρ μ t)) := by
  apply (integrable_gaussianPDFReal (μ i) 1).mono'
    ((measurable_gaussianPDFReal (μ i) 1).mul (section_mass_monotone i ρ μ hρ ν).measurable).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  simp only [Pi.mul_apply]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) measureReal_nonneg)]
  exact mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _) measureReal_le_one

set_option maxHeartbeats 1000000 in
/-- A dimension-independent short-interval bound for a unit-variance
Gaussian maximum with bounded means. The deliberately loose positive
constant is sufficient for qualitative uniform anti-concentration. All
winner sections and their monotonicity are derived, including singular
covariances and ties; there is no assumed maximum density. -/
theorem bounded_means_band_bound (P : Measure Ω) [IsProbabilityMeasure P] (hn : 0 < m)
    (X : Ω → Fin m → ℝ) (hX : Measurable X) (hG : HasGaussianLaw X P)
    (hm : ∀ j, (∫ ω, X ω j ∂P)=0) (hv : ∀ j, Var[fun ω ↦ X ω j;P]=1)
    (μ : Fin m → ℝ) (M : ℝ) (hM : ∀ i, |μ i| ≤ M)
    (h : ℝ) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    P.real {ω | maximum hn (fun j ↦ X ω j+μ j) ∈ Set.Icc (-h) h} ≤
      2*h*upperDensity/lowerDensity M := by
  let ρ := fun i j ↦ cov[fun ω ↦ X ω i,fun ω ↦ X ω j;P]
  let ν := fun i ↦ P.map (residual P X i)
  have hR i : Measurable (residual P X i) := by
    change Measurable (fun ω j ↦ X ω j-ρ i j*X ω i)
    exact Measurable.of_eval (fun j ↦ ((measurable_pi_apply j).comp hX).sub
      (((measurable_pi_apply i).comp hX).const_mul _))
  letI : ∀ i, IsProbabilityMeasure (ν i) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hR i).aemeasurable).mpr inferInstance
  let p := fun i t ↦ (ν i).real (sectionSet i (ρ i) μ t)
  let f := fun i t ↦ gaussianPDFReal (μ i) 1 t*p i t
  have hp0 i t : 0 ≤ p i t := measureReal_nonneg
  have hmono i : Monotone (p i) := section_mass_monotone i (ρ i) μ
    (fun j ↦ correlation_le_one P X hG hv i j) (ν i)
  have hf i : Integrable (f i) := section_density_integrable i (ρ i) μ
    (fun j ↦ correlation_le_one P X hG hv i j) (ν i)
  have hformula S (hS : MeasurableSet S) :
      P.real {ω | maximum hn (fun j ↦ X ω j+μ j) ∈ S}=∑ i, ∫ t in S, f i t :=
    maximum_band_integral P hn X hX hG hm hv μ S hS
  have hsmall i : (∫ t in Set.Icc (-h) h, f i t) ≤ (2*h*upperDensity)*p i h := by
    have hb := setIntegral_mono_on (hf i).integrableOn
      (show IntegrableOn (fun _ : ℝ ↦ upperDensity*p i h) (Set.Icc (-h) h) from integrableOn_const (by simp [Real.volume_Icc]))
      measurableSet_Icc (fun t ht ↦ mul_le_mul (density_upper (μ i) t) (hmono i ht.2)
        (hp0 i t) upper_density_pos.le)
    rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith : -h ≤ h)] at hb
    convert hb using 1 <;> simp only [smul_eq_mul] <;> ring
  have hlarge i : lowerDensity M*p i h ≤ ∫ t in Set.Icc h (h+1), f i t := by
    have hb := setIntegral_mono_on
      (show IntegrableOn (fun _ : ℝ ↦ lowerDensity M*p i h) (Set.Icc h (h+1)) from integrableOn_const (by simp [Real.volume_Icc]))
      (hf i).integrableOn measurableSet_Icc (fun t ht ↦
        mul_le_mul (density_lower (μ i) M t (hM i) (hh0.trans ht.1) (by linarith [ht.2]))
          (hmono i ht.1) (hp0 i h) (gaussianPDFReal_nonneg _ _ _))
    simpa only [setIntegral_const,Real.volume_real_Icc_of_le (by linarith : h ≤ h+1),
      add_sub_cancel_left,smul_eq_mul,one_mul] using hb
  have hsumlarge : lowerDensity M*(∑ i, p i h) ≤ 1 := by
    rw [mul_sum]
    apply (sum_le_sum (fun i _ ↦ hlarge i)).trans
    rw [← hformula _ measurableSet_Icc]
    exact measureReal_le_one
  have hsumsmall : P.real {ω | maximum hn (fun j ↦ X ω j+μ j) ∈ Set.Icc (-h) h} ≤
      (2*h*upperDensity)*(∑ i, p i h) := by
    rw [hformula _ measurableSet_Icc,mul_sum]
    exact sum_le_sum (fun i _ ↦ hsmall i)
  apply (le_div_iff₀ (lower_density_pos M)).mpr
  calc
    _ ≤ ((2*h*upperDensity)*(∑ i, p i h))*lowerDensity M :=
      mul_le_mul_of_nonneg_right hsumsmall (lower_density_pos M).le
    _ = (2*h*upperDensity)*(lowerDensity M*(∑ i, p i h)) := by ring
    _ ≤ (2*h*upperDensity)*1 := mul_le_mul_of_nonneg_left hsumlarge
      (mul_nonneg (mul_nonneg (by norm_num) hh0) upper_density_pos.le)
    _ = _ := mul_one _


theorem coordinate_le_maximum (hn : 0 < m) (x : Fin m → ℝ) (i : Fin m) :
    x i ≤ maximum hn x := le_sup' x (mem_univ i)

theorem maximum_le (hn : 0 < m) (x : Fin m → ℝ) (b : ℝ) (h : ∀ i, x i ≤ b) :
    maximum hn x ≤ b := sup'_le _ _ (fun i _ ↦ h i)

theorem normalized_band_inclusion (hn : 0 < m) (x σ : Fin m → ℝ)
    (a : ℝ) (ha : 0 < a) (hσ : ∀ i, a ≤ σ i) (t ε : ℝ) (hε : 0 ≤ ε)
    (hband : |maximum hn x-t| ≤ ε) :
    maximum hn (fun i ↦ x i/σ i+(-t/σ i)) ∈ Set.Icc (-(ε/a)) (ε/a) := by
  have hσpos i : 0 < σ i := ha.trans_le (hσ i)
  have hb := abs_le.mp hband
  constructor
  · obtain ⟨i,hi⟩ := winner_exists hn x
    have hm := maximum_of_winner hn x i hi
    have hlo : -(ε/a) ≤ x i/σ i+(-t/σ i) := by
      have hdiv := div_le_div_of_nonneg_left hε ha (hσ i)
      have hh : -ε ≤ x i-t := by rw [hm] at hb; linarith [hb.1]
      have hhdiv := div_le_div_of_nonneg_right hh (hσpos i).le
      have heq : (x i-t)/σ i=x i/σ i+(-t/σ i) := by ring
      rw [heq,neg_div] at hhdiv
      linarith
    exact hlo.trans (coordinate_le_maximum hn (fun j ↦ x j/σ j+(-t/σ j)) i)
  · apply maximum_le
    intro i
    have hh : x i-t ≤ ε := by linarith [coordinate_le_maximum hn x i,hb.2]
    have hhdiv := div_le_div_of_nonneg_right hh (hσpos i).le
    have hdiv := div_le_div_of_nonneg_left hε ha (hσ i)
    have heq : (x i-t)/σ i=x i/σ i+(-t/σ i) := by ring
    rw [heq] at hhdiv
    exact hhdiv.trans hdiv

set_option maxHeartbeats 1000000 in
/-- Compact-threshold anti-concentration for arbitrary centered Gaussian
maxima whose marginal standard deviations are bounded below. The constant
is independent of dimension and covariance. Small-variance coordinates and
unbounded thresholds still need process-level localisation. -/
theorem positive_variance_band_bound (P : Measure Ω) [IsProbabilityMeasure P] (hn : 0 < m)
    (X : Ω → Fin m → ℝ) (hX : Measurable X) (hG : HasGaussianLaw X P)
    (hm : ∀ j, (∫ ω, X ω j ∂P)=0) (σ : Fin m → ℝ)
    (hv : ∀ j, Var[fun ω ↦ X ω j;P]=(σ j)^2)
    (a : ℝ) (ha : 0 < a) (hσ : ∀ i, a ≤ σ i)
    (T t ε : ℝ) (ht : |t| ≤ T) (hε : 0 ≤ ε) (hεa : ε ≤ a) :
    P.real {ω | |maximum hn (X ω)-t| ≤ ε} ≤
      2*(ε/a)*upperDensity/lowerDensity (T/a) := by
  let Y := fun ω i ↦ X ω i/σ i
  let μ := fun i ↦ -t/σ i
  have hσpos i : 0 < σ i := ha.trans_le (hσ i)
  have hYm : Measurable Y := Measurable.of_eval (fun i ↦ ((measurable_pi_apply i).comp hX).div_const _)
  let L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi (fun i ↦ (σ i)⁻¹ • ContinuousLinearMap.proj i)
  have hYG : HasGaussianLaw Y P := by
    convert hG.map L using 1
    funext ω i
    change X ω i/σ i=(σ i)⁻¹*X ω i
    ring
  have hmean i : (∫ ω, Y ω i ∂P)=0 := by
    dsimp [Y]
    rw [integral_div,hm,zero_div]
  have hvar i : Var[fun ω ↦ Y ω i;P]=1 := by
    change Var[fun ω ↦ X ω i/σ i;P]=1
    simp_rw [div_eq_inv_mul]
    rw [variance_const_mul,hv]
    field_simp [(hσpos i).ne']
  have hμ i : |μ i| ≤ T/a := by
    dsimp [μ]
    rw [abs_div,abs_neg,abs_of_pos (hσpos i)]
    exact (div_le_div_of_nonneg_right ht (hσpos i).le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg t).trans ht) ha (hσ i))
  have hb := bounded_means_band_bound P hn Y hYm hYG hmean hvar μ (T/a) hμ (ε/a)
    (div_nonneg hε ha.le) ((div_le_one ha).mpr hεa)
  apply (measureReal_mono ?_).trans hb
  intro ω hω
  exact normalized_band_inclusion hn (X ω) σ a ha hσ t ε hε hω

end GaussianMaxSections
end ResidualProcesses
