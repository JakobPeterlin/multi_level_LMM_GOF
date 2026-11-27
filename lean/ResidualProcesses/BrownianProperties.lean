import ResidualProcesses.BrownianConstruction
import ResidualProcesses.Paired
import ResidualProcesses.ContinuousPaths

/-! Moments and continuous transformations of the constructed Brownian
law, including the Brownian bridge used in the paper's limit formulas. -/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal BigOperators

namespace ResidualProcesses
namespace BrownianProperties

abbrev Time := Set.Icc (0:ℝ) 1

def HasBrownianLaws {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → Time → ℝ) (P : Measure Ω) : Prop :=
  ∀ (d : ℕ) (t : Fin d → Time) (a : Fin d → ℝ),
    HasLaw (fun x ↦ ∑ i, a i*Y x (t i))
      (gaussianReal 0 (Real.toNNReal (∑ i, ∑ j, a i*a j*min (t i).val (t j).val))) P

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y : Ω → Time → ℝ}

/-- The one-time law follows from the finite-projection specification. -/
theorem eval_law (h : HasBrownianLaws Y P) (t : Time) :
    HasLaw (fun x ↦ Y x t) (gaussianReal 0 (Real.toNNReal t.val)) P := by
  simpa using h 1 (fun _ ↦ t) (fun _ ↦ 1)

theorem eval_mean (h : HasBrownianLaws Y P) (t : Time) :
    (∫ x, Y x t ∂P) = 0 := by
  rw [(eval_law h t).integral_eq,integral_id_gaussianReal]

theorem eval_variance (h : HasBrownianLaws Y P) (t : Time) :
    Var[fun x ↦ Y x t; P] = t.val := by
  rw [(eval_law h t).variance_eq,variance_id_gaussianReal,Real.coe_toNNReal _ t.property.1]

theorem eval_zero_ae (h : HasBrownianLaws Y P) :
    (fun x ↦ Y x ⟨0,by constructor <;> norm_num⟩) =ᵐ[P] (fun _ ↦ 0) := by
  have hz := eval_law h ⟨0,by constructor <;> norm_num⟩
  simp only [Real.toNNReal_zero,gaussianReal_zero_var] at hz
  exact hz.ae_eq_of_dirac

/-- The covariance is identified from the two-dimensional Gaussian law,
using its sum variance and the two marginal variances. -/
theorem eval_covariance [IsProbabilityMeasure P] (h : HasBrownianLaws Y P) (s t : Time) :
    cov[fun x ↦ Y x s,fun x ↦ Y x t; P] = min s.val t.val := by
  have hs := (eval_law h s).hasGaussianLaw.memLp_two
  have ht := (eval_law h t).hasGaussianLaw.memLp_two
  have hsum : HasLaw (fun x ↦ Y x s+Y x t)
      (gaussianReal 0 (Real.toNNReal (s.val+t.val+2*min s.val t.val))) P := by
    convert h 2 ![s,t] ![1,1] using 1
    · simp [Fin.sum_univ_two]
    · simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,one_mul,
        min_self,min_comm]
      congr 2
      ring
  have hv := hsum.variance_eq
  rw [variance_fun_add hs ht,eval_variance h s,eval_variance h t,
    variance_id_gaussianReal,Real.coe_toNNReal _ (by
      have := s.property.1
      have := t.property.1
      positivity)] at hv
  linarith

def endpoint : Time := ⟨1,by constructor <;> norm_num⟩

/-- Subtract time times the terminal value. -/
def bridge (f : C(Time,ℝ)) : C(Time,ℝ) :=
  f - f endpoint • ⟨Subtype.val,continuous_subtype_val⟩

theorem bridge_apply (f : C(Time,ℝ)) (t : Time) :
    bridge f t = f t-t.val*f endpoint := by simp [bridge,mul_comm]

theorem bridge_continuous : Continuous bridge := by
  have he : Continuous (fun f : C(Time,ℝ) ↦ f endpoint) := continuous_eval_const endpoint
  exact continuous_id.sub (he.smul (continuous_const (y :=
    (⟨Subtype.val,continuous_subtype_val⟩ : C(Time,ℝ)))))

/-- The centered paths have the exact Brownian-bridge covariance. -/
theorem bridge_covariance [IsProbabilityMeasure P] (h : HasBrownianLaws Y P) (s t : Time) :
    cov[fun x ↦ Y x s-s.val*Y x endpoint,
      fun x ↦ Y x t-t.val*Y x endpoint; P] = min s.val t.val-s.val*t.val := by
  have hlp (u : Time) := (eval_law h u).hasGaussianLaw.memLp_two
  rw [covariance_fun_sub_fun_sub (hlp s) ((hlp endpoint).const_mul s.val)
    (hlp t) ((hlp endpoint).const_mul t.val)]
  simp only [covariance_const_mul_left,covariance_const_mul_right,eval_covariance h,
    endpoint,min_eq_left s.property.2,min_eq_right t.property.2,min_self]
  ring

/-- Centering at the endpoint preserves joint Gaussianity, checked for
every finite scalar projection by adding one endpoint coordinate. -/
theorem bridge_projection_gaussian (h : HasBrownianLaws Y P)
    (d : ℕ) (t : Fin d → Time) (a : Fin d → ℝ) :
    HasGaussianLaw (fun x ↦ ∑ i, a i*(Y x (t i)-(t i).val*Y x endpoint)) P := by
  have hg := (h (d+1) (Fin.cons endpoint t)
    (Fin.cons (-(∑ i, a i*(t i).val)) a)).hasGaussianLaw
  convert hg using 1
  funext x
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,neg_mul,
    sum_mul,mul_sub,sum_sub_distrib,mul_assoc]
  ring

/-- The bridge is centered; integrability comes from the already
identified Gaussian marginal laws. -/
theorem bridge_mean [IsProbabilityMeasure P] (h : HasBrownianLaws Y P) (t : Time) :
    (∫ x, Y x t-t.val*Y x endpoint ∂P) = 0 := by
  rw [integral_sub (eval_law h t).hasGaussianLaw.integrable
      ((eval_law h endpoint).hasGaussianLaw.integrable.const_mul t.val),
    integral_const_mul,eval_mean h t,eval_mean h endpoint]
  ring

/-- The four Brownian covariance terms equal the interval-intersection
length, including disjoint intervals and coincident endpoints. -/
theorem interval_min_identity (l r l' r' : ℝ) (h : l ≤ r) (h' : l' ≤ r') :
    min l l'-min l r'-min r l'+min r r' = max (min r r'-max l l') 0 := by
  simp only [min_def,max_def]
  split_ifs <;> linarith

/-- The oracle increment covariance, now for an actually constructed
Gaussian law rather than a formal covariance identity. -/
theorem increment_covariance [IsProbabilityMeasure P] (h : HasBrownianLaws Y P)
    (l r l' r' : Time) (hr : l.val ≤ r.val) (hr' : l'.val ≤ r'.val) :
    cov[fun x ↦ (Y x l-Y x r)/2,fun x ↦ (Y x l'-Y x r')/2; P] =
      max (min r.val r'.val-max l.val l'.val) 0/4 := by
  have hlp (u : Time) := (eval_law h u).hasGaussianLaw.memLp_two
  simp only [div_eq_mul_inv,covariance_mul_const_left,covariance_mul_const_right]
  rw [covariance_fun_sub_fun_sub (hlp l) (hlp r) (hlp l') (hlp r')]
  simp only [eval_covariance h]
  rw [interval_min_identity _ _ _ _ hr hr']
  ring

/-- The corrected interval process has the covariance asserted for the
paired ML/REML example. Its centering subtracts the product of the two
signed interval means. -/
theorem bridge_increment_covariance [IsProbabilityMeasure P] (h : HasBrownianLaws Y P)
    (l r l' r' : Time) (hr : l.val ≤ r.val) (hr' : l'.val ≤ r'.val) :
    cov[fun x ↦ ((Y x l-l.val*Y x endpoint)-(Y x r-r.val*Y x endpoint))/2,
      fun x ↦ ((Y x l'-l'.val*Y x endpoint)-(Y x r'-r'.val*Y x endpoint))/2; P] =
      (max (min r.val r'.val-max l.val l'.val) 0-
        (l.val-r.val)*(l'.val-r'.val))/4 := by
  have hlp (u : Time) : MemLp (fun x ↦ Y x u-u.val*Y x endpoint) 2 P :=
    ((eval_law h u).hasGaussianLaw.memLp_two).sub
      (((eval_law h endpoint).hasGaussianLaw.memLp_two).const_mul u.val)
  simp only [div_eq_mul_inv,covariance_mul_const_left,covariance_mul_const_right]
  rw [covariance_fun_sub_fun_sub (hlp l) (hlp r) (hlp l') (hlp r')]
  simp only [bridge_covariance h]
  have hi := interval_min_identity l.val r.val l'.val r'.val hr hr'
  rw [← hi]
  ring

/-- Specializing to cdf time verifies the paper's oracle covariance
formula for arbitrary monotone cdfs, including empty intersections. -/
theorem cdf_increment_covariance [IsProbabilityMeasure P] (h : HasBrownianLaws Y P)
    (G : ℝ → Time) (hG : Monotone (fun t ↦ (G t).val))
    (β : ℝ) (hβ : 0 ≤ β) (s t : ℝ) :
    cov[fun x ↦ (Y x (G (s-β))-Y x (G (s+β)))/2,
      fun x ↦ (Y x (G (t-β))-Y x (G (t+β)))/2; P] =
      Paired.oracleKernel (fun u ↦ (G u).val) β s t := by
  rw [increment_covariance h _ _ _ _ (hG (by linarith)) (hG (by linarith))]
  simp only [Paired.oracleKernel,Paired.intervalMass,hG.map_min,hG.map_max]

/-- The cdf-time bridge covariance equals the paper's corrected kernel. -/
theorem cdf_bridge_increment_covariance [IsProbabilityMeasure P] (h : HasBrownianLaws Y P)
    (G : ℝ → Time) (hG : Monotone (fun t ↦ (G t).val))
    (β : ℝ) (hβ : 0 ≤ β) (s t : ℝ) :
    cov[fun x ↦ ((Y x (G (s-β))-(G (s-β)).val*Y x endpoint)-
        (Y x (G (s+β))-(G (s+β)).val*Y x endpoint))/2,
      fun x ↦ ((Y x (G (t-β))-(G (t-β)).val*Y x endpoint)-
        (Y x (G (t+β))-(G (t+β)).val*Y x endpoint))/2; P] =
      Paired.oracleKernel (fun u ↦ (G u).val) β s t-
        ((G (s-β)).val-(G (s+β)).val)*((G (t-β)).val-(G (t+β)).val)/4 := by
  rw [bridge_increment_covariance h _ _ _ _ (hG (by linarith)) (hG (by linarith))]
  simp only [Paired.oracleKernel,Paired.intervalMass,hG.map_min,hG.map_max]
  ring

/-- Time changes and increments are continuous maps into the actual
supremum-norm space, even for an arbitrary threshold index set. -/
noncomputable def pairedPath {I : Type*} (l r : I → Time) (f : C(Time,ℝ)) :
    BoundedProcesses.BoundedPath I :=
  (1/2:ℝ) • (ContinuousPaths.indexedPath l f-ContinuousPaths.indexedPath r f)

theorem paired_path_apply {I : Type*} (l r : I → Time) (f : C(Time,ℝ)) (t : I) :
    pairedPath l r f t = (f (l t)-f (r t))/2 := by
  change (1/2:ℝ)*(f (l t)-f (r t)) = _
  ring

theorem paired_path_continuous {I : Type*} (l r : I → Time) :
    Continuous (pairedPath l r) :=
  ((ContinuousPaths.indexed_path_continuous l).sub
    (ContinuousPaths.indexed_path_continuous r)).const_smul (1/2:ℝ)

/-- The paired candidate is tight in the full bounded-function space,
not merely in its finite-dimensional coordinate projections. -/
theorem paired_path_law_tight {I : Type*}
    [MeasurableSpace (BoundedProcesses.BoundedPath I)]
    [BorelSpace (BoundedProcesses.BoundedPath I)]
    [IsFiniteMeasure P] (l r : I → Time) (Z : Ω → C(Time,ℝ)) (hZ : Measurable Z) :
    IsTightMeasureSet {P.map (fun x ↦ pairedPath l r (Z x))} := by
  have ht := (ContinuousVersion.continuous_law_tight (P := P) Z).map
    (paired_path_continuous l r)
  simpa only [Set.image_singleton,Measure.map_map (paired_path_continuous l r).measurable hZ,
    Function.comp_def] using ht

/-- All finite projections of paired bridge increments are Gaussian. -/
theorem paired_bridge_projection_gaussian (h : HasBrownianLaws Y P)
    (d : ℕ) (l r : Fin d → Time) (a : Fin d → ℝ) :
    HasGaussianLaw (fun x ↦ ∑ i, a i*
      ((Y x (l i)-(l i).val*Y x endpoint)-(Y x (r i)-(r i).val*Y x endpoint))/2) P := by
  have hg := bridge_projection_gaussian h (d+d) (Fin.append l r)
    (Fin.append (fun i ↦ a i/2) (fun i ↦ -(a i/2)))
  convert hg using 1
  funext x
  simp only [Fin.sum_univ_add,Fin.append_left,Fin.append_right,neg_mul,sum_neg_distrib]
  rw [← sub_eq_add_neg,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  ring

theorem paired_bridge_mean [IsProbabilityMeasure P] (h : HasBrownianLaws Y P) (l r : Time) :
    (∫ x, ((Y x l-l.val*Y x endpoint)-(Y x r-r.val*Y x endpoint))/2 ∂P) = 0 := by
  have hi (u : Time) : Integrable (fun x ↦ Y x u-u.val*Y x endpoint) P :=
    (eval_law h u).hasGaussianLaw.integrable.sub
      ((eval_law h endpoint).hasGaussianLaw.integrable.const_mul u.val)
  rw [integral_div,integral_sub (hi l) (hi r),bridge_mean h l,bridge_mean h r]
  norm_num

/-- The paired example's limiting bridge-increment process actually
exists as a measurable tight random element of the paper's full
supremum-norm space, with the stated mean and covariance. -/
theorem exists_paired_bridge_candidate
    [MeasurableSpace (BoundedProcesses.BoundedPath ℝ)]
    [BorelSpace (BoundedProcesses.BoundedPath ℝ)]
    (G : ℝ → Time) (hG : Monotone (fun t ↦ (G t).val)) (β : ℝ) (hβ : 0 ≤ β) :
    ∃ (P : Measure (ℕ → ℝ)) (Z : (ℕ → ℝ) → BoundedProcesses.BoundedPath ℝ),
      IsProbabilityMeasure P ∧ Measurable Z ∧ IsTightMeasureSet {P.map Z} ∧
      (∀ t, (∫ x, Z x t ∂P) = 0) ∧
      (∀ s t, cov[fun x ↦ Z x s,fun x ↦ Z x t; P] =
        Paired.oracleKernel (fun u ↦ (G u).val) β s t-
          ((G (s-β)).val-(G (s+β)).val)*((G (t-β)).val-(G (t+β)).val)/4) ∧
      (∀ (d : ℕ) (t : Fin d → ℝ) (a : Fin d → ℝ),
        HasGaussianLaw (fun x ↦ ∑ i, a i*Z x (t i)) P) := by
  obtain ⟨P,Y,hP,hY,hlaw⟩ := BrownianConstruction.exists_continuous_brownian
  let := hP
  let l : ℝ → Time := fun t ↦ G (t-β)
  let r : ℝ → Time := fun t ↦ G (t+β)
  have hm := bridge_continuous.measurable.comp hY
  refine ⟨P,fun x ↦ pairedPath l r (bridge (Y x)),hP,
    (paired_path_continuous l r).measurable.comp hm,
    paired_path_law_tight l r _ hm,?_,?_,?_⟩
  · intro t
    simp only [paired_path_apply,bridge_apply]
    exact paired_bridge_mean hlaw _ _
  · intro s t
    simp only [paired_path_apply,bridge_apply]
    exact cdf_bridge_increment_covariance hlaw G hG β hβ s t
  · intro d t a
    simp only [paired_path_apply,bridge_apply]
    convert paired_bridge_projection_gaussian hlaw d (fun i ↦ l (t i)) (fun i ↦ r (t i)) a using 1
    funext x
    apply sum_congr rfl
    intro i hi
    ring

/-- Existence of a measurable continuous centered Gaussian bridge,
with its covariance proved from the constructed Brownian law. -/
theorem exists_continuous_bridge :
    ∃ (P : Measure (ℕ → ℝ)) (Z : (ℕ → ℝ) → C(Time,ℝ)),
      IsProbabilityMeasure P ∧ Measurable Z ∧ IsTightMeasureSet {P.map Z} ∧
      (∀ t, (∫ x, Z x t ∂P) = 0) ∧
      (∀ s t, cov[fun x ↦ Z x s,fun x ↦ Z x t; P] = min s.val t.val-s.val*t.val) ∧
      (∀ (d : ℕ) (t : Fin d → Time) (a : Fin d → ℝ),
        HasGaussianLaw (fun x ↦ ∑ i, a i*Z x (t i)) P) := by
  obtain ⟨P,Y,hP,hY,hlaw⟩ := BrownianConstruction.exists_continuous_brownian
  let := hP
  refine ⟨P,fun x ↦ bridge (Y x),hP,bridge_continuous.measurable.comp hY,
    ContinuousVersion.continuous_law_tight _,?_,?_,?_⟩
  · intro t
    simp only [bridge_apply]
    exact bridge_mean hlaw t
  · intro s t
    simp only [bridge_apply]
    exact bridge_covariance hlaw s t
  · intro d t a
    simp only [bridge_apply]
    exact bridge_projection_gaussian hlaw d t a

end BrownianProperties
end ResidualProcesses
