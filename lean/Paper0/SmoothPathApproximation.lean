import Paper0.UnitSmoothMoments
import Paper0.MixedOrderings

/-! Approximation in supremum norm by a finite grid on the threshold
interval. The expected interpolation error uses only second moments of the
linear contrasts, also for corrected unit multipliers. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset
open scoped ENNReal
namespace P0.SmoothPathApproximation
open ResidualProcesses BoundedProcesses QuinticSmoothing ScoreEnvelope SmoothFamily
variable {N : ℕ} {A T F : Type*} [MeasurableSpace A] [Fintype F]
noncomputable def derivativeWeight (v : Fin N → ℝ) (l t : ℝ) (i : Fin N) := baseFirst (v i+l*t)*l
noncomputable def bound (v : Fin N → ℝ) (l : ℝ) (r : Fin N → ℝ) :=
  envelope r (derivativeWeight v l) (360* |l| * |l|)

theorem slope (v r : Fin N → ℝ) (l : ℝ) (s t : Time) :
    |SmoothOracleModulus.path r v l s.val-SmoothOracleModulus.path r v l t.val| ≤ bound v l r* |s.val-t.val| := by
  let w := derivativeWeight v l
  have spec := SmoothReplacement.derivative_curve (fun t i ↦ v i+l*t) baseFirst (fun _ ↦ l)
    (by norm_num : (0:ℝ)≤360) (abs_nonneg l) MeanFunction.abs_baseFirst_le QuinticBump.abs_baseFirst_sub_le
    (show ∀ s t (i : Fin N), |(v i+l*s)-(v i+l*t)|≤|l| * |s-t| from fun s t i ↦ by rw [← abs_mul,show (v i+l*s)-(v i+l*t)=l*(s-t) by ring])
    (fun _ ↦ le_rfl)
  have deriv (t : ℝ) : HasDerivAt (SmoothOracleModulus.path r v l) (score r (w t)) t := by
    change HasDerivAt (fun s ↦ ∑ i,base (v i+l*s)*r i) (∑ i,(baseFirst (v i+l*t)*l)*r i) t
    apply HasDerivAt.fun_sum; intro i _
    have dt : HasDerivAt (fun z : ℝ ↦ v i+l*z) l t := by simpa using ((hasDerivAt_id t).const_mul l).const_add (v i)
    exact ((base_hasDerivAt _).comp t dt).mul_const (r i)
  apply (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (deriv x).hasDerivWithinAt) _ t.property s.property
  exact fun x hx ↦ score_le_envelope r w (by positivity) hx spec.2

theorem expectation (P : Measure A) [IsProbabilityMeasure P] (r : A → Fin N → ℝ)
    (hr : ∀ i, Integrable (fun x ↦ r x i) P)
    (mom : ∀ v : Fin N → ℝ, ∀ b≥0, (∀ i, |v i|≤b) → (∫ x, |score (r x) v| ∂P)≤b)
    (v : Fin N → ℝ) (l : ℝ) :
    Integrable (fun x ↦ bound v l (r x)) P ∧ (∫ x, bound v l (r x) ∂P)≤30* |l|+2*(360* |l| * |l|) := by
  have spec := SmoothReplacement.derivative_curve (fun t i ↦ v i+l*t) baseFirst (fun _ ↦ l)
    (by norm_num : (0:ℝ)≤360) (abs_nonneg l) MeanFunction.abs_baseFirst_le QuinticBump.abs_baseFirst_sub_le
    (show ∀ s t (i : Fin N), |(v i+l*s)-(v i+l*t)|≤|l| * |s-t| from fun s t i ↦ by rw [← abs_mul,show (v i+l*s)-(v i+l*t)=l*(s-t) by ring])
    (fun _ ↦ le_rfl)
  apply envelope_mean r hr mom _ (by positivity) (by positivity) spec.1 spec.2
  intro i
  have h := mom (Pi.single i 1) 1 zero_le_one (fun j ↦ by by_cases hj : i=j <;> simp [Pi.single_apply,hj])
  simpa [score,Pi.single_apply] using h

theorem grid_distance (X : BoundedPath T) (grid : F → T) (idx : T → F) {δ : ℝ} (hd : 0≤δ)
    (near : ∀ t, |X t-X (grid (idx t))|≤δ) :
    dist X (embedFinite idx (fun i ↦ X (grid i)))≤δ := (path_dist_le_iff _ _ hd).mpr near

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]

theorem coupling (P : Measure A) [IsProbabilityMeasure P] (X Y : A → E)
    (mx : Measurable X) (my : Measurable Y) (e : A → ℝ) (he : Integrable e P) (near : ∀ a, dist (X a) (Y a)≤e a) :
    RadialGeneral.blDistance (P.map X) (P.map Y) ≤ ∫ a,e a ∂P := by
  haveI := RadialGeneral.blClass_nonempty (E:=E)
  apply ciSup_le; intro f
  rw [integral_map mx.aemeasurable f.2.1.continuous.measurable.aestronglyMeasurable,
    integral_map my.aemeasurable f.2.1.continuous.measurable.aestronglyMeasurable]
  have iX : Integrable (fun a ↦ f.val (X a)) P := Integrable.of_bound (f.2.1.continuous.measurable.comp mx).aestronglyMeasurable 1 (ae_of_all _ (fun a ↦ f.2.2 _))
  have iY : Integrable (fun a ↦ f.val (Y a)) P := Integrable.of_bound (f.2.1.continuous.measurable.comp my).aestronglyMeasurable 1 (ae_of_all _ (fun a ↦ f.2.2 _))
  rw [← integral_sub iX iY]
  apply abs_integral_le_integral_abs.trans (integral_mono (iX.sub iY).abs he _)
  intro a; exact (show |f.val (X a)-f.val (Y a)|≤dist (X a) (Y a) by simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using f.2.1.dist_le_mul (X a) (Y a)).trans (near a)
end P0.SmoothPathApproximation
