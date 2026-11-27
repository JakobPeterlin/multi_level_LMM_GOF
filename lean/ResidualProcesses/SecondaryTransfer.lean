import ResidualProcesses.PrimaryCorrection
import ResidualProcesses.StochasticBounds
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! The deterministic part of the general secondary-process argument.
For fixed data, a unit bounded-Lipschitz discrepancy is split into a
discretization error of the secondary process, a finite-dimensional
bounded-Lipschitz discrepancy, and a discretization error of the limit.
These are the three brackets in the proof of the secondary theorem. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace ResidualProcesses
namespace SecondaryTransfer

open BoundedProcesses PrimaryCorrection

theorem min_two_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min 2 (a+b) ≤ min 2 a+min 2 b := by
  rcases le_total a 2 with h1|h1 <;> rcases le_total b 2 with h2|h2
  · rw [min_eq_right h1,min_eq_right h2]
    exact min_le_right _ _
  · rw [min_eq_left h2]
    exact (min_le_left _ _).trans (by linarith [le_min (by norm_num : (0:ℝ) ≤ 2) ha])
  · rw [min_eq_left h1]
    exact (min_le_left _ _).trans (by linarith [le_min (by norm_num : (0:ℝ) ≤ 2) hb])
  · rw [min_eq_left h1,min_eq_left h2]
    exact (min_le_left _ _).trans (by norm_num)

theorem min_two_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ min 2 a := le_min (by norm_num) ha

theorem min_two_le_two (a : ℝ) : min 2 a ≤ 2 := min_le_left _ _

/-- A unit bounded-Lipschitz test changes by at most `min 2 d`. -/
theorem bl_sub_le {X : Type*} [PseudoMetricSpace X] (h : BoundedContinuousFunction X ℝ)
    (hh : LipschitzWith 1 h) (hb : ∀ y, |h y| ≤ 1) (x y : X) :
    |h x-h y| ≤ min 2 (dist x y) := by
  apply le_min
  · exact (abs_sub _ _).trans (by linarith [hb x,hb y])
  · simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hh.dist_le_mul x y

/-- The elementary tail bound for a truncated nonnegative variable. -/
theorem integral_min_two_le {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] (X : Ξ → ℝ) (hX : Measurable X) (a M : ℝ)
    (ha : 0 ≤ a) (hM : 0 ≤ M) (hX0 : ∀ ξ, 0 ≤ X ξ) :
    ∫ ξ, min 2 (a*X ξ) ∂ν ≤ a*M+2*ν.real {ξ | M < X ξ} := by
  have hset : MeasurableSet {ξ | M < X ξ} := measurableSet_lt measurable_const hX
  have hle : ∀ ξ, min 2 (a*X ξ) ≤ a*M+2*({ξ | M < X ξ}.indicator (fun _ ↦ (1:ℝ)) ξ) := by
    intro ξ
    by_cases hξ : M < X ξ
    · have hi : {ξ | M < X ξ}.indicator (fun _ ↦ (1:ℝ)) ξ = 1 := by
        simp [Set.indicator,hξ]
      rw [hi]
      exact (min_le_left _ _).trans (by nlinarith)
    · have hi : {ξ | M < X ξ}.indicator (fun _ ↦ (1:ℝ)) ξ = 0 := by
        simp [Set.indicator,hξ]
      rw [hi]
      exact (min_le_right _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left (not_lt.mp hξ) ha])
  have hint1 : Integrable (fun ξ ↦ min 2 (a*X ξ)) ν := by
    apply Integrable.of_bound ((measurable_const.min (hX.const_mul a)).aestronglyMeasurable) 2
    exact Eventually.of_forall (fun ξ ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (min_two_nonneg (mul_nonneg ha (hX0 ξ)))]
      exact min_two_le_two _)
  have hint2 : Integrable (fun ξ ↦ a*M+2*({ξ | M < X ξ}.indicator (fun _ ↦ (1:ℝ)) ξ)) ν :=
    (integrable_const _).add ((integrable_const (1:ℝ)).indicator hset |>.const_mul 2)
  calc
    _ ≤ ∫ ξ, a*M+2*({ξ | M < X ξ}.indicator (fun _ ↦ (1:ℝ)) ξ) ∂ν :=
      integral_mono hint1 hint2 hle
    _ = a*M+2*ν.real {ξ | M < X ξ} := by
      rw [integral_add (integrable_const _) ((integrable_const (1:ℝ)).indicator hset |>.const_mul 2),
        integral_const,integral_const_mul,integral_indicator hset]
      simp

theorem precompose_correction {I p : Type*} [Fintype p] (π : I → I)
    (A : p → BoundedPath I) (τ : p → ℝ) :
    precompose π (correction A τ) = correction (fun j ↦ precompose π (A j)) τ := by
  ext t
  simp only [correction_apply]
  change correction A τ (π t) = _
  rw [correction_apply]
  rfl

theorem precompose_sub {I : Type*} (π : I → I) (x y : BoundedPath I) :
    precompose π (x-y) = precompose π x-precompose π y := by
  ext t
  rfl

/-- The discretized comparison map of the proof. It is Lipschitz with
constant `1 + card(p) ‖A‖` for the maximum norms. -/
noncomputable def discretized {I p : Type*} [Fintype p] (S : Finset I) (π : I → S)
    (A : p → BoundedPath I) (z : (S → ℝ) × (p → ℝ)) : BoundedPath I :=
  embedFinite π z.1-precompose (fun t ↦ (π t).val) (correction A z.2)

theorem discretized_dist_le {I p : Type*} [Fintype p] (S : Finset I) (π : I → S)
    (A : p → BoundedPath I) (z z' : (S → ℝ) × (p → ℝ)) :
    dist (discretized S π A z) (discretized S π A z') ≤
      (1+(Fintype.card p : ℝ)*‖A‖)*dist z z' := by
  have e1 : embedFinite π (z.1-z'.1) = embedFinite π z.1-embedFinite π z'.1 :=
    (embedFiniteCLM π).map_sub z.1 z'.1
  have hid : discretized S π A z-discretized S π A z' =
      embedFinite π (z.1-z'.1)-precompose (fun t ↦ (π t).val) (correction A (z.2-z'.2)) := by
    rw [e1,correction_sub_right,precompose_sub]
    simp only [discretized]
    abel
  rw [dist_eq_norm,hid]
  have h1 : ‖embedFinite π (z.1-z'.1)‖ ≤ dist z z' :=
    (embed_finite_norm_le π _).trans (by
      rw [← dist_eq_norm,Prod.dist_eq]; exact le_max_left _ _)
  have h2 : ‖precompose (fun t ↦ (π t).val) (correction A (z.2-z'.2))‖ ≤
      (Fintype.card p : ℝ)*‖A‖*dist z z' := by
    apply (precompose_norm_le _ _).trans ((correction_norm_le _ _).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← dist_eq_norm,Prod.dist_eq]
    exact le_max_right _ _
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ dist z z'+(Fintype.card p : ℝ)*‖A‖*dist z z' := add_le_add h1 h2
    _ = _ := by ring

theorem discretized_continuous {I p : Type*} [Fintype p] (S : Finset I) (π : I → S)
    (A : p → BoundedPath I) : Continuous (discretized S π A) := by
  apply LipschitzWith.continuous (K := ⟨1+(Fintype.card p : ℝ)*‖A‖,by positivity⟩)
  apply LipschitzWith.of_dist_le_mul
  intro z z'
  exact discretized_dist_le S π A z z'

/-- The finite-dimensional test obtained by composing a unit BL test with
the discretized map and dividing by its Lipschitz constant. -/
noncomputable def finiteTest {I p : Type*} [Fintype p] (S : Finset I) (π : I → S)
    (A : p → BoundedPath I) (h : BoundedContinuousFunction (BoundedPath I) ℝ) :
    BoundedContinuousFunction ((S → ℝ) × (p → ℝ)) ℝ :=
  (1+(Fintype.card p : ℝ)*‖A‖)⁻¹ •
    h.compContinuous ⟨discretized S π A,discretized_continuous S π A⟩

theorem finiteTest_apply {I p : Type*} [Fintype p] (S : Finset I) (π : I → S)
    (A : p → BoundedPath I) (h : BoundedContinuousFunction (BoundedPath I) ℝ)
    (z : (S → ℝ) × (p → ℝ)) :
    finiteTest S π A h z = (1+(Fintype.card p : ℝ)*‖A‖)⁻¹*h (discretized S π A z) := rfl

theorem finiteTest_bl {I p : Type*} [Fintype p] (S : Finset I) (π : I → S)
    (A : p → BoundedPath I) (h : BoundedContinuousFunction (BoundedPath I) ℝ)
    (hh : LipschitzWith 1 h) (hb : ∀ y, |h y| ≤ 1) :
    LipschitzWith 1 (finiteTest S π A h) ∧ ∀ z, |finiteTest S π A h z| ≤ 1 := by
  have hL : 0 < 1+(Fintype.card p : ℝ)*‖A‖ := by positivity
  have hLinv : (1+(Fintype.card p : ℝ)*‖A‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
    have : 0 ≤ (Fintype.card p : ℝ)*‖A‖ := by positivity
    linarith)
  constructor
  · apply LipschitzWith.of_dist_le_mul
    intro z z'
    rw [finiteTest_apply,finiteTest_apply,Real.dist_eq,← mul_sub,abs_mul,
      abs_of_pos (inv_pos.mpr hL),NNReal.coe_one,one_mul]
    have hd := (bl_sub_le h hh hb (discretized S π A z) (discretized S π A z')).trans
      (min_le_right _ _)
    calc
      _ ≤ (1+(Fintype.card p : ℝ)*‖A‖)⁻¹*((1+(Fintype.card p : ℝ)*‖A‖)*dist z z') :=
        mul_le_mul_of_nonneg_left (hd.trans (discretized_dist_le S π A z z'))
          (inv_nonneg.mpr hL.le)
      _ = dist z z' := by field_simp
  · intro z
    rw [finiteTest_apply,abs_mul,abs_of_pos (inv_pos.mpr hL)]
    calc
      _ ≤ (1+(Fintype.card p : ℝ)*‖A‖)⁻¹*1 :=
        mul_le_mul_of_nonneg_left (hb _) (inv_nonneg.mpr hL.le)
      _ ≤ 1 := by rw [mul_one]; exact hLinv

theorem eval_measurable {X I : Type*} [MeasurableSpace X]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    (W : X → BoundedPath I) (hW : Measurable W) (t : I) : Measurable (fun x ↦ W x t) :=
  (lp.evalCLM ℝ (fun _ : I ↦ ℝ) ∞ t).continuous.measurable.comp hW

theorem restrict_measurable {X I : Type*} [MeasurableSpace X]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)] (S : Finset I)
    (W : X → BoundedPath I) (hW : Measurable W) :
    Measurable (fun x (s : S) ↦ W x s.val) :=
  measurable_pi_iff.mpr (fun s ↦ eval_measurable W hW s.val)

theorem corrected_measurable {X I p : Type*} [MeasurableSpace X] [Fintype p]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    (W : X → BoundedPath I) (T : X → p → ℝ) (A : p → BoundedPath I)
    (hW : Measurable W) (hT : Measurable T) :
    Measurable (fun x ↦ W x-correction A (T x)) := by
  have hc : Continuous (fun z : BoundedPath I × (p → ℝ) ↦ z.1-correction A z.2) :=
    continuous_fst.sub (correction_continuous.comp (continuous_const.prodMk continuous_snd))
  exact hc.measurable.comp (hW.prodMk hT)

theorem discretization_error_measurable {X I : Type*} [MeasurableSpace X]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)] (π : I → I)
    (W : X → BoundedPath I) (hW : Measurable W) :
    Measurable (fun x ↦ ‖W x-precompose π (W x)‖) :=
  ((continuous_id.sub (precomposeCLM π).continuous).norm.measurable).comp hW

theorem integrable_bl {X Y : Type*} [MeasurableSpace X] [PseudoMetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ : Measure X) [IsFiniteMeasure μ]
    (h : BoundedContinuousFunction Y ℝ) (hb : ∀ y, |h y| ≤ 1) (V : X → Y) (hV : Measurable V) :
    Integrable (fun x ↦ h (V x)) μ :=
  Integrable.of_bound (h.continuous.measurable.comp hV).aestronglyMeasurable 1
    (Eventually.of_forall (fun x ↦ by rw [Real.norm_eq_abs]; exact hb _))

theorem integrable_min_two {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → ℝ) (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) :
    Integrable (fun x ↦ min 2 (f x)) μ :=
  Integrable.of_bound (measurable_const.min hf).aestronglyMeasurable 2
    (Eventually.of_forall (fun x ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (min_two_nonneg (h0 x))]
      exact min_two_le_two _))

theorem bl_integral_sub_le {X Y : Type*} [MeasurableSpace X] [PseudoMetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] (μ : Measure X) [IsFiniteMeasure μ]
    (h : BoundedContinuousFunction Y ℝ) (hh : LipschitzWith 1 h) (hb : ∀ y, |h y| ≤ 1)
    (U V : X → Y) (hU : Measurable U) (hV : Measurable V) (B : X → ℝ) (hB : Integrable B μ)
    (hle : ∀ x, min 2 (dist (U x) (V x)) ≤ B x) :
    |(∫ x, h (U x) ∂μ)-(∫ x, h (V x) ∂μ)| ≤ ∫ x, B x ∂μ := by
  rw [← integral_sub (integrable_bl μ h hb U hU) (integrable_bl μ h hb V hV)]
  apply (abs_integral_le_integral_abs).trans
  apply integral_mono ((integrable_bl μ h hb U hU).sub (integrable_bl μ h hb V hV)).abs hB
  intro x
  exact (bl_sub_le h hh hb (U x) (V x)).trans (hle x)

/-- For fixed data, the three-bracket decomposition of a unit
bounded-Lipschitz discrepancy between the secondary process and the
corrected limit. The middle bracket uses a constructed finite-dimensional
unit bounded-Lipschitz test. -/
theorem conditional_bl_split
    {Ξ Ω' I p : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω'] [Fintype p]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] (μ : Measure Ω') [IsProbabilityMeasure μ]
    (S : Finset I) (π : I → S)
    (W : Ξ → BoundedPath I) (Sh Th : Ξ → p → ℝ) (Ah A : p → BoundedPath I)
    (G : Ω' → BoundedPath I) (Tl : Ω' → p → ℝ)
    (hW : Measurable W) (hS : Measurable Sh) (hT : Measurable Th)
    (hG : Measurable G) (hTl : Measurable Tl)
    (h : BoundedContinuousFunction (BoundedPath I) ℝ) (hh : LipschitzWith 1 h)
    (hb : ∀ y, |h y| ≤ 1) :
    |(∫ ξ, h (W ξ-correction Ah (Sh ξ)) ∂ν)-(∫ ω, h (G ω-correction A (Tl ω)) ∂μ)| ≤
      ((∫ ξ, min 2 ‖W ξ-precompose (fun t ↦ (π t).val) (W ξ)‖ ∂ν)+
        (∫ ξ, min 2 ((Fintype.card p : ℝ)*‖Ah-A‖*‖Sh ξ‖) ∂ν)+
        (∫ ξ, min 2 ((Fintype.card p : ℝ)*
          ‖A-(fun j ↦ precompose (fun t ↦ (π t).val) (A j))‖*‖Sh ξ‖) ∂ν)+
        (∫ ξ, min 2 ((Fintype.card p : ℝ)*‖A‖*‖Sh ξ-Th ξ‖) ∂ν))+
      (1+(Fintype.card p : ℝ)*‖A‖)*
        |(∫ ξ, finiteTest S π A h ((fun s : S ↦ W ξ s.val),Th ξ) ∂ν)-
          (∫ ω, finiteTest S π A h ((fun s : S ↦ G ω s.val),Tl ω) ∂μ)|+
      ∫ ω, min 2 (‖G ω-precompose (fun t ↦ (π t).val) (G ω)‖+(Fintype.card p : ℝ)*
          ‖A-(fun j ↦ precompose (fun t ↦ (π t).val) (A j))‖*‖Tl ω‖) ∂μ := by
  set π' : I → I := fun t ↦ (π t).val with hπ'
  set c : ℝ := (Fintype.card p : ℝ) with hc
  set Aπ : p → BoundedPath I := fun j ↦ precompose π' (A j) with hAπ
  set L : ℝ := 1+c*‖A‖ with hL
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hLpos : 0 < L := by positivity
  let V : Ξ → BoundedPath I := fun ξ ↦ discretized S π A ((fun s : S ↦ W ξ s.val),Th ξ)
  let Gπ : Ω' → BoundedPath I := fun ω ↦ discretized S π A ((fun s : S ↦ G ω s.val),Tl ω)
  have hV : Measurable V := (discretized_continuous S π A).measurable.comp
    ((restrict_measurable S W hW).prodMk hT)
  have hGπ : Measurable Gπ := (discretized_continuous S π A).measurable.comp
    ((restrict_measurable S G hG).prodMk hTl)
  have hŴ := corrected_measurable W Sh Ah hW hS
  have hĜ := corrected_measurable G Tl A hG hTl
  have hembed (x : BoundedPath I) : embedFinite π (fun s : S ↦ x s.val) = precompose π' x := by
    ext t
    rfl
  have hVeq (ξ : Ξ) : V ξ = precompose π' (W ξ)-precompose π' (correction A (Th ξ)) := by
    rw [show V ξ = embedFinite π (fun s : S ↦ W ξ s.val)-precompose π' (correction A (Th ξ))
      from rfl,hembed]
  have hGπeq (ω : Ω') : Gπ ω = precompose π' (G ω)-correction Aπ (Tl ω) := by
    rw [show Gπ ω = embedFinite π (fun s : S ↦ G ω s.val)-precompose π' (correction A (Tl ω))
      from rfl,hembed,precompose_correction]
  -- first bracket
  have hnS : Measurable (fun ξ ↦ ‖Sh ξ‖) := continuous_norm.measurable.comp hS
  have hnST : Measurable (fun ξ ↦ ‖Sh ξ-Th ξ‖) := continuous_norm.measurable.comp (hS.sub hT)
  have hdW := discretization_error_measurable π' W hW
  have hi1 : Integrable (fun ξ ↦ min 2 ‖W ξ-precompose π' (W ξ)‖) ν :=
    integrable_min_two ν _ hdW (fun _ ↦ norm_nonneg _)
  have hi2 : Integrable (fun ξ ↦ min 2 (c*‖Ah-A‖*‖Sh ξ‖)) ν :=
    integrable_min_two ν (fun ξ ↦ c*‖Ah-A‖*‖Sh ξ‖) (measurable_const.mul hnS)
      (fun _ ↦ by positivity)
  have hi3 : Integrable (fun ξ ↦ min 2 (c*‖A-Aπ‖*‖Sh ξ‖)) ν :=
    integrable_min_two ν (fun ξ ↦ c*‖A-Aπ‖*‖Sh ξ‖) (measurable_const.mul hnS)
      (fun _ ↦ by positivity)
  have hi4 : Integrable (fun ξ ↦ min 2 (c*‖A‖*‖Sh ξ-Th ξ‖)) ν :=
    integrable_min_two ν (fun ξ ↦ c*‖A‖*‖Sh ξ-Th ξ‖) (measurable_const.mul hnST)
      (fun _ ↦ by positivity)
  have hB1 : Integrable (fun ξ ↦ min 2 ‖W ξ-precompose π' (W ξ)‖+
      min 2 (c*‖Ah-A‖*‖Sh ξ‖)+min 2 (c*‖A-Aπ‖*‖Sh ξ‖)+min 2 (c*‖A‖*‖Sh ξ-Th ξ‖)) ν :=
    ((hi1.add hi2).add hi3).add hi4
  have hfirst : |(∫ ξ, h (W ξ-correction Ah (Sh ξ)) ∂ν)-(∫ ξ, h (V ξ) ∂ν)| ≤
      ∫ ξ, (min 2 ‖W ξ-precompose π' (W ξ)‖+min 2 (c*‖Ah-A‖*‖Sh ξ‖)+
        min 2 (c*‖A-Aπ‖*‖Sh ξ‖)+min 2 (c*‖A‖*‖Sh ξ-Th ξ‖)) ∂ν := by
    apply bl_integral_sub_le ν h hh hb _ V hŴ hV _ hB1
    intro ξ
    have hid : W ξ-correction Ah (Sh ξ)-V ξ = (W ξ-precompose π' (W ξ))-
        (correction (Ah-A) (Sh ξ)+correction (A-Aπ) (Sh ξ)+
          precompose π' (correction A (Sh ξ-Th ξ))) := by
      rw [hVeq,correction_sub_left,correction_sub_left,correction_sub_right,precompose_sub,
        hAπ,← precompose_correction]
      abel
    have hn : dist (W ξ-correction Ah (Sh ξ)) (V ξ) ≤ ‖W ξ-precompose π' (W ξ)‖+
        c*‖Ah-A‖*‖Sh ξ‖+c*‖A-Aπ‖*‖Sh ξ‖+c*‖A‖*‖Sh ξ-Th ξ‖ := by
      rw [dist_eq_norm,hid]
      have h1 := correction_norm_le (Ah-A) (Sh ξ)
      have h2 := correction_norm_le (A-Aπ) (Sh ξ)
      have h3 := (precompose_norm_le π' (correction A (Sh ξ-Th ξ))).trans
        (correction_norm_le A (Sh ξ-Th ξ))
      calc
        _ ≤ ‖W ξ-precompose π' (W ξ)‖+‖correction (Ah-A) (Sh ξ)+correction (A-Aπ) (Sh ξ)+
            precompose π' (correction A (Sh ξ-Th ξ))‖ := norm_sub_le _ _
        _ ≤ ‖W ξ-precompose π' (W ξ)‖+(‖correction (Ah-A) (Sh ξ)‖+
            ‖correction (A-Aπ) (Sh ξ)‖+‖precompose π' (correction A (Sh ξ-Th ξ))‖) :=
          add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
        _ ≤ _ := by linarith
    calc
      _ ≤ min 2 (‖W ξ-precompose π' (W ξ)‖+c*‖Ah-A‖*‖Sh ξ‖+c*‖A-Aπ‖*‖Sh ξ‖+
          c*‖A‖*‖Sh ξ-Th ξ‖) := min_le_min le_rfl hn
      _ ≤ _ := by
        have ha := norm_nonneg (W ξ-precompose π' (W ξ))
        have hb' : 0 ≤ c*‖Ah-A‖*‖Sh ξ‖ := by positivity
        have hc' : 0 ≤ c*‖A-Aπ‖*‖Sh ξ‖ := by positivity
        have hd' : 0 ≤ c*‖A‖*‖Sh ξ-Th ξ‖ := by positivity
        calc
          _ ≤ min 2 (‖W ξ-precompose π' (W ξ)‖+c*‖Ah-A‖*‖Sh ξ‖+c*‖A-Aπ‖*‖Sh ξ‖)+
              min 2 (c*‖A‖*‖Sh ξ-Th ξ‖) := min_two_add_le (by positivity) hd'
          _ ≤ min 2 (‖W ξ-precompose π' (W ξ)‖+c*‖Ah-A‖*‖Sh ξ‖)+
              min 2 (c*‖A-Aπ‖*‖Sh ξ‖)+min 2 (c*‖A‖*‖Sh ξ-Th ξ‖) :=
            add_le_add (min_two_add_le (by positivity) hc') le_rfl
          _ ≤ _ := add_le_add (add_le_add (min_two_add_le ha hb') le_rfl) le_rfl
  -- third bracket
  have hnTl : Measurable (fun ω ↦ ‖Tl ω‖) := continuous_norm.measurable.comp hTl
  have hdG := discretization_error_measurable π' G hG
  have hB3 : Integrable (fun ω ↦ min 2 (‖G ω-precompose π' (G ω)‖+c*‖A-Aπ‖*‖Tl ω‖)) μ :=
    integrable_min_two μ (fun ω ↦ ‖G ω-precompose π' (G ω)‖+c*‖A-Aπ‖*‖Tl ω‖)
      (hdG.add (measurable_const.mul hnTl)) (fun _ ↦ by positivity)
  have hthird : |(∫ ω, h (Gπ ω) ∂μ)-(∫ ω, h (G ω-correction A (Tl ω)) ∂μ)| ≤
      ∫ ω, min 2 (‖G ω-precompose π' (G ω)‖+c*‖A-Aπ‖*‖Tl ω‖) ∂μ := by
    apply bl_integral_sub_le μ h hh hb Gπ _ hGπ hĜ _ hB3
    intro ω
    apply min_le_min le_rfl
    have hid : Gπ ω-(G ω-correction A (Tl ω)) =
        correction (A-Aπ) (Tl ω)-(G ω-precompose π' (G ω)) := by
      rw [hGπeq,correction_sub_left]
      abel
    rw [dist_eq_norm,hid]
    calc
      _ ≤ ‖correction (A-Aπ) (Tl ω)‖+‖G ω-precompose π' (G ω)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [correction_norm_le (A-Aπ) (Tl ω)]
  -- middle bracket
  have hmid : (∫ ξ, h (V ξ) ∂ν)-(∫ ω, h (Gπ ω) ∂μ) =
      L*((∫ ξ, finiteTest S π A h ((fun s : S ↦ W ξ s.val),Th ξ) ∂ν)-
        (∫ ω, finiteTest S π A h ((fun s : S ↦ G ω s.val),Tl ω) ∂μ)) := by
    have hfun (z : (S → ℝ) × (p → ℝ)) : h (discretized S π A z) = L*finiteTest S π A h z := by
      rw [finiteTest_apply,← mul_assoc,mul_inv_cancel₀ hLpos.ne',one_mul]
    simp only [V,Gπ,hfun,integral_const_mul,mul_sub]
  calc
    _ = |((∫ ξ, h (W ξ-correction Ah (Sh ξ)) ∂ν)-(∫ ξ, h (V ξ) ∂ν))+
        ((∫ ξ, h (V ξ) ∂ν)-(∫ ω, h (Gπ ω) ∂μ))+
        ((∫ ω, h (Gπ ω) ∂μ)-(∫ ω, h (G ω-correction A (Tl ω)) ∂μ))| := by ring_nf
    _ ≤ _ := by
      rw [hmid]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add ?_ ?_)) hthird)
      · refine hfirst.trans_eq ?_
        have e1 : (∫ ξ, (min 2 ‖W ξ-precompose π' (W ξ)‖+min 2 (c*‖Ah-A‖*‖Sh ξ‖)+
            min 2 (c*‖A-Aπ‖*‖Sh ξ‖)+min 2 (c*‖A‖*‖Sh ξ-Th ξ‖)) ∂ν) =
            (∫ ξ, (min 2 ‖W ξ-precompose π' (W ξ)‖+min 2 (c*‖Ah-A‖*‖Sh ξ‖)+
            min 2 (c*‖A-Aπ‖*‖Sh ξ‖)) ∂ν)+∫ ξ, min 2 (c*‖A‖*‖Sh ξ-Th ξ‖) ∂ν :=
          integral_add ((hi1.add hi2).add hi3) hi4
        have e2 : (∫ ξ, (min 2 ‖W ξ-precompose π' (W ξ)‖+min 2 (c*‖Ah-A‖*‖Sh ξ‖)+
            min 2 (c*‖A-Aπ‖*‖Sh ξ‖)) ∂ν) =
            (∫ ξ, (min 2 ‖W ξ-precompose π' (W ξ)‖+min 2 (c*‖Ah-A‖*‖Sh ξ‖)) ∂ν)+
            ∫ ξ, min 2 (c*‖A-Aπ‖*‖Sh ξ‖) ∂ν :=
          integral_add (hi1.add hi2) hi3
        have e3 : (∫ ξ, (min 2 ‖W ξ-precompose π' (W ξ)‖+min 2 (c*‖Ah-A‖*‖Sh ξ‖)) ∂ν) =
            (∫ ξ, min 2 ‖W ξ-precompose π' (W ξ)‖ ∂ν)+∫ ξ, min 2 (c*‖Ah-A‖*‖Sh ξ‖) ∂ν :=
          integral_add hi1 hi2
        rw [e1,e2,e3]
      · rw [abs_mul,abs_of_pos hLpos]

/-- Total boundedness gives a deterministic finite net map at every radius. -/
theorem exists_net_map {I : Type*} [PseudoMetricSpace I]
    (htot : TotallyBounded (Set.univ : Set I)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S : Finset I) (π : I → S), ∀ t, dist t (π t).val ≤ δ := by
  classical
  obtain ⟨T,hT,hcov⟩ := (Metric.totallyBounded_iff.mp htot) δ hδ
  have hx (x : I) : ∃ y ∈ hT.toFinset, dist x y ≤ δ := by
    obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
    exact ⟨y,hT.mem_toFinset.mpr hy,(Metric.mem_ball.mp hxy).le⟩
  choose π hmem hd using hx
  exact ⟨hT.toFinset,fun x ↦ ⟨π x,hmem x⟩,hd⟩

/-- Uniformly continuous bounded paths are uniformly approximated by
precomposition with net maps of vanishing radius. -/
theorem discretization_tendsto {I : Type*} [PseudoMetricSpace I] (f : BoundedPath I)
    (hf : UniformContinuous (fun s ↦ f s)) (π : ℕ → I → I)
    (hπ : ∀ k t, dist t (π k t) ≤ (1/2:ℝ)^k) :
    Tendsto (fun k ↦ ‖f-precompose (π k) f‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ,hδ,hδf⟩ := Metric.uniformContinuous_iff.mp hf (ε/2) (by positivity)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1/2:ℝ) < 1)
  refine ⟨k,fun m hm ↦ ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  have hle : ‖f-precompose (π m) f‖ ≤ ε/2 := by
    rw [← dist_eq_norm]
    apply (path_dist_le_iff _ _ (by positivity)).mpr
    intro t
    have hdist : dist t (π m t) < δ := (hπ m t).trans_lt
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans_lt hk)
    have h := hδf hdist
    rw [Real.dist_eq] at h
    exact h.le
  linarith

theorem vector_discretization_tendsto {I p : Type*} [PseudoMetricSpace I] [Fintype p]
    (A : p → BoundedPath I) (hA : ∀ j, UniformContinuous (fun s ↦ A j s)) (π : ℕ → I → I)
    (hπ : ∀ k t, dist t (π k t) ≤ (1/2:ℝ)^k) :
    Tendsto (fun k ↦ ‖A-(fun j ↦ precompose (π k) (A j))‖) atTop (𝓝 0) := by
  have hj (j : p) := discretization_tendsto (A j) (hA j) π hπ
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ k in atTop, ∀ j, ‖A j-precompose (π k) (A j)‖ < ε/2 := by
    rw [eventually_all]
    intro j
    exact (hj j).eventually (gt_mem_nhds (by positivity))
  obtain ⟨k,hk⟩ := eventually_atTop.mp hev
  refine ⟨k,fun m hm ↦ ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  have hle : ‖A-(fun j ↦ precompose (π m) (A j))‖ ≤ ε/2 :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun j ↦ (hk m hm j).le)
  linarith

theorem vector_discretization_measurable {E I p : Type*} [MeasurableSpace E] [Fintype p]
    [MeasurableSpace (p → BoundedPath I)] [BorelSpace (p → BoundedPath I)]
    (π : I → I) (A : E → p → BoundedPath I) (hA : Measurable A) :
    Measurable (fun e ↦ ‖A e-(fun j ↦ precompose π (A e j))‖) := by
  have hc : Continuous (fun a : p → BoundedPath I ↦ ‖a-(fun j ↦ precompose π (a j))‖) :=
    (continuous_id.sub (continuous_pi (fun j ↦ (precomposeCLM π).continuous.comp
      (continuous_apply j)))).norm
  exact hc.measurable.comp hA

theorem ae_fst_of_ae {E Ω' : Type*} [MeasurableSpace E] [MeasurableSpace Ω']
    (μ : Measure E) [IsProbabilityMeasure μ] (κ : Kernel E Ω') [IsMarkovKernel κ]
    {q : E → Prop} (h : ∀ᵐ e ∂μ, q e) : ∀ᵐ x ∂(μ ⊗ₘ κ), q x.1 := by
  have hfst : (μ ⊗ₘ κ).map Prod.fst = μ := Measure.fst_compProd μ κ
  apply ae_of_ae_map measurable_fst.aemeasurable
  rw [hfst]
  exact h

theorem measure_union_le_add {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {A B : Set Ω} {a b : ℝ≥0∞} (hA : P A ≤ a) (hB : P B ≤ b) : P (A ∪ B) ≤ a+b :=
  (measure_union_le A B).trans (add_le_add hA hB)

theorem measure_union_le_ofReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {A B : Set Ω} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : P A ≤ ENNReal.ofReal a) (hB : P B ≤ ENNReal.ofReal b) :
    P (A ∪ B) ≤ ENNReal.ofReal (a+b) :=
  (measure_union_le A B).trans ((add_le_add hA hB).trans_eq (ENNReal.ofReal_add ha hb).symm)

theorem integral_min_two_le_one {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ)
    [IsProbabilityMeasure ν] (X : Ξ → ℝ) (hX : Measurable X) (M : ℝ)
    (hM : 0 ≤ M) (hX0 : ∀ ξ, 0 ≤ X ξ) :
    ∫ ξ, min 2 (X ξ) ∂ν ≤ M+2*ν.real {ξ | M < X ξ} := by
  simpa only [one_mul] using integral_min_two_le ν X hX 1 M zero_le_one hM hX0

theorem lt_of_sq_lt_sq_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a^2 < b^2) : a < b := by
  by_contra hcon
  push_neg at hcon
  nlinarith

theorem mul_div_scale_le {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (k : ℝ) (hk : 0 < k) :
    a*(ε/(k*(a+1))) ≤ ε/k := by
  have h1 : 0 < k*(a+1) := by positivity
  rw [mul_div_assoc',div_le_div_iff₀ h1 hk]
  nlinarith [mul_nonneg ha hε, mul_nonneg (mul_nonneg ha hε) hk.le]

/-- **General secondary-process theorem, abstract form.** The inputs are
the conditional Gaussian modulus of the leading secondary process in its
own canonical semimetric, the covariance domination and coefficient
conditions of (S4), the two parts of (S1), the finite-dimensional
conditional limit (S3), and uniform continuity of the limiting paths in
the (O3) semimetric. The conditional law of the limit given `U = σ(env)`
is the Markov kernel `κ`. Measurability of the data-dependent
bounded-Lipschitz supremum is not assumed: probabilities are outer. -/
theorem conditional_secondary_limit
    {Ω E Ω' I p : Type*} {Ξ : ℕ → Type*} [MeasurableSpace Ω] [∀ n, MeasurableSpace (Ξ n)]
    [MeasurableSpace E]
    [MeasurableSpace Ω'] [PseudoMetricSpace I] [Nonempty I] [Fintype p]
    [MeasurableSpace (BoundedPath I)] [BorelSpace (BoundedPath I)]
    [MeasurableSpace (p → BoundedPath I)] [BorelSpace (p → BoundedPath I)]
    (htot : TotallyBounded (Set.univ : Set I))
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : (n : ℕ) → Measure (Ξ n)) [∀ n, IsProbabilityMeasure (ν n)]
    (env : Ω → E) (henv : Measurable env) (κ : Kernel E Ω') [IsMarkovKernel κ]
    (G : Ω' → BoundedPath I) (Tl : Ω' → p → ℝ) (Alim : E → p → BoundedPath I)
    (hG : Measurable G) (hTl : Measurable Tl) (hAlim : Measurable Alim)
    (Wlead : (n : ℕ) → Ω → Ξ n → BoundedPath I) (Ssharp Tsharp : (n : ℕ) → Ω → Ξ n → p → ℝ)
    (Ahat : ℕ → Ω → p → BoundedPath I)
    (hW : ∀ n ω, Measurable (Wlead n ω)) (hS : ∀ n ω, Measurable (Ssharp n ω))
    (hT : ∀ n ω, Measurable (Tsharp n ω))
    (ρhat : ℕ → Ω → I → I → ℝ) (ζhat : ℕ → Ω → ℝ) (Bad : ℕ → Set Ω)
    (hBad : Tendsto (fun n ↦ P (Bad n)) atTop (𝓝 0))
    (hmod : ∀ n ω, ω ∉ Bad n → ∀ K : ℕ, ν n {ξ | ∃ s t, ρhat n ω s t < 1/(2:ℝ)^K ∧
      (96*(K:ℝ)+160)/(2:ℝ)^K < |Wlead n ω ξ s-Wlead n ω ξ t|} ≤ ENNReal.ofReal (60/(2:ℝ)^K))
    (hdom : ∀ n, ∀ᵐ ω ∂P, ω ∉ Bad n → ∀ s t, (ρhat n ω s t)^2 ≤ (dist s t)^2+ζhat n ω)
    (hζ : ∀ r : ℝ, 0 < r → Tendsto (fun n ↦ P {ω | r < ζhat n ω}) atTop (𝓝 0))
    (hA : StochasticBounds.Small (fun _ ↦ P) (fun n ω ↦ Ahat n ω-Alim (env ω)))
    (hAcont : ∀ᵐ e ∂(P.map env), ∀ j, UniformContinuous (fun s ↦ Alim e j s))
    (hGcont : ∀ᵐ x ∂((P.map env) ⊗ₘ κ), UniformContinuous (fun s ↦ G x.2 s))
    (hS1tight : ∀ η : ℝ, 0 < η → ∃ M : ℝ, Tendsto (fun n ↦ P {ω |
      ENNReal.ofReal η < ν n {ξ | M < ‖Tsharp n ω ξ‖}}) atTop (𝓝 0))
    (hS1lin : ∀ ε η : ℝ, 0 < ε → 0 < η → Tendsto (fun n ↦ P {ω |
      ENNReal.ofReal η < ν n {ξ | ε < ‖Ssharp n ω ξ-Tsharp n ω ξ‖}}) atTop (𝓝 0))
    (hS3 : ∀ (S : Finset I) (ε : ℝ), 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ f : BoundedContinuousFunction ((S → ℝ) × (p → ℝ)) ℝ,
        LipschitzWith 1 f ∧ (∀ z, |f z| ≤ 1) ∧
        ε < |(∫ ξ, f ((fun s : S ↦ Wlead n ω ξ s.val),Tsharp n ω ξ) ∂ν n)-
          (∫ x, f ((fun s : S ↦ G x s.val),Tl x) ∂κ (env ω))|}) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P {ω |
      ∃ h : BoundedContinuousFunction (BoundedPath I) ℝ,
        LipschitzWith 1 h ∧ (∀ y, |h y| ≤ 1) ∧
        ε < |(∫ ξ, h (Wlead n ω ξ-correction (Ahat n ω) (Ssharp n ω ξ)) ∂ν n)-
          (∫ x, h (G x-correction (Alim (env ω)) (Tl x)) ∂κ (env ω))|}) atTop (𝓝 0) := by
  intro ε hε
  set c : ℝ := (Fintype.card p : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  rw [ENNReal.tendsto_nhds_zero]
  intro η' hη'
  obtain ⟨η,hη,hηle⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η ≤ η' := by
    by_cases htop : η' = ∞
    · exact ⟨1,one_pos,by simp [htop]⟩
    · exact ⟨η'.toReal,ENNReal.toReal_pos hη'.ne' htop,by rw [ENNReal.ofReal_toReal htop]⟩
  -- Step 1: a bound for the limiting coefficient
  obtain ⟨B,hB,hBev⟩ := StochasticBounds.stationary_bounded P (fun ω ↦ Alim (env ω))
    (hAlim.comp henv).aemeasurable (η/8) (by positivity)
  obtain ⟨n0,hn0⟩ := hBev.exists_forall_of_atTop
  have hBP : P {ω | B < ‖Alim (env ω)‖} < ENNReal.ofReal (η/8) := hn0 n0 le_rfl
  -- Step 2: conditional tightness level
  obtain ⟨M0,hM0⟩ := hS1tight (ε/96) (by positivity)
  set M1 : ℝ := max M0 0 with hM1
  have hM10 : 0 ≤ M1 := le_max_right _ _
  -- Step 3: the linearity tolerance
  set κ0 : ℝ := ε/(24*(c*B+1)) with hκ0
  have hκ0pos : 0 < κ0 := by positivity
  -- Step 4a: the chaining level
  have hbudget : Tendsto (fun K : ℕ ↦ (96*(K:ℝ)+160)/(2:ℝ)^K+120/(2:ℝ)^K) atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℕ ↦ (96*(K:ℝ)+160)/(2:ℝ)^K) atTop (𝓝 0) := by
      simpa only [GaussianChaining.modulus_budget_eq] using
        GaussianChaining.modulus_budgets_tendsto_zero.1
    have h2 : Tendsto (fun K : ℕ ↦ 120/(2:ℝ)^K) atTop (𝓝 0) := by
      have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) < 1)).const_mul 120
      simpa only [mul_zero,div_pow,one_pow,mul_one_div] using hg
    simpa only [add_zero] using h1.add h2
  obtain ⟨K,hK⟩ := (hbudget.eventually (gt_mem_nhds (by positivity : (0:ℝ) < ε/12))).exists
  -- Step 4b: nets of every dyadic radius
  have hnet (k : ℕ) := exists_net_map htot (by positivity : (0:ℝ) < (1/2:ℝ)^k)
  choose Snet πnet hπnet using hnet
  let πI : ℕ → I → I := fun k t ↦ (πnet k t).val
  have hπI (k : ℕ) (t : I) : dist t (πI k t) ≤ (1/2:ℝ)^k := hπnet k t
  let Aπ : ℕ → E → p → BoundedPath I := fun k e j ↦ precompose (πI k) (Alim e j)
  -- Step 4c: the coefficient discretization error
  have hXmeas (k : ℕ) : Measurable (fun ω ↦ ‖Alim (env ω)-Aπ k (env ω)‖) :=
    (vector_discretization_measurable (πI k) Alim hAlim).comp henv
  have hXae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖Alim (env ω)-Aπ k (env ω)‖) atTop (𝓝 0) := by
    filter_upwards [ae_of_ae_map henv.aemeasurable hAcont] with ω hω
    exact vector_discretization_tendsto (Alim (env ω)) hω πI hπI
  have hXprob : Tendsto (fun k ↦ P {ω | ε/24 < c*‖Alim (env ω)-Aπ k (env ω)‖*(M1+1)})
      atTop (𝓝 0) := by
    have hin := tendstoInMeasure_iff_dist.mp
      (tendstoInMeasure_of_tendsto_ae (fun k ↦ (hXmeas k).aestronglyMeasurable) hXae)
    have hr : 0 < ε/(24*(c*(M1+1)+1)) := by positivity
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hin _ hr)
      (fun _ ↦ zero_le)
    intro k
    apply measure_mono
    intro ω hω
    simp only [Set.mem_setOf_eq,Real.dist_eq,sub_zero] at hω ⊢
    rw [abs_of_nonneg (norm_nonneg _)]
    have hx := norm_nonneg (Alim (env ω)-Aπ k (env ω))
    have hpos : 0 < 24*(c*(M1+1)+1) := by positivity
    rw [div_le_iff₀ hpos]
    nlinarith
  -- Step 4d: the limit discretization error
  let Φ : ℕ → E × Ω' → ℝ := fun k x ↦
    min 2 (‖G x.2-precompose (πI k) (G x.2)‖+c*‖Alim x.1-Aπ k x.1‖*‖Tl x.2‖)
  have hΦmeas (k : ℕ) : Measurable (Φ k) := by
    have h1 : Measurable (fun x : E × Ω' ↦ ‖G x.2-precompose (πI k) (G x.2)‖) :=
      (discretization_error_measurable (πI k) G hG).comp measurable_snd
    have h2 : Measurable (fun x : E × Ω' ↦ ‖Alim x.1-Aπ k x.1‖) :=
      (vector_discretization_measurable (πI k) Alim hAlim).comp measurable_fst
    have h3 : Measurable (fun x : E × Ω' ↦ ‖Tl x.2‖) :=
      (continuous_norm.measurable.comp hTl).comp measurable_snd
    exact measurable_const.min (h1.add ((h2.const_mul c).mul h3))
  have hΦ0 (k : ℕ) (x : E × Ω') : 0 ≤ Φ k x := min_two_nonneg (by positivity)
  let Ψ : ℕ → E → ℝ := fun k e ↦ ∫ y, Φ k (e,y) ∂κ e
  have hΨmeas (k : ℕ) : Measurable (Ψ k) :=
    ((hΦmeas k).stronglyMeasurable.integral_kernel_prod_right').measurable
  have hΨ0 (k : ℕ) (e : E) : 0 ≤ Ψ k e := integral_nonneg (fun y ↦ hΦ0 k (e,y))
  have hΦint (k : ℕ) : Integrable (Φ k) ((P.map env) ⊗ₘ κ) := by
    apply Integrable.of_bound (hΦmeas k).aestronglyMeasurable 2
    exact Eventually.of_forall (fun x ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (hΦ0 k x)]
      exact min_two_le_two _)
  have hΨint (k : ℕ) : ∫ e, Ψ k e ∂(P.map env) = ∫ x, Φ k x ∂((P.map env) ⊗ₘ κ) :=
    (Measure.integral_compProd (hΦint k)).symm
  have hΦlim : Tendsto (fun k ↦ ∫ x, Φ k x ∂((P.map env) ⊗ₘ κ)) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := (P.map env) ⊗ₘ κ)
      (F := Φ) (f := fun _ ↦ (0:ℝ)) (fun _ ↦ 2)
      (fun k ↦ (hΦmeas k).aestronglyMeasurable) (integrable_const _)
      (fun k ↦ Eventually.of_forall (fun x ↦ by
        rw [Real.norm_eq_abs,abs_of_nonneg (hΦ0 k x)]
        exact min_two_le_two _)) ?_
    · simpa only [integral_zero] using h
    filter_upwards [hGcont,ae_fst_of_ae (P.map env) κ hAcont] with x hGx hAx
    have hg := discretization_tendsto (G x.2) hGx πI hπI
    have ha := vector_discretization_tendsto (Alim x.1) hAx πI hπI
    have hsum : Tendsto (fun k ↦ ‖G x.2-precompose (πI k) (G x.2)‖+
        c*‖Alim x.1-Aπ k x.1‖*‖Tl x.2‖) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_mul,add_zero] using hg.add ((ha.const_mul c).mul_const ‖Tl x.2‖)
    have hmin := (tendsto_const_nhds (x := (2:ℝ))).min hsum
    simpa only [min_eq_right (by norm_num : (0:ℝ) ≤ 2)] using hmin
  have hΨprob : Tendsto (fun k ↦ P {ω | ε/3 < Ψ k (env ω)}) atTop (𝓝 0) := by
    have hbound (k : ℕ) : P {ω | ε/3 < Ψ k (env ω)} ≤
        ENNReal.ofReal ((3/ε)*∫ x, Φ k x ∂((P.map env) ⊗ₘ κ)) := by
      have hset : MeasurableSet {e | ε/3 < Ψ k e} := measurableSet_lt measurable_const (hΨmeas k)
      rw [show {ω | ε/3 < Ψ k (env ω)} = env ⁻¹' {e | ε/3 < Ψ k e} from rfl,
        ← Measure.map_apply henv hset]
      have hm := mul_meas_ge_le_integral_of_nonneg (μ := P.map env)
        (Eventually.of_forall (hΨ0 k)) (Integrable.of_bound (hΨmeas k).aestronglyMeasurable 2
          (Eventually.of_forall (fun e ↦ by
            rw [Real.norm_eq_abs,abs_of_nonneg (hΨ0 k e)]
            calc
              _ ≤ ∫ _y, (2:ℝ) ∂κ e := integral_mono_of_nonneg
                (Eventually.of_forall (fun y ↦ hΦ0 k (e,y))) (integrable_const _)
                (Eventually.of_forall (fun y ↦ min_two_le_two _))
              _ = 2 := by simp))) (ε/3)
      rw [hΨint] at hm
      have hreal : (P.map env).real {e | ε/3 ≤ Ψ k e} ≤
          (3/ε)*∫ x, Φ k x ∂((P.map env) ⊗ₘ κ) := by
        have h3 : (0:ℝ) < ε/3 := by positivity
        calc
          _ ≤ (∫ x, Φ k x ∂((P.map env) ⊗ₘ κ))/(ε/3) := by
            rw [le_div_iff₀ h3]
            linarith
          _ = _ := by field_simp
      calc (P.map env) {e | ε/3 < Ψ k e} ≤ (P.map env) {e | ε/3 ≤ Ψ k e} :=
            measure_mono (fun e (he : ε/3 < Ψ k e) ↦ show ε/3 ≤ Ψ k e from le_of_lt he)
        _ = ENNReal.ofReal ((P.map env).real {e | ε/3 ≤ Ψ k e}) := by
          rw [ofReal_measureReal]
        _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun _ ↦ zero_le) hbound
    have h := (hΦlim.const_mul (3/ε))
    rw [mul_zero] at h
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  -- Step 4e: fix the net
  obtain ⟨k,hkK,hkX,hkΨ⟩ := ((eventually_ge_atTop (K+1)).and
    ((hXprob.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < η/8)))).and
      (hΨprob.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < η/8)))))).exists
  set δ : ℝ := (1/2:ℝ)^k with hδ
  have hδpos : 0 < δ := by positivity
  have hδK : 2*δ^2 < (1/(2:ℝ)^K)^2 := by
    have hle : δ ≤ (1/2:ℝ)^(K+1) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hkK
    have h0 : 0 ≤ δ := hδpos.le
    rw [pow_succ] at hle
    have : (1/(2:ℝ)^K) = (1/2:ℝ)^K := by rw [div_pow,one_pow]
    rw [this]
    nlinarith [pow_pos (by norm_num : (0:ℝ) < 1/2) K]
  -- Step 5: events whose probabilities vanish with `n`
  have hq : 0 < η/12 := by positivity
  have hq' : ENNReal.ofReal 0 < ENNReal.ofReal (η/12) := by
    rw [ENNReal.ofReal_zero]; exact ENNReal.ofReal_pos.mpr hq
  have hsmall (f : ℕ → ℝ≥0∞) (hf : Tendsto f atTop (𝓝 0)) :
      ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal (η/12) :=
    (hf.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hq))).mono (fun _ h ↦ h.le)
  have hrb : 0 < ε/(24*(c*(M1+1)+1)) := by positivity
  have hLB : 0 < 3*(1+c*B) := by positivity
  filter_upwards [hsmall _ (hζ (δ^2) (by positivity)), hsmall _ (hA _ hrb),
    hsmall _ hM0, hsmall _ (hS1lin 1 (ε/96) one_pos (by positivity)),
    hsmall _ (hS1lin κ0 (ε/48) hκ0pos (by positivity)),
    hsmall _ (hS3 (Snet k) (ε/(3*(1+c*B))) (by positivity)),
    hsmall _ hBad] with n ha hb hcc hd he hf hbad
  let Nn : Set Ω := {ω | ¬ (ω ∉ Bad n → ∀ s t, (ρhat n ω s t)^2 ≤ (dist s t)^2+ζhat n ω)}
  have hN : P Nn ≤ ENNReal.ofReal 0 := by
    rw [ENNReal.ofReal_zero]
    exact (ae_iff.mp (hdom n)).le
  refine le_trans ?_ hηle
  refine le_trans (measure_mono ?_) (le_trans (measure_union_le_ofReal P (by positivity) le_rfl
    (measure_union_le_ofReal P (by positivity) (by positivity)
    (measure_union_le_ofReal P (by positivity) (by positivity)
      (measure_union_le_ofReal P (by positivity) (by positivity)
        (measure_union_le_ofReal P (by positivity) (by positivity)
          (measure_union_le_ofReal P (by positivity) (by positivity)
            (measure_union_le_ofReal P (by positivity) (by positivity)
              (measure_union_le_ofReal P (by positivity) (by positivity)
                (measure_union_le_ofReal P (by positivity) (by positivity)
                  (measure_union_le_ofReal P (by positivity) (by positivity) ha hb) hcc) hd) he) hf)
            hBP.le) hkX.le) hkΨ.le) hbad) hN) (ENNReal.ofReal_le_ofReal (by linarith)))
  -- Step 6: outside these events every unit BL discrepancy is at most `ε`
  intro ω hω
  by_contra hout
  simp only [Set.mem_union,not_or,Set.mem_setOf_eq,not_lt,not_not,Nn] at hout
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hωa,hωb⟩,hωc⟩,hωd⟩,hωe⟩,hωf⟩,hωg⟩,hωh⟩,hωi⟩,hωbad⟩,hωN⟩ := hout
  have hωN' := hωN hωbad
  obtain ⟨h,hh,hbh,hgt⟩ := hω
  have hsplit := conditional_bl_split (ν n) (κ (env ω)) (Snet k) (πnet k) (Wlead n ω) (Ssharp n ω)
    (Tsharp n ω) (Ahat n ω) (Alim (env ω)) G Tl (hW n ω) (hS n ω) (hT n ω) hG hTl h hh hbh
  rw [← hc] at hsplit
  set A := Alim (env ω) with hAdef
  have hAB : ‖A‖ ≤ B := hωg
  -- first bracket, chaining term
  have hI1 : (∫ ξ, min 2 ‖Wlead n ω ξ-precompose (fun t ↦ (πnet k t).val) (Wlead n ω ξ)‖ ∂ν n)
      ≤ ε/12 := by
    have hX := discretization_error_measurable (fun t ↦ (πnet k t).val) (Wlead n ω) (hW n ω)
    have hbound : (∫ ξ, min 2 ‖Wlead n ω ξ-precompose (fun t ↦ (πnet k t).val) (Wlead n ω ξ)‖ ∂ν n)
        ≤ (96*(K:ℝ)+160)/(2:ℝ)^K+2*(ν n).real {ξ | (96*(K:ℝ)+160)/(2:ℝ)^K <
          ‖Wlead n ω ξ-precompose (fun t ↦ (πnet k t).val) (Wlead n ω ξ)‖} :=
      integral_min_two_le_one (ν n) _ hX ((96*(K:ℝ)+160)/(2:ℝ)^K) (by positivity)
        (fun _ ↦ norm_nonneg _)
    refine hbound.trans ?_
    have hsub : {ξ | (96*(K:ℝ)+160)/(2:ℝ)^K <
        ‖Wlead n ω ξ-precompose (fun t ↦ (πnet k t).val) (Wlead n ω ξ)‖} ⊆
        {ξ | ∃ s t, ρhat n ω s t < 1/(2:ℝ)^K ∧
          (96*(K:ℝ)+160)/(2:ℝ)^K < |Wlead n ω ξ s-Wlead n ω ξ t|} := by
      intro ξ hξ
      simp only [Set.mem_setOf_eq,← dist_eq_norm] at hξ
      obtain ⟨t,ht⟩ := (path_dist_gt_iff _ _ (by positivity)).mp hξ
      refine ⟨t,πI k t,?_,ht⟩
      have hd := hωN' t (πI k t)
      have hdist : (dist t (πI k t))^2 ≤ δ^2 :=
        pow_le_pow_left₀ dist_nonneg (hπI k t) 2
      exact lt_of_sq_lt_sq_of_nonneg (by positivity) (by linarith)
    have hreal : (ν n).real {ξ | (96*(K:ℝ)+160)/(2:ℝ)^K <
        ‖Wlead n ω ξ-precompose (fun t ↦ (πnet k t).val) (Wlead n ω ξ)‖} ≤ 60/(2:ℝ)^K :=
      (measureReal_mono hsub).trans
        (ENNReal.toReal_le_of_le_ofReal (by positivity) (hmod n ω hωbad K))
    have h120 : 120/(2:ℝ)^K = 2*(60/(2:ℝ)^K) := by ring
    linarith
  -- tail of the re-estimated score
  have hStail : (ν n).real {ξ | M1+1 < ‖Ssharp n ω ξ‖} ≤ ε/48 := by
    have hsub : {ξ | M1+1 < ‖Ssharp n ω ξ‖} ⊆
        {ξ | M0 < ‖Tsharp n ω ξ‖} ∪ {ξ | 1 < ‖Ssharp n ω ξ-Tsharp n ω ξ‖} := by
      intro ξ hξ
      simp only [Set.mem_union,Set.mem_setOf_eq] at hξ ⊢
      by_contra hc'
      push_neg at hc'
      have htri : ‖Ssharp n ω ξ‖ ≤ ‖Tsharp n ω ξ‖+‖Ssharp n ω ξ-Tsharp n ω ξ‖ := by
        simpa using norm_add_le (Tsharp n ω ξ) (Ssharp n ω ξ-Tsharp n ω ξ)
      have hM0M1 : M0 ≤ M1 := le_max_left _ _
      linarith [hc'.1,hc'.2]
    have h1 := ENNReal.toReal_le_of_le_ofReal (by positivity) hωc
    have h2 := ENNReal.toReal_le_of_le_ofReal (by positivity) hωd
    calc
      _ ≤ (ν n).real ({ξ | M0 < ‖Tsharp n ω ξ‖} ∪ {ξ | 1 < ‖Ssharp n ω ξ-Tsharp n ω ξ‖}) :=
        measureReal_mono hsub
      _ ≤ _ := measureReal_union_le _ _
      _ ≤ ε/96+ε/96 := add_le_add h1 h2
      _ = ε/48 := by ring
  have hnS : Measurable (fun ξ ↦ ‖Ssharp n ω ξ‖) := continuous_norm.measurable.comp (hS n ω)
  -- first bracket, coefficient-error term
  have hI2 : (∫ ξ, min 2 (c*‖Ahat n ω-A‖*‖Ssharp n ω ξ‖) ∂ν n) ≤ ε/12 := by
    refine (integral_min_two_le (ν n) _ hnS (c*‖Ahat n ω-A‖) (M1+1) (by positivity) (by positivity)
      (fun _ ↦ norm_nonneg _)).trans ?_
    have hcoef : c*‖Ahat n ω-A‖*(M1+1) ≤ ε/24 := by
      have hle : ‖Ahat n ω-A‖ ≤ ε/(24*(c*(M1+1)+1)) := hωb
      calc
        _ = (c*(M1+1))*‖Ahat n ω-A‖ := by ring
        _ ≤ (c*(M1+1))*(ε/(24*(c*(M1+1)+1))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
        _ ≤ ε/24 := mul_div_scale_le (by positivity) hε.le 24 (by norm_num)
    linarith
  -- first bracket, coefficient-discretization term
  have hI3 : (∫ ξ, min 2 (c*‖A-(fun j ↦ precompose (fun t ↦ (πnet k t).val) (A j))‖*
      ‖Ssharp n ω ξ‖) ∂ν n) ≤ ε/12 := by
    refine (integral_min_two_le (ν n) _ hnS _ (M1+1) (by positivity) (by positivity)
      (fun _ ↦ norm_nonneg _)).trans ?_
    have hcoef : c*‖A-(fun j ↦ precompose (fun t ↦ (πnet k t).val) (A j))‖*(M1+1) ≤ ε/24 := hωh
    linarith
  -- first bracket, linearization term
  have hI4 : (∫ ξ, min 2 (c*‖A‖*‖Ssharp n ω ξ-Tsharp n ω ξ‖) ∂ν n) ≤ ε/12 := by
    have hnST : Measurable (fun ξ ↦ ‖Ssharp n ω ξ-Tsharp n ω ξ‖) :=
      continuous_norm.measurable.comp ((hS n ω).sub (hT n ω))
    refine (integral_min_two_le (ν n) _ hnST (c*‖A‖) κ0 (by positivity) hκ0pos.le
      (fun _ ↦ norm_nonneg _)).trans ?_
    have htail : (ν n).real {ξ | κ0 < ‖Ssharp n ω ξ-Tsharp n ω ξ‖} ≤ ε/48 :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hωe
    have hcoef : c*‖A‖*κ0 ≤ ε/24 := by
      calc
        _ ≤ (c*B)*κ0 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hAB hc0) hκ0pos.le
        _ ≤ ε/24 := mul_div_scale_le (by positivity) hε.le 24 (by norm_num)
    linarith
  -- middle bracket
  have hMid : (1+c*‖A‖)*|(∫ ξ, finiteTest (Snet k) (πnet k) A h
      ((fun s : Snet k ↦ Wlead n ω ξ s.val),Tsharp n ω ξ) ∂ν n)-
      (∫ x, finiteTest (Snet k) (πnet k) A h ((fun s : Snet k ↦ G x s.val),Tl x)
        ∂κ (env ω))| ≤ ε/3 := by
    obtain ⟨hfl,hfb⟩ := finiteTest_bl (Snet k) (πnet k) A h hh hbh
    have hle : |(∫ ξ, finiteTest (Snet k) (πnet k) A h
        ((fun s : Snet k ↦ Wlead n ω ξ s.val),Tsharp n ω ξ) ∂ν n)-
        (∫ x, finiteTest (Snet k) (πnet k) A h ((fun s : Snet k ↦ G x s.val),Tl x)
          ∂κ (env ω))| ≤ ε/(3*(1+c*B)) := by
      by_contra hcon
      exact hωf ⟨finiteTest (Snet k) (πnet k) A h,hfl,hfb,lt_of_not_ge hcon⟩
    have hL : 1+c*‖A‖ ≤ 1+c*B := by nlinarith
    calc
      _ ≤ (1+c*B)*(ε/(3*(1+c*B))) :=
        mul_le_mul hL hle (abs_nonneg _) (by positivity)
      _ = ε/3 := by field_simp
  -- third bracket
  have hI5 : Ψ k (env ω) ≤ ε/3 := hωi
  have htot' : |(∫ ξ, h (Wlead n ω ξ-correction (Ahat n ω) (Ssharp n ω ξ)) ∂ν n)-
      (∫ x, h (G x-correction A (Tl x)) ∂κ (env ω))| ≤
      ((∫ ξ, min 2 ‖Wlead n ω ξ-precompose (fun t ↦ (πnet k t).val) (Wlead n ω ξ)‖ ∂ν n)+
        (∫ ξ, min 2 (c*‖Ahat n ω-A‖*‖Ssharp n ω ξ‖) ∂ν n)+
        (∫ ξ, min 2 (c*‖A-(fun j ↦ precompose (fun t ↦ (πnet k t).val) (A j))‖*
          ‖Ssharp n ω ξ‖) ∂ν n)+
        (∫ ξ, min 2 (c*‖A‖*‖Ssharp n ω ξ-Tsharp n ω ξ‖) ∂ν n))+
      (1+c*‖A‖)*|(∫ ξ, finiteTest (Snet k) (πnet k) A h
        ((fun s : Snet k ↦ Wlead n ω ξ s.val),Tsharp n ω ξ) ∂ν n)-
        (∫ x, finiteTest (Snet k) (πnet k) A h ((fun s : Snet k ↦ G x s.val),Tl x)
          ∂κ (env ω))|+Ψ k (env ω) := hsplit
  linarith

end SecondaryTransfer
end ResidualProcesses
