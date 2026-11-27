import Paper0.FittedQuintic
import Paper0.ProjectedScore
import ResidualProcesses.SlopeActivity

/-! A finite-sample probability bound on the entire fitted-minus-oracle curve.
The localization is an outer event. The fit can use the very same marks. -/
open Finset MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal BigOperators
namespace P0.SmoothReplacement
open ScoreEnvelope ProjectedScore FittedQuintic ResidualProcesses
open QuinticSmoothing
variable {n : ℕ} {Ω K J : Type*} [MeasurableSpace Ω] [Fintype K] [DecidableEq K]
  [Fintype J] {P : Measure Ω} [IsProbabilityMeasure P]

theorem integrable_mark (G : Matrix (Fin n) K ℝ) (e : Ω → Fin n → ℝ)
    (h2 : ∀ i, MemLp (fun ω ↦ e ω i) 2 P) (i : Fin n) :
    Integrable (fun ω ↦ marks G (e ω) i) P := by
  apply Integrable.const_mul
  exact integrable_finsetSum univ fun j _ ↦ ((h2 j).integrable (by norm_num)).const_mul (GeneralProjection.residualMatrix G i j)

theorem curve (G : Matrix (Fin n) K ℝ) (e : Ω → Fin n → ℝ)
    (h2 : ∀ i, MemLp (fun ω ↦ e ω i) 2 P)
    (iso : ∀ i j, (∫ ω, e ω i * e ω j ∂P) = if i=j then 1 else 0)
    (w : ℝ → Fin n → ℝ) {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hw : ∀ i, |w 0 i| ≤ A) (lip : ∀ s t i, |w s i-w t i| ≤ L*|s-t|) :
    Integrable (fun ω ↦ envelope (marks G (e ω)) w L) P ∧
    (∫ ω, envelope (marks G (e ω)) w L ∂P) ≤ A+2*L := by
  apply envelope_mean _ (integrable_mark G e h2) (box G e h2 iso) _ hA hL hw lip
  intro i
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := i.isLt; omega)
  exact (coordinate G e h2 iso i).trans (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hn))

/-- Bounds on a deterministic derivative weight multiplied by a bounded row factor. -/
theorem derivative_curve (u : ℝ → Fin n → ℝ) (f : ℝ → ℝ) (z : Fin n → ℝ)
    {A L S B : ℝ} (hL : 0 ≤ L) (hS : 0 ≤ S)
    (hf : ∀ x, |f x| ≤ A) (hl : ∀ x y, |f x-f y| ≤ L*|x-y|)
    (hu : ∀ s t i, |u s i-u t i| ≤ S*|s-t|) (hz : ∀ i, |z i| ≤ B) :
    (∀ i, |f (u 0 i)*z i| ≤ A*B) ∧
    ∀ s t i, |f (u s i)*z i-f (u t i)*z i| ≤ (L*S*B)*|s-t| := by
  constructor
  · intro i; rw [abs_mul]; exact mul_le_mul (hf _) (hz i) (abs_nonneg _) ((abs_nonneg (f 0)).trans (hf 0))
  · intro s t i; rw [← sub_mul, abs_mul]
    calc _ ≤ (L*(S*|s-t|))*B :=
               mul_le_mul ((hl _ _).trans (mul_le_mul_of_nonneg_left (hu _ _ _) hL)) (hz _)
                 (abs_nonneg _) (by positivity)
         _ = _ := by ring

noncomputable def firstWeight (u : ℝ → Fin n → ℝ) (Z : Fin n → J → ℝ) (j : J)
    (t : ℝ) (i : Fin n) := baseFirst (u t i)*Z i j

noncomputable def secondWeight (u : ℝ → Fin n → ℝ) (Z : Fin n → J → ℝ) (j k : J)
    (t : ℝ) (i : Fin n) := baseSecond (u t i)/2*Z i j*Z i k

theorem uniform_tail (G : Matrix (Fin n) K ℝ) (e : Ω → Fin n → ℝ)
    (h2 : ∀ i, MemLp (fun ω ↦ e ω i) 2 P)
    (iso : ∀ i j, (∫ ω, e ω i * e ω j ∂P) = if i=j then 1 else 0)
    (u : ℝ → Fin n → ℝ) (Z : Fin n → J → ℝ) (a : Ω → ℝ → J → ℝ)
    {S B D ε : ℝ} (hS : 0 ≤ S) (hB : 0 ≤ B) (hD : 0 ≤ D) (hε : 0 < ε)
    (hu : ∀ s t i, |u s i-u t i| ≤ S*|s-t|) (hZ : ∀ i j, |Z i j| ≤ B) :
    P {ω | ∃ t ∈ Set.Icc (0:ℝ) 1,
      ε < |score (marks G (e ω)) (fun i ↦ base (u t i+shift Z (a ω t) i)) -
           score (marks G (e ω)) (fun i ↦ base (u t i))|} ≤
    P {ω | ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ j, D < |a ω t j|} +
    ENNReal.ofReal ((D*Fintype.card J*(30*B+2*(360*S*B)) +
      D^2*Fintype.card J^2*(360*(B^2/2)+2*(60*S*(B^2/2))) +
      60*((Fintype.card J:ℝ)*B*D)^3*Real.sqrt n)/ε) := by
  classical
  let r := fun ω ↦ marks G (e ω)
  let U := fun j ω ↦ envelope (r ω) (firstWeight u Z j) (360*S*B)
  let V := fun j k ω ↦ envelope (r ω) (secondWeight u Z j k) (60*S*(B^2/2))
  have hf j := derivative_curve u baseFirst (fun i ↦ Z i j) (by norm_num : (0:ℝ)≤360) hS
    MeanFunction.abs_baseFirst_le QuinticBump.abs_baseFirst_sub_le hu (fun i ↦ hZ i j)
  have hs (j k : J) : (∀ i, |secondWeight u Z j k 0 i| ≤ 360*(B^2/2)) ∧
      ∀ s t i, |secondWeight u Z j k s i-secondWeight u Z j k t i| ≤ (60*S*(B^2/2))*|s-t| := by
    have hz i : |Z i j*Z i k/2| ≤ B^2/2 := by
      rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),sq]
      gcongr; exacts [hZ _ _, hZ _ _]
    have eq (t i) : secondWeight u Z j k t i = baseSecond (u t i)*(Z i j*Z i k/2) := by
      unfold secondWeight; ring
    simp_rw [eq]
    exact derivative_curve u baseSecond _ (by norm_num) hS QuinticBump.abs_baseSecond_le
      QuinticTaylor.baseSecond_lipschitz hu hz
  have cu j := curve G e h2 iso (firstWeight u Z j) (by positivity) (by positivity) (hf j).1 (hf j).2
  have cv j k := curve G e h2 iso (secondWeight u Z j k) (by positivity) (by positivity)
    (hs j k).1 (hs j k).2
  let c := 60*((Fintype.card J:ℝ)*B*D)^3
  let H := fun ω ↦ D*(∑ j, U j ω)+D^2*(∑ j, ∑ k, V j k ω)+c*(∑ i, |r ω i|)
  have iU := integrable_finsetSum univ (fun j _ ↦ (cu j).1)
  have iV j := integrable_finsetSum univ (fun k _ ↦ (cv j k).1)
  have iVV := integrable_finsetSum univ (fun j _ ↦ iV j)
  have ir := integrable_finsetSum univ (fun i _ ↦ (integrable_mark G e h2 i).abs)
  have hI : Integrable H P := (((iU.const_mul D).add (iVV.const_mul (D^2))).add (ir.const_mul c))
  have enn (w : ℝ → Fin n → ℝ) {L : ℝ} (hL : 0 ≤ L) (ω) : 0 ≤ envelope (r ω) w L := by
    unfold envelope; positivity
  have hN (ω) : 0 ≤ H ω := by
    have uu (j:J) : 0 ≤ U j ω := enn _ (by positivity) _
    have vv (j k:J) : 0 ≤ V j k ω := enn _ (by positivity) _
    have hc : 0 ≤ c := by dsimp [c]; positivity
    exact add_nonneg (add_nonneg (mul_nonneg hD (sum_nonneg fun j _ ↦ uu j))
      (mul_nonneg (sq_nonneg D) (sum_nonneg fun j _ ↦ sum_nonneg fun k _ ↦ vv j k)))
      (mul_nonneg hc (sum_nonneg fun i _ ↦ abs_nonneg _))
  have mU : ∑ j, (∫ ω, U j ω ∂P) ≤ Fintype.card J*(30*B+2*(360*S*B)) := by
    simpa [U,r,mul_add] using sum_le_sum (s:=univ) (fun j _ ↦ (cu j).2)
  have mV : ∑ j, ∑ k, (∫ ω, V j k ω ∂P) ≤ (Fintype.card J:ℝ)^2*(360*(B^2/2)+2*(60*S*(B^2/2))) := by
    have h j := sum_le_sum (s:=univ) (fun k _ ↦ (cv j k).2)
    simpa [V,r,sq, mul_assoc,mul_add] using sum_le_sum (s:=univ) (fun j _ ↦ h j)
  have mr : ∑ i, (∫ ω, |r ω i| ∂P) ≤ Real.sqrt n := by
    have h := sum_le_sum (s:=univ) (fun i _ ↦ coordinate G e h2 iso i)
    have eq : (n:ℝ)*(Real.sqrt n)⁻¹=Real.sqrt n := by
      by_cases h0 : Real.sqrt n=0
      · simp [h0]
      · field_simp; nlinarith [Real.sq_sqrt (Nat.cast_nonneg n)]
    simpa [eq] using h
  have hmean : (∫ ω, H ω ∂P) ≤ _ := calc
    _ = D*(∑ j, ∫ ω, U j ω ∂P)+D^2*(∑ j, ∑ k, ∫ ω, V j k ω ∂P)+c*(∑ i, ∫ ω, |r ω i| ∂P) := by
      dsimp only [H]
      rw [integral_add (f := fun ω ↦ D*(∑ j, U j ω)+D^2*(∑ j, ∑ k, V j k ω)) ((iU.const_mul D).add (iVV.const_mul (D^2))) (ir.const_mul c),
          integral_add (iU.const_mul D) (iVV.const_mul (D^2))]
      simp only [integral_const_mul, integral_finsetSum _ (fun j _ ↦ (cu j).1),
        integral_finsetSum _ (fun j _ ↦ iV j), integral_finsetSum _ (fun k _ ↦ (cv _ k).1),
        integral_finsetSum _ (fun i _ ↦ (integrable_mark G e h2 i).abs), U,V,r]
      try rw [integral_finsetSum _ (fun j _ ↦ (cu j).1), integral_finsetSum _ (fun j _ ↦ iV j), integral_finsetSum _ (fun i _ ↦ (integrable_mark G e h2 i).abs)]
      try simp_rw [integral_finsetSum _ (fun k _ ↦ (cv _ k).1)]
    _ ≤ D*(Fintype.card J*(30*B+2*(360*S*B))) +
        D^2*((Fintype.card J:ℝ)^2*(360*(B^2/2)+2*(60*S*(B^2/2))))+c*Real.sqrt n := by
      have hc : 0 ≤ c := by dsimp [c]; positivity
      gcongr
  apply (measure_mono (t := {ω | ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ j, D < |a ω t j|} ∪ {ω | ε < H ω}) ?_).trans
  · apply (measure_union_le _ _).trans
    apply add_le_add le_rfl
    apply (SlopeActivity.markov_nonnegative P H hI hN ε hε).trans
    apply ENNReal.ofReal_le_ofReal
    gcongr
    simpa [c,mul_assoc] using hmean
  · rintro ω ⟨t,ht,he⟩
    by_cases bad : ∃ j, D < |a ω t j|
    · exact Or.inl ⟨t,ht,bad⟩
    · push Not at bad
      exact Or.inr (he.trans_le (path_error _ _ _ _ hB hD hZ bad _ _
        (fun j ↦ score_le_envelope _ _ (by positivity) ht (hf j).2)
        (fun j k ↦ score_le_envelope _ _ (by positivity) ht (hs j k).2)))

end P0.SmoothReplacement
